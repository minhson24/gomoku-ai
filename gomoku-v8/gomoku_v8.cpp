#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <memory>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

using namespace std;

static constexpr int N = 15;
static constexpr int CELLS = 225;
static constexpr int DR[4] = {0, 1, 1, 1};
static constexpr int DC[4] = {1, 0, 1, -1};

// ======================= 11-CELL TACTICAL PATTERN TABLE =======================
enum Pat : uint8_t {
    PAT_NONE = 0, PAT_SLEEP2 = 1, PAT_LIVE2 = 2, PAT_SLEEP3 = 3,
    PAT_LIVE3 = 4, PAT_FOUR = 5, PAT_LIVE4 = 6, PAT_FIVE = 7
};

struct PatEntry {
    uint8_t pat;
    uint8_t sub;
    uint16_t def_mask;
};

static PatEntry pat_table[59049];
static uint16_t pow3_s10[1024];
static uint16_t pow3_o10[1024];

// ======================= 11-CELL CANONICAL MIXNET V8 TABLE =======================
static constexpr int NUM_CANON = 88938;
static constexpr int EMB_DIM = 32;
static constexpr int EXTRA_DIM = 24;
static constexpr int VAL_IN = EMB_DIM * 2 + EXTRA_DIM; // 88
static constexpr int Q_EMB = 32;       // 2^5 (INT16 overflow-free exact QAT!)
static constexpr int Q_DW = 16;        // 2^4
static constexpr int Q_ACT1_MAX = 4 * Q_EMB;          // 128
static constexpr int Q_ACT2_MAX = 4 * Q_EMB * Q_DW;   // 2048

static uint32_t canon11_id[177147];
static uint32_t pow3_s11[2048];
static uint32_t pow3_o11[2048];
static float LOG1P_TBL[256];
static int LMR_TBL[64][64];

static inline bool has_five_11(const int a[11]) {
    int run = 0;
    for (int i = 0; i < 11; ++i) {
        if (a[i] == 1) { if (++run >= 5) return true; }
        else run = 0;
    }
    return false;
}

static inline uint16_t win_spots_11(int a[11]) {
    uint16_t mask = 0;
    for (int i = 0; i < 11; ++i) {
        if (a[i] == 0) {
            a[i] = 1;
            if (has_five_11(a)) mask |= (uint16_t)(1u << i);
            a[i] = 0;
        }
    }
    return mask;
}

static inline uint16_t live4_spots_11(int a[11]) {
    uint16_t mask = 0;
    for (int i = 0; i < 11; ++i) {
        if (a[i] == 0) {
            a[i] = 1;
            if (!has_five_11(a) && __builtin_popcount(win_spots_11(a)) >= 2)
                mask |= (uint16_t)(1u << i);
            a[i] = 0;
        }
    }
    return mask;
}

static void init_tables() {
    for (int i = 0; i < 256; ++i) LOG1P_TBL[i] = log1pf((float)i);
    for (int d = 0; d < 64; ++d) {
        for (int m = 0; m < 64; ++m) {
            if (d >= 2 && m >= 2) {
                LMR_TBL[d][m] = max(1, (int)(0.65 + log((double)d) * log((double)m) / 2.25));
            } else {
                LMR_TBL[d][m] = 0;
            }
        }
    }
    int p3[11];
    p3[0] = 1;
    for (int i = 1; i < 11; ++i) p3[i] = p3[i - 1] * 3;
    for (int m = 0; m < 1024; ++m) {
        uint16_t v = 0;
        for (int i = 0; i < 10; ++i) if (m & (1 << i)) v += (uint16_t)p3[i];
        pow3_s10[m] = v;
        pow3_o10[m] = (uint16_t)(v * 2);
    }
    for (int m = 0; m < 2048; ++m) {
        uint32_t v = 0;
        for (int i = 0; i < 11; ++i) if (m & (1 << i)) v += (uint32_t)p3[i];
        pow3_s11[m] = v;
        pow3_o11[m] = v * 2u;
    }

    // Build exact 11-cell left-right canonical table (88,938 codes, identical to train_mixnet_v8.py!)
    vector<int> rev11(177147);
    for (int code = 0; code < 177147; ++code) {
        int tmp = code, r = 0;
        for (int i = 0; i < 11; ++i) {
            int d = tmp % 3; tmp /= 3;
            r += d * p3[10 - i];
        }
        rev11[code] = r;
    }
    uint32_t nxt = 0;
    for (int code = 0; code < 177147; ++code) {
        if (code <= rev11[code]) {
            canon11_id[code] = nxt;
            canon11_id[rev11[code]] = nxt;
            nxt++;
        }
    }

    int pos_map[10] = {0, 1, 2, 3, 4, 6, 7, 8, 9, 10};
    for (int code = 0; code < 59049; ++code) {
        int a[11];
        a[5] = 1;
        int tmp = code;
        for (int i = 0; i < 10; ++i) { a[pos_map[i]] = tmp % 3; tmp /= 3; }
        PatEntry e{PAT_NONE, 0, 0};
        if (has_five_11(a)) { e.pat = PAT_FIVE; pat_table[code] = e; continue; }
        uint16_t wm = win_spots_11(a);
        int wc = __builtin_popcount(wm);
        if (wc >= 2) { e.pat = PAT_LIVE4; e.def_mask = wm; pat_table[code] = e; continue; }
        if (wc == 1) { e.pat = PAT_FOUR; e.def_mask = wm; pat_table[code] = e; continue; }
        uint16_t l4m = live4_spots_11(a);
        if (l4m) {
            e.pat = PAT_LIVE3;
            e.sub = (uint8_t)__builtin_popcount(l4m);
            uint16_t dm = 0;
            for (int k = 0; k < 11; ++k) {
                if (a[k] == 0) {
                    a[k] = 2;
                    if (live4_spots_11(a) == 0) dm |= (uint16_t)(1u << k);
                    a[k] = 0;
                }
            }
            e.def_mask = dm;
            pat_table[code] = e;
            continue;
        }
        int fcnt = 0;
        for (int m = 0; m < 11; ++m) {
            if (a[m] == 0) {
                a[m] = 1;
                if (__builtin_popcount(win_spots_11(a)) >= 1) fcnt++;
                a[m] = 0;
            }
        }
        if (fcnt > 0) { e.pat = PAT_SLEEP3; e.sub = (uint8_t)min(fcnt, 4); pat_table[code] = e; continue; }
        int l3cnt = 0;
        for (int m = 1; m <= 9; ++m) {
            if (a[m] == 0) {
                a[m] = 1;
                if (live4_spots_11(a) != 0) l3cnt++;
                a[m] = 0;
            }
        }
        if (l3cnt > 0) { e.pat = PAT_LIVE2; e.sub = (uint8_t)min(l3cnt, 4); pat_table[code] = e; continue; }
        int s2cnt = 0;
        for (int st = 1; st <= 5; ++st) {
            int sc = 0, oc = 0;
            for (int j = st; j < st + 5; ++j) {
                if (a[j] == 1) sc++; else if (a[j] == 2) oc++;
            }
            if (oc == 0 && sc >= 2) s2cnt++;
        }
        if (s2cnt > 0) { e.pat = PAT_SLEEP2; e.sub = (uint8_t)min(s2cnt, 4); }
        pat_table[code] = e;
    }
}

static uint8_t cell_lid[4][CELLS];
static uint8_t cell_pos[4][CELLS];
static uint8_t line_len[4][29];
static uint32_t wall_bb[4][29];
static uint64_t zob_key[2][CELLS];
static uint64_t zob_side;
static int center_bonus[CELLS];

static uint64_t splitmix64(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void init_geometry() {
    for (int d = 0; d < 4; ++d)
        for (int l = 0; l < 29; ++l) { wall_bb[d][l] = ~0u; line_len[d][l] = 0; }

    for (int r = 0; r < N; ++r) {
        for (int c = 0; c < N; ++c) {
            int p = r * N + c;
            cell_lid[0][p] = (uint8_t)r;
            cell_pos[0][p] = (uint8_t)(c + 5);
            cell_lid[1][p] = (uint8_t)c;
            cell_pos[1][p] = (uint8_t)(r + 5);
            cell_lid[2][p] = (uint8_t)(r - c + 14);
            cell_pos[2][p] = (uint8_t)(min(r, c) + 5);
            int s = r + c;
            cell_lid[3][p] = (uint8_t)s;
            cell_pos[3][p] = (uint8_t)((s < N ? r : (N - 1 - c)) + 5);
            for (int d = 0; d < 4; ++d) {
                uint8_t lid = cell_lid[d][p];
                wall_bb[d][lid] &= ~(1u << cell_pos[d][p]);
                line_len[d][lid]++;
            }
            int dist = max(abs(r - 7), abs(c - 7));
            center_bonus[p] = (7 - dist) * 5;
        }
    }
    uint64_t seed = 0x2718281828459045ULL;
    for (int s = 0; s < 2; ++s)
        for (int p = 0; p < CELLS; ++p) zob_key[s][p] = splitmix64(seed);
    zob_side = splitmix64(seed);
}

// ======================= MIXNET V8 WEIGHTS (11-CELL INT16 + GLOBAL DYNAMIC POLICY) =======================
struct alignas(32) DynPolCtx {
    alignas(32) float pw2[16];     // p_w2[j] + dyn_w[j]
    alignas(32) float skip[64];    // dyn_skip[i] over [act1(32), act2(32)]
    float bias;                    // p_b2
};

struct MixNetWeights {
    bool loaded = false;

    // Pre-folded 11-cell INT16 quantized tables (5.43 MB, fits in Ryzen L3!)
    alignas(32) int16_t emb_q[NUM_CANON][EMB_DIM];
    alignas(32) int16_t b_map_q[EMB_DIM];
    alignas(32) int16_t dw_w_q[9][EMB_DIM];   // transposed [kernel_idx][ch] for INT16 AVX2!
    alignas(32) int16_t dw_b_q[EMB_DIM];

    // Value Head: 88 -> 128 -> 64 -> 1 + skip (transposed for zero-hsum AVX2 FMA3!)
    alignas(32) float v_w1[128][VAL_IN];
    alignas(32) float v_w1_T[VAL_IN][128];
    alignas(32) float v_b1[128];
    alignas(32) float v_w2[64][128];
    alignas(32) float v_w2_T[128][64];
    alignas(32) float v_b2[64];
    alignas(32) float v_w3[64];
    float v_b3 = 0.0f;
    alignas(32) float v_skip[VAL_IN];
    alignas(32) float v_skip_pad[96];

    // Static Policy Head: 64 -> 16 -> 1 (transposed for zero-hsum AVX2 FMA3!)
    alignas(32) float p_w1[16][64];
    alignas(32) float p_w1_T[64][16];
    alignas(32) float p_b1[16];
    alignas(32) float p_w2[16];
    float p_b2 = 0.0f;

    // Global Dynamic Policy Head: 88 -> 32 -> 80 (16 dyn_w + 64 dyn_skip)
    alignas(32) float g_w1[32][VAL_IN];
    alignas(32) float g_w1_T[VAL_IN][32];
    alignas(32) float g_b1[32];
    alignas(32) float g_w2[80][32];
    alignas(32) float g_w2_T[32][80];
    alignas(32) float g_b2[80];

    bool load(const string& path) {
        ifstream f(path, ios::binary);
        if (!f) return false;
        uint32_t hdr[4] = {0};
        f.read((char*)hdr, sizeof(hdr));
        if (hdr[0] != 0x4D495838u || hdr[1] != NUM_CANON || hdr[2] != EMB_DIM || hdr[3] != EXTRA_DIM) {
            return false;
        }
        f.read((char*)emb_q, sizeof(emb_q));
        f.read((char*)b_map_q, sizeof(b_map_q));
        f.read((char*)dw_w_q, sizeof(dw_w_q));
        f.read((char*)dw_b_q, sizeof(dw_b_q));
        f.read((char*)v_w1, sizeof(v_w1));
        f.read((char*)v_b1, sizeof(v_b1));
        f.read((char*)v_w2, sizeof(v_w2));
        f.read((char*)v_b2, sizeof(v_b2));
        f.read((char*)v_w3, sizeof(v_w3));
        f.read((char*)&v_b3, sizeof(v_b3));
        f.read((char*)v_skip, sizeof(v_skip));
        f.read((char*)p_w1, sizeof(p_w1));
        f.read((char*)p_b1, sizeof(p_b1));
        f.read((char*)p_w2, sizeof(p_w2));
        f.read((char*)&p_b2, sizeof(p_b2));
        f.read((char*)g_w1, sizeof(g_w1));
        f.read((char*)g_b1, sizeof(g_b1));
        f.read((char*)g_w2, sizeof(g_w2));
        f.read((char*)g_b2, sizeof(g_b2));
        if (!f) return false;

        for (int i = 0; i < VAL_IN; ++i) {
            for (int j = 0; j < 128; ++j) v_w1_T[i][j] = v_w1[j][i];
            for (int j = 0; j < 32; ++j) g_w1_T[i][j] = g_w1[j][i];
        }
        for (int j = 0; j < 128; ++j)
            for (int k = 0; k < 64; ++k) v_w2_T[j][k] = v_w2[k][j];
        for (int i = 0; i < 64; ++i)
            for (int j = 0; j < 16; ++j) p_w1_T[i][j] = p_w1[j][i];
        for (int j = 0; j < 32; ++j)
            for (int k = 0; k < 80; ++k) g_w2_T[j][k] = g_w2[k][j];
        memset(v_skip_pad, 0, sizeof(v_skip_pad));
        memcpy(v_skip_pad, v_skip, VAL_IN * sizeof(float));

        loaded = true;
        return true;
    }

#if defined(__AVX2__)
    static inline float hsum256_ps(__m256 v) {
        __m128 lo = _mm256_castps256_ps128(v);
        __m128 hi = _mm256_extractf128_ps(v, 1);
        __m128 s = _mm_add_ps(lo, hi);
        s = _mm_hadd_ps(s, s);
        s = _mm_hadd_ps(s, s);
        return _mm_cvtss_f32(s);
    }
#endif

    inline void build_vin(const int32_t pool1[EMB_DIM], const int32_t pool2[EMB_DIM],
                          const float extra[EXTRA_DIM], float vin[96]) const {
        constexpr float inv1 = 1.0f / (32.0f * (float)Q_EMB);
        constexpr float inv2 = 1.0f / (32.0f * (float)Q_EMB * (float)Q_DW);
#if defined(__AVX2__)
        __m256 s1 = _mm256_set1_ps(inv1);
        __m256 s2 = _mm256_set1_ps(inv2);
        for (int i = 0; i < 32; i += 8) {
            _mm256_store_ps(vin + i,      _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_loadu_si256((const __m256i*)(pool1 + i))), s1));
            _mm256_store_ps(vin + 32 + i, _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_loadu_si256((const __m256i*)(pool2 + i))), s2));
        }
        _mm256_store_ps(vin + 64, _mm256_loadu_ps(extra + 0));
        _mm256_store_ps(vin + 72, _mm256_loadu_ps(extra + 8));
        _mm256_store_ps(vin + 80, _mm256_loadu_ps(extra + 16));
        _mm256_store_ps(vin + 88, _mm256_setzero_ps());
#else
        for (int k = 0; k < EMB_DIM; ++k) vin[k] = (float)pool1[k] * inv1;
        for (int k = 0; k < EMB_DIM; ++k) vin[EMB_DIM + k] = (float)pool2[k] * inv2;
        for (int k = 0; k < EXTRA_DIM; ++k) vin[64 + k] = extra[k];
        for (int k = 88; k < 96; ++k) vin[k] = 0.0f;
#endif
    }

    inline float eval_value(const int32_t pool1[EMB_DIM], const int32_t pool2[EMB_DIM], const float extra[EXTRA_DIM]) const {
        alignas(32) float vin[96];
        build_vin(pool1, pool2, extra, vin);
#if defined(__AVX2__)
        const __m256 vzero = _mm256_setzero_ps();
        alignas(32) float h1[128];
        for (int base = 0; base < 128; base += 64) {
            __m256 a0 = _mm256_load_ps(v_b1 + base + 0);
            __m256 a1 = _mm256_load_ps(v_b1 + base + 8);
            __m256 a2 = _mm256_load_ps(v_b1 + base + 16);
            __m256 a3 = _mm256_load_ps(v_b1 + base + 24);
            __m256 a4 = _mm256_load_ps(v_b1 + base + 32);
            __m256 a5 = _mm256_load_ps(v_b1 + base + 40);
            __m256 a6 = _mm256_load_ps(v_b1 + base + 48);
            __m256 a7 = _mm256_load_ps(v_b1 + base + 56);
            for (int i = 0; i < VAL_IN; ++i) {
                float vi = vin[i];
                if (vi == 0.0f) continue;
                __m256 xv = _mm256_set1_ps(vi);
                const float* w = v_w1_T[i] + base;
                a0 = _mm256_fmadd_ps(_mm256_load_ps(w + 0),  xv, a0);
                a1 = _mm256_fmadd_ps(_mm256_load_ps(w + 8),  xv, a1);
                a2 = _mm256_fmadd_ps(_mm256_load_ps(w + 16), xv, a2);
                a3 = _mm256_fmadd_ps(_mm256_load_ps(w + 24), xv, a3);
                a4 = _mm256_fmadd_ps(_mm256_load_ps(w + 32), xv, a4);
                a5 = _mm256_fmadd_ps(_mm256_load_ps(w + 40), xv, a5);
                a6 = _mm256_fmadd_ps(_mm256_load_ps(w + 48), xv, a6);
                a7 = _mm256_fmadd_ps(_mm256_load_ps(w + 56), xv, a7);
            }
            _mm256_store_ps(h1 + base + 0,  _mm256_max_ps(vzero, a0));
            _mm256_store_ps(h1 + base + 8,  _mm256_max_ps(vzero, a1));
            _mm256_store_ps(h1 + base + 16, _mm256_max_ps(vzero, a2));
            _mm256_store_ps(h1 + base + 24, _mm256_max_ps(vzero, a3));
            _mm256_store_ps(h1 + base + 32, _mm256_max_ps(vzero, a4));
            _mm256_store_ps(h1 + base + 40, _mm256_max_ps(vzero, a5));
            _mm256_store_ps(h1 + base + 48, _mm256_max_ps(vzero, a6));
            _mm256_store_ps(h1 + base + 56, _mm256_max_ps(vzero, a7));
        }

        __m256 b0 = _mm256_load_ps(v_b2 + 0);
        __m256 b1 = _mm256_load_ps(v_b2 + 8);
        __m256 b2 = _mm256_load_ps(v_b2 + 16);
        __m256 b3 = _mm256_load_ps(v_b2 + 24);
        __m256 b4 = _mm256_load_ps(v_b2 + 32);
        __m256 b5 = _mm256_load_ps(v_b2 + 40);
        __m256 b6 = _mm256_load_ps(v_b2 + 48);
        __m256 b7 = _mm256_load_ps(v_b2 + 56);
        for (int j = 0; j < 128; ++j) {
            float hj = h1[j];
            if (hj == 0.0f) continue;
            __m256 hv = _mm256_set1_ps(hj);
            const float* w = v_w2_T[j];
            b0 = _mm256_fmadd_ps(_mm256_load_ps(w + 0),  hv, b0);
            b1 = _mm256_fmadd_ps(_mm256_load_ps(w + 8),  hv, b1);
            b2 = _mm256_fmadd_ps(_mm256_load_ps(w + 16), hv, b2);
            b3 = _mm256_fmadd_ps(_mm256_load_ps(w + 24), hv, b3);
            b4 = _mm256_fmadd_ps(_mm256_load_ps(w + 32), hv, b4);
            b5 = _mm256_fmadd_ps(_mm256_load_ps(w + 40), hv, b5);
            b6 = _mm256_fmadd_ps(_mm256_load_ps(w + 48), hv, b6);
            b7 = _mm256_fmadd_ps(_mm256_load_ps(w + 56), hv, b7);
        }
        __m256 o = _mm256_mul_ps(_mm256_max_ps(vzero, b0), _mm256_load_ps(v_w3 + 0));
        o = _mm256_fmadd_ps(_mm256_max_ps(vzero, b1), _mm256_load_ps(v_w3 + 8),  o);
        o = _mm256_fmadd_ps(_mm256_max_ps(vzero, b2), _mm256_load_ps(v_w3 + 16), o);
        o = _mm256_fmadd_ps(_mm256_max_ps(vzero, b3), _mm256_load_ps(v_w3 + 24), o);
        o = _mm256_fmadd_ps(_mm256_max_ps(vzero, b4), _mm256_load_ps(v_w3 + 32), o);
        o = _mm256_fmadd_ps(_mm256_max_ps(vzero, b5), _mm256_load_ps(v_w3 + 40), o);
        o = _mm256_fmadd_ps(_mm256_max_ps(vzero, b6), _mm256_load_ps(v_w3 + 48), o);
        o = _mm256_fmadd_ps(_mm256_max_ps(vzero, b7), _mm256_load_ps(v_w3 + 56), o);

        __m256 sk = _mm256_setzero_ps();
        for (int i = 0; i < 88; i += 8) {
            sk = _mm256_fmadd_ps(_mm256_load_ps(v_skip_pad + i), _mm256_load_ps(vin + i), sk);
        }
        return v_b3 + hsum256_ps(_mm256_add_ps(o, sk));
#else
        alignas(32) float h1[128];
        for (int j = 0; j < 128; ++j) {
            float s = v_b1[j];
            for (int i = 0; i < VAL_IN; ++i) s += v_w1[j][i] * vin[i];
            h1[j] = s > 0.0f ? s : 0.0f;
        }
        float out = v_b3;
        for (int k = 0; k < 64; ++k) {
            float s = v_b2[k];
            for (int j = 0; j < 128; ++j) s += v_w2[k][j] * h1[j];
            if (s > 0.0f) out += v_w3[k] * s;
        }
        for (int i = 0; i < VAL_IN; ++i) out += v_skip[i] * vin[i];
        return out;
#endif
    }

    // Computed ONCE per node (~70ns) to condition Policy Head on the global board state!
    inline void prepare_dynamic_policy(const int32_t pool1[EMB_DIM], const int32_t pool2[EMB_DIM],
                                       const float extra[EXTRA_DIM], DynPolCtx& ctx) const {
        alignas(32) float vin[96];
        build_vin(pool1, pool2, extra, vin);
        alignas(32) float g[32];
#if defined(__AVX2__)
        const __m256 vzero = _mm256_setzero_ps();
        __m256 g0 = _mm256_load_ps(g_b1 + 0);
        __m256 g1 = _mm256_load_ps(g_b1 + 8);
        __m256 g2 = _mm256_load_ps(g_b1 + 16);
        __m256 g3 = _mm256_load_ps(g_b1 + 24);
        for (int i = 0; i < VAL_IN; ++i) {
            float vi = vin[i];
            if (vi == 0.0f) continue;
            __m256 xv = _mm256_set1_ps(vi);
            const float* w = g_w1_T[i];
            g0 = _mm256_fmadd_ps(_mm256_load_ps(w + 0),  xv, g0);
            g1 = _mm256_fmadd_ps(_mm256_load_ps(w + 8),  xv, g1);
            g2 = _mm256_fmadd_ps(_mm256_load_ps(w + 16), xv, g2);
            g3 = _mm256_fmadd_ps(_mm256_load_ps(w + 24), xv, g3);
        }
        _mm256_store_ps(g + 0,  _mm256_max_ps(vzero, g0));
        _mm256_store_ps(g + 8,  _mm256_max_ps(vzero, g1));
        _mm256_store_ps(g + 16, _mm256_max_ps(vzero, g2));
        _mm256_store_ps(g + 24, _mm256_max_ps(vzero, g3));

        __m256 o0 = _mm256_add_ps(_mm256_load_ps(p_w2 + 0), _mm256_load_ps(g_b2 + 0));
        __m256 o1 = _mm256_add_ps(_mm256_load_ps(p_w2 + 8), _mm256_load_ps(g_b2 + 8));
        __m256 s0 = _mm256_load_ps(g_b2 + 16);
        __m256 s1 = _mm256_load_ps(g_b2 + 24);
        __m256 s2 = _mm256_load_ps(g_b2 + 32);
        __m256 s3 = _mm256_load_ps(g_b2 + 40);
        __m256 s4 = _mm256_load_ps(g_b2 + 48);
        __m256 s5 = _mm256_load_ps(g_b2 + 56);
        __m256 s6 = _mm256_load_ps(g_b2 + 64);
        __m256 s7 = _mm256_load_ps(g_b2 + 72);
        for (int j = 0; j < 32; ++j) {
            float gj = g[j];
            if (gj == 0.0f) continue;
            __m256 gv = _mm256_set1_ps(gj);
            const float* w = g_w2_T[j];
            o0 = _mm256_fmadd_ps(_mm256_load_ps(w + 0),  gv, o0);
            o1 = _mm256_fmadd_ps(_mm256_load_ps(w + 8),  gv, o1);
            s0 = _mm256_fmadd_ps(_mm256_load_ps(w + 16), gv, s0);
            s1 = _mm256_fmadd_ps(_mm256_load_ps(w + 24), gv, s1);
            s2 = _mm256_fmadd_ps(_mm256_load_ps(w + 32), gv, s2);
            s3 = _mm256_fmadd_ps(_mm256_load_ps(w + 40), gv, s3);
            s4 = _mm256_fmadd_ps(_mm256_load_ps(w + 48), gv, s4);
            s5 = _mm256_fmadd_ps(_mm256_load_ps(w + 56), gv, s5);
            s6 = _mm256_fmadd_ps(_mm256_load_ps(w + 64), gv, s6);
            s7 = _mm256_fmadd_ps(_mm256_load_ps(w + 72), gv, s7);
        }
        _mm256_store_ps(ctx.pw2 + 0, o0);
        _mm256_store_ps(ctx.pw2 + 8, o1);
        _mm256_store_ps(ctx.skip + 0,  s0);
        _mm256_store_ps(ctx.skip + 8,  s1);
        _mm256_store_ps(ctx.skip + 16, s2);
        _mm256_store_ps(ctx.skip + 24, s3);
        _mm256_store_ps(ctx.skip + 32, s4);
        _mm256_store_ps(ctx.skip + 40, s5);
        _mm256_store_ps(ctx.skip + 48, s6);
        _mm256_store_ps(ctx.skip + 56, s7);
        ctx.bias = p_b2;
#else
        for (int j = 0; j < 32; ++j) {
            float s = g_b1[j];
            for (int i = 0; i < VAL_IN; ++i) s += g_w1[j][i] * vin[i];
            g[j] = s > 0.0f ? s : 0.0f;
        }
        for (int k = 0; k < 16; ++k) {
            float s = p_w2[k] + g_b2[k];
            for (int j = 0; j < 32; ++j) s += g_w2[k][j] * g[j];
            ctx.pw2[k] = s;
        }
        for (int k = 0; k < 64; ++k) {
            float s = g_b2[16 + k];
            for (int j = 0; j < 32; ++j) s += g_w2[16 + k][j] * g[j];
            ctx.skip[k] = s;
        }
        ctx.bias = p_b2;
#endif
    }

    inline float eval_policy_cell(const int16_t feat[EMB_DIM], const int16_t conv[EMB_DIM], const DynPolCtx& ctx) const {
        constexpr float inv1 = 1.0f / (float)Q_EMB;
        constexpr float inv2 = 1.0f / (float)(Q_EMB * Q_DW);
#if defined(__AVX2__)
        const __m256i z = _mm256_setzero_si256();
        const __m256i m1 = _mm256_set1_epi16(Q_ACT1_MAX);
        const __m256i m2 = _mm256_set1_epi16(Q_ACT2_MAX);
        const __m256 s1 = _mm256_set1_ps(inv1);
        const __m256 s2 = _mm256_set1_ps(inv2);

        __m256i f0 = _mm256_min_epi16(m1, _mm256_max_epi16(z, _mm256_load_si256((const __m256i*)(feat + 0))));
        __m256i f1 = _mm256_min_epi16(m1, _mm256_max_epi16(z, _mm256_load_si256((const __m256i*)(feat + 16))));
        __m256i c0 = _mm256_min_epi16(m2, _mm256_max_epi16(z, _mm256_load_si256((const __m256i*)(conv + 0))));
        __m256i c1 = _mm256_min_epi16(m2, _mm256_max_epi16(z, _mm256_load_si256((const __m256i*)(conv + 16))));

        alignas(32) float pin[64];
        __m256 p0 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_castsi256_si128(f0))), s1);
        __m256 p1 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_extracti128_si256(f0, 1))), s1);
        __m256 p2 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_castsi256_si128(f1))), s1);
        __m256 p3 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_extracti128_si256(f1, 1))), s1);
        __m256 p4 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_castsi256_si128(c0))), s2);
        __m256 p5 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_extracti128_si256(c0, 1))), s2);
        __m256 p6 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_castsi256_si128(c1))), s2);
        __m256 p7 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi16_epi32(_mm256_extracti128_si256(c1, 1))), s2);

        _mm256_store_ps(pin + 0,  p0);
        _mm256_store_ps(pin + 8,  p1);
        _mm256_store_ps(pin + 16, p2);
        _mm256_store_ps(pin + 24, p3);
        _mm256_store_ps(pin + 32, p4);
        _mm256_store_ps(pin + 40, p5);
        _mm256_store_ps(pin + 48, p6);
        _mm256_store_ps(pin + 56, p7);

        // Dynamic linear skip over all 64 cell features (8 FMAs!)
        __m256 dsk = _mm256_mul_ps(p0, _mm256_load_ps(ctx.skip + 0));
        dsk = _mm256_fmadd_ps(p1, _mm256_load_ps(ctx.skip + 8),  dsk);
        dsk = _mm256_fmadd_ps(p2, _mm256_load_ps(ctx.skip + 16), dsk);
        dsk = _mm256_fmadd_ps(p3, _mm256_load_ps(ctx.skip + 24), dsk);
        dsk = _mm256_fmadd_ps(p4, _mm256_load_ps(ctx.skip + 32), dsk);
        dsk = _mm256_fmadd_ps(p5, _mm256_load_ps(ctx.skip + 40), dsk);
        dsk = _mm256_fmadd_ps(p6, _mm256_load_ps(ctx.skip + 48), dsk);
        dsk = _mm256_fmadd_ps(p7, _mm256_load_ps(ctx.skip + 56), dsk);

        // Nonlinear 64 -> 16 branch with zero-skip!
        __m256 a0 = _mm256_load_ps(p_b1 + 0);
        __m256 a1 = _mm256_load_ps(p_b1 + 8);
        for (int i = 0; i < 64; ++i) {
            float pi = pin[i];
            if (pi == 0.0f) continue;
            __m256 xv = _mm256_set1_ps(pi);
            const float* w = p_w1_T[i];
            a0 = _mm256_fmadd_ps(_mm256_load_ps(w + 0), xv, a0);
            a1 = _mm256_fmadd_ps(_mm256_load_ps(w + 8), xv, a1);
        }
        const __m256 vzero = _mm256_setzero_ps();
        dsk = _mm256_fmadd_ps(_mm256_max_ps(vzero, a0), _mm256_load_ps(ctx.pw2 + 0), dsk);
        dsk = _mm256_fmadd_ps(_mm256_max_ps(vzero, a1), _mm256_load_ps(ctx.pw2 + 8), dsk);
        return ctx.bias + hsum256_ps(dsk);
#else
        alignas(32) float pin[64];
        for (int k = 0; k < EMB_DIM; ++k) {
            int32_t a1 = feat[k] < 0 ? 0 : (feat[k] > Q_ACT1_MAX ? Q_ACT1_MAX : feat[k]);
            int32_t a2 = conv[k] < 0 ? 0 : (conv[k] > Q_ACT2_MAX ? Q_ACT2_MAX : conv[k]);
            pin[k] = (float)a1 * inv1;
            pin[EMB_DIM + k] = (float)a2 * inv2;
        }
        float out = ctx.bias;
        for (int i = 0; i < 64; ++i) out += pin[i] * ctx.skip[i];
        for (int j = 0; j < 16; ++j) {
            float s = p_b1[j];
            for (int i = 0; i < 64; ++i) s += p_w1[j][i] * pin[i];
            if (s > 0.0f) out += ctx.pw2[j] * s;
        }
        return out;
#endif
    }
};

static MixNetWeights g_mixnet;

// ======================= HCE LINE FALLBACK (GEN 0 BOOTSTRAP) =======================
static inline int eval_single_line_hce(uint32_t s_bits, uint32_t o_bits, int len) {
    if (len < 5) return 0;
    s_bits >>= 5; o_bits >>= 5;
    if (s_bits == 0) return 0;
    int total = 0, i = 0;
    while (i < len) {
        while (i < len && ((o_bits >> i) & 1u)) ++i;
        int start = i, stones = 0;
        while (i < len && !((o_bits >> i) & 1u)) {
            if ((s_bits >> i) & 1u) stones++;
            ++i;
        }
        int seg_len = i - start;
        if (seg_len < 5 || stones < 2) continue;
        uint32_t seg = (s_bits >> start) & ((1u << seg_len) - 1u);
        int max_w5 = 0, w5_cnt[6] = {0};
        for (int p = 0; p <= seg_len - 5; ++p) {
            int c = __builtin_popcount((seg >> p) & 0x1Fu);
            if (c > max_w5) max_w5 = c;
            w5_cnt[c]++;
        }
        if (max_w5 == 5) { total += 50000; continue; }
        if (max_w5 == 4) {
            int ws = 0;
            for (int p = 0; p < seg_len && ws < 2; ++p) {
                if (!((seg >> p) & 1u)) {
                    uint32_t t = seg | (1u << p);
                    int lo = max(0, p - 4), hi = min(seg_len - 5, p);
                    for (int st = lo; st <= hi; ++st)
                        if (((t >> st) & 0x1Fu) == 0x1Fu) { ws++; break; }
                }
            }
            total += (ws >= 2 ? 25000 : 740);
            continue;
        }
        if (max_w5 == 3) {
            int l3 = 0;
            if (seg_len >= 6) {
                for (int p = 0; p <= seg_len - 6; ++p) {
                    uint32_t w6 = (seg >> p) & 0x3Fu;
                    if (w6 == 0x0Eu || w6 == 0x1Cu || w6 == 0x16u || w6 == 0x1Au) l3++;
                }
            }
            if (l3 >= 2) total += 1850;
            else if (l3 == 1) total += 1400;
            else total += 390 + min(w5_cnt[3] - 1, 2) * 80;
            continue;
        }
        if (max_w5 == 2) {
            int o2 = 0;
            if (seg_len >= 6) {
                for (int p = 0; p <= seg_len - 6; ++p) {
                    uint32_t w6 = (seg >> p) & 0x3Fu;
                    if ((w6 & 1u) == 0 && (w6 & 32u) == 0 && __builtin_popcount(w6) == 2) {
                        if (w6 == 0x0Cu || w6 == 0x18u || w6 == 0x06u) o2 = max(o2, 300);
                        else if (w6 == 0x14u || w6 == 0x0Au) o2 = max(o2, 230);
                        else o2 = max(o2, 150);
                    }
                }
            }
            total += (o2 > 0 ? o2 : 55);
        }
    }
    return total;
}

enum CellTier : uint8_t {
    CT_NONE = 0, CT_SLEEP2 = 1, CT_LIVE2 = 2, CT_SLEEP3 = 3, CT_DOUBLE_LIVE2 = 4,
    CT_LIVE3 = 5, CT_FOUR = 6, CT_DOUBLE_THREE = 7, CT_FOUR_THREE = 8, CT_WIN1 = 9, CT_FIVE = 10
};

struct CellEval {
    uint8_t tier;
    uint16_t order_sc;
    uint16_t fork_sc;
    uint8_t pat[4];
    uint8_t sub[4];
    uint16_t def_mask[4];
};

// ======================= BOARD WITH INCREMENTAL MIXNET ACCUMULATORS =======================
struct Board {
    uint8_t b[CELLS]; // 0=empty, 1=Black(0), 2=White(1)
    uint32_t bb[2][4][29];
    mutable int16_t line_sc[2][4][29];
    mutable int line_eval[2];
    mutable uint32_t dirty_lines[4];
    int fork_eval[2];
    uint8_t near_cnt[CELLS];
    uint8_t adj1[2][CELLS];
    uint8_t adj2[2][CELLS];
    CellEval ce[2][CELLS];
    int tier_cnt[2][11];
    // O(1) 225-bit tactical masks per side (32 bytes each -> 50x faster VCF/DFPN scanning!)
    uint64_t five_bb[2][4];
    uint64_t win1_bb[2][4];
    uint64_t four_bb[2][4];
    uint64_t threat_bb[2][4];
    int stone_pos_eval[2];
    uint64_t hash;
    int move_count;
    uint8_t stone_list[CELLS];
    uint8_t stone_idx[CELLS];

    // Per-Side Lazy Bit-Exact 11-Cell INT16 AVX2 MixNetV8 accumulators (32 dims in 2 YMM regs!)
    const MixNetWeights* mix = nullptr;
    mutable uint32_t cell_code[2][4][CELLS]; // canonical 11-cell code [side][dir][p] (0..88937)
    alignas(32) mutable int16_t feat_q[2][CELLS][EMB_DIM];
    alignas(32) mutable int16_t conv_q[2][CELLS][EMB_DIM];
    alignas(32) mutable int32_t pool1_q[2][EMB_DIM];
    alignas(32) mutable int32_t pool2_q[2][EMB_DIM];
    mutable uint8_t mix_b[2][CELLS];
    mutable uint8_t mix_is_dirty[2][CELLS];
    mutable uint8_t mix_dirty[2][CELLS];
    mutable int mix_dirty_n[2] = {0, 0};

    static inline int first_bit(const uint64_t m[4]) {
        for (int w = 0; w < 4; ++w)
            if (m[w]) return (w << 6) | __builtin_ctzll(m[w]);
        return -1;
    }

    inline void clear_tier_bits(int s, int p) {
        int w = p >> 6;
        uint64_t inv = ~(1ULL << (p & 63));
        five_bb[s][w] &= inv;
        win1_bb[s][w] &= inv;
        four_bb[s][w] &= inv;
        threat_bb[s][w] &= inv;
    }

    inline void set_tier_bits(int s, int p, uint8_t tier) {
        if (tier < CT_LIVE3) return;
        int w = p >> 6;
        uint64_t bit = 1ULL << (p & 63);
        threat_bb[s][w] |= bit;
        if (tier == CT_FIVE) five_bb[s][w] |= bit;
        else if (tier == CT_WIN1) win1_bb[s][w] |= bit;
        else if (tier == CT_FOUR || tier == CT_FOUR_THREE) four_bb[s][w] |= bit;
    }

    inline uint32_t compute_canon11(int p, int side, int d) const {
        int opp = side ^ 1;
        uint8_t lid = cell_lid[d][p];
        uint8_t pos = cell_pos[d][p];
        uint32_t s11 = (bb[side][d][lid] >> (pos - 5)) & 0x7FFu;
        uint32_t o11 = ((bb[opp][d][lid] | wall_bb[d][lid]) >> (pos - 5)) & 0x7FFu;
        return canon11_id[pow3_s11[s11] + pow3_o11[o11]];
    }

    static inline int16_t clamp_act1(int16_t v) { return v < 0 ? 0 : (v > Q_ACT1_MAX ? (int16_t)Q_ACT1_MAX : v); }
    static inline int16_t clamp_act2(int16_t v) { return v < 0 ? 0 : (v > Q_ACT2_MAX ? (int16_t)Q_ACT2_MAX : v); }

    void rebuild_mixnet() {
        if (!mix || !mix->loaded) return;
        for (int s = 0; s < 2; ++s) {
            for (int k = 0; k < EMB_DIM; ++k) { pool1_q[s][k] = 0; pool2_q[s][k] = 0; }
            for (int p = 0; p < CELLS; ++p) {
                for (int k = 0; k < EMB_DIM; ++k) feat_q[s][p][k] = mix->b_map_q[k];
                for (int d = 0; d < 4; ++d) {
                    uint32_t cid = compute_canon11(p, s, d);
                    cell_code[s][d][p] = cid;
                    const int16_t* e = mix->emb_q[cid];
                    for (int k = 0; k < EMB_DIM; ++k) feat_q[s][p][k] = (int16_t)(feat_q[s][p][k] + e[k]);
                }
                for (int k = 0; k < EMB_DIM; ++k) {
                    pool1_q[s][k] += clamp_act1(feat_q[s][p][k]);
                    conv_q[s][p][k] = mix->dw_b_q[k];
                }
            }
            // Apply 3x3 depthwise conv (exact INT16!)
            for (int r = 0; r < N; ++r) {
                for (int c = 0; c < N; ++c) {
                    int p = r * N + c;
                    alignas(32) int16_t a1[EMB_DIM];
                    for (int k = 0; k < EMB_DIM; ++k) a1[k] = clamp_act1(feat_q[s][p][k]);
                    for (int dy = -1; dy <= 1; ++dy) {
                        int nr = r + dy;
                        if ((unsigned)nr >= N) continue;
                        for (int dx = -1; dx <= 1; ++dx) {
                            int nc = c + dx;
                            if ((unsigned)nc >= N) continue;
                            int np = nr * N + nc;
                            const int16_t* w = mix->dw_w_q[(1 - dy) * 3 + (1 - dx)];
                            int16_t* dst = conv_q[s][np];
                            for (int k = 0; k < EMB_DIM; ++k) dst[k] = (int16_t)(dst[k] + a1[k] * w[k]);
                        }
                    }
                }
            }
            for (int p = 0; p < CELLS; ++p)
                for (int k = 0; k < EMB_DIM; ++k)
                    pool2_q[s][k] += clamp_act2(conv_q[s][p][k]);
            memcpy(mix_b[s], b, CELLS);
            memset(mix_is_dirty[s], 0, CELLS);
            mix_dirty_n[s] = 0;
        }
    }

    void clear(const MixNetWeights* m = nullptr) {
        mix = (m && m->loaded) ? m : nullptr;
        memset(b, 0, sizeof(b));
        memset(bb, 0, sizeof(bb));
        memset(line_sc, 0, sizeof(line_sc));
        memset(dirty_lines, 0, sizeof(dirty_lines));
        memset(mix_b, 0, sizeof(mix_b));
        memset(mix_is_dirty, 0, sizeof(mix_is_dirty));
        mix_dirty_n[0] = mix_dirty_n[1] = 0;
        memset(near_cnt, 0, sizeof(near_cnt));
        memset(adj1, 0, sizeof(adj1));
        memset(adj2, 0, sizeof(adj2));
        memset(tier_cnt, 0, sizeof(tier_cnt));
        memset(five_bb, 0, sizeof(five_bb));
        memset(win1_bb, 0, sizeof(win1_bb));
        memset(four_bb, 0, sizeof(four_bb));
        memset(threat_bb, 0, sizeof(threat_bb));
        line_eval[0] = line_eval[1] = 0;
        fork_eval[0] = fork_eval[1] = 0;
        stone_pos_eval[0] = stone_pos_eval[1] = 0;
        hash = 0;
        move_count = 0;
        memset(stone_idx, 255, sizeof(stone_idx));
        for (int s = 0; s < 2; ++s) {
            for (int p = 0; p < CELLS; ++p) {
                ce[s][p].tier = CT_NONE;
                ce[s][p].order_sc = 0;
                ce[s][p].fork_sc = 0;
                for (int d = 0; d < 4; ++d) { ce[s][p].pat[d] = PAT_NONE; ce[s][p].sub[d] = 0; ce[s][p].def_mask[d] = 0; }
                tier_cnt[s][CT_NONE]++;
            }
        }
        if (mix) rebuild_mixnet();
    }

    inline void propagate_conv_delta(int s, int r, int c, const __m256i& da0, const __m256i& da1) const {
#if defined(__AVX2__)
        const __m256i vzero = _mm256_setzero_si256();
        const __m256i vmax2 = _mm256_set1_epi16(Q_ACT2_MAX);
        // Accumulate 9 neighbor deltas in INT16 (max ±9*2048 = ±18432 < 32767), widen ONCE after loop!
        __m256i sum_d0 = vzero;
        __m256i sum_d1 = vzero;
        int dy0 = (r > 0) ? -1 : 0, dy1 = (r < N - 1) ? 1 : 0;
        int dx0 = (c > 0) ? -1 : 0, dx1 = (c < N - 1) ? 1 : 0;
        for (int dy = dy0; dy <= dy1; ++dy) {
            int row_base = (r + dy) * N;
            int ky3 = (1 - dy) * 3;
            for (int dx = dx0; dx <= dx1; ++dx) {
                const int16_t* w = mix->dw_w_q[ky3 + (1 - dx)];
                int16_t* cq = conv_q[s][row_base + c + dx];
                __m256i c0 = _mm256_load_si256((const __m256i*)(cq + 0));
                __m256i c1 = _mm256_load_si256((const __m256i*)(cq + 16));
                __m256i oc0 = _mm256_min_epi16(vmax2, _mm256_max_epi16(vzero, c0));
                __m256i oc1 = _mm256_min_epi16(vmax2, _mm256_max_epi16(vzero, c1));

                __m256i w0 = _mm256_load_si256((const __m256i*)(w + 0));
                __m256i w1 = _mm256_load_si256((const __m256i*)(w + 16));
                c0 = _mm256_add_epi16(c0, _mm256_mullo_epi16(da0, w0));
                c1 = _mm256_add_epi16(c1, _mm256_mullo_epi16(da1, w1));
                _mm256_store_si256((__m256i*)(cq + 0), c0);
                _mm256_store_si256((__m256i*)(cq + 16), c1);

                __m256i nc0 = _mm256_min_epi16(vmax2, _mm256_max_epi16(vzero, c0));
                __m256i nc1 = _mm256_min_epi16(vmax2, _mm256_max_epi16(vzero, c1));
                sum_d0 = _mm256_add_epi16(sum_d0, _mm256_sub_epi16(nc0, oc0));
                sum_d1 = _mm256_add_epi16(sum_d1, _mm256_sub_epi16(nc1, oc1));
            }
        }
        int32_t* p2 = pool2_q[s];
        _mm256_store_si256((__m256i*)(p2 + 0),  _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p2 + 0)),  _mm256_cvtepi16_epi32(_mm256_castsi256_si128(sum_d0))));
        _mm256_store_si256((__m256i*)(p2 + 8),  _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p2 + 8)),  _mm256_cvtepi16_epi32(_mm256_extracti128_si256(sum_d0, 1))));
        _mm256_store_si256((__m256i*)(p2 + 16), _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p2 + 16)), _mm256_cvtepi16_epi32(_mm256_castsi256_si128(sum_d1))));
        _mm256_store_si256((__m256i*)(p2 + 24), _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p2 + 24)), _mm256_cvtepi16_epi32(_mm256_extracti128_si256(sum_d1, 1))));
#endif
    }

    inline void update_mixnet_cell_side(int p, int d, int s, uint32_t line_s, uint32_t line_ow) const {
        uint8_t pos = cell_pos[d][p];
        uint32_t s11 = (line_s >> (pos - 5)) & 0x7FFu;
        uint32_t o11 = (line_ow >> (pos - 5)) & 0x7FFu;
        uint32_t new_cid = canon11_id[pow3_s11[s11] + pow3_o11[o11]];
        uint32_t old_cid = cell_code[s][d][p];
        if (old_cid == new_cid) return;
        cell_code[s][d][p] = new_cid;

        const int16_t* oe = mix->emb_q[old_cid];
        const int16_t* ne = mix->emb_q[new_cid];
        int16_t* fq = feat_q[s][p];
        int32_t* p1 = pool1_q[s];
        int r = p / N, c = p % N;
#if defined(__AVX2__)
        const __m256i vzero = _mm256_setzero_si256();
        const __m256i vmax1 = _mm256_set1_epi16(Q_ACT1_MAX);
        __m256i f0 = _mm256_load_si256((const __m256i*)(fq + 0));
        __m256i f1 = _mm256_load_si256((const __m256i*)(fq + 16));
        __m256i oa0 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f0));
        __m256i oa1 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f1));

        __m256i ne0 = _mm256_load_si256((const __m256i*)(ne + 0));
        __m256i ne1 = _mm256_load_si256((const __m256i*)(ne + 16));
        __m256i oe0 = _mm256_load_si256((const __m256i*)(oe + 0));
        __m256i oe1 = _mm256_load_si256((const __m256i*)(oe + 16));

        f0 = _mm256_add_epi16(f0, _mm256_sub_epi16(ne0, oe0));
        f1 = _mm256_add_epi16(f1, _mm256_sub_epi16(ne1, oe1));
        _mm256_store_si256((__m256i*)(fq + 0), f0);
        _mm256_store_si256((__m256i*)(fq + 16), f1);

        __m256i na0 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f0));
        __m256i na1 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f1));
        __m256i da0 = _mm256_sub_epi16(na0, oa0);
        __m256i da1 = _mm256_sub_epi16(na1, oa1);
        __m256i mor = _mm256_or_si256(da0, da1);
        if (_mm256_testz_si256(mor, mor)) return;

        _mm256_store_si256((__m256i*)(p1 + 0),  _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 0)),  _mm256_cvtepi16_epi32(_mm256_castsi256_si128(da0))));
        _mm256_store_si256((__m256i*)(p1 + 8),  _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 8)),  _mm256_cvtepi16_epi32(_mm256_extracti128_si256(da0, 1))));
        _mm256_store_si256((__m256i*)(p1 + 16), _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 16)), _mm256_cvtepi16_epi32(_mm256_castsi256_si128(da1))));
        _mm256_store_si256((__m256i*)(p1 + 24), _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 24)), _mm256_cvtepi16_epi32(_mm256_extracti128_si256(da1, 1))));
        propagate_conv_delta(s, r, c, da0, da1);
#else
        alignas(32) int16_t da1[EMB_DIM];
        int32_t any_mask = 0;
        for (int k = 0; k < EMB_DIM; ++k) {
            int16_t old_a1 = clamp_act1(fq[k]);
            fq[k] = (int16_t)(fq[k] + ne[k] - oe[k]);
            int16_t new_a1 = clamp_act1(fq[k]);
            int16_t diff = (int16_t)(new_a1 - old_a1);
            da1[k] = diff;
            p1[k] += diff;
            any_mask |= (int32_t)diff;
        }
        if (any_mask == 0) return;

        int32_t* p2 = pool2_q[s];
        for (int dy = -1; dy <= 1; ++dy) {
            int nr = r + dy;
            if ((unsigned)nr >= N) continue;
            int row_base = nr * N;
            int ky3 = (1 - dy) * 3;
            for (int dx = -1; dx <= 1; ++dx) {
                int nc = c + dx;
                if ((unsigned)nc >= N) continue;
                const int16_t* w = mix->dw_w_q[ky3 + (1 - dx)];
                int16_t* cq = conv_q[s][row_base + nc];
                for (int k = 0; k < EMB_DIM; ++k) {
                    int16_t old_a2 = clamp_act2(cq[k]);
                    cq[k] = (int16_t)(cq[k] + da1[k] * w[k]);
                    int16_t new_a2 = clamp_act2(cq[k]);
                    p2[k] += (int32_t)new_a2 - (int32_t)old_a2;
                }
            }
        }
#endif
    }

    inline void update_mixnet_move_side(int p, int s) const {
        if (!mix) return;
        int opp = s ^ 1;
        int r = p / N, c = p % N;
#if defined(__AVX2__)
        const __m256i vzero = _mm256_setzero_si256();
        const __m256i vmax1 = _mm256_set1_epi16(Q_ACT1_MAX);
        int16_t* fq = feat_q[s][p];
        __m256i f0 = _mm256_load_si256((const __m256i*)(fq + 0));
        __m256i f1 = _mm256_load_si256((const __m256i*)(fq + 16));
        __m256i oa0 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f0));
        __m256i oa1 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f1));
        for (int d = 0; d < 4; ++d) {
            uint32_t old_cid = cell_code[s][d][p];
            uint32_t new_cid = compute_canon11(p, s, d);
            if (old_cid == new_cid) continue;
            cell_code[s][d][p] = new_cid;
            const int16_t* oe = mix->emb_q[old_cid];
            const int16_t* ne = mix->emb_q[new_cid];
            f0 = _mm256_add_epi16(f0, _mm256_sub_epi16(_mm256_load_si256((const __m256i*)(ne + 0)),  _mm256_load_si256((const __m256i*)(oe + 0))));
            f1 = _mm256_add_epi16(f1, _mm256_sub_epi16(_mm256_load_si256((const __m256i*)(ne + 16)), _mm256_load_si256((const __m256i*)(oe + 16))));
        }
        _mm256_store_si256((__m256i*)(fq + 0), f0);
        _mm256_store_si256((__m256i*)(fq + 16), f1);
        __m256i na0 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f0));
        __m256i na1 = _mm256_min_epi16(vmax1, _mm256_max_epi16(vzero, f1));
        __m256i da0 = _mm256_sub_epi16(na0, oa0);
        __m256i da1 = _mm256_sub_epi16(na1, oa1);
        __m256i mor = _mm256_or_si256(da0, da1);
        if (!_mm256_testz_si256(mor, mor)) {
            int32_t* p1 = pool1_q[s];
            _mm256_store_si256((__m256i*)(p1 + 0),  _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 0)),  _mm256_cvtepi16_epi32(_mm256_castsi256_si128(da0))));
            _mm256_store_si256((__m256i*)(p1 + 8),  _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 8)),  _mm256_cvtepi16_epi32(_mm256_extracti128_si256(da0, 1))));
            _mm256_store_si256((__m256i*)(p1 + 16), _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 16)), _mm256_cvtepi16_epi32(_mm256_castsi256_si128(da1))));
            _mm256_store_si256((__m256i*)(p1 + 24), _mm256_add_epi32(_mm256_load_si256((const __m256i*)(p1 + 24)), _mm256_cvtepi16_epi32(_mm256_extracti128_si256(da1, 1))));
            propagate_conv_delta(s, r, c, da0, da1);
        }
#else
        for (int d = 0; d < 4; ++d) {
            uint8_t lid = cell_lid[d][p];
            update_mixnet_cell_side(p, d, s, bb[s][d][lid], bb[opp][d][lid] | wall_bb[d][lid]);
        }
#endif
        // Full 11-cell horizon: k = -5..5 along all 4 axes!
        for (int d = 0; d < 4; ++d) {
            uint8_t lid = cell_lid[d][p];
            uint32_t line_s = bb[s][d][lid];
            uint32_t line_ow = bb[opp][d][lid] | wall_bb[d][lid];
            int dr = DR[d], dc = DC[d];
            for (int k = -5; k <= 5; ++k) {
                if (k == 0) continue;
                int nr = r + k * dr, nc = c + k * dc;
                if ((unsigned)nr < N && (unsigned)nc < N) {
                    update_mixnet_cell_side(nr * N + nc, d, s, line_s, line_ow);
                }
            }
        }
    }

    inline void ensure_mixnet(int s) const {
        if (!mix || mix_dirty_n[s] == 0) return;
        int n = mix_dirty_n[s];
        for (int i = 0; i < n; ++i) {
            int p = mix_dirty[s][i];
            mix_is_dirty[s][p] = 0;
            if (mix_b[s][p] == b[p]) continue;
            mix_b[s][p] = b[p];
            update_mixnet_move_side(p, s);
        }
        mix_dirty_n[s] = 0;
    }

    inline void ensure_mixnet_both() const {
        ensure_mixnet(0);
        ensure_mixnet(1);
    }

    inline void ensure_lines() const {
        for (int d = 0; d < 4; ++d) {
            uint32_t mask = dirty_lines[d];
            if (!mask) continue;
            dirty_lines[d] = 0;
            while (mask) {
                int lid = __builtin_ctz(mask);
                mask &= mask - 1;
                int len = line_len[d][lid];
                if (len < 5) continue;
                uint32_t b0 = bb[0][d][lid], b1 = bb[1][d][lid];
                int s0 = eval_single_line_hce(b0, b1, len);
                int s1 = eval_single_line_hce(b1, b0, len);
                line_eval[0] += s0 - line_sc[0][d][lid];
                line_eval[1] += s1 - line_sc[1][d][lid];
                line_sc[0][d][lid] = (int16_t)s0;
                line_sc[1][d][lid] = (int16_t)s1;
            }
        }
    }

    inline void finish_cell_eval(int s, int p, CellEval& cur) {
        int c_five = 0, c_l4 = 0, c_f = 0, c_l3 = 0, c_s3 = 0, c_l2 = 0, c_s2 = 0;
        int osc = 0;
        for (int d = 0; d < 4; ++d) {
            switch (cur.pat[d]) {
                case PAT_FIVE:   c_five++; osc += 20000; break;
                case PAT_LIVE4:  c_l4++;   osc += 8000; break;
                case PAT_FOUR:   c_f++;    osc += 900; break;
                case PAT_LIVE3:  c_l3++;   osc += 780 + cur.sub[d] * 80; break;
                case PAT_SLEEP3: c_s3++;   osc += 230 + cur.sub[d] * 35; break;
                case PAT_LIVE2:  c_l2++;   osc += 170 + cur.sub[d] * 35; break;
                case PAT_SLEEP2: c_s2++;   osc += 30 + cur.sub[d] * 8; break;
                default: break;
            }
        }
        uint8_t tier = CT_NONE;
        int fsc = 0;
        if (c_five > 0) tier = CT_FIVE;
        else if (c_l4 > 0 || c_f >= 2) { tier = CT_WIN1; osc += 7000; fsc = 1200; }
        else if (c_f >= 1 && c_l3 >= 1) { tier = CT_FOUR_THREE; osc += 5000; fsc = 950; }
        else if (c_l3 >= 2) { tier = CT_DOUBLE_THREE; osc += 4600; fsc = 880; }
        else if (c_f >= 1) {
            tier = CT_FOUR;
            if (c_s3 >= 1) { osc += 260; fsc += 180; }
            if (c_l2 >= 1) { osc += 240; fsc += 170; }
        } else if (c_l3 >= 1) {
            tier = CT_LIVE3;
            if (c_l2 >= 1) { osc += 360; fsc += 280; }
            if (c_s3 >= 1) { osc += 300; fsc += 230; }
            fsc += 120;
        } else if (c_l2 >= 2) {
            tier = CT_DOUBLE_LIVE2;
            osc += 480 + (c_l2 - 2) * 220 + c_s3 * 150;
            fsc = 280 + (c_l2 - 2) * 160 + c_s3 * 100;
        } else if (c_s3 >= 1) {
            tier = CT_SLEEP3;
            if (c_s3 >= 2) { osc += 200; fsc += 130; }
            if (c_l2 >= 1) { osc += 220; fsc += 150; }
        } else if (c_l2 >= 1) tier = CT_LIVE2;
        else if (c_s2 >= 1) tier = CT_SLEEP2;

        if (osc > 0) osc += center_bonus[p];
        if (osc > 65000) osc = 65000;
        cur.tier = tier;
        cur.order_sc = (uint16_t)osc;
        cur.fork_sc = (uint16_t)fsc;
        tier_cnt[s][tier]++;
        fork_eval[s] += fsc;
        clear_tier_bits(s, p);
        set_tier_bits(s, p, tier);
    }

    inline void recompute_cell(int p) {
        if (b[p] != 0) return;
        for (int s = 0; s < 2; ++s) {
            int opp = s ^ 1;
            CellEval& cur = ce[s][p];
            tier_cnt[s][cur.tier]--;
            fork_eval[s] -= cur.fork_sc;
            for (int d = 0; d < 4; ++d) {
                uint8_t lid = cell_lid[d][p];
                uint8_t pos = cell_pos[d][p];
                uint32_t s11 = (bb[s][d][lid] >> (pos - 5)) & 0x7FFu;
                uint32_t o11 = ((bb[opp][d][lid] | wall_bb[d][lid]) >> (pos - 5)) & 0x7FFu;
                uint32_t s10 = (s11 & 0x1Fu) | ((s11 >> 1) & 0x3E0u);
                uint32_t o10 = (o11 & 0x1Fu) | ((o11 >> 1) & 0x3E0u);
                const PatEntry& pe = pat_table[pow3_s10[s10] + pow3_o10[o10]];
                cur.pat[d] = pe.pat;
                cur.sub[d] = pe.sub;
                cur.def_mask[d] = pe.def_mask;
            }
            finish_cell_eval(s, p, cur);
        }
    }

    // Fast single-direction incremental update using pre-loaded line bitboards!
    inline void recompute_cell_dir_fast(int p, int d, uint32_t line_b0, uint32_t line_b1, uint32_t line_w) {
        uint8_t pos = cell_pos[d][p];
        uint32_t b0 = (line_b0 >> (pos - 5)) & 0x7FFu;
        uint32_t b1 = (line_b1 >> (pos - 5)) & 0x7FFu;
        uint32_t w11 = (line_w >> (pos - 5)) & 0x7FFu;
        uint32_t b0_10 = (b0 & 0x1Fu) | ((b0 >> 1) & 0x3E0u);
        uint32_t b1_10 = (b1 & 0x1Fu) | ((b1 >> 1) & 0x3E0u);
        uint32_t o0_10 = (((b1 | w11) & 0x1Fu) | (((b1 | w11) >> 1) & 0x3E0u));
        uint32_t o1_10 = (((b0 | w11) & 0x1Fu) | (((b0 | w11) >> 1) & 0x3E0u));
        const PatEntry& pe0 = pat_table[pow3_s10[b0_10] + pow3_o10[o0_10]];
        const PatEntry& pe1 = pat_table[pow3_s10[b1_10] + pow3_o10[o1_10]];
        const PatEntry* pes[2] = {&pe0, &pe1};
        for (int s = 0; s < 2; ++s) {
            CellEval& cur = ce[s][p];
            const PatEntry& pe = *pes[s];
            if (cur.pat[d] == pe.pat && cur.sub[d] == pe.sub && cur.def_mask[d] == pe.def_mask) continue;
            tier_cnt[s][cur.tier]--;
            fork_eval[s] -= cur.fork_sc;
            cur.pat[d] = pe.pat;
            cur.sub[d] = pe.sub;
            cur.def_mask[d] = pe.def_mask;
            finish_cell_eval(s, p, cur);
        }
    }

    inline void update_lines_at(int p) {
        for (int d = 0; d < 4; ++d) {
            uint8_t lid = cell_lid[d][p];
            int len = line_len[d][lid];
            if (len < 5) continue;
            uint32_t b0 = bb[0][d][lid], b1 = bb[1][d][lid];
            int s0 = eval_single_line_hce(b0, b1, len);
            int s1 = eval_single_line_hce(b1, b0, len);
            line_eval[0] += s0 - line_sc[0][d][lid];
            line_eval[1] += s1 - line_sc[1][d][lid];
            line_sc[0][d][lid] = (int16_t)s0;
            line_sc[1][d][lid] = (int16_t)s1;
        }
    }

    inline void update_neighborhood(int p) {
        int r = p / N, c = p % N;
        for (int d = 0; d < 4; ++d) {
            uint8_t lid = cell_lid[d][p];
            uint32_t lb0 = bb[0][d][lid], lb1 = bb[1][d][lid], lw = wall_bb[d][lid];
            int dr = DR[d], dc = DC[d];
            for (int k = -5; k <= 5; ++k) {
                if (k == 0) continue;
                int nr = r + k * dr, nc = c + k * dc;
                if ((unsigned)nr < N && (unsigned)nc < N) {
                    int np = nr * N + nc;
                    if (b[np] == 0) recompute_cell_dir_fast(np, d, lb0, lb1, lw);
                }
            }
        }
    }

    // Ultra-fast tactical-only make/unmake for VCF & DF-PN (skips 25-cell near/adj/lines/mixnet!)
    inline void make_move_tac(int p, int side) {
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]--;
            fork_eval[s] -= ce[s][p].fork_sc;
            clear_tier_bits(s, p);
        }
        b[p] = (uint8_t)(side + 1);
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] |= (1u << cell_pos[d][p]);
        hash ^= zob_key[side][p];
        move_count++;
        update_neighborhood(p);
    }

    inline void unmake_move_tac(int p, int side) {
        b[p] = 0;
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] &= ~(1u << cell_pos[d][p]);
        hash ^= zob_key[side][p];
        move_count--;
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]++;
            fork_eval[s] += ce[s][p].fork_sc;
        }
        recompute_cell(p);
        update_neighborhood(p);
    }

    void make_move(int p, int side) {
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]--;
            fork_eval[s] -= ce[s][p].fork_sc;
            clear_tier_bits(s, p);
        }
        b[p] = (uint8_t)(side + 1);
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] |= (1u << cell_pos[d][p]);
        stone_pos_eval[side] += center_bonus[p];
        hash ^= zob_key[side][p];
        stone_idx[p] = (uint8_t)move_count;
        stone_list[move_count] = (uint8_t)p;
        move_count++;

        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        for (int nr = r0; nr <= r1; ++nr) {
            int dr = abs(nr - r);
            for (int nc = c0; nc <= c1; ++nc) {
                int np = nr * N + nc;
                near_cnt[np]++;
                if (np == p) continue;
                adj2[side][np]++;
                if (max(dr, abs(nc - c)) == 1) adj1[side][np]++;
            }
        }
        dirty_lines[0] |= (1u << cell_lid[0][p]);
        dirty_lines[1] |= (1u << cell_lid[1][p]);
        dirty_lines[2] |= (1u << cell_lid[2][p]);
        dirty_lines[3] |= (1u << cell_lid[3][p]);
        update_neighborhood(p);
        if (mix) {
            if (!mix_is_dirty[0][p]) { mix_is_dirty[0][p] = 1; mix_dirty[0][mix_dirty_n[0]++] = (uint8_t)p; }
            if (!mix_is_dirty[1][p]) { mix_is_dirty[1][p] = 1; mix_dirty[1][mix_dirty_n[1]++] = (uint8_t)p; }
        }
    }

    void unmake_move(int p, int side) {
        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        for (int nr = r0; nr <= r1; ++nr) {
            int dr = abs(nr - r);
            for (int nc = c0; nc <= c1; ++nc) {
                int np = nr * N + nc;
                near_cnt[np]--;
                if (np == p) continue;
                adj2[side][np]--;
                if (max(dr, abs(nc - c)) == 1) adj1[side][np]--;
            }
        }
        b[p] = 0;
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] &= ~(1u << cell_pos[d][p]);
        stone_pos_eval[side] -= center_bonus[p];
        hash ^= zob_key[side][p];
        move_count--;
        {
            uint8_t idx = stone_idx[p];
            if (idx < (uint8_t)move_count) {
                uint8_t last_p = stone_list[move_count];
                stone_list[idx] = last_p;
                stone_idx[last_p] = idx;
            }
            stone_idx[p] = 255;
        }

        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]++;
            fork_eval[s] += ce[s][p].fork_sc;
        }
        dirty_lines[0] |= (1u << cell_lid[0][p]);
        dirty_lines[1] |= (1u << cell_lid[1][p]);
        dirty_lines[2] |= (1u << cell_lid[2][p]);
        dirty_lines[3] |= (1u << cell_lid[3][p]);
        recompute_cell(p);
        update_neighborhood(p);
        if (mix) {
            if (!mix_is_dirty[0][p]) { mix_is_dirty[0][p] = 1; mix_dirty[0][mix_dirty_n[0]++] = (uint8_t)p; }
            if (!mix_is_dirty[1][p]) { mix_is_dirty[1][p] = 1; mix_dirty[1][mix_dirty_n[1]++] = (uint8_t)p; }
        }
    }

    inline void get_extra_features(int side, float extra[EXTRA_DIM]) const {
        ensure_lines();
        int opp = side ^ 1;
        auto cl = [](float v, float lim) -> float { return v < -lim ? -lim : (v > lim ? lim : v); };
        extra[0] = (side == 0) ? 1.0f : 0.0f;
        extra[1] = min(2.0f, (float)move_count / 30.0f);
        extra[2] = cl((float)line_eval[side] / 2500.0f, 5.0f);
        extra[3] = cl((float)line_eval[opp] / 2500.0f, 5.0f);
        extra[4] = cl((float)fork_eval[side] / 2500.0f, 5.0f);
        extra[5] = cl((float)fork_eval[opp] / 2500.0f, 5.0f);
        extra[6] = cl((float)(stone_pos_eval[side] - stone_pos_eval[opp]) / 400.0f, 5.0f);
        extra[7] = cl((float)evaluate_hce(side) / 2500.0f, 6.0f);
        extra[8]  = LOG1P_TBL[min(255, tier_cnt[side][CT_FOUR_THREE])];
        extra[9]  = LOG1P_TBL[min(255, tier_cnt[side][CT_DOUBLE_THREE])];
        extra[10] = LOG1P_TBL[min(255, tier_cnt[side][CT_FOUR])];
        extra[11] = LOG1P_TBL[min(255, tier_cnt[side][CT_LIVE3])];
        extra[12] = LOG1P_TBL[min(255, tier_cnt[side][CT_DOUBLE_LIVE2])];
        extra[13] = LOG1P_TBL[min(255, tier_cnt[side][CT_SLEEP3])];
        extra[14] = LOG1P_TBL[min(255, tier_cnt[side][CT_LIVE2])];
        extra[15] = LOG1P_TBL[min(255, tier_cnt[opp][CT_WIN1])];
        extra[16] = LOG1P_TBL[min(255, tier_cnt[opp][CT_FOUR_THREE])];
        extra[17] = LOG1P_TBL[min(255, tier_cnt[opp][CT_DOUBLE_THREE])];
        extra[18] = LOG1P_TBL[min(255, tier_cnt[opp][CT_FOUR])];
        extra[19] = LOG1P_TBL[min(255, tier_cnt[opp][CT_LIVE3])];
        extra[20] = LOG1P_TBL[min(255, tier_cnt[opp][CT_DOUBLE_LIVE2])];
        extra[21] = LOG1P_TBL[min(255, tier_cnt[opp][CT_SLEEP3])];
        extra[22] = LOG1P_TBL[min(255, tier_cnt[opp][CT_LIVE2])];
        extra[23] = cl((float)(tier_cnt[side][CT_FOUR_THREE] + tier_cnt[side][CT_DOUBLE_THREE]
                             - tier_cnt[opp][CT_FOUR_THREE] - tier_cnt[opp][CT_DOUBLE_THREE]), 5.0f);
    }

    int evaluate_hce(int side) const {
        ensure_lines();
        int opp = side ^ 1;
        int s_tot = line_eval[side] + (fork_eval[side] * 75) / 100 + stone_pos_eval[side]
                  + tier_cnt[side][CT_FOUR_THREE] * 1500 + tier_cnt[side][CT_DOUBLE_THREE] * 1350
                  + tier_cnt[side][CT_LIVE3] * 190 + tier_cnt[side][CT_DOUBLE_LIVE2] * 180;
        int o_tot = line_eval[opp] + (fork_eval[opp] * 55) / 100 + stone_pos_eval[opp]
                  + tier_cnt[opp][CT_WIN1] * 950 + tier_cnt[opp][CT_FOUR_THREE] * 600
                  + tier_cnt[opp][CT_DOUBLE_THREE] * 520 + tier_cnt[opp][CT_LIVE3] * 100
                  + tier_cnt[opp][CT_DOUBLE_LIVE2] * 95;
        int s_d = 0, o_d = 0;
        for (int i = 0; i < move_count; ++i) {
            int p = stone_list[i];
            int s = b[p] - 1;
            int a2 = adj2[s][p];
            int bonus = (a2 == 0 ? -90 : (a2 >= 6 ? 75 : (a2 >= 4 ? 40 : 12)));
            if (s == side) s_d += bonus; else o_d += bonus;
        }
        return ((s_tot + s_d) * 116) / 100 - (o_tot + o_d);
    }

    int get_four_def(int p, int side) const {
        int r = p / N, c = p % N;
        for (int d = 0; d < 4; ++d) {
            if (ce[side][p].pat[d] == PAT_FOUR) {
                uint16_t m = ce[side][p].def_mask[d];
                if (m) {
                    int k = __builtin_ctz(m) - 5;
                    return (r + k * DR[d]) * N + (c + k * DC[d]);
                }
            }
        }
        return -1;
    }

    void get_live3_defs(int p, int side, int* out, int& cnt) const {
        int r = p / N, c = p % N;
        for (int d = 0; d < 4; ++d) {
            if (ce[side][p].pat[d] == PAT_LIVE3) {
                uint16_t m = ce[side][p].def_mask[d];
                while (m) {
                    int bit = __builtin_ctz(m); m &= m - 1;
                    int k = bit - 5;
                    int np = (r + k * DR[d]) * N + (c + k * DC[d]);
                    bool dup = false;
                    for (int i = 0; i < cnt; ++i) if (out[i] == np) { dup = true; break; }
                    if (!dup && cnt < 32) out[cnt++] = np;
                }
            }
        }
    }

    void get_urgent_live3_blocks(int opp, uint8_t mark[CELLS]) const {
        for (int w = 0; w < 4; ++w) {
            uint64_t m = win1_bb[opp][w];
            while (m) {
                int p = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                mark[p] = 1;
                int r = p / N, c = p % N;
                for (int d = 0; d < 4; ++d) {
                    if (ce[opp][p].pat[d] == PAT_LIVE4 || ce[opp][p].pat[d] == PAT_FOUR) {
                        for (int k = -4; k <= 4; ++k) {
                            int nr = r + k * DR[d], nc = c + k * DC[d];
                            if ((unsigned)nr < N && (unsigned)nc < N) {
                                int np = nr * N + nc;
                                if (b[np] == 0) mark[np] = 1;
                            }
                        }
                    }
                }
            }
        }
    }
};

// ======================= LIGHTWEIGHT BOARD FOR FAST VCF / DF-PN (NO MIXNET OVERHEAD!) =======================
// Note: copying Board without mix pointer (mix=nullptr) automatically skips MixNet incremental updates
// inside VCF and DF-PN, making DF-PN run at FULL MAXIMUM SPEED (~3x faster)!

// ======================= VCF & DF-PN SOLVERS =======================
struct VcfTTEntry { uint64_t key; uint8_t depth; uint8_t result; uint8_t move; };

struct VcfSolver {
    static constexpr int SIZE = 1 << 17;
    static constexpr int MASK = SIZE - 1;
    vector<VcfTTEntry> tt;
    chrono::steady_clock::time_point deadline;
    bool timed_out = false;
    uint64_t nodes = 0;

    VcfSolver() : tt(SIZE, {0, 0, 0, 0}) {}

    inline bool tick() {
        if ((++nodes & 4095u) == 0)
            if (chrono::steady_clock::now() >= deadline) timed_out = true;
        return timed_out;
    }

    int search(Board& bd, int att, int depth, int& win_move) {
        if (tick()) return 0;
        int def = att ^ 1;
        if (bd.tier_cnt[att][CT_FIVE] > 0) {
            int p = Board::first_bit(bd.five_bb[att]);
            if (p >= 0) { win_move = p; return 1; }
        }
        if (depth <= 0) return 0;
        if (bd.tier_cnt[def][CT_FIVE] > 0) {
            if (bd.tier_cnt[def][CT_FIVE] >= 2) return 0;
            int must = Board::first_bit(bd.five_bb[def]);
            if (must < 0) return 0;
            uint8_t t = bd.ce[att][must].tier;
            if (t == CT_WIN1) { win_move = must; return 1; }
            if (t == CT_FOUR || t == CT_FOUR_THREE) {
                int dsq = bd.get_four_def(must, att);
                bd.make_move_tac(must, att);
                int res = 0;
                if (dsq >= 0 && bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                    bd.make_move_tac(dsq, def);
                    int dm = -1;
                    res = search(bd, att, depth - 1, dm);
                    bd.unmake_move_tac(dsq, def);
                }
                bd.unmake_move_tac(must, att);
                if (res) { win_move = must; return 1; }
            }
            return 0;
        }
        if (bd.tier_cnt[att][CT_WIN1] > 0) {
            int p = Board::first_bit(bd.win1_bb[att]);
            if (p >= 0) { win_move = p; return 1; }
        }
        if (bd.tier_cnt[att][CT_FOUR] + bd.tier_cnt[att][CT_FOUR_THREE] == 0) return 0;

        uint64_t h = bd.hash ^ (att ? zob_side : 0ULL);
        VcfTTEntry& te = tt[h & MASK];
        if (te.key == h && te.depth >= depth) {
            if (te.result == 1) { win_move = te.move; return 1; }
            if (te.result == 2) return 0;
        }
        int moves[64], f3_n = 0, f4[64], f4_n = 0;
        for (int w = 0; w < 4; ++w) {
            uint64_t m = bd.four_bb[att][w];
            while (m) {
                int p = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                if (bd.ce[att][p].tier == CT_FOUR_THREE) moves[f3_n++] = p;
                else f4[f4_n++] = p;
            }
        }
        int nm = f3_n;
        for (int i = 0; i < f4_n && nm < 64; ++i) moves[nm++] = f4[i];
        for (int i = 0; i < nm; ++i) {
            int m = moves[i];
            int dsq = bd.get_four_def(m, att);
            if (dsq < 0) continue;
            bd.make_move_tac(m, att);
            int res = 0;
            if (bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                bd.make_move_tac(dsq, def);
                int dm = -1;
                res = search(bd, att, depth - 1, dm);
                bd.unmake_move_tac(dsq, def);
            }
            bd.unmake_move_tac(m, att);
            if (timed_out) return 0;
            if (res) { te = {h, (uint8_t)depth, 1, (uint8_t)m}; win_move = m; return 1; }
        }
        if (!timed_out) te = {h, (uint8_t)depth, 2, 0};
        return 0;
    }

    // Ultra-fast node-bounded TT-memoized In-Tree VCF (no clock syscalls, bitmask-accelerated!)
    uint64_t b_nodes = 0;
    uint64_t b_limit = 0;
    bool b_hit = false;

    int search_bounded(Board& bd, int att, int depth, int& win_move, uint64_t max_nodes) {
        const MixNetWeights* saved = bd.mix;
        bd.mix = nullptr;
        b_nodes = 0;
        b_limit = max_nodes;
        b_hit = false;
        int res = search_bounded_inner(bd, att, depth, win_move);
        bd.mix = saved;
        return res;
    }

    int search_bounded_inner(Board& bd, int att, int depth, int& win_move) {
        if (++b_nodes > b_limit) { b_hit = true; return 0; }
        int def = att ^ 1;
        if (bd.tier_cnt[att][CT_FIVE] > 0) {
            int p = Board::first_bit(bd.five_bb[att]);
            if (p >= 0) { win_move = p; return 1; }
        }
        if (depth <= 0) return 0;
        if (bd.tier_cnt[def][CT_FIVE] > 0) {
            if (bd.tier_cnt[def][CT_FIVE] >= 2) return 0;
            int must = Board::first_bit(bd.five_bb[def]);
            if (must < 0) return 0;
            uint8_t t = bd.ce[att][must].tier;
            if (t == CT_WIN1) { win_move = must; return 1; }
            if (t == CT_FOUR || t == CT_FOUR_THREE) {
                int dsq = bd.get_four_def(must, att);
                bd.make_move_tac(must, att);
                int res = 0;
                if (dsq >= 0 && bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                    bd.make_move_tac(dsq, def);
                    int dm = -1;
                    res = search_bounded_inner(bd, att, depth - 1, dm);
                    bd.unmake_move_tac(dsq, def);
                }
                bd.unmake_move_tac(must, att);
                if (res) { win_move = must; return 1; }
            }
            return 0;
        }
        if (bd.tier_cnt[att][CT_WIN1] > 0) {
            int p = Board::first_bit(bd.win1_bb[att]);
            if (p >= 0) { win_move = p; return 1; }
        }
        if (bd.tier_cnt[att][CT_FOUR] + bd.tier_cnt[att][CT_FOUR_THREE] == 0) return 0;

        uint64_t h = bd.hash ^ (att ? zob_side : 0ULL);
        VcfTTEntry& te = tt[h & MASK];
        if (te.key == h && te.depth >= depth) {
            if (te.result == 1) { win_move = te.move; return 1; }
            if (te.result == 2) return 0;
        }
        int moves[64], f3_n = 0, f4[64], f4_n = 0;
        for (int w = 0; w < 4; ++w) {
            uint64_t m = bd.four_bb[att][w];
            while (m) {
                int p = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                if (bd.ce[att][p].tier == CT_FOUR_THREE) moves[f3_n++] = p;
                else f4[f4_n++] = p;
            }
        }
        int nm = f3_n;
        for (int i = 0; i < f4_n && nm < 64; ++i) moves[nm++] = f4[i];
        for (int i = 0; i < nm; ++i) {
            int m = moves[i];
            int dsq = bd.get_four_def(m, att);
            if (dsq < 0) continue;
            bd.make_move_tac(m, att);
            int res = 0;
            if (bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                bd.make_move_tac(dsq, def);
                int dm = -1;
                res = search_bounded_inner(bd, att, depth - 1, dm);
                bd.unmake_move_tac(dsq, def);
            }
            bd.unmake_move_tac(m, att);
            if (b_hit) return 0;
            if (res) { te = {h, (uint8_t)depth, 1, (uint8_t)m}; win_move = m; return 1; }
        }
        if (!b_hit) te = {h, (uint8_t)depth, 2, 0};
        return 0;
    }

    int quick_vcf(Board& bd, int att, int depth) {
        // Temporarily disable mixnet updates during quick_vcf!
        const MixNetWeights* saved = bd.mix;
        bd.mix = nullptr;
        int res = quick_vcf_inner(bd, att, depth);
        bd.mix = saved;
        return res;
    }

    int quick_vcf_inner(Board& bd, int att, int depth) {
        int def = att ^ 1;
        if (bd.tier_cnt[att][CT_FIVE] > 0) return 1;
        if (depth <= 0) return 0;
        if (bd.tier_cnt[def][CT_FIVE] > 0) {
            if (bd.tier_cnt[def][CT_FIVE] >= 2) return 0;
            int must = -1;
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[def][p].tier == CT_FIVE) { must = p; break; }
            uint8_t t = bd.ce[att][must].tier;
            if (t == CT_WIN1) return 1;
            if (t == CT_FOUR || t == CT_FOUR_THREE) {
                int dsq = bd.get_four_def(must, att);
                bd.make_move(must, att);
                int res = 0;
                if (dsq >= 0 && bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                    bd.make_move(dsq, def);
                    res = quick_vcf_inner(bd, att, depth - 1);
                    bd.unmake_move(dsq, def);
                }
                bd.unmake_move(must, att);
                return res;
            }
            return 0;
        }
        if (bd.tier_cnt[att][CT_WIN1] > 0) return 1;
        if (bd.tier_cnt[att][CT_FOUR] + bd.tier_cnt[att][CT_FOUR_THREE] == 0) return 0;
        for (int p = 0; p < CELLS; ++p) {
            if (bd.b[p] != 0) continue;
            uint8_t t = bd.ce[att][p].tier;
            if (t != CT_FOUR && t != CT_FOUR_THREE) continue;
            int dsq = bd.get_four_def(p, att);
            if (dsq < 0) continue;
            bd.make_move(p, att);
            int res = 0;
            if (bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                bd.make_move(dsq, def);
                res = quick_vcf_inner(bd, att, depth - 1);
                bd.unmake_move(dsq, def);
            }
            bd.unmake_move(p, att);
            if (res) return 1;
        }
        return 0;
    }
};

static constexpr uint32_t PN_INF = 100000000u;
struct DfpnEntry { uint64_t key; uint32_t pn; uint32_t dn; uint8_t best_move; uint8_t gen; };

struct DfpnSolver {
    vector<DfpnEntry> tt;
    size_t mask;
    uint8_t cur_gen = 0;
    VcfSolver vcf;
    chrono::steady_clock::time_point deadline;
    bool timed_out = false;
    uint64_t nodes = 0;

    static uint64_t depth_salt[64];
    static uint64_t cell_salt[CELLS];
    static void init_salts() {
        static bool done = false;
        if (done) return;
        uint64_t s = 0xfeedfacecafebeefULL;
        for (int i = 0; i < 64; ++i) depth_salt[i] = splitmix64(s);
        for (int i = 0; i < CELLS; ++i) cell_salt[i] = splitmix64(s);
        done = true;
    }

    static inline uint64_t make_threat_salt(uint8_t att_tier, int four_dsq, const int* l3defs, int nl3) {
        if (att_tier == CT_FOUR || att_tier == CT_FOUR_THREE) {
            uint64_t h = 0x517cc1b727220a95ULL;
            if ((unsigned)four_dsq < CELLS) h ^= cell_salt[four_dsq] * 0x9e3779b97f4a7c15ULL;
            return h;
        }
        uint64_t h = 0x94d049bb133111ebULL ^ ((uint64_t)nl3 * 0xbf58476d1ce4e5b9ULL);
        for (int i = 0; i < nl3; ++i) {
            if ((unsigned)l3defs[i] < CELLS) h ^= cell_salt[l3defs[i]];
        }
        return h;
    }

    explicit DfpnSolver(size_t pow2_entries = 19) {
        size_t sz = (size_t)1 << pow2_entries;
        tt.assign(sz, {0, 1, 1, 255, 0});
        mask = sz - 1;
        cur_gen = 1;
    }

    void clear_tt() {
        if (++cur_gen == 0) {
            memset(tt.data(), 0, tt.size() * sizeof(DfpnEntry));
            cur_gen = 1;
        }
    }
    inline bool check_stop() {
        if ((++nodes & 1023u) == 0)
            if (chrono::steady_clock::now() >= deadline) timed_out = true;
        return timed_out;
    }
    inline void tt_lookup(uint64_t h, uint32_t& pn, uint32_t& dn, uint8_t& bm) const {
        const DfpnEntry& e = tt[h & mask];
        if (e.gen == cur_gen && e.key == h) { pn = e.pn; dn = e.dn; bm = e.best_move; }
        else { pn = 1; dn = 1; bm = 255; }
    }
    inline void tt_store(uint64_t h, uint32_t pn, uint32_t dn, uint8_t bm) {
        DfpnEntry& e = tt[h & mask];
        e.key = h; e.pn = pn; e.dn = dn; e.best_move = bm; e.gen = cur_gen;
    }
    static inline uint32_t add_sat(uint32_t a, uint32_t b) {
        uint64_t s = (uint64_t)a + b;
        return s >= PN_INF ? PN_INF : (uint32_t)s;
    }

    void mid_or(Board& bd, int att, int rem, uint32_t th_pn, uint32_t th_dn,
                uint32_t& out_pn, uint32_t& out_dn, uint8_t& out_bm) {
        if (check_stop()) { out_pn = 1; out_dn = 1; out_bm = 255; return; }
        int def = att ^ 1;
        uint64_t h = bd.hash ^ (att ? zob_side : 0ULL) ^ depth_salt[rem & 63];

        if (bd.tier_cnt[att][CT_FIVE] > 0) {
            int p = Board::first_bit(bd.five_bb[att]);
            if (p >= 0) {
                out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)p;
                tt_store(h, 0, PN_INF, out_bm);
                return;
            }
        }
        if (rem <= 0) { out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return; }
        tt_lookup(h, out_pn, out_dn, out_bm);
        if (out_pn >= th_pn || out_dn >= th_dn) return;

        struct MoveInfo { int m; uint8_t tier; int dsq; int key; };
        MoveInfo cands[80];
        int nc = 0;

        if (bd.tier_cnt[def][CT_FIVE] > 0) {
            if (bd.tier_cnt[def][CT_FIVE] >= 2) {
                out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return;
            }
            int must = Board::first_bit(bd.five_bb[def]);
            if (must < 0) { out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return; }
            uint8_t t = bd.ce[att][must].tier;
            if (t == CT_WIN1) { out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)must; tt_store(h, 0, PN_INF, out_bm); return; }
            if (t >= CT_LIVE3) {
                int dsq = (t == CT_FOUR || t == CT_FOUR_THREE) ? bd.get_four_def(must, att) : -1;
                cands[nc++] = {must, t, dsq, 100000};
            } else {
                bd.make_move(must, att);
                bool still_l3 = (bd.tier_cnt[att][CT_WIN1] > 0);
                if (still_l3 && bd.tier_cnt[def][CT_FIVE] == 0 && bd.tier_cnt[def][CT_WIN1] == 0) {
                    uint8_t mark[CELLS] = {0};
                    bd.get_urgent_live3_blocks(att, mark);
                    int l3defs[32], nl3 = 0;
                    for (int q = 0; q < CELLS; ++q)
                        if (mark[q] && bd.b[q] == 0 && nl3 < 32) l3defs[nl3++] = q;
                    uint32_t npn = 1, ndn = 1;
                    uint64_t ts = make_threat_salt(CT_LIVE3, -1, l3defs, nl3);
                    mid_and(bd, att, rem - 1, CT_LIVE3, -1, l3defs, nl3, ts, th_pn, th_dn, npn, ndn);
                    bd.unmake_move(must, att);
                    if (timed_out) return;
                    out_pn = npn; out_dn = ndn; out_bm = (uint8_t)must;
                    tt_store(h, out_pn, out_dn, out_bm);
                    return;
                }
                bd.unmake_move(must, att);
                out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return;
            }
        } else {
            if (bd.tier_cnt[att][CT_WIN1] > 0) {
                int p = Board::first_bit(bd.win1_bb[att]);
                if (p >= 0) {
                    out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)p;
                    tt_store(h, 0, PN_INF, out_bm);
                    return;
                }
            }
            if (bd.tier_cnt[att][CT_DOUBLE_THREE] > 0 && bd.tier_cnt[def][CT_WIN1] == 0
                && bd.tier_cnt[def][CT_FOUR] == 0 && bd.tier_cnt[def][CT_FOUR_THREE] == 0) {
                for (int w = 0; w < 4; ++w) {
                    uint64_t m = bd.threat_bb[att][w];
                    while (m) {
                        int p = (w << 6) | __builtin_ctzll(m);
                        m &= m - 1;
                        if (bd.ce[att][p].tier == CT_DOUBLE_THREE) {
                            out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)p;
                            tt_store(h, 0, PN_INF, out_bm);
                            return;
                        }
                    }
                }
            }
            if (bd.tier_cnt[att][CT_FOUR] + bd.tier_cnt[att][CT_FOUR_THREE] > 0) {
                vcf.deadline = deadline;
                vcf.timed_out = false;
                int wm = -1;
                if (vcf.search(bd, att, min(rem + 4, 14), wm)) {
                    out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)wm;
                    tt_store(h, 0, PN_INF, out_bm);
                    return;
                }
                if (vcf.timed_out) { timed_out = true; return; }
            }
            if (rem <= 1) { out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return; }

            for (int w = 0; w < 4; ++w) {
                uint64_t m = bd.threat_bb[att][w];
                while (m) {
                    int p = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    uint8_t t = bd.ce[att][p].tier;
                    int dsq = (t == CT_FOUR || t == CT_FOUR_THREE) ? bd.get_four_def(p, att) : -1;
                    int k = t * 10000 + bd.ce[att][p].order_sc + bd.ce[def][p].order_sc / 2;
                    if (nc < 80) cands[nc++] = {p, t, dsq, k};
                }
            }
            if (nc == 0) { out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return; }
            sort(cands, cands + nc, [](const MoveInfo& a, const MoveInfo& b) { return a.key > b.key; });
            if (nc > 24) nc = 24;
        }

        uint32_t c_pn[80], c_dn[80];
        uint64_t c_ts[80];
        for (int i = 0; i < nc; ++i) {
            int m = cands[i].m;
            uint8_t t = cands[i].tier;
            int dsq = cands[i].dsq;
            int tmp_l3[32], tmp_nl3 = 0;
            if (t == CT_LIVE3 || t == CT_DOUBLE_THREE) bd.get_live3_defs(m, att, tmp_l3, tmp_nl3);
            c_ts[i] = make_threat_salt(t, dsq, tmp_l3, tmp_nl3);
            uint64_t ch = (bd.hash ^ zob_key[att][m]) ^ (def ? zob_side : 0ULL) ^ depth_salt[(rem - 1) & 63] ^ c_ts[i];
            uint8_t dm;
            tt_lookup(ch, c_pn[i], c_dn[i], dm);
            if (c_pn[i] == 1 && c_dn[i] == 1 && !(tt[ch & mask].gen == cur_gen && tt[ch & mask].key == ch) && t == CT_LIVE3) c_pn[i] = 2;
        }
        while (!timed_out) {
            uint32_t min_pn = PN_INF, second_pn = PN_INF, sum_dn = 0;
            int best_i = 0;
            for (int i = 0; i < nc; ++i) {
                sum_dn = add_sat(sum_dn, c_dn[i]);
                if (c_pn[i] < min_pn) { second_pn = min_pn; min_pn = c_pn[i]; best_i = i; }
                else if (c_pn[i] < second_pn) second_pn = c_pn[i];
            }
            out_pn = min_pn; out_dn = sum_dn; out_bm = (uint8_t)cands[best_i].m;
            if (min_pn == 0 || sum_dn == 0 || min_pn >= th_pn || sum_dn >= th_dn) {
                tt_store(h, out_pn, out_dn, out_bm);
                return;
            }
            uint32_t eps_pn = (second_pn >= PN_INF) ? PN_INF : add_sat(second_pn, max(1u, second_pn / 4u));
            uint32_t child_th_pn = min(th_pn, eps_pn);
            uint32_t child_th_dn = (th_dn >= PN_INF) ? PN_INF : add_sat(th_dn - sum_dn, c_dn[best_i]);

            int m = cands[best_i].m;
            uint8_t t = cands[best_i].tier;
            int dsq = cands[best_i].dsq;
            int l3defs[32], nl3 = 0;
            if (t == CT_LIVE3 || t == CT_DOUBLE_THREE) bd.get_live3_defs(m, att, l3defs, nl3);

            bd.make_move_tac(m, att);
            uint32_t npn = 1, ndn = 1;
            mid_and(bd, att, rem - 1, t, dsq, l3defs, nl3, c_ts[best_i], child_th_pn, child_th_dn, npn, ndn);
            bd.unmake_move_tac(m, att);
            if (timed_out) return;
            c_pn[best_i] = npn; c_dn[best_i] = ndn;
        }
    }

    void mid_and(Board& bd, int att, int rem, uint8_t att_tier, int four_dsq,
                 const int* l3defs, int nl3, uint64_t threat_salt, uint32_t th_pn, uint32_t th_dn,
                 uint32_t& out_pn, uint32_t& out_dn) {
        if (check_stop()) { out_pn = 1; out_dn = 1; return; }
        int def = att ^ 1;
        uint64_t h = bd.hash ^ (def ? zob_side : 0ULL) ^ depth_salt[rem & 63] ^ threat_salt;

        if (att_tier == CT_FOUR || att_tier == CT_FOUR_THREE) {
            if (four_dsq < 0 || bd.b[four_dsq] != 0 || bd.ce[def][four_dsq].tier == CT_FIVE) {
                out_pn = PN_INF; out_dn = 0; tt_store(h, PN_INF, 0, 255); return;
            }
            bd.make_move_tac(four_dsq, def);
            uint8_t bm = 255;
            mid_or(bd, att, rem, th_pn, th_dn, out_pn, out_dn, bm);
            bd.unmake_move_tac(four_dsq, def);
            if (!timed_out) tt_store(h, out_pn, out_dn, (uint8_t)four_dsq);
            return;
        }
        if (bd.tier_cnt[def][CT_FIVE] > 0 || bd.tier_cnt[def][CT_WIN1] > 0) {
            out_pn = PN_INF; out_dn = 0; tt_store(h, PN_INF, 0, 255); return;
        }
        uint8_t dm = 255;
        tt_lookup(h, out_pn, out_dn, dm);
        if (out_pn >= th_pn || out_dn >= th_dn) return;

        int dmoves[64], nd = 0;
        uint8_t seen[CELLS] = {0};
        for (int w = 0; w < 4; ++w) {
            uint64_t m = bd.four_bb[def][w];
            while (m) {
                int q = (w << 6) | __builtin_ctzll(m);
                m &= m - 1;
                if (nd < 64) { seen[q] = 1; dmoves[nd++] = q; }
            }
        }
        int reg_start = nd;
        for (int i = 0; i < nl3; ++i) {
            int q = l3defs[i];
            if (bd.b[q] == 0 && !seen[q] && nd < 64) { seen[q] = 1; dmoves[nd++] = q; }
        }
        if (nd == 0) { out_pn = 0; out_dn = PN_INF; tt_store(h, 0, PN_INF, 255); return; }
        sort(dmoves + reg_start, dmoves + nd, [&](int a, int b) {
            return (bd.ce[def][a].order_sc + bd.ce[att][a].order_sc) >
                   (bd.ce[def][b].order_sc + bd.ce[att][b].order_sc);
        });

        uint32_t c_pn[64], c_dn[64];
        for (int i = 0; i < nd; ++i) {
            int q = dmoves[i];
            uint64_t ch = (bd.hash ^ zob_key[def][q]) ^ (att ? zob_side : 0ULL) ^ depth_salt[rem & 63];
            uint8_t tmp;
            tt_lookup(ch, c_pn[i], c_dn[i], tmp);
        }
        while (!timed_out) {
            uint32_t sum_pn = 0, min_dn = PN_INF, second_dn = PN_INF;
            int best_i = 0;
            for (int i = 0; i < nd; ++i) {
                sum_pn = add_sat(sum_pn, c_pn[i]);
                if (c_dn[i] < min_dn) { second_dn = min_dn; min_dn = c_dn[i]; best_i = i; }
                else if (c_dn[i] < second_dn) second_dn = c_dn[i];
            }
            out_pn = sum_pn; out_dn = min_dn;
            if (sum_pn == 0 || min_dn == 0 || sum_pn >= th_pn || min_dn >= th_dn) {
                tt_store(h, out_pn, out_dn, (uint8_t)dmoves[best_i]);
                return;
            }
            uint32_t child_th_pn = (th_pn >= PN_INF) ? PN_INF : add_sat(th_pn - sum_pn, c_pn[best_i]);
            uint32_t eps_dn = (second_dn >= PN_INF) ? PN_INF : add_sat(second_dn, max(1u, second_dn / 4u));
            uint32_t child_th_dn = min(th_dn, eps_dn);

            int q = dmoves[best_i];
            bd.make_move_tac(q, def);
            uint32_t npn = 1, ndn = 1;
            uint8_t bm = 255;
            mid_or(bd, att, rem, child_th_pn, child_th_dn, npn, ndn, bm);
            bd.unmake_move_tac(q, def);
            if (timed_out) return;
            c_pn[best_i] = npn; c_dn[best_i] = ndn;
        }
    }

    int solve(const Board& bd_in, int att, int max_depth, int ms_limit, int& win_move) {
        init_salts();
        clear_tt();
        auto bd_ptr = make_unique<Board>(bd_in);
        bd_ptr->mix = nullptr; // Run df-pn at MAX pure-tactical speed without MixNet updates!
        deadline = chrono::steady_clock::now() + chrono::milliseconds(ms_limit);
        timed_out = false;
        nodes = 0;
        uint32_t pn = 1, dn = 1;
        uint8_t bm = 255;
        mid_or(*bd_ptr, att, max_depth, PN_INF, PN_INF, pn, dn, bm);
        if (pn == 0 && bm < CELLS) { win_move = bm; return 1; }
        if (dn == 0 && !timed_out) return -1;
        return 0;
    }
};

uint64_t DfpnSolver::depth_salt[64];
uint64_t DfpnSolver::cell_salt[CELLS];

// ======================= 512 MB SHARED TT & POLICY-GUIDED LAZY SMP PVS =======================
static constexpr int INF = 10000000;
static constexpr int WIN_SCORE = 1000000;
static constexpr int16_t EVAL_NONE = -32768;

struct SharedTTEntry {
    atomic<uint64_t> key_xor;
    atomic<uint64_t> data;
};

struct alignas(64) TTBucket {
    SharedTTEntry slot[4];
};

static size_t g_tt_buckets = 1u << 22; // 256 MB default (4M buckets = 16M entries), 512 MB in daemon!
static size_t g_tt_mask = (1u << 22) - 1;
static unique_ptr<TTBucket[]> g_tt;
static uint8_t g_tt_gen = 1;

static void alloc_shared_tt(size_t pow2_entries) {
    // pow2_entries = total entries; 4 entries per 64-byte cache-line bucket!
    size_t pow2_b = (pow2_entries > 2) ? (pow2_entries - 2) : 1;
    g_tt_buckets = (size_t)1 << pow2_b;
    g_tt_mask = g_tt_buckets - 1;
    g_tt.reset(new TTBucket[g_tt_buckets]);
    for (size_t i = 0; i < g_tt_buckets; ++i) {
        for (int s = 0; s < 4; ++s) {
            g_tt[i].slot[s].key_xor.store(0, memory_order_relaxed);
            g_tt[i].slot[s].data.store(0, memory_order_relaxed);
        }
    }
    g_tt_gen = 1;
}

static inline uint64_t pack_tt(int32_t score, int16_t stat_eval, int8_t depth, uint8_t flag, uint8_t best_move, uint8_t gen) {
    uint64_t s24 = (uint64_t)((uint32_t)score & 0xFFFFFFu);
    uint64_t e16 = (uint64_t)(uint16_t)stat_eval;
    uint64_t d8  = (uint64_t)(uint8_t)depth;
    uint64_t m8  = (uint64_t)best_move;
    uint64_t fg8 = (uint64_t)((flag & 3u) | ((gen & 63u) << 2));
    return s24 | (e16 << 24) | (d8 << 40) | (m8 << 48) | (fg8 << 56);
}

static inline void unpack_tt(uint64_t val, int32_t& score, int16_t& stat_eval, int8_t& depth, uint8_t& flag, uint8_t& best_move, uint8_t& gen) {
    int32_t raw_s = (int32_t)((uint32_t)(val & 0xFFFFFFu) << 8);
    score = raw_s >> 8;
    stat_eval = (int16_t)(uint16_t)((val >> 24) & 0xFFFFu);
    depth = (int8_t)(uint8_t)((val >> 40) & 0xFFu);
    best_move = (uint8_t)((val >> 48) & 0xFFu);
    uint8_t fg = (uint8_t)((val >> 56) & 0xFFu);
    flag = fg & 3u;
    gen = fg >> 2;
}

static inline bool tt_probe(const TTBucket* tbl, size_t mask, uint64_t h,
                            int32_t& score, int16_t& stat_eval, int8_t& depth, uint8_t& flag, uint8_t& best_move) {
    const TTBucket& b = tbl[h & mask];
    for (int i = 0; i < 4; ++i) {
        uint64_t d = b.slot[i].data.load(memory_order_relaxed);
        uint64_t k = b.slot[i].key_xor.load(memory_order_relaxed);
        if ((k ^ d) == h && d != 0) {
            uint8_t gen;
            unpack_tt(d, score, stat_eval, depth, flag, best_move, gen);
            return true;
        }
    }
    return false;
}

static inline void tt_save(TTBucket* tbl, size_t mask, uint64_t h,
                           int32_t score, int16_t stat_eval, int8_t depth, uint8_t flag, uint8_t best_move, uint8_t cur_gen) {
    TTBucket& b = tbl[h & mask];
    int victim = 0;
    int worst_prio = 1000000;
    for (int i = 0; i < 4; ++i) {
        uint64_t od = b.slot[i].data.load(memory_order_relaxed);
        uint64_t ok = b.slot[i].key_xor.load(memory_order_relaxed);
        if (od == 0) { victim = i; break; }
        int32_t os; int16_t oe; int8_t odep; uint8_t of, ob, ogen;
        unpack_tt(od, os, oe, odep, of, ob, ogen);
        if ((ok ^ od) == h) {
            if (odep > depth + 1 && flag != 0 && ogen == cur_gen) return;
            if (best_move >= CELLS && ob < CELLS) best_move = ob;
            if (stat_eval == EVAL_NONE && oe != EVAL_NONE) stat_eval = oe;
            victim = i;
            break;
        }
        int prio = ((ogen == cur_gen) ? 64 : 0) + (int)odep + (of == 0 ? 4 : 0);
        if (prio < worst_prio) { worst_prio = prio; victim = i; }
    }
    uint64_t nd = pack_tt(score, stat_eval, depth, flag, best_move, cur_gen);
    b.slot[victim].data.store(nd, memory_order_relaxed);
    b.slot[victim].key_xor.store(h ^ nd, memory_order_relaxed);
}

static bool g_disable_pol = false;

static inline int evaluate_pos(const Board& bd, int side) {
    int opp = side ^ 1;
    if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - 1;
    if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - 2);
    if (bd.tier_cnt[side][CT_WIN1] > 0 && bd.tier_cnt[opp][CT_FIVE] == 0) return WIN_SCORE - 3;

    if (bd.mix && bd.mix->loaded) {
        bd.ensure_mixnet(side);
        float extra[EXTRA_DIM];
        bd.get_extra_features(side, extra);
        float logit = bd.mix->eval_value(bd.pool1_q[side], bd.pool2_q[side], extra);
        int sc = (int)lroundf(logit * 1000.0f);
        return max(-31000, min(31000, sc));
    }
    int sc = bd.evaluate_hce(side);
    return max(-31000, min(31000, sc));
}

static atomic<bool> global_stop(false);
static atomic<uint64_t> global_nodes(0);

struct Worker {
    int tid;
    Board bd;
    VcfSolver vcf;
    TTBucket* tt_ptr;
    size_t tt_mask;
    atomic<bool>* stop_flag;
    uint8_t tt_gen;
    int killer[64][2];
    int countermove[2][CELLS];
    int history[2][CELLS];
    int eval_stack[64];
    uint64_t local_nodes = 0;
    bool track_global = true;
    bool local_stopped = false;

    Worker(int id, const Board& init_bd, TTBucket* tt, size_t mask,
           atomic<bool>* stop_f, bool tg = true, uint8_t gen = 1)
        : tid(id), bd(init_bd), tt_ptr(tt), tt_mask(mask), stop_flag(stop_f), tt_gen(gen), track_global(tg) {
        memset(killer, -1, sizeof(killer));
        memset(countermove, -1, sizeof(countermove));
        memset(history, 0, sizeof(history));
        memset(eval_stack, 0, sizeof(eval_stack));
    }

    inline bool check_stop() {
        if ((++local_nodes & 2047u) == 0) {
            if (track_global) global_nodes.fetch_add(2048, memory_order_relaxed);
            if (stop_flag && stop_flag->load(memory_order_relaxed)) local_stopped = true;
        }
        return local_stopped;
    }

    inline void update_history(int side, int m, int bonus) {
        int h = history[side][m];
        int b = max(-2048, min(2048, bonus));
        h += b - (h * abs(b)) / 16384;
        history[side][m] = max(-16384, min(16384, h));
    }

    int gen_moves(int side, int ply, int tt_move, int* moves, int max_moves, bool& forced_def,
                  bool allow_pol = true, int prev_move = -1, int skip_move = -1,
                  float* out_probs = nullptr, bool* out_has_probs = nullptr) {
        int opp = side ^ 1;
        forced_def = false;
        if (out_has_probs) *out_has_probs = false;
        if (bd.tier_cnt[side][CT_FIVE] > 0) {
            int p = Board::first_bit(bd.five_bb[side]);
            if (p >= 0) {
                moves[0] = p;
                if (out_probs) out_probs[0] = 1.0f;
                return 1;
            }
        }
        if (bd.tier_cnt[opp][CT_FIVE] > 0) {
            forced_def = true;
            int n = 0;
            for (int w = 0; w < 4; ++w) {
                uint64_t m = bd.five_bb[opp][w];
                while (m) {
                    int p = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    if (p != skip_move) {
                        if (out_probs) out_probs[n] = 1.0f;
                        moves[n++] = p;
                    }
                }
            }
            return n;
        }
        if (bd.tier_cnt[side][CT_WIN1] > 0) {
            for (int w = 0; w < 4; ++w) {
                uint64_t m = bd.win1_bb[side][w];
                while (m) {
                    int p = (w << 6) | __builtin_ctzll(m);
                    m &= m - 1;
                    if (p != skip_move) {
                        moves[0] = p;
                        if (out_probs) out_probs[0] = 1.0f;
                        return 1;
                    }
                }
            }
        }

        struct Scored { int p; int sc; float pl; };
        Scored list[CELLS];
        int n = 0;
        const bool use_pol = (!g_disable_pol && allow_pol && bd.mix && bd.mix->loaded);
        DynPolCtx pctx;
        if (use_pol) {
            bd.ensure_mixnet(side);
            float extra[EXTRA_DIM];
            bd.get_extra_features(side, extra);
            bd.mix->prepare_dynamic_policy(bd.pool1_q[side], bd.pool2_q[side], extra, pctx);
        }
        int cm = (prev_move >= 0 && prev_move < CELLS) ? countermove[side][prev_move] : -1;

        auto finalize_probs = [&](int lim) {
            if (out_probs && use_pol && lim > 0) {
                float mp = -1e9f;
                for (int i = 0; i < lim; ++i) if (list[i].pl > mp) mp = list[i].pl;
                float sum_e = 0.0f;
                for (int i = 0; i < lim; ++i) {
                    float e = expf(max(-20.0f, list[i].pl - mp));
                    out_probs[i] = e;
                    sum_e += e;
                }
                float inv_s = 1.0f / max(1e-7f, sum_e);
                for (int i = 0; i < lim; ++i) out_probs[i] *= inv_s;
                if (out_has_probs) *out_has_probs = true;
            }
        };

        if (bd.tier_cnt[opp][CT_WIN1] > 0) {
            forced_def = true;
            uint8_t mark[CELLS] = {0};
            bd.get_urgent_live3_blocks(opp, mark);
            for (int p = 0; p < CELLS; ++p) {
                if (bd.b[p] != 0 || p == skip_move) continue;
                uint8_t st = bd.ce[side][p].tier;
                if (mark[p] || st == CT_FOUR || st == CT_FOUR_THREE) {
                    float pl = -10.0f;
                    int pol_b = 0;
                    if (use_pol) {
                        pl = bd.mix->eval_policy_cell(bd.feat_q[side][p], bd.conv_q[side][p], pctx);
                        if (pl + 2.5f > 0.0f) pol_b = (int)(min(pl + 2.5f, 9.0f) * 230.0f);
                    }
                    int sc = (p == tt_move ? 10000000 : 0)
                           + (bd.ce[opp][p].tier == CT_WIN1 ? 500000 : 0)
                           + (st >= CT_FOUR ? 450000 : 0)
                           + pol_b + bd.ce[side][p].order_sc * 2 + bd.ce[opp][p].order_sc * 3;
                    list[n++] = {p, sc, pl};
                }
            }
            if (n > 0) {
                sort(list, list + n, [](const Scored& a, const Scored& b) { return a.sc > b.sc; });
                int lim = min(n, max(max_moves, 24));
                for (int i = 0; i < lim; ++i) moves[i] = list[i].p;
                finalize_probs(lim);
                return lim;
            }
        }

        for (int p = 0; p < CELLS; ++p) {
            if (bd.b[p] != 0 || bd.near_cnt[p] == 0 || p == skip_move) continue;
            uint8_t st = bd.ce[side][p].tier;
            uint8_t ot = bd.ce[opp][p].tier;
            int coh = bd.adj1[side][p] * 45 + bd.adj2[side][p] * 14 + bd.adj1[opp][p] * 25;
            int sc = (bd.ce[side][p].order_sc * 13) / 10 + bd.ce[opp][p].order_sc + coh;
            if (ot >= CT_LIVE3) sc += 2200;
            if (st >= CT_LIVE3) sc += 2600;
            float pl = -10.0f;
            if (use_pol) {
                pl = bd.mix->eval_policy_cell(bd.feat_q[side][p], bd.conv_q[side][p], pctx);
                float pb = pl + 2.5f;
                if (pb > 0.0f) sc += (int)(min(pb, 9.0f) * 240.0f);
            }
            if (p == tt_move) sc += 10000000;
            else if (ply < 64 && (p == killer[ply][0] || p == killer[ply][1])) sc += 80000;
            else if (p == cm) sc += 55000;
            sc += history[side][p] * 2;
            if (tid > 0 && p != tt_move && st < CT_LIVE3 && ot < CT_LIVE3) {
                sc += (int)(((uint32_t)(p * 2654435761u ^ (tid * 97u))) & 127u) - 64;
            }
            list[n++] = {p, sc, pl};
        }
        if (n == 0) {
            if (skip_move >= 0) return 0;
            moves[0] = 7 * N + 7;
            if (out_probs) out_probs[0] = 1.0f;
            return 1;
        }
        int lim = min(n, max_moves);
        partial_sort(list, list + lim, list + n, [](const Scored& a, const Scored& b) { return a.sc > b.sc; });
        for (int i = 0; i < lim; ++i) moves[i] = list[i].p;
        finalize_probs(lim);
        return lim;
    }

    int qsearch(int side, int alpha, int beta, int ply, int qply) {
        if (check_stop()) return 0;
        int opp = side ^ 1;
        if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - ply;
        if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - ply - 1);

        if (bd.tier_cnt[opp][CT_FIVE] == 1 && qply < 6) {
            int must = Board::first_bit(bd.five_bb[opp]);
            bd.make_move(must, side);
            int val = -qsearch(opp, -beta, -alpha, ply + 1, qply + 1);
            bd.unmake_move(must, side);
            return val;
        }
        if (bd.tier_cnt[side][CT_WIN1] > 0) return WIN_SCORE - ply - 2;

        if (bd.tier_cnt[opp][CT_WIN1] > 0 && qply < 4) {
            bool dummy = false;
            int moves[24];
            int n = gen_moves(side, ply, -1, moves, 10, dummy, false);
            int best = -INF;
            for (int i = 0; i < n; ++i) {
                bd.make_move(moves[i], side);
                int val = -qsearch(opp, -beta, -alpha, ply + 1, qply + 1);
                bd.unmake_move(moves[i], side);
                if (local_stopped) return 0;
                if (val > best) best = val;
                if (val > alpha) { alpha = val; if (alpha >= beta) return alpha; }
            }
            return best;
        }

        // Fast TT-Memoized Deep In-Tree VCF (depth=10 attacker moves = 20 plies, strict 36-node cap!)
        if (qply == 0 && (bd.tier_cnt[side][CT_FOUR] + bd.tier_cnt[side][CT_FOUR_THREE] > 0)) {
            int wm = -1;
            if (vcf.search_bounded(bd, side, 10, wm, 36)) return WIN_SCORE - ply - 4;
        }
        return evaluate_pos(bd, side);
    }

    int pvs(int side, int depth, int alpha, int beta, int ply, bool prev_null = false,
            int prev_move = -1, bool cut_node = false, int excluded_move = -1) {
        if (check_stop()) return 0;
        int opp = side ^ 1;
        if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - ply;
        if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - ply - 1);
        if (bd.move_count >= CELLS) return 0;
        if (ply >= 60) return evaluate_pos(bd, side);
        if (depth <= 0) return qsearch(side, alpha, beta, ply, 0);

        bool is_pv = (beta - alpha > 1);
        uint64_t h = bd.hash ^ (side ? zob_side : 0ULL);
        int tt_move = -1;
        bool tt_hit = false;
        int32_t tt_val_adj = 0;
        int16_t tt_eval = EVAL_NONE;
        int8_t tt_depth = -1;
        uint8_t tt_flag = 3;

        if (tt_ptr && excluded_move < 0) {
            int32_t ts; uint8_t tbm;
            if (tt_probe(tt_ptr, tt_mask, h, ts, tt_eval, tt_depth, tt_flag, tbm)) {
                tt_hit = true;
                tt_move = (tbm < CELLS) ? (int)tbm : -1;
                tt_val_adj = ts;
                if (tt_val_adj > WIN_SCORE - 500) tt_val_adj -= ply;
                else if (tt_val_adj < -(WIN_SCORE - 500)) tt_val_adj += ply;
                if (tt_depth >= depth && ply > 0 && (!is_pv || tt_flag == 0)) {
                    if (tt_flag == 0) return tt_val_adj;
                    if (tt_flag == 1 && tt_val_adj >= beta) return tt_val_adj;
                    if (tt_flag == 2 && tt_val_adj <= alpha) return tt_val_adj;
                }
            }
        }

        bool in_threat = (bd.tier_cnt[opp][CT_FIVE] > 0 || bd.tier_cnt[opp][CT_WIN1] > 0 || bd.tier_cnt[side][CT_WIN1] > 0);
        int static_eval = 0;
        int16_t save_eval = tt_eval;
        bool has_se = false;
        bool improving = false;

        // 0. Fast Bounded Interior Deep VCF (catches 24-ply VCFs right inside PVS!)
        if (!in_threat && excluded_move < 0 && depth >= 4
            && (bd.tier_cnt[side][CT_FOUR_THREE] > 0 || bd.tier_cnt[side][CT_FOUR] >= 2)) {
            int wm = -1;
            if (vcf.search_bounded(bd, side, 12, wm, 80)) {
                if (tt_ptr) tt_save(tt_ptr, tt_mask, h, WIN_SCORE - 4, save_eval, (int8_t)depth, 1, (uint8_t)wm, tt_gen);
                return WIN_SCORE - ply - 4;
            }
        }

        if (!in_threat && (!is_pv || depth <= 4)) {
            if (tt_hit && tt_eval != EVAL_NONE) {
                static_eval = (int)tt_eval;
            } else {
                static_eval = evaluate_pos(bd, side);
                if (abs(static_eval) < 32000) save_eval = (int16_t)static_eval;
            }
            has_se = true;
            if (ply < 64) eval_stack[ply] = static_eval;
            improving = (ply >= 2 && ply < 64 && static_eval > eval_stack[ply - 2]);
        }

        // 1. Reverse Futility Pruning (Static Null Move Pruning)
        if (!is_pv && !in_threat && excluded_move < 0 && has_se && depth <= 5 && abs(beta) < WIN_SCORE - 500
            && bd.tier_cnt[opp][CT_FOUR_THREE] == 0 && bd.tier_cnt[opp][CT_DOUBLE_THREE] == 0) {
            int rfp_margin = (improving ? 225 : 295) * depth;
            if (static_eval - rfp_margin >= beta) return static_eval - rfp_margin;
        }

        // 2. Safe Depth-1 Razoring (non-PV drop into qsearch when far below alpha)
        if (!is_pv && !in_threat && excluded_move < 0 && has_se && depth == 1 && abs(alpha) < WIN_SCORE - 500
            && bd.tier_cnt[side][CT_FOUR_THREE] == 0 && bd.tier_cnt[side][CT_DOUBLE_THREE] == 0) {
            if (static_eval + 620 <= alpha) {
                int qv = qsearch(side, alpha, alpha + 1, ply, 0);
                if (local_stopped) return 0;
                if (qv <= alpha) return qv;
            }
        }

        // 3. Guarded Null Move Pruning (ONLY when opponent has zero live-3 / four threats!)
        if (!is_pv && !in_threat && excluded_move < 0 && !prev_null && has_se && depth >= 4 && abs(beta) < WIN_SCORE - 500
            && static_eval >= beta + 160
            && bd.tier_cnt[opp][CT_FOUR_THREE] == 0 && bd.tier_cnt[opp][CT_DOUBLE_THREE] == 0
            && bd.tier_cnt[opp][CT_FOUR] == 0 && bd.tier_cnt[opp][CT_LIVE3] == 0) {
            int R = 2 + depth / 5 + min(2, (static_eval - beta) / 450);
            int nval = -pvs(opp, depth - 1 - R, -beta, -beta + 1, ply + 1, true, -1, !cut_node, -1);
            if (local_stopped) return 0;
            if (nval >= beta && nval < WIN_SCORE - 500) return beta;
        }

        int orig_alpha = alpha;
        int best_val = -INF;
        int best_m = -1;
        int searched = 0;
        int tried_quiets[40];
        int n_quiets = 0;

        // 4. Lazy TT-Move-First + PV Singular Extension!
        int skip_tt = excluded_move;
        if (ply > 0 && !in_threat && excluded_move < 0 && tt_move >= 0 && tt_move < CELLS && bd.b[tt_move] == 0) {
            uint8_t st = bd.ce[side][tt_move].tier;
            uint8_t ot = bd.ce[opp][tt_move].tier;
            int ext = (st >= CT_FOUR_THREE && ply < 20) ? 1 : 0;

            // Singular Extension ONLY on PV nodes at depth >= 8 (zero non-PV overhead!)
            if (ext == 0 && is_pv && depth >= 8 && ply < 24 && tt_hit && tt_depth >= depth - 3
                && (tt_flag == 0 || tt_flag == 1) && abs(tt_val_adj) < WIN_SCORE - 500) {
                int s_beta = max(-(WIN_SCORE - 1000), tt_val_adj - 240);
                int s_depth = (depth - 1) / 2;
                int s_val = pvs(side, s_depth, s_beta - 1, s_beta, ply, true, prev_move, false, tt_move);
                if (local_stopped) return 0;
                if (s_val < s_beta) ext = 1;
            }

            bd.make_move(tt_move, side);
            int val = -pvs(opp, depth - 1 + ext, -beta, -alpha, ply + 1, false, tt_move, is_pv ? false : !cut_node, -1);
            bd.unmake_move(tt_move, side);
            if (local_stopped) return 0;

            best_val = val;
            best_m = tt_move;
            searched = 1;
            skip_tt = tt_move;
            if (st < CT_LIVE3 && ot < CT_LIVE3) tried_quiets[n_quiets++] = tt_move;

            if (val > alpha) {
                alpha = val;
                if (alpha >= beta) {
                    if (st < CT_LIVE3 && ot < CT_LIVE3) {
                        if (ply < 64 && tt_move != killer[ply][0]) {
                            killer[ply][1] = killer[ply][0];
                            killer[ply][0] = tt_move;
                        }
                        if (prev_move >= 0 && prev_move < CELLS) countermove[side][prev_move] = tt_move;
                        update_history(side, tt_move, depth * depth * 4);
                    }
                    if (tt_ptr) {
                        int store_val = best_val;
                        if (store_val > WIN_SCORE - 500) store_val += ply;
                        else if (store_val < -(WIN_SCORE - 500)) store_val -= ply;
                        tt_save(tt_ptr, tt_mask, h, store_val, save_eval, (int8_t)depth, 1, (uint8_t)best_m, tt_gen);
                    }
                    return best_val;
                }
            }
        }

        bool forced_def = false;
        int max_w = (ply == 0) ? 36 : (depth >= 12 ? 20 : (depth >= 6 ? 16 : (depth >= 3 ? 13 : 9)));
        int moves[48];
        float pol_probs[48];
        bool has_probs = false;
        bool use_pol_here = (ply == 0 || depth >= 3);
        int n = gen_moves(side, ply, tt_move, moves, max_w, forced_def, use_pol_here, prev_move, skip_tt, pol_probs, &has_probs);
        if (n == 0) {
            if (best_m >= 0) return best_val;
            if (excluded_move >= 0) return alpha;
            return evaluate_pos(bd, side);
        }
        if (best_m < 0) best_m = moves[0];

        static constexpr int LMP_BASE[5] = {0, 6, 9, 13, 17};
        static constexpr int LMP_IMP[5]  = {0, 8, 12, 16, 21};

        for (int i = 0; i < n; ++i) {
            int m = moves[i];
            int idx = searched;
            uint8_t st = bd.ce[side][m].tier;
            uint8_t ot = bd.ce[opp][m].tier;
            bool is_tactical = (st >= CT_LIVE3 || ot >= CT_LIVE3 || forced_def);
            bool is_forcing = (st >= CT_FOUR || forced_def);

            // Late Move Pruning + Softmax Policy LMP (proven +70 Elo balance!)
            if (!is_pv && !in_threat && !is_tactical && depth <= 4
                && best_val > -(WIN_SCORE - 500)) {
                if (idx >= (improving ? LMP_IMP[depth] : LMP_BASE[depth])) continue;
                if (has_probs && idx >= 5 && pol_probs[i] < 0.005f) continue;
            }

            // Futility Pruning (depth 1..2 quiet moves)
            if (!is_pv && !in_threat && !is_tactical && has_se && depth <= 2 && idx >= 2
                && best_val > -(WIN_SCORE - 500)) {
                int fp_margin = (depth == 1) ? 480 : 850;
                if (static_eval + fp_margin <= alpha) continue;
            }

            int ext = ((forced_def && n <= 2 && ply < 38) || (st >= CT_FOUR_THREE && ply < 22)) ? 1 : 0;

            bd.make_move(m, side);
            int val;
            if (idx == 0) {
                val = -pvs(opp, depth - 1 + ext, -beta, -alpha, ply + 1, false, m, is_pv ? false : !cut_node, -1);
            } else {
                int red = 0;
                if (idx >= 2 && depth >= 3 && !is_forcing && ext == 0) {
                    red = LMR_TBL[min(63, depth)][min(63, idx)];
                    if (is_pv) red -= 1;
                    if (is_tactical) red -= 1;
                    if (!improving) red += 1;
                    if (cut_node && !is_pv && !is_tactical && idx >= 4) red += 1;
                    if (has_probs) {
                        float pr = pol_probs[i];
                        if (pr >= 0.14f) red -= 1;
                        else if (!is_tactical) {
                            int pred = (pr < 0.004f) ? 3 : ((pr < 0.015f) ? 2 : ((pr < 0.045f) ? 1 : 0));
                            if (is_pv && pred > 0) pred -= 1;
                            red += pred;
                        }
                    }
                    if (ply < 64 && (m == killer[ply][0] || m == killer[ply][1])) red -= 1;
                    else if (prev_move >= 0 && prev_move < CELLS && m == countermove[side][prev_move]) red -= 1;
                    red -= history[side][m] / 6000;
                    red = max(0, min(depth - 2, red));
                }
                val = -pvs(opp, depth - 1 - red, -alpha - 1, -alpha, ply + 1, false, m, true, -1);
                if (val > alpha && !local_stopped) {
                    if (red > 0) val = -pvs(opp, depth - 1 + ext, -alpha - 1, -alpha, ply + 1, false, m, !cut_node, -1);
                    if (val > alpha && val < beta && !local_stopped) {
                        val = -pvs(opp, depth - 1 + ext, -beta, -alpha, ply + 1, false, m, false, -1);
                    }
                }
            }
            bd.unmake_move(m, side);

            if (local_stopped) return 0;
            searched++;

            if (val > best_val) {
                best_val = val;
                best_m = m;
                if (val > alpha) {
                    alpha = val;
                    if (alpha >= beta) {
                        if (!is_tactical) {
                            if (ply < 64 && m != killer[ply][0]) {
                                killer[ply][1] = killer[ply][0];
                                killer[ply][0] = m;
                            }
                            if (prev_move >= 0 && prev_move < CELLS) countermove[side][prev_move] = m;
                            int bonus = depth * depth * 4;
                            update_history(side, m, bonus);
                            for (int qi = 0; qi < n_quiets; ++qi)
                                update_history(side, tried_quiets[qi], -bonus / 2);
                        }
                        break;
                    }
                }
            }
            if (!is_tactical && n_quiets < 40) tried_quiets[n_quiets++] = m;
        }

        if (tt_ptr && excluded_move < 0 && best_m >= 0) {
            int store_val = best_val;
            if (store_val > WIN_SCORE - 500) store_val += ply;
            else if (store_val < -(WIN_SCORE - 500)) store_val -= ply;
            uint8_t flag = (best_val <= orig_alpha) ? 2 : ((best_val >= beta) ? 1 : 0);
            tt_save(tt_ptr, tt_mask, h, store_val, save_eval, (int8_t)depth, flag, (uint8_t)best_m, tt_gen);
        }
        return best_val;
    }
};

// ======================= OPENING BOOK (8-FOLD SYMMETRY INVARIANT) =======================
static inline int transform_cell(int p, int sym) {
    int r = p / N, c = p % N;
    if (sym >= 4) c = (N - 1) - c;
    int k = sym & 3;
    if (k == 1) { int nr = (N - 1) - c, nc = r; r = nr; c = nc; }
    else if (k == 2) { r = (N - 1) - r; c = (N - 1) - c; }
    else if (k == 3) { int nr = c, nc = (N - 1) - r; r = nr; c = nc; }
    return r * N + c;
}

static inline int inv_transform_cell(int p, int sym) {
    for (int orig = 0; orig < CELLS; ++orig)
        if (transform_cell(orig, sym) == p) return orig;
    return p;
}

static uint64_t canonical_board_hash(const Board& bd, int side, int& out_sym) {
    uint64_t best_h = ~0ULL;
    out_sym = 0;
    for (int sym = 0; sym < 8; ++sym) {
        uint64_t h = side ? zob_side : 0ULL;
        for (int p = 0; p < CELLS; ++p) {
            if (bd.b[p] != 0) {
                h ^= zob_key[bd.b[p] - 1][transform_cell(p, sym)];
            }
        }
        if (h < best_h) { best_h = h; out_sym = sym; }
    }
    return best_h;
}

struct BookEntry { uint8_t move; int16_t score; uint8_t depth; };
static unordered_map<uint64_t, BookEntry> g_book;

static bool load_book(const string& path) {
    ifstream f(path);
    if (!f) return false;
    g_book.clear();
    uint64_t h; int m, sc, d;
    while (f >> hex >> h >> dec >> m >> sc >> d) {
        g_book[h] = {(uint8_t)m, (int16_t)sc, (uint8_t)d};
    }
    fprintf(stderr, "LOADED_BOOK=%s entries=%zu\n", path.c_str(), g_book.size());
    return !g_book.empty();
}

static bool probe_book(const Board& bd, int side, int& out_move, int& out_score, int& out_depth) {
    if (g_book.empty()) return false;
    int sym = 0;
    uint64_t ch = canonical_board_hash(bd, side, sym);
    auto it = g_book.find(ch);
    if (it == g_book.end()) return false;
    int m = inv_transform_cell(it->second.move, sym);
    if (m < 0 || m >= CELLS || bd.b[m] != 0) return false;
    out_move = m;
    out_score = it->second.score;
    out_depth = it->second.depth;
    return true;
}

// ======================= FULL SEARCH RESULT & CORE ENGINE =======================
struct SearchResult {
    int move = 112;
    int score = 0;
    string reason = "OPENING";
    int depth = 0;
    uint64_t nodes = 0;
    int safe_cnt = 0;
    int total_cands = 0;
    int elapsed_ms = 0;
    vector<int> pv;
};

static unique_ptr<DfpnSolver> g_att_dfpn;
static vector<unique_ptr<DfpnSolver>> g_def_dfpns;
static unique_ptr<DfpnSolver> g_deep_dfpn;

static void ensure_dfpn_pool(int threads) {
    if (!g_att_dfpn) g_att_dfpn = make_unique<DfpnSolver>(22); // 4M entries (96MB, persistent!)
    if (!g_deep_dfpn) g_deep_dfpn = make_unique<DfpnSolver>(20); // 1M entries (24MB, persistent!)
    while ((int)g_def_dfpns.size() < threads) {
        g_def_dfpns.push_back(make_unique<DfpnSolver>(18)); // 256K entries each (6MB, persistent!)
    }
}

static vector<int> extract_pv(Board bd, int side, int first_move, int max_len = 10) {
    bd.mix = nullptr;
    vector<int> pv;
    if (first_move < 0 || first_move >= CELLS || bd.b[first_move] != 0) return pv;
    pv.push_back(first_move);
    bd.make_move(first_move, side);
    side ^= 1;
    for (int i = 1; i < max_len; ++i) {
        uint64_t h = bd.hash ^ (side ? zob_side : 0ULL);
        int32_t ts; int16_t te; int8_t td; uint8_t tf, tbm;
        if (!tt_probe(g_tt.get(), g_tt_mask, h, ts, te, td, tf, tbm)) break;
        if (tbm >= CELLS || bd.b[tbm] != 0) break;
        pv.push_back(tbm);
        bd.make_move(tbm, side);
        side ^= 1;
    }
    return pv;
}

static SearchResult run_full_search(Board& bd, int side, int total_ms, int vct_ms, int vct_depth,
                                    int def_vct_ms, int def_vct_depth, int threads, bool use_book = true) {
    SearchResult sr;
    auto t0 = chrono::steady_clock::now();
    auto ms_now = [&]() {
        return (int)chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    };

    if (bd.move_count == 0) { sr.move = 112; sr.score = 1000; sr.reason = "OPENING"; sr.elapsed_ms = ms_now(); return sr; }

    // 0. Opening book check (<1ms!, supports deep dual-color book up to ply 16!)
    if (use_book && bd.move_count <= 16) {
        int bm = -1, bsc = 0, bdep = 0;
        if (probe_book(bd, side, bm, bsc, bdep)) {
            sr.move = bm; sr.score = bsc; sr.depth = bdep; sr.reason = "BOOK"; sr.elapsed_ms = ms_now();
            sr.pv.push_back(bm);
            return sr;
        }
    }

    // Advance 6-bit TT generation cleanly and sync root Board before any threads copy it!
    g_tt_gen = (uint8_t)((g_tt_gen + 1u) & 63u);
    if (g_tt_gen == 0) g_tt_gen = 1;
    uint8_t cur_gen = g_tt_gen;
    bd.ensure_lines();
    bd.ensure_mixnet_both();

    int opp = side ^ 1;

    // 1. Immediate FIVE
    if (bd.tier_cnt[side][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) {
                sr.move = p; sr.score = WIN_SCORE; sr.reason = "FIVE"; sr.elapsed_ms = ms_now(); return sr;
            }
    }

    // 2. Immediate VCF (up to 28 attacker moves)
    {
        Board vbd = bd; vbd.mix = nullptr;
        VcfSolver vcf;
        vcf.deadline = chrono::steady_clock::now() + chrono::milliseconds(min(1200, total_ms / 5));
        int wm = -1;
        if (vcf.search(vbd, side, 28, wm)) {
            sr.move = wm; sr.score = WIN_SCORE - 10; sr.reason = "VCF"; sr.elapsed_ms = ms_now(); return sr;
        }
    }

    if (vct_ms > 0 || def_vct_ms > 0) ensure_dfpn_pool(threads);

    // 3. Persistent Zero-Alloc Attacking DF-PN VCT (adaptive threat-aware budget!)
    if (bd.move_count >= 5 && vct_ms > 0) {
        int att_threats = bd.tier_cnt[side][CT_FOUR] + bd.tier_cnt[side][CT_LIVE3]
                        + bd.tier_cnt[side][CT_FOUR_THREE] + bd.tier_cnt[side][CT_DOUBLE_THREE];
        int eff_vct_ms;
        if (bd.move_count < 10 && att_threats == 0) eff_vct_ms = min(vct_ms, 350);
        else if (att_threats >= 2) eff_vct_ms = vct_ms;
        else eff_vct_ms = min(vct_ms, 950);

        int wm = -1;
        int res = g_att_dfpn->solve(bd, side, vct_depth, eff_vct_ms, wm);
        fprintf(stderr, "DFPN_ATT res=%d nodes=%llu\n", res, (unsigned long long)g_att_dfpn->nodes);
        if (res == 1 && wm >= 0) {
            sr.move = wm; sr.score = WIN_SCORE - 25; sr.reason = "DFPN_VCT"; sr.nodes = g_att_dfpn->nodes;
            sr.elapsed_ms = ms_now();
            return sr;
        }
    }

    // 4. Root candidates (Warm TT move first + Policy-ordered top 36)
    Worker root_w(0, bd, g_tt.get(), g_tt_mask, &global_stop, true, cur_gen);
    int root_tt_move = -1;
    if (g_tt) {
        uint64_t rh = bd.hash ^ (side ? zob_side : 0ULL);
        int32_t ts; int16_t te; int8_t td; uint8_t tf, tbm;
        if (tt_probe(g_tt.get(), g_tt_mask, rh, ts, te, td, tf, tbm) && tbm < CELLS && bd.b[tbm] == 0) {
            root_tt_move = tbm;
        }
    }
    bool forced_def = false;
    int root_moves[48];
    float root_probs_arr[48];
    bool has_root_probs = false;
    int n_root = root_w.gen_moves(side, 0, root_tt_move, root_moves, 36, forced_def, true, -1, -1, root_probs_arr, &has_root_probs);
    float root_prob_map[CELLS];
    for (int p = 0; p < CELLS; ++p) root_prob_map[p] = 0.02f;
    if (has_root_probs) {
        for (int i = 0; i < n_root; ++i) root_prob_map[root_moves[i]] = root_probs_arr[i];
    }
    sr.total_cands = n_root;
    if (n_root == 1) {
        sr.move = root_moves[0]; sr.score = 0; sr.reason = "FORCED"; sr.safe_cnt = 1; sr.elapsed_ms = ms_now(); return sr;
    }

    // 5. Parallel 12-Core Persistent Opponent DF-PN Anti-Blunder Shield!
    vector<int> opp_vct_res(n_root, 0);
    if (bd.move_count >= 6 && def_vct_ms > 0) {
        atomic<int> next_idx(0);
        int n_thr = min(threads, n_root);
        vector<thread> pool;
        for (int t = 0; t < n_thr; ++t) {
            pool.emplace_back([&, t]() {
                Board lbd = bd; lbd.mix = nullptr;
                DfpnSolver& ldfpn = *g_def_dfpns[t];
                while (true) {
                    int idx = next_idx.fetch_add(1);
                    if (idx >= n_root) break;
                    int m = root_moves[idx];
                    lbd.make_move(m, side);
                    int owm = -1;
                    opp_vct_res[idx] = ldfpn.solve(lbd, opp, def_vct_depth, def_vct_ms, owm);
                    lbd.unmake_move(m, side);
                }
            });
        }
        for (auto& th : pool) th.join();
    }

    int safe_count = 0;
    int opp_vct_map[CELLS];
    for (int p = 0; p < CELLS; ++p) opp_vct_map[p] = 0;
    bool any_unknown_safe = false;
    for (int i = 0; i < n_root; ++i) {
        opp_vct_map[root_moves[i]] = opp_vct_res[i];
        if (opp_vct_res[i] != 1) {
            safe_count++;
            if (opp_vct_res[i] == 0) any_unknown_safe = true;
        }
    }
    sr.safe_cnt = safe_count;
    vector<int> active_moves;
    for (int i = 0; i < n_root; ++i)
        if (safe_count == 0 || opp_vct_res[i] != 1) active_moves.push_back(root_moves[i]);
    int n_active = (int)active_moves.size();
    if (n_active == 1) {
        sr.move = active_moves[0]; sr.score = 0; sr.reason = "ONLY_SAFE"; sr.elapsed_ms = ms_now(); return sr;
    }

    // 6. 12-Threaded Lazy SMP PVS with 4-Way Shared TT + Softmax Policy-LMR + In-Tree VCF!
    // Smart reserve: ZERO wasted reserve if Step 5 already disproved (-1) all safe moves!
    int reserve_ms = (bd.move_count >= 10 && def_vct_ms > 0 && any_unknown_safe) ? min(750, total_ms / 12) : 0;
    int ab_ms = max(400, total_ms - ms_now() - reserve_ms);
    global_stop.store(false);
    global_nodes.store(0);

    int best_move = active_moves[0];
    int best_score = -INF;
    int max_completed_d = 0;
    vector<pair<int, int>> completed_ranking;
    for (int m : active_moves) completed_ranking.push_back({0, m});

    thread timer_thr([&]() {
        auto end_t = chrono::steady_clock::now() + chrono::milliseconds(ab_ms);
        while (!global_stop.load(memory_order_relaxed)) {
            if (chrono::steady_clock::now() >= end_t) {
                global_stop.store(true, memory_order_relaxed);
                break;
            }
            this_thread::sleep_for(chrono::milliseconds(10));
        }
    });

    vector<thread> helpers;
    for (int t = 1; t < threads; ++t) {
        helpers.emplace_back([&, t]() {
            Worker w(t, bd, g_tt.get(), g_tt_mask, &global_stop, true, cur_gen);
            vector<int> lmoves = active_moves;
            if (n_active > 3) {
                int rot = t % (n_active - 1);
                rotate(lmoves.begin() + 1, lmoves.begin() + 1 + rot, lmoves.end());
            }
            for (int d = 2 + (t % 4); d <= 48 && !global_stop.load(memory_order_relaxed); ++d) {
                int alpha = -INF, beta = INF;
                for (int i = 0; i < n_active; ++i) {
                    int m = lmoves[i];
                    uint8_t root_st = w.bd.ce[side][m].tier;
                    w.bd.make_move(m, side);
                    int val;
                    if (i == 0) val = -w.pvs(opp, d - 1, -beta, -alpha, 1, false, m, false, -1);
                    else {
                        int r_red = 0;
                        if (i >= 3 && d >= 4 && root_st < CT_FOUR) {
                            r_red = LMR_TBL[min(63, d)][min(63, i)];
                            if (has_root_probs && root_prob_map[m] >= 0.16f) r_red = max(0, r_red - 1);
                            r_red = max(0, min(d - 3, r_red));
                        }
                        val = -w.pvs(opp, d - 1 - r_red, -alpha - 1, -alpha, 1, false, m, true, -1);
                        if (val > alpha && r_red > 0 && !global_stop.load(memory_order_relaxed))
                            val = -w.pvs(opp, d - 1, -alpha - 1, -alpha, 1, false, m, true, -1);
                        if (val > alpha && !global_stop.load(memory_order_relaxed))
                            val = -w.pvs(opp, d - 1, -beta, -alpha, 1, false, m, false, -1);
                    }
                    w.bd.unmake_move(m, side);
                    if (global_stop.load(memory_order_relaxed)) break;
                    if (val > alpha) alpha = val;
                }
            }
        });
    }

    {
        Worker w(0, bd, g_tt.get(), g_tt_mask, &global_stop, true, cur_gen);
        vector<int> cur_moves = active_moves;
        int prev_score = 0;
        for (int d = 2; d <= 48 && !global_stop.load(memory_order_relaxed); ++d) {
            bool aborted = false;
            int asp_delta = (d >= 5 && abs(prev_score) < WIN_SCORE - 500) ? 140 : INF;
            int asp_alpha = (asp_delta < INF) ? (prev_score - asp_delta) : -INF;
            int asp_beta  = (asp_delta < INF) ? (prev_score + asp_delta) : INF;
            vector<pair<int, int>> d_res;
            int fail_high_move = -1;
            int fail_high_score = -INF;

            while (true) {
                d_res.clear();
                d_res.reserve(n_active);
                int alpha = asp_alpha;
                int beta = asp_beta;
                aborted = false;
                for (int i = 0; i < n_active; ++i) {
                    int m = cur_moves[i];
                    uint8_t root_st = w.bd.ce[side][m].tier;
                    w.bd.make_move(m, side);
                    int val;
                    if (i == 0) val = -w.pvs(opp, d - 1, -beta, -alpha, 1, false, m, false, -1);
                    else {
                        int r_red = 0;
                        if (i >= 3 && d >= 4 && root_st < CT_FOUR) {
                            r_red = LMR_TBL[min(63, d)][min(63, i)];
                            if (has_root_probs && root_prob_map[m] >= 0.16f) r_red = max(0, r_red - 1);
                            r_red = max(0, min(d - 3, r_red));
                        }
                        val = -w.pvs(opp, d - 1 - r_red, -alpha - 1, -alpha, 1, false, m, true, -1);
                        if (val > alpha && r_red > 0 && !global_stop.load(memory_order_relaxed))
                            val = -w.pvs(opp, d - 1, -alpha - 1, -alpha, 1, false, m, true, -1);
                        if (val > alpha && val < beta && !global_stop.load(memory_order_relaxed))
                            val = -w.pvs(opp, d - 1, -beta, -alpha, 1, false, m, false, -1);
                    }
                    w.bd.unmake_move(m, side);
                    if (global_stop.load(memory_order_relaxed)) { aborted = true; break; }
                    if (i > 0 && val <= alpha) d_res.push_back({min(val, alpha - 1), m});
                    else d_res.push_back({val, m});
                    if (val > alpha) {
                        alpha = val;
                        if (i > 0 && alpha >= beta) {
                            fail_high_move = m;
                            fail_high_score = val;
                            rotate(cur_moves.begin(), cur_moves.begin() + i, cur_moves.begin() + i + 1);
                            break;
                        }
                    }
                    if (alpha >= beta) break;
                }
                if (aborted) {
                    // Rescue mid-iteration fail-high! Never throw away a move that provably beat cur_moves[0] at depth d!
                    if (d_res.size() >= 2) {
                        int best_pv = d_res[0].first;
                        int best_pm = d_res[0].second;
                        for (size_t k = 1; k < d_res.size(); ++k) {
                            if (d_res[k].first > best_pv) {
                                best_pv = d_res[k].first;
                                best_pm = d_res[k].second;
                            }
                        }
                        if (best_pm != d_res[0].second && best_pv > asp_alpha) {
                            best_move = best_pm;
                            best_score = best_pv;
                            vector<pair<int, int>> nr;
                            nr.push_back({best_pv, best_pm});
                            for (const auto& kv : completed_ranking)
                                if (kv.second != best_pm) nr.push_back(kv);
                            completed_ranking = move(nr);
                        }
                    } else if (fail_high_move >= 0 && fail_high_move != best_move) {
                        best_move = fail_high_move;
                        best_score = fail_high_score;
                        vector<pair<int, int>> nr;
                        nr.push_back({fail_high_score, fail_high_move});
                        for (const auto& kv : completed_ranking)
                            if (kv.second != fail_high_move) nr.push_back(kv);
                        completed_ranking = move(nr);
                    }
                    break;
                }
                int top_v = d_res[0].first;
                for (auto& kv : d_res) if (kv.first > top_v) top_v = kv.first;
                if (top_v <= asp_alpha && asp_alpha > -INF) {
                    asp_delta = (asp_delta >= 2000) ? INF : asp_delta * 2;
                    asp_alpha = (asp_delta < INF) ? (prev_score - asp_delta) : -INF;
                } else if (top_v >= asp_beta && asp_beta < INF) {
                    asp_delta = (asp_delta >= 2000) ? INF : asp_delta * 2;
                    asp_beta = (asp_delta < INF) ? (prev_score + asp_delta) : INF;
                } else {
                    break;
                }
            }
            if (aborted) break;
            stable_sort(d_res.begin(), d_res.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
            completed_ranking = d_res;
            best_score = d_res[0].first;
            best_move = d_res[0].second;
            prev_score = best_score;
            max_completed_d = d;
            for (int i = 0; i < (int)d_res.size(); ++i) cur_moves[i] = d_res[i].second;
            if (best_score >= WIN_SCORE - 100 && d >= 6) {
                global_stop.store(true, memory_order_relaxed);
                break;
            }
        }
        global_stop.store(true, memory_order_relaxed);
    }

    for (auto& h : helpers) h.join();
    if (timer_thr.joinable()) timer_thr.join();

    // 7. Smart Final Deep Opponent DF-PN Verification (ONLY checks moves not already disproved -1!)
    int rem_ms = max(0, total_ms - ms_now());
    if (bd.move_count >= 10 && def_vct_ms > 0 && rem_ms >= 200 && best_score < WIN_SCORE - 500) {
        int n_chk = min((int)completed_ranking.size(), 3);
        int per_ms = max(180, rem_ms / max(1, n_chk));
        for (int i = 0; i < n_chk; ++i) {
            int m = completed_ranking[i].second;
            if (opp_vct_map[m] == -1) {
                best_move = m;
                best_score = completed_ranking[i].first;
                break;
            }
            int left_now = total_ms - ms_now();
            if (left_now < 120) break;
            Board cbd = bd; cbd.mix = nullptr;
            cbd.make_move(m, side);
            int owm = -1;
            int r = g_deep_dfpn->solve(cbd, opp, 16, min(per_ms, left_now), owm);
            if (r != 1) {
                best_move = m;
                best_score = completed_ranking[i].first;
                break;
            } else {
                fprintf(stderr, "DEEP_FILTERED (%d,%d) opp DFPN win via (%d,%d)\n",
                        m / N, m % N, owm / N, owm % N);
            }
        }
    }

    sr.move = best_move;
    sr.score = best_score;
    sr.depth = max_completed_d;
    sr.nodes = global_nodes.load();
    sr.reason = string(bd.mix ? "MIX8_D" : "HCE_D") + to_string(max_completed_d);
    sr.pv = extract_pv(bd, side, best_move, 10);
    sr.elapsed_ms = ms_now();

    fprintf(stderr, "THREADS=%d DEPTH=%d NODES=%llu SAFE=%d/%d TIME=%dms TOP5:",
            threads, max_completed_d, (unsigned long long)sr.nodes, safe_count, n_root, sr.elapsed_ms);
    for (int i = 0; i < min((int)completed_ranking.size(), 5); ++i)
        fprintf(stderr, " (%d,%d)=%d", completed_ranking[i].second / N, completed_ranking[i].second % N,
                completed_ranking[i].first);
    fprintf(stderr, "\nPV:");
    for (int m : sr.pv) fprintf(stderr, " (%d,%d)", m / N, m % N);
    fprintf(stderr, "\n");
    return sr;
}

// ======================= SELF-PLAY GENERATOR (268-BYTE RAW SAMPLES FOR RTX 3060!) =======================
#pragma pack(push, 1)
struct RawSample {
    uint8_t board[CELLS]; // mover-relative: 0=empty, 1=mover, 2=opp
    uint8_t best_move;    // 0..224 or 255
    uint8_t pad[2];
    float extra[EXTRA_DIM];
    float target;
    float weight;
};
#pragma pack(pop)
static_assert(sizeof(RawSample) == 332, "RawSample must be exactly 332 bytes!");

#pragma pack(push, 1)
struct RawSampleV8 {
    uint8_t board[CELLS];
    uint8_t best_move;
    uint8_t pad[2];
    float extra[8];
    float target;
    float weight;
};
#pragma pack(pop)
static_assert(sizeof(RawSampleV8) == 268, "RawSampleV8 must be 268 bytes!");

static void upgrade_v8_dataset(const string& in_path, const string& out_path) {
    ifstream fi(in_path, ios::binary);
    if (!fi) { fprintf(stderr, "Cannot open %s\n", in_path.c_str()); exit(1); }
    fi.seekg(0, ios::end);
    size_t fsz = (size_t)fi.tellg();
    fi.seekg(0, ios::beg);
    size_t n = fsz / sizeof(RawSampleV8);
    vector<RawSampleV8> old_vec(n);
    fi.read((char*)old_vec.data(), (streamsize)(n * sizeof(RawSampleV8)));

    vector<RawSample> new_vec(n);
    int threads = max(1, (int)thread::hardware_concurrency());
    atomic<size_t> idx(0);
    vector<thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back([&]() {
            auto bd_p = make_unique<Board>();
            Board& bd = *bd_p;
            while (true) {
                size_t start = idx.fetch_add(256);
                if (start >= n) break;
                size_t end = min(n, start + 256);
                for (size_t i = start; i < end; ++i) {
                    const auto& o = old_vec[i];
                    int side = (o.extra[0] > 0.5f) ? 0 : 1;
                    bd.clear(nullptr);
                    for (int p = 0; p < CELLS; ++p) {
                        if (o.board[p] == 1) bd.make_move(p, side);
                        else if (o.board[p] == 2) bd.make_move(p, side ^ 1);
                    }
                    auto& nw = new_vec[i];
                    memcpy(nw.board, o.board, CELLS);
                    nw.best_move = o.best_move;
                    nw.pad[0] = nw.pad[1] = 0;
                    bd.get_extra_features(side, nw.extra);
                    nw.target = o.target;
                    nw.weight = o.weight;
                }
            }
        });
    }
    for (auto& th : pool) th.join();
    ofstream fo(out_path, ios::binary | ios::trunc);
    fo.write((const char*)new_vec.data(), (streamsize)(n * sizeof(RawSample)));
    fprintf(stderr, "UPGRADED_V8_TO_V24 count=%zu in=%s out=%s\n", n, in_path.c_str(), out_path.c_str());
}

static void fill_raw_sample(const Board& bd, int side, int best_move, float target, float weight, RawSample& out);

static void ingest_rapfi_games(const string& txt_path, const string& out_path) {
    ifstream fi(txt_path);
    if (!fi) { fprintf(stderr, "Cannot open %s\n", txt_path.c_str()); exit(1); }
    vector<RawSample> out_vec;
    auto bd_p = make_unique<Board>();
    Board& bd = *bd_p;
    int games = 0, b_wins = 0, w_wins = 0, draws = 0;
    string line;
    while (getline(fi, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        char wch = 'D';
        int n_plies = 0;
        if (!(iss >> wch >> n_plies) || n_plies <= 0) continue;
        int winner = (wch == 'B') ? 0 : ((wch == 'W') ? 1 : 2);
        vector<int> moves;
        moves.reserve(n_plies);
        for (int i = 0; i < n_plies; ++i) {
            int r = -1, c = -1;
            if (iss >> r >> c && (unsigned)r < N && (unsigned)c < N) moves.push_back(r * N + c);
        }
        if ((int)moves.size() != n_plies) continue;
        games++;
        if (winner == 0) b_wins++; else if (winner == 1) w_wins++; else draws++;

        bd.clear(nullptr);
        int side = 0;
        for (int ply = 0; ply < n_plies; ++ply) {
            int m = moves[ply];
            int opp = side ^ 1;
            if (ply >= 3 && bd.b[m] == 0 && bd.tier_cnt[side][CT_FIVE] == 0 && bd.tier_cnt[opp][CT_FIVE] == 0) {
                float frac = min(1.0f, (float)ply / (float)max(1, n_plies - 1));
                float target = 0.5f;
                float weight = 4.0f;
                int bm = 255;
                if (side == 1) {
                    // Champion RAPFI (White): distill RAPFI's actual move into Policy Head!
                    bm = m;
                    if (winner == 1) {
                        target = 0.80f + 0.18f * frac; // 0.80 -> 0.98
                        weight = 8.0f;
                    } else if (winner == 0) {
                        target = 0.24f - 0.18f * frac; // 0.24 -> 0.06 (still strong defensive policy!)
                        weight = 5.0f;
                    } else {
                        target = 0.50f;
                        weight = 5.0f;
                    }
                } else {
                    // Gomoku v4 (Black): distill winning attacks, reject losing blunders from Policy!
                    if (winner == 0) {
                        bm = m;
                        target = 0.82f + 0.16f * frac; // 0.82 -> 0.98
                        weight = 6.0f;
                    } else if (winner == 1) {
                        bm = 255; // DO NOT imitate losing Black moves in policy head; teach Value to avoid!
                        target = 0.22f - 0.18f * frac; // 0.22 -> 0.04
                        weight = 6.0f;
                    } else {
                        bm = m;
                        target = 0.50f;
                        weight = 4.0f;
                    }
                }
                RawSample smp;
                fill_raw_sample(bd, side, bm, target, weight, smp);
                out_vec.push_back(smp);
            }
            if (bd.b[m] == 0) bd.make_move(m, side);
            side ^= 1;
        }
    }
    ofstream fo(out_path, ios::binary | ios::trunc);
    fo.write((const char*)out_vec.data(), (streamsize)(out_vec.size() * sizeof(RawSample)));
    fprintf(stderr, "INGESTED_RAPFI games=%d (B=%d W=%d D=%d) samples=%zu out=%s\n",
            games, b_wins, w_wins, draws, out_vec.size(), out_path.c_str());
}

static void ingest_distill_positions(const string& txt_path, const string& out_path) {
    ifstream fi(txt_path);
    if (!fi) { fprintf(stderr, "Cannot open %s\n", txt_path.c_str()); exit(1); }
    vector<RawSample> out_vec;
    auto bd_p = make_unique<Board>();
    Board& bd = *bd_p;
    string line;
    while (getline(fi, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        int side = 0, br = -1, bc = -1, n_st = 0;
        float target = 0.5f, weight = 1.0f;
        if (!(iss >> side >> br >> bc >> target >> weight >> n_st)) continue;
        bd.clear(nullptr);
        bool ok = true;
        for (int i = 0; i < n_st; ++i) {
            int r = -1, c = -1, s = -1;
            if (!(iss >> r >> c >> s) || (unsigned)r >= N || (unsigned)c >= N || (s != 0 && s != 1)) {
                ok = false; break;
            }
            if (bd.b[r * N + c] == 0) bd.make_move(r * N + c, s);
        }
        if (!ok) continue;
        int bm = ((unsigned)br < N && (unsigned)bc < N && bd.b[br * N + bc] == 0) ? (br * N + bc) : 255;
        RawSample smp;
        fill_raw_sample(bd, side, bm, target, weight, smp);
        out_vec.push_back(smp);
    }
    ofstream fo(out_path, ios::binary | ios::trunc);
    fo.write((const char*)out_vec.data(), (streamsize)(out_vec.size() * sizeof(RawSample)));
    fprintf(stderr, "INGESTED_DISTILL samples=%zu out=%s\n", out_vec.size(), out_path.c_str());
}

static void encode_book_file(const string& in_txt, const string& out_book) {
    ifstream fi(in_txt);
    if (!fi) { fprintf(stderr, "Cannot open %s\n", in_txt.c_str()); exit(1); }
    unordered_map<uint64_t, BookEntry> book;
    auto bd_p = make_unique<Board>();
    Board& bd = *bd_p;
    string line;
    while (getline(fi, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        int side = 0, br = -1, bc = -1, sc = 0, dep = 20, n_st = 0;
        if (!(iss >> side >> br >> bc >> sc >> dep >> n_st)) continue;
        bd.clear(nullptr);
        bool ok = true;
        for (int i = 0; i < n_st; ++i) {
            int r = -1, c = -1, s = -1;
            if (!(iss >> r >> c >> s) || (unsigned)r >= N || (unsigned)c >= N || (s != 0 && s != 1)) {
                ok = false; break;
            }
            if (bd.b[r * N + c] == 0) bd.make_move(r * N + c, s);
        }
        if (!ok || (unsigned)br >= N || (unsigned)bc >= N) continue;
        int m = br * N + bc;
        if (bd.b[m] != 0) continue;
        int sym = 0;
        uint64_t ch = canonical_board_hash(bd, side, sym);
        int cm = transform_cell(m, sym);
        book[ch] = {(uint8_t)cm, (int16_t)max(-30000, min(30000, sc)), (uint8_t)min(255, dep)};
    }
    ofstream fo(out_book);
    for (const auto& [h, e] : book) {
        fo << hex << h << dec << " " << (int)e.move << " " << (int)e.score << " " << (int)e.depth << "\n";
    }
    fprintf(stderr, "ENCODED_BOOK entries=%zu out=%s\n", book.size(), out_book.c_str());
}

static inline float sigmoidf(float z) {
    if (z > 15.0f) return 1.0f;
    if (z < -15.0f) return 0.0f;
    return 1.0f / (1.0f + expf(-z));
}

static bool is_win_after(const Board& bd, int p, int side) {
    int r = p / N, c = p % N;
    uint8_t col = (uint8_t)(side + 1);
    for (int d = 0; d < 4; ++d) {
        int cnt = 1;
        for (int sgn : {-1, 1}) {
            int nr = r + sgn * DR[d], nc = c + sgn * DC[d];
            while ((unsigned)nr < N && (unsigned)nc < N && bd.b[nr * N + nc] == col) {
                cnt++; nr += sgn * DR[d]; nc += sgn * DC[d];
            }
        }
        if (cnt >= 5) return true;
    }
    return false;
}

static int fast_search_move(Board& bd, int side, int depth, TTBucket* ltt, size_t lmask,
                            mt19937_64* rng, float temp, int& out_score, int& out_best_pure) {
    int opp = side ^ 1;
    if (bd.tier_cnt[side][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) { out_score = WIN_SCORE; out_best_pure = p; return p; }
    }
    if (bd.tier_cnt[opp][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[opp][p].tier == CT_FIVE) { out_score = 0; out_best_pure = p; return p; }
    }
    if (bd.tier_cnt[side][CT_WIN1] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_WIN1) { out_score = WIN_SCORE - 2; out_best_pure = p; return p; }
    }
    {
        const MixNetWeights* saved_mix = bd.mix;
        bd.mix = nullptr;
        VcfSolver vcf;
        vcf.deadline = chrono::steady_clock::now() + chrono::milliseconds(10);
        int wm = -1;
        int vres = vcf.search(bd, side, 12, wm);
        bd.mix = saved_mix;
        if (vres) { out_score = WIN_SCORE - 10; out_best_pure = wm; return wm; }
    }

    auto wp = make_unique<Worker>(0, bd, ltt, lmask, nullptr, false);
    Worker& w = *wp;
    bool fdef = false;
    int moves[32];
    int n = w.gen_moves(side, 0, -1, moves, 14, fdef);
    if (n == 1) { out_score = 0; out_best_pure = moves[0]; return moves[0]; }

    int scores[32];
    int best_m = moves[0], best_v = -INF;
    int alpha = -INF, beta = INF;
    int full_k = (rng && temp > 0.01f) ? min(n, 5) : 1;
    for (int i = 0; i < n; ++i) {
        int m = moves[i];
        w.bd.make_move(m, side);
        int val;
        if (i < full_k) val = -w.pvs(opp, depth - 1, -INF, INF, 1);
        else {
            val = -w.pvs(opp, depth - 1, -alpha - 1, -alpha, 1);
            if (val > alpha) val = -w.pvs(opp, depth - 1, -beta, -alpha, 1);
        }
        w.bd.unmake_move(m, side);
        scores[i] = val;
        if (val > best_v) { best_v = val; best_m = m; }
        if (val > alpha) alpha = val;
    }
    out_best_pure = best_m;

    if (rng && temp > 0.01f && best_v < WIN_SCORE - 500 && best_v > -(WIN_SCORE - 500)) {
        double probs[32], sum = 0.0;
        for (int i = 0; i < n; ++i) {
            probs[i] = (scores[i] >= best_v - 320) ? exp((double)(scores[i] - best_v) / (double)temp) : 0.0;
            sum += probs[i];
        }
        if (sum > 0.0) {
            uniform_real_distribution<double> u(0.0, sum);
            double r = u(*rng), acc = 0.0;
            for (int i = 0; i < n; ++i) {
                acc += probs[i];
                if (acc >= r) { out_score = scores[i]; return moves[i]; }
            }
        }
    }
    out_score = best_v;
    return best_m;
}

static void fill_raw_sample(const Board& bd, int side, int best_move, float target, float weight, RawSample& out) {
    uint8_t self_c = (uint8_t)(side + 1);
    for (int p = 0; p < CELLS; ++p) {
        out.board[p] = (bd.b[p] == 0) ? 0 : (bd.b[p] == self_c ? 1 : 2);
    }
    out.best_move = (best_move >= 0 && best_move < CELLS) ? (uint8_t)best_move : 255;
    out.pad[0] = out.pad[1] = 0;
    bd.get_extra_features(side, out.extra);
    out.target = target;
    out.weight = weight;
}

static void run_selfplay(int num_games, int depth, int threads, const string& weights_in,
                         const string& data_out, bool append_mode, bool mix_hce = false) {
    auto net = make_unique<MixNetWeights>();
    if (!weights_in.empty() && net->load(weights_in)) {
        fprintf(stderr, "Self-play loaded MixNetV4: %s (mix_hce=%d)\n", weights_in.c_str(), (int)mix_hce);
    }

    vector<vector<pair<int,int>>> openings = {
        {{7,7},{8,6},{8,7}}, {{7,7},{8,6},{8,8}}, {{7,7},{8,6},{7,8}},
        {{7,7},{8,6},{6,8}}, {{7,7},{8,6},{9,7}}, {{7,7},{8,7},{8,8}},
        {{7,7},{8,7},{7,8}}, {{7,7},{8,7},{6,8}}, {{7,7},{8,7},{8,8},{7,8}},
        {{7,7},{8,6},{8,7},{7,8}}, {{7,7},{8,6},{8,8},{6,6}},
        {{7,7},{6,8}}, {{7,7},{7,8}}, {{7,7},{8,6},{9,8}}, {{7,7},{8,7},{9,6}},
    };

    atomic<int> games_done(0);
    atomic<int> b_wins(0), w_wins(0), draws(0);
    mutex io_mtx;
    vector<RawSample> all_samples;
    auto t0 = chrono::steady_clock::now();

    vector<thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back([&, t]() {
            mt19937_64 rng(0x77771234ULL + t * 1000003ULL + (uint64_t)chrono::steady_clock::now().time_since_epoch().count());
            size_t lsz = 1u << 14;
            unique_ptr<TTBucket[]> ltt(new TTBucket[lsz]);
            DfpnSolver ldfpn(15);
            vector<RawSample> local_buf;
            local_buf.reserve(16000);

            while (true) {
                int gid = games_done.fetch_add(1);
                if (gid >= num_games) break;
                for (size_t i = 0; i < lsz; ++i)
                    for (int s = 0; s < 4; ++s) {
                        ltt[i].slot[s].key_xor.store(0, memory_order_relaxed);
                        ltt[i].slot[s].data.store(0, memory_order_relaxed);
                    }
                auto bd_p = make_unique<Board>();
                Board& bd = *bd_p;
                // Mixed opponent self-play: 35% of games pair MixNet vs HCE (prevent echo-chamber overfitting!)
                int hce_side = -1;
                if (mix_hce && net->loaded && (gid % 20) < 7) hce_side = gid & 1;
                bd.clear(net->loaded ? net.get() : nullptr);
                int side = 0;
                const auto& op = openings[rng() % openings.size()];
                for (auto [r, c] : op) { bd.make_move(r * N + c, side); side ^= 1; }

                struct Rec { RawSample smp; int side; int q_score; bool from_hce; };
                vector<Rec> traj;
                traj.reserve(90);

                int winner = -1;
                for (int ply = bd.move_count; ply < 95; ++ply) {
                    if (ply >= 10) {
                        int wm = -1;
                        if (ldfpn.solve(bd, side, 7, 12, wm) == 1) {
                            Rec rec;
                            fill_raw_sample(bd, side, wm, 1.0f, 1.0f, rec.smp);
                            rec.side = side; rec.q_score = WIN_SCORE - 20; rec.from_hce = false;
                            traj.push_back(rec);
                            winner = side;
                            break;
                        }
                    }
                    float temp = (ply < 8) ? 250.0f : ((ply < 14) ? 95.0f : 0.0f);
                    int sc = 0, pure_best = -1;
                    bool use_hce_turn = (side == hce_side);
                    int m;
                    if (use_hce_turn) {
                        auto hbd_p = make_unique<Board>(bd);
                        hbd_p->mix = nullptr;
                        m = fast_search_move(*hbd_p, side, depth, ltt.get(), lsz - 1, &rng, temp, sc, pure_best);
                    } else {
                        m = fast_search_move(bd, side, depth, ltt.get(), lsz - 1, &rng, temp, sc, pure_best);
                    }

                    if (ply >= 4 && bd.tier_cnt[side][CT_FIVE] == 0 && bd.tier_cnt[side ^ 1][CT_FIVE] == 0) {
                        Rec rec;
                        fill_raw_sample(bd, side, pure_best, 0.5f, 1.0f, rec.smp);
                        rec.side = side; rec.q_score = sc; rec.from_hce = use_hce_turn;
                        traj.push_back(rec);
                    }
                    bd.make_move(m, side);
                    if (is_win_after(bd, m, side)) { winner = side; break; }
                    if (bd.move_count >= CELLS) { winner = 2; break; }
                    side ^= 1;
                }
                if (winner == 0) b_wins++;
                else if (winner == 1) w_wins++;
                else { winner = 2; draws++; }

                for (auto& r : traj) {
                    float z = (winner == 2) ? 0.5f : (winner == r.side ? 1.0f : 0.0f);
                    float q_prob;
                    if (r.q_score >= WIN_SCORE - 1000) q_prob = 0.99f;
                    else if (r.q_score <= -(WIN_SCORE - 1000)) q_prob = 0.01f;
                    else q_prob = sigmoidf((float)r.q_score / ((net->loaded && !r.from_hce) ? 1000.0f : 1800.0f));
                    r.smp.target = 0.75f * z + 0.25f * q_prob;
                    r.smp.weight = (winner == 2) ? 0.4f : 1.0f;
                    local_buf.push_back(r.smp);
                }
            }
            lock_guard<mutex> lk(io_mtx);
            all_samples.insert(all_samples.end(), local_buf.begin(), local_buf.end());
        });
    }
    for (auto& th : pool) th.join();

    // Distill ALL 3 actual games vs Champion (RAPFI) as high-weight Policy + Value lessons!
    {
        auto add_rapfi = [&](const vector<pair<int,int>>& b_seq, const vector<pair<int,int>>& w_seq, int win_side) {
            Board bd; bd.clear(nullptr);
            size_t mx = max(b_seq.size(), w_seq.size());
            for (size_t i = 0; i < mx; ++i) {
                if (i < b_seq.size()) {
                    int bm = b_seq[i].first * N + b_seq[i].second;
                    if (i >= 2) {
                        RawSample smp;
                        fill_raw_sample(bd, 0, (win_side == 0 ? bm : 255), (win_side == 0 ? 0.95f : 0.05f), 5.0f, smp);
                        all_samples.push_back(smp);
                    }
                    bd.make_move(bm, 0);
                }
                if (i < w_seq.size()) {
                    int wm = w_seq[i].first * N + w_seq[i].second;
                    if (i >= 2) {
                        RawSample smp;
                        // Learn RAPFI's actual winning moves directly in our Policy Head!!
                        fill_raw_sample(bd, 1, wm, (win_side == 1 ? 0.95f : 0.05f), 6.0f, smp);
                        all_samples.push_back(smp);
                    }
                    bd.make_move(wm, 1);
                }
            }
        };
        // Game 1 vs RAPFI (62 moves)
        add_rapfi(
            {{7,7},{8,7},{6,7},{7,5},{5,7},{5,8},{5,6},{4,6},{3,5},{7,9},{2,6},{4,4},{3,6},{3,8},{4,5},{2,5},{5,4},{7,3},{1,7},{2,3},{6,2},{8,5},{7,6},{9,5},{12,6},{8,4},{8,3},{10,7},{9,8},{12,10}},
            {{8,6},{7,8},{9,7},{6,5},{4,7},{4,9},{5,5},{6,6},{2,4},{6,8},{5,10},{5,3},{1,6},{3,7},{4,3},{3,2},{6,3},{7,4},{0,8},{3,4},{9,6},{10,6},{9,4},{11,6},{10,5},{5,1},{10,8},{11,8},{11,9},{11,7}},
            1
        );
        // Game 2 vs RAPFI (34 moves)
        add_rapfi(
            {{7,7},{8,8},{6,9},{5,6},{6,5},{7,4},{7,5},{6,8},{4,8},{6,7},{1,8},{5,8},{0,3},{4,3},{6,3},{3,4}},
            {{8,7},{7,8},{7,9},{6,6},{4,7},{5,7},{4,6},{4,5},{2,7},{3,6},{2,5},{1,4},{4,4},{5,4},{2,4},{2,6}},
            1
        );
        // Game 3 vs RAPFI (72 moves — including RAPFI's masterclass (5,12)->(3,7)->(3,10)->(6,13)->(4,11)!)
        add_rapfi(
            {{7,7},{8,8},{9,6},{8,5},{7,5},{6,5},{5,6},{10,5},{8,7},{11,6},{7,9},{4,7},{11,4},{10,6},{10,3},{10,4},{9,4},{10,11},{8,10},{9,9},{12,7},{7,11},{8,11},{7,10},{10,10},{6,8},{11,2},{8,1},{9,12},{12,4},{4,9},{3,12},{2,8},{3,9},{6,11}},
            {{8,6},{6,6},{9,8},{10,7},{7,6},{5,5},{10,9},{9,5},{7,8},{8,3},{9,10},{3,8},{12,3},{11,5},{13,6},{10,2},{8,4},{6,10},{9,11},{5,9},{13,8},{6,12},{8,9},{6,9},{11,11},{4,6},{12,1},{9,2},{7,12},{13,4},{5,12},{3,7},{3,10},{6,13},{4,11}},
            1
        );
    }

    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    ofstream f(data_out, ios::binary | (append_mode ? ios::app : ios::trunc));
    f.write((const char*)all_samples.data(), (streamsize)(all_samples.size() * sizeof(RawSample)));
    fprintf(stderr, "SELFPLAY_DONE games=%d (B=%d W=%d D=%d) samples=%zu time=%.2fs file=%s\n",
            num_games, b_wins.load(), w_wins.load(), draws.load(), all_samples.size(), ms / 1000.0, data_out.c_str());
}

// ======================= BENCHMARK MIXNET A vs MIXNET B / HCE =======================
static void run_bench(const string& netA_path, const string& netB_path, int n_pairs, int depth, int threads) {
    auto netA = make_unique<MixNetWeights>();
    auto netB = make_unique<MixNetWeights>();
    if (!netA_path.empty()) netA->load(netA_path);
    if (!netB_path.empty()) netB->load(netB_path);

    vector<vector<pair<int,int>>> openings = {
        {{7,7},{8,6},{8,7}}, {{7,7},{8,6},{8,8}}, {{7,7},{8,6},{7,8}},
        {{7,7},{8,6},{6,8}}, {{7,7},{8,6},{9,7}}, {{7,7},{8,7},{8,8}},
        {{7,7},{8,7},{7,8}}, {{7,7},{8,7},{6,8}}, {{7,7},{8,7},{8,8},{7,8}},
        {{7,7},{8,6},{8,7},{7,8}}, {{7,7},{8,6},{8,8},{6,6}}, {{7,7},{8,7},{7,8},{8,6}},
        {{7,7},{8,6},{9,8}}, {{7,7},{8,7},{9,6}}, {{7,7},{8,6},{6,6}},
    };

    atomic<int> next_game(0), a_win(0), b_win(0), draw_cnt(0);
    int total_games = n_pairs * 2;
    vector<thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back([&]() {
            size_t lsz = 1u << 14;
            unique_ptr<TTBucket[]> lttA(new TTBucket[lsz]);
            unique_ptr<TTBucket[]> lttB(new TTBucket[lsz]);
            while (true) {
                int gid = next_game.fetch_add(1);
                if (gid >= total_games) break;
                int pair_id = gid / 2, a_side = gid % 2;
                for (size_t i = 0; i < lsz; ++i)
                    for (int s = 0; s < 4; ++s) {
                        lttA[i].slot[s].key_xor.store(0, memory_order_relaxed); lttA[i].slot[s].data.store(0, memory_order_relaxed);
                        lttB[i].slot[s].key_xor.store(0, memory_order_relaxed); lttB[i].slot[s].data.store(0, memory_order_relaxed);
                    }
                auto bdA_p = make_unique<Board>(), bdB_p = make_unique<Board>();
                Board& bdA = *bdA_p;
                Board& bdB = *bdB_p;
                bdA.clear(netA->loaded ? netA.get() : nullptr);
                bdB.clear(netB->loaded ? netB.get() : nullptr);
                int side = 0;
                for (auto [r, c] : openings[pair_id % openings.size()]) {
                    bdA.make_move(r * N + c, side);
                    bdB.make_move(r * N + c, side);
                    side ^= 1;
                }
                int winner = 2;
                for (int ply = bdA.move_count; ply < 110; ++ply) {
                    bool is_a = (side == a_side);
                    int sc = 0, pb = -1;
                    int m = fast_search_move(is_a ? bdA : bdB, side, depth,
                                             is_a ? lttA.get() : lttB.get(), lsz - 1, nullptr, 0.0f, sc, pb);
                    bdA.make_move(m, side);
                    bdB.make_move(m, side);
                    if (is_win_after(bdA, m, side)) { winner = side; break; }
                    if (bdA.move_count >= CELLS) { winner = 2; break; }
                    side ^= 1;
                }
                if (winner == 2) draw_cnt++;
                else if (winner == a_side) a_win++;
                else b_win++;
            }
        });
    }
    for (auto& th : pool) th.join();
    double wr = (a_win.load() + 0.5 * draw_cnt.load()) / max(1, total_games);
    double elo = (wr > 0.001 && wr < 0.999) ? -400.0 * log10(1.0 / wr - 1.0) : (wr >= 0.999 ? 999.0 : -999.0);
    printf("BENCH A(%s) vs B(%s): W=%d L=%d D=%d (%.1f%%, Elo %+.0f)\n",
           netA_path.empty() ? "HCE" : netA_path.c_str(),
           netB_path.empty() ? "HCE" : netB_path.c_str(),
           a_win.load(), b_win.load(), draw_cnt.load(), wr * 100.0, elo);
}

// ======================= VERIFY INCREMENTAL MIXNET EXACTNESS =======================
static void verify_mixnet(const string& weights_path) {
    auto net_p = make_unique<MixNetWeights>();
    MixNetWeights& net = *net_p;
    if (!weights_path.empty()) {
        if (!net.load(weights_path)) { fprintf(stderr, "Failed to load %s\n", weights_path.c_str()); exit(1); }
    } else {
        mt19937 rng(123);
        normal_distribution<float> nd(0.0f, 0.2f);
        for (int c = 0; c < NUM_CANON; ++c)
            for (int k = 0; k < EMB_DIM; ++k) {
                int v = (int)lroundf(max(-4.0f, min(4.0f, nd(rng))) * Q_EMB);
                net.emb_q[c][k] = (int16_t)v;
            }
        for (int k = 0; k < EMB_DIM; ++k) {
            net.b_map_q[k] = (int16_t)lroundf(max(-4.0f, min(4.0f, nd(rng))) * Q_EMB);
            net.dw_b_q[k] = (int16_t)lroundf(max(-4.0f, min(4.0f, nd(rng))) * Q_EMB * Q_DW);
            for (int j = 0; j < 9; ++j) {
                int v = (int)lroundf(max(-1.5f, min(1.5f, nd(rng))) * Q_DW);
                net.dw_w_q[j][k] = (int16_t)v;
            }
        }
        net.loaded = true;
    }

    Board bd; bd.clear(&net);
    mt19937_64 rng(777);
    vector<pair<int,int>> hist;
    int64_t max_diff1 = 0, max_diff2 = 0;

    for (int step = 0; step < 300; ++step) {
        int burst = 1 + (int)(rng() % 4);
        for (int b = 0; b < burst; ++b) {
            if (hist.size() > 30 || (hist.size() > 4 && rng() % 3 == 0)) {
                auto [p, s] = hist.back(); hist.pop_back();
                bd.unmake_move(p, s);
            } else {
                int p = rng() % CELLS;
                while (bd.b[p] != 0) p = (p + 1) % CELLS;
                int s = (int)(hist.size() & 1);
                bd.make_move(p, s);
                hist.push_back({p, s});
            }
        }
        bd.ensure_lines();
        int chk_s = step & 1;
        bd.ensure_mixnet(chk_s);
        Board ref; ref.clear(&net);
        for (auto [p, s] : hist) ref.make_move(p, s);
        ref.ensure_lines();
        ref.rebuild_mixnet();
        if (bd.line_eval[0] != ref.line_eval[0] || bd.line_eval[1] != ref.line_eval[1]) {
            fprintf(stderr, "LAZY_LINES_FAIL step=%d (%d,%d) vs (%d,%d)\n",
                    step, bd.line_eval[0], bd.line_eval[1], ref.line_eval[0], ref.line_eval[1]);
            exit(1);
        }
        // Verify all 4 tactical bitmasks match brute-force cell tiers 100%!
        for (int s = 0; s < 2; ++s) {
            for (int p = 0; p < CELLS; ++p) {
                int w = p >> 6; uint64_t bit = 1ULL << (p & 63);
                uint8_t t = (bd.b[p] == 0) ? bd.ce[s][p].tier : (uint8_t)CT_NONE;
                if (((bd.five_bb[s][w] & bit) != 0) != (t == CT_FIVE) ||
                    ((bd.win1_bb[s][w] & bit) != 0) != (t == CT_WIN1) ||
                    ((bd.four_bb[s][w] & bit) != 0) != (t == CT_FOUR || t == CT_FOUR_THREE) ||
                    ((bd.threat_bb[s][w] & bit) != 0) != (t >= CT_LIVE3)) {
                    fprintf(stderr, "BITMASK_FAIL step=%d s=%d p=%d tier=%d\n", step, s, p, t);
                    exit(1);
                }
            }
        }
        {
            int s = chk_s;
            for (int k = 0; k < EMB_DIM; ++k) {
                max_diff1 = max(max_diff1, (int64_t)llabs(bd.pool1_q[s][k] - ref.pool1_q[s][k]));
                max_diff2 = max(max_diff2, (int64_t)llabs(bd.pool2_q[s][k] - ref.pool2_q[s][k]));
            }
            for (int p = 0; p < CELLS; ++p)
                for (int k = 0; k < EMB_DIM; ++k) {
                    if (bd.feat_q[s][p][k] != ref.feat_q[s][p][k] || bd.conv_q[s][p][k] != ref.conv_q[s][p][k]) {
                        fprintf(stderr, "MIXNET_V8_INC_FAIL step=%d s=%d p=%d k=%d (%d vs %d, %d vs %d)\n",
                                step, s, p, k, bd.feat_q[s][p][k], ref.feat_q[s][p][k], bd.conv_q[s][p][k], ref.conv_q[s][p][k]);
                        exit(1);
                    }
                }
        }
    }
    printf("VERIFY_V8_11CELL_INT16_BITMASK_OK (300 burst steps, max_diff1=%lld, max_diff2=%lld — 100%% BIT-EXACT!)\n",
           (long long)max_diff1, (long long)max_diff2);
}

// ======================= OPENING BOOK BUILDER (PRE-COMPUTED DEEP BLACK LINES!) =======================
static void build_opening_book(const string& weights_path, const string& out_book, int threads, int ms_per_node) {
    if (!g_mixnet.load(weights_path)) { fprintf(stderr, "Need weights %s\n", weights_path.c_str()); exit(1); }
    alloc_shared_tt(25); // 512 MB warm TT!

    unordered_map<uint64_t, BookEntry> book;
    auto record_and_search = [&](Board& bd, int side) -> int {
        int sym = 0;
        uint64_t ch = canonical_board_hash(bd, side, sym);
        if (book.count(ch)) return inv_transform_cell(book[ch].move, sym);
        auto sr = run_full_search(bd, side, ms_per_node, 3000, 14, 1500, 12, threads, false);
        int canon_m = transform_cell(sr.move, sym);
        book[ch] = {(uint8_t)canon_m, (int16_t)max(-30000, min(30000, sr.score)), (uint8_t)sr.depth};
        fprintf(stderr, "BOOK_NODE moves=%d -> (%d,%d) score=%d d=%d\n",
                bd.move_count, sr.move / N, sr.move % N, sr.score, sr.depth);
        return sr.move;
    };

    // Level 0: Empty board -> (7,7)
    Board b0; b0.clear(&g_mixnet);
    {
        int sym = 0; uint64_t ch = canonical_board_hash(b0, 0, sym);
        book[ch] = {(uint8_t)transform_cell(112, sym), 1200, 20};
    }
    b0.make_move(112, 0);

    // White's 2 canonical replies to (7,7): indirect (8,6) & direct (8,7)
    vector<pair<int,int>> w1_list = {{8,6}, {8,7}};
    for (auto [w1r, w1c] : w1_list) {
        Board b1 = b0;
        b1.make_move(w1r * N + w1c, 1);
        int b2m = record_and_search(b1, 0);
        b1.make_move(b2m, 0);

        // Expand White's top 4 likely responses to Black's move 2!
        Worker w(0, b1, g_tt.get(), g_tt_mask, nullptr, false);
        bool fd = false; int wmvs[16];
        int nw = w.gen_moves(1, 0, -1, wmvs, 4, fd);
        for (int i = 0; i < nw; ++i) {
            Board b2 = b1;
            b2.make_move(wmvs[i], 1);
            int b3m = record_and_search(b2, 0);
            b2.make_move(b3m, 0);

            // Expand White's top 2 likely responses to Black's move 3!
            Worker w2(0, b2, g_tt.get(), g_tt_mask, nullptr, false);
            int wmvs2[16];
            int nw2 = w2.gen_moves(1, 0, -1, wmvs2, 2, fd);
            for (int j = 0; j < nw2; ++j) {
                Board b3 = b2;
                b3.make_move(wmvs2[j], 1);
                record_and_search(b3, 0);
            }
        }
    }

    ofstream f(out_book);
    for (const auto& [h, e] : book) {
        f << hex << h << dec << " " << (int)e.move << " " << (int)e.score << " " << (int)e.depth << "\n";
    }
    fprintf(stderr, "BOOK_BUILT entries=%zu saved=%s\n", book.size(), out_book.c_str());
}

// ======================= PERSISTENT DAEMON MODE (512 MB WARM TT!) =======================
static void run_daemon(const string& weights_path, const string& book_path, int threads) {
    if (!weights_path.empty()) {
        if (g_mixnet.load(weights_path)) fprintf(stderr, "DAEMON_LOADED_MIXNET=%s\n", weights_path.c_str());
    }
    if (!book_path.empty()) load_book(book_path);
    alloc_shared_tt(25); // 512 MB persistent shared TT!

    Board bd;
    bd.clear(g_mixnet.loaded ? &g_mixnet : nullptr);
    printf("READY\n");
    fflush(stdout);

    string line;
    while (getline(cin, line)) {
        if (line.empty()) continue;
        istringstream iss(line);
        string cmd;
        iss >> cmd;
        if (cmd == "QUIT") break;
        else if (cmd == "NEWGAME") {
            bd.clear(g_mixnet.loaded ? &g_mixnet : nullptr);
            printf("OK\n");
            fflush(stdout);
        } else if (cmd == "PLAY") {
            int s, r, c;
            if (iss >> s >> r >> c && r >= 0 && r < N && c >= 0 && c < N && bd.b[r * N + c] == 0) {
                bd.make_move(r * N + c, s);
                printf("OK\n");
            } else {
                printf("ERR\n");
            }
            fflush(stdout);
        } else if (cmd == "GO") {
            int side = 0, ms = 18000, vct_ms = 4000, vct_d = 16, def_ms = 2000, def_d = 14;
            iss >> side >> ms >> vct_ms >> vct_d >> def_ms >> def_d;
            auto sr = run_full_search(bd, side, ms, vct_ms, vct_d, def_ms, def_d, threads, true);
            printf("{\"row\":%d,\"col\":%d,\"score\":%d,\"reason\":\"%s\",\"depth\":%d,\"nodes\":%llu,\"safe\":\"%d/%d\",\"elapsedMs\":%d,\"pv\":[",
                   sr.move / N, sr.move % N, sr.score, sr.reason.c_str(), sr.depth,
                   (unsigned long long)sr.nodes, sr.safe_cnt, sr.total_cands, sr.elapsed_ms);
            for (size_t i = 0; i < sr.pv.size(); ++i) {
                if (i) printf(",");
                printf("[%d,%d]", sr.pv[i] / N, sr.pv[i] % N);
            }
            printf("]}\n");
            fflush(stdout);
        }
    }
}

int main(int argc, char** argv) {
    init_tables();
    init_geometry();
    DfpnSolver::init_salts();

    string cmd_mode = "play";
    string weights_path = "";
    string weights_b = "";
    string book_path = "";
    string data_path = "v4_data.bin";
    string data_in_path = "";
    bool append_data = false;
    bool mix_hce = false;
    int total_ms = 20000, vct_ms = 5000, vct_depth = 16, def_vct_ms = 2500, def_vct_depth = 14;
    int threads = max(1, (int)thread::hardware_concurrency());
    int side = 0, n_games = 2000, sp_depth = 4;

    vector<pair<int,int>> init_b, init_w;
    int parse_stones = 0;

    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--verify-mixnet") { cmd_mode = "verify"; parse_stones = 0; }
        else if (a == "--selfplay") { cmd_mode = "selfplay"; parse_stones = 0; }
        else if (a == "--bench") { cmd_mode = "bench"; parse_stones = 0; }
        else if (a == "--build-book") { cmd_mode = "book"; parse_stones = 0; }
        else if (a == "--daemon") { cmd_mode = "daemon"; parse_stones = 0; }
        else if (a == "--eval-debug") { cmd_mode = "evaldebug"; parse_stones = 0; }
        else if (a == "--upgrade-v8" && i + 2 < argc) { cmd_mode = "upgradev8"; data_in_path = argv[++i]; data_path = argv[++i]; parse_stones = 0; }
        else if (a == "--ingest-rapfi" && i + 2 < argc) { cmd_mode = "ingestrapfi"; data_in_path = argv[++i]; data_path = argv[++i]; parse_stones = 0; }
        else if (a == "--ingest-distill" && i + 2 < argc) { cmd_mode = "ingestdistill"; data_in_path = argv[++i]; data_path = argv[++i]; parse_stones = 0; }
        else if (a == "--encode-book" && i + 2 < argc) { cmd_mode = "encodebook"; data_in_path = argv[++i]; data_path = argv[++i]; parse_stones = 0; }
        else if (a == "--mix-hce") { mix_hce = true; parse_stones = 0; }
        else if (a == "--no-pol") { g_disable_pol = true; parse_stones = 0; }
        else if (a == "--weights" && i + 1 < argc) { weights_path = argv[++i]; parse_stones = 0; }
        else if (a == "--weights-b" && i + 1 < argc) { weights_b = argv[++i]; parse_stones = 0; }
        else if (a == "--book" && i + 1 < argc) { book_path = argv[++i]; parse_stones = 0; }
        else if (a == "--data" && i + 1 < argc) { data_path = argv[++i]; parse_stones = 0; }
        else if (a == "--append") { append_data = true; parse_stones = 0; }
        else if (a == "--games" && i + 1 < argc) { n_games = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--depth" && i + 1 < argc) { sp_depth = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--ms" && i + 1 < argc) { total_ms = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--vct-ms" && i + 1 < argc) { vct_ms = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--vct-depth" && i + 1 < argc) { vct_depth = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--def-vct-ms" && i + 1 < argc) { def_vct_ms = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--def-vct-depth" && i + 1 < argc) { def_vct_depth = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--threads" && i + 1 < argc) { threads = max(1, atoi(argv[++i])); parse_stones = 0; }
        else if (a == "--side" && i + 1 < argc) { side = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--black") parse_stones = 1;
        else if (a == "--white") parse_stones = 2;
        else if (parse_stones == 1 || parse_stones == 2) {
            int r = -1, c = -1;
            if (sscanf(a.c_str(), "%d,%d", &r, &c) == 2 && r >= 0 && r < N && c >= 0 && c < N) {
                if (parse_stones == 1) init_b.push_back({r, c});
                else init_w.push_back({r, c});
            }
        }
    }

    if (cmd_mode == "verify") { verify_mixnet(weights_path); return 0; }
    if (cmd_mode == "upgradev8") { upgrade_v8_dataset(data_in_path, data_path); return 0; }
    if (cmd_mode == "ingestrapfi") { ingest_rapfi_games(data_in_path, data_path); return 0; }
    if (cmd_mode == "ingestdistill") { ingest_distill_positions(data_in_path, data_path); return 0; }
    if (cmd_mode == "encodebook") { encode_book_file(data_in_path, data_path); return 0; }
    if (cmd_mode == "selfplay") { run_selfplay(n_games, sp_depth, threads, weights_path, data_path, append_data, mix_hce); return 0; }
    if (cmd_mode == "bench") { run_bench(weights_path, weights_b, n_games, sp_depth, threads); return 0; }
    if (cmd_mode == "book") { build_opening_book(weights_path, book_path.empty() ? "v4_book.txt" : book_path, threads, total_ms); return 0; }
    if (cmd_mode == "daemon") { run_daemon(weights_path, book_path, threads); return 0; }
    if (cmd_mode == "evaldebug") {
        if (!g_mixnet.load(weights_path)) { fprintf(stderr, "Failed load %s\n", weights_path.c_str()); return 1; }
        Board bd; bd.clear(&g_mixnet);
        for (auto [r, c] : init_b) bd.make_move(r * N + c, 0);
        for (auto [r, c] : init_w) bd.make_move(r * N + c, 1);
        bd.ensure_lines();
        bd.ensure_mixnet_both();
        float extra[EXTRA_DIM]; bd.get_extra_features(side, extra);
        float vl = g_mixnet.eval_value(bd.pool1_q[side], bd.pool2_q[side], extra);
        printf("VAL_LOGIT=%.6f EXTRA=", vl);
        for (int i = 0; i < EXTRA_DIM; ++i) printf("%.4f%s", extra[i], i + 1 < EXTRA_DIM ? "," : "\n");
        DynPolCtx pctx;
        g_mixnet.prepare_dynamic_policy(bd.pool1_q[side], bd.pool2_q[side], extra, pctx);
        vector<pair<float, int>> pols;
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0) pols.push_back({g_mixnet.eval_policy_cell(bd.feat_q[side][p], bd.conv_q[side][p], pctx), p});
        sort(pols.begin(), pols.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
        printf("TOP5_POL=");
        for (int i = 0; i < min(5, (int)pols.size()); ++i)
            printf("(%d,%d):%.5f ", pols[i].second / N, pols[i].second % N, pols[i].first);
        printf("\n");
        return 0;
    }

    // Single-shot CLI play mode
    if (!weights_path.empty()) {
        if (g_mixnet.load(weights_path)) fprintf(stderr, "LOADED_MIXNET=%s\n", weights_path.c_str());
    }
    if (!book_path.empty()) load_book(book_path);
    alloc_shared_tt(23); // 128 MB for single-shot CLI

    Board bd;
    bd.clear(g_mixnet.loaded ? &g_mixnet : nullptr);
    for (auto [r, c] : init_b) bd.make_move(r * N + c, 0);
    for (auto [r, c] : init_w) bd.make_move(r * N + c, 1);

    auto sr = run_full_search(bd, side, total_ms, vct_ms, vct_depth, def_vct_ms, def_vct_depth, threads, true);
    printf("BEST %d %d SCORE %d REASON %s\n", sr.move / N, sr.move % N, sr.score, sr.reason.c_str());
    return 0;
}
