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
#include <string>
#include <thread>
#include <vector>

using namespace std;

static constexpr int N = 15;
static constexpr int CELLS = 225;
static constexpr int DR[4] = {0, 1, 1, 1};
static constexpr int DC[4] = {1, 0, 1, -1};

enum Pat : uint8_t {
    PAT_NONE = 0,
    PAT_SLEEP2 = 1,
    PAT_LIVE2 = 2,
    PAT_SLEEP3 = 3,
    PAT_LIVE3 = 4,
    PAT_FOUR = 5,
    PAT_LIVE4 = 6,
    PAT_FIVE = 7
};

struct PatEntry {
    uint8_t pat;
    uint8_t sub;
    uint16_t def_mask;
};

static PatEntry pat_table[59049];
static uint16_t pow3_s[1024];
static uint16_t pow3_o[1024];

static inline bool has_five_11(const int a[11]) {
    int run = 0;
    for (int i = 0; i < 11; ++i) {
        if (a[i] == 1) {
            if (++run >= 5) return true;
        } else run = 0;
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
    int p3[10];
    p3[0] = 1;
    for (int i = 1; i < 10; ++i) p3[i] = p3[i - 1] * 3;
    for (int m = 0; m < 1024; ++m) {
        uint16_t v = 0;
        for (int i = 0; i < 10; ++i)
            if (m & (1 << i)) v += (uint16_t)p3[i];
        pow3_s[m] = v;
        pow3_o[m] = (uint16_t)(v * 2);
    }

    int pos_map[10] = {0, 1, 2, 3, 4, 6, 7, 8, 9, 10};
    for (int code = 0; code < 59049; ++code) {
        int a[11];
        a[5] = 1;
        int tmp = code;
        for (int i = 0; i < 10; ++i) {
            a[pos_map[i]] = tmp % 3;
            tmp /= 3;
        }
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
static uint8_t cell_ring[CELLS]; // 0: d<=2, 1: d<=4, 2: d<=6, 3: d==7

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
            cell_ring[p] = (dist <= 2) ? 0 : (dist <= 4 ? 1 : (dist <= 6 ? 2 : 3));
        }
    }
    uint64_t seed = 0x3141592653589793ULL;
    for (int s = 0; s < 2; ++s)
        for (int p = 0; p < CELLS; ++p) zob_key[s][p] = splitmix64(seed);
    zob_side = splitmix64(seed);
}

// ======================= RICH LINE FEATURE EXTRACTOR (16 features/line) =======================
struct LineFeat {
    uint8_t c[16];
    int16_t hce; // baseline HCE score for Gen-0 bootstrap
};

static inline void extract_line_feat(uint32_t s_bits, uint32_t o_bits, int len, bool is_diag, LineFeat& out) {
    memset(&out, 0, sizeof(out));
    if (len < 5) return;
    s_bits >>= 5;
    o_bits >>= 5;
    if (s_bits == 0) return;

    int total = 0;
    int i = 0;
    while (i < len) {
        while (i < len && ((o_bits >> i) & 1u)) ++i;
        int start = i;
        int stones = 0;
        while (i < len && !((o_bits >> i) & 1u)) {
            if ((s_bits >> i) & 1u) stones++;
            ++i;
        }
        int seg_len = i - start;
        if (stones == 0) continue;
        if (seg_len < 5) {
            out.c[13] = (uint8_t)min(255, out.c[13] + stones); // DEAD stones!
            continue;
        }
        if (stones == 1) continue; // ZERO bonus for isolated 1-stone scatter!

        if (seg_len >= 8) out.c[11]++; // long open attacking highway
        if (seg_len >= 7 && stones >= 3) out.c[12]++;

        uint32_t seg = (s_bits >> start) & ((1u << seg_len) - 1u);
        int max_w5 = 0;
        int w5_cnt[6] = {0};
        for (int p = 0; p <= seg_len - 5; ++p) {
            int cnt = __builtin_popcount((seg >> p) & 0x1Fu);
            if (cnt > max_w5) max_w5 = cnt;
            w5_cnt[cnt]++;
        }
        if (max_w5 == 5) {
            out.c[0]++;
            total += 50000;
            continue;
        }
        if (max_w5 == 4) {
            int ws = 0;
            for (int p = 0; p < seg_len && ws < 2; ++p) {
                if (!((seg >> p) & 1u)) {
                    uint32_t t = seg | (1u << p);
                    int lo = max(0, p - 4), hi = min(seg_len - 5, p);
                    for (int st = lo; st <= hi; ++st) {
                        if (((t >> st) & 0x1Fu) == 0x1Fu) { ws++; break; }
                    }
                }
            }
            if (ws >= 2) { out.c[0]++; total += 25000; }
            else { out.c[1]++; total += 750; }
            continue;
        }
        if (max_w5 == 3) {
            int l3_wins = 0;
            if (seg_len >= 6) {
                for (int p = 0; p <= seg_len - 6; ++p) {
                    uint32_t w6 = (seg >> p) & 0x3Fu;
                    if (w6 == 0x0Eu || w6 == 0x1Cu || w6 == 0x16u || w6 == 0x1Au) l3_wins++;
                }
            }
            if (l3_wins >= 2) {
                out.c[2]++; // PURE OPEN THREE ..XXX..
                if (is_diag) out.c[15]++;
                total += 1850;
            } else if (l3_wins == 1) {
                out.c[3]++; // BROKEN / 1-SIDE LIVE THREE
                if (is_diag) out.c[15]++;
                total += 1400;
            } else {
                if (w5_cnt[3] >= 2) { out.c[4]++; total += 460; }
                else { out.c[5]++; total += 380; }
            }
            continue;
        }
        if (max_w5 == 2) {
            int best_l2 = 0; // 3=adj, 2=gap1, 1=gap2
            if (seg_len >= 6) {
                for (int p = 0; p <= seg_len - 6; ++p) {
                    uint32_t w6 = (seg >> p) & 0x3Fu;
                    if ((w6 & 1u) == 0 && (w6 & 32u) == 0 && __builtin_popcount(w6) == 2) {
                        if (w6 == 0x0Cu || w6 == 0x18u || w6 == 0x06u) best_l2 = max(best_l2, 3);
                        else if (w6 == 0x14u || w6 == 0x0Au) best_l2 = max(best_l2, 2);
                        else best_l2 = max(best_l2, 1);
                    }
                }
            }
            if (best_l2 == 3) { out.c[6]++; if (is_diag) out.c[14]++; total += 300; }
            else if (best_l2 == 2) { out.c[7]++; if (is_diag) out.c[14]++; total += 230; }
            else if (best_l2 == 1) { out.c[8]++; if (is_diag) out.c[14]++; total += 150; }
            else {
                if (w5_cnt[2] >= 2) { out.c[9]++; total += 70; }
                else { out.c[10]++; total += 45; }
            }
        }
    }
    out.hce = (int16_t)min(total, 30000);
}

enum CellTier : uint8_t {
    CT_NONE = 0,
    CT_SLEEP2 = 1,
    CT_LIVE2 = 2,
    CT_SLEEP3 = 3,
    CT_DOUBLE_LIVE2 = 4,
    CT_LIVE3 = 5,
    CT_FOUR = 6,
    CT_DOUBLE_THREE = 7,
    CT_FOUR_THREE = 8,
    CT_WIN1 = 9,
    CT_FIVE = 10
};

// Per-cell compact fork-feature bitmask (16 bits -> 16 exact intersection features!)
enum ForkBit : uint8_t {
    FB_FIVE = 0,
    FB_WIN1 = 1,
    FB_FOUR_THREE = 2,
    FB_DOUBLE_THREE = 3,
    FB_FOUR_SLEEP3 = 4,
    FB_FOUR_LIVE2 = 5,
    FB_LIVE3_SLEEP3 = 6,
    FB_LIVE3_LIVE2 = 7,
    FB_LIVE3_2LIVE2 = 8,
    FB_DOUBLE_LIVE2 = 9,
    FB_TRIPLE_LIVE2 = 10,
    FB_DLIVE2_SLEEP3 = 11,
    FB_SLEEP3_LIVE2 = 12,
    FB_DOUBLE_SLEEP3 = 13,
    FB_PURE_FOUR = 14,
    FB_PURE_LIVE3 = 15
};

struct CellEval {
    uint8_t tier;
    uint16_t order_sc;
    uint16_t fork_sc;
    uint16_t fork_bits;
    uint8_t pat[4];
    uint16_t def_mask[4];
};

// ======================= NNUE ARCHITECTURE (128 -> 64 -> 32 -> 1 + Skip Linear) =======================
static constexpr int NN_IN = 128;  // 64 mover features + 64 opp features
static constexpr int NN_H1 = 64;
static constexpr int NN_H2 = 32;

struct NnueNet {
    bool loaded = false;
    float w1[NN_H1][NN_IN];
    float b1[NN_H1];
    float w2[NN_H2][NN_H1];
    float b2[NN_H2];
    float w3[NN_H2];
    float w_skip[NN_IN];
    float b3 = 0.0f;

    void init_random(uint64_t seed) {
        mt19937_64 rng(seed);
        normal_distribution<float> d1(0.0f, sqrtf(2.0f / NN_IN));
        normal_distribution<float> d2(0.0f, sqrtf(2.0f / NN_H1));
        normal_distribution<float> d3(0.0f, sqrtf(1.0f / NN_H2));
        for (int j = 0; j < NN_H1; ++j) {
            b1[j] = 0.0f;
            for (int i = 0; i < NN_IN; ++i) w1[j][i] = d1(rng);
        }
        for (int k = 0; k < NN_H2; ++k) {
            b2[k] = 0.0f;
            w3[k] = d3(rng);
            for (int j = 0; j < NN_H1; ++j) w2[k][j] = d2(rng);
        }
        for (int i = 0; i < NN_IN; ++i) w_skip[i] = 0.0f;
        b3 = 0.0f;
        loaded = true;
    }

    inline float forward(const float x[NN_IN]) const {
        float h1[NN_H1];
        for (int j = 0; j < NN_H1; ++j) {
            float s = b1[j];
            const float* row = w1[j];
            for (int i = 0; i < NN_IN; ++i) s += row[i] * x[i];
            h1[j] = s > 0.0f ? s : 0.0f;
        }
        float out = b3;
        for (int k = 0; k < NN_H2; ++k) {
            float s = b2[k];
            const float* row = w2[k];
            for (int j = 0; j < NN_H1; ++j) s += row[j] * h1[j];
            float a = s > 0.0f ? s : 0.0f;
            out += w3[k] * a;
        }
        for (int i = 0; i < NN_IN; ++i) out += w_skip[i] * x[i];
        return out;
    }

    bool save(const string& path) const {
        ofstream f(path, ios::binary);
        if (!f) return false;
        uint32_t magic = 0x474D5633u; // "GMV3"
        f.write((const char*)&magic, sizeof(magic));
        f.write((const char*)w1, sizeof(w1));
        f.write((const char*)b1, sizeof(b1));
        f.write((const char*)w2, sizeof(w2));
        f.write((const char*)b2, sizeof(b2));
        f.write((const char*)w3, sizeof(w3));
        f.write((const char*)w_skip, sizeof(w_skip));
        f.write((const char*)&b3, sizeof(b3));
        return (bool)f;
    }

    bool load(const string& path) {
        ifstream f(path, ios::binary);
        if (!f) return false;
        uint32_t magic = 0;
        f.read((char*)&magic, sizeof(magic));
        if (magic != 0x474D5633u) return false;
        f.read((char*)w1, sizeof(w1));
        f.read((char*)b1, sizeof(b1));
        f.read((char*)w2, sizeof(w2));
        f.read((char*)b2, sizeof(b2));
        f.read((char*)w3, sizeof(w3));
        f.read((char*)w_skip, sizeof(w_skip));
        f.read((char*)&b3, sizeof(b3));
        loaded = (bool)f;
        return loaded;
    }
};

static NnueNet g_nnue;

// ======================= BOARD WITH FULL INCREMENTAL FEATURES =======================
struct Board {
    uint8_t b[CELLS]; // 0=empty, 1=Black(0), 2=White(1)
    uint32_t bb[2][4][29];
    LineFeat lfeat[2][4][29];
    int line_feat_sum[2][16];
    int line_eval[2];
    int fork_feat_sum[2][16];
    int fork_eval[2];
    int shared_hotspot;   // empty cells where BOTH sides have >= CT_LIVE2
    int shared_killspot;  // empty cells where BOTH sides have >= CT_LIVE3
    int opp_overlap[2];   // empty cells where s has >= LIVE3 and opp >= LIVE2
    int multi3_dir[2];    // empty cells where s has >= 3 active dirs (>= SLEEP2)
    uint8_t cell_active_dirs[2][CELLS];
    uint8_t near_cnt[CELLS];
    uint8_t adj1[2][CELLS]; // friendly stones within dist 1 (excluding self)
    uint8_t adj2[2][CELLS]; // friendly stones within dist 2 (excluding self)
    CellEval ce[2][CELLS];
    int tier_cnt[2][11];
    int ring_cnt[2][4];
    int shape_pairs[2][4]; // 0:ortho, 1:diag, 2:knight, 3:jump1
    int stone_pos_eval[2];
    uint64_t hash;
    int move_count;

    void clear() {
        memset(b, 0, sizeof(b));
        memset(bb, 0, sizeof(bb));
        memset(lfeat, 0, sizeof(lfeat));
        memset(line_feat_sum, 0, sizeof(line_feat_sum));
        memset(fork_feat_sum, 0, sizeof(fork_feat_sum));
        memset(cell_active_dirs, 0, sizeof(cell_active_dirs));
        memset(near_cnt, 0, sizeof(near_cnt));
        memset(adj1, 0, sizeof(adj1));
        memset(adj2, 0, sizeof(adj2));
        memset(tier_cnt, 0, sizeof(tier_cnt));
        memset(ring_cnt, 0, sizeof(ring_cnt));
        memset(shape_pairs, 0, sizeof(shape_pairs));
        line_eval[0] = line_eval[1] = 0;
        fork_eval[0] = fork_eval[1] = 0;
        shared_hotspot = shared_killspot = 0;
        opp_overlap[0] = opp_overlap[1] = 0;
        multi3_dir[0] = multi3_dir[1] = 0;
        stone_pos_eval[0] = stone_pos_eval[1] = 0;
        hash = 0;
        move_count = 0;
        for (int s = 0; s < 2; ++s) {
            for (int p = 0; p < CELLS; ++p) {
                ce[s][p].tier = CT_NONE;
                ce[s][p].order_sc = 0;
                ce[s][p].fork_sc = 0;
                ce[s][p].fork_bits = 0;
                for (int d = 0; d < 4; ++d) {
                    ce[s][p].pat[d] = PAT_NONE;
                    ce[s][p].def_mask[d] = 0;
                }
                tier_cnt[s][CT_NONE]++;
            }
        }
    }

    inline void remove_empty_cell_contrib(int p) {
        uint8_t t0 = ce[0][p].tier, t1 = ce[1][p].tier;
        if (t0 >= CT_LIVE2 && t1 >= CT_LIVE2) shared_hotspot--;
        if (t0 >= CT_LIVE3 && t1 >= CT_LIVE3) shared_killspot--;
        if (t0 >= CT_LIVE3 && t1 >= CT_LIVE2) opp_overlap[0]--;
        if (t1 >= CT_LIVE3 && t0 >= CT_LIVE2) opp_overlap[1]--;
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]--;
            fork_eval[s] -= ce[s][p].fork_sc;
            uint16_t fb = ce[s][p].fork_bits;
            while (fb) {
                int bit = __builtin_ctz(fb);
                fb &= fb - 1;
                fork_feat_sum[s][bit]--;
            }
            if (cell_active_dirs[s][p] >= 3) multi3_dir[s]--;
        }
    }

    inline void add_empty_cell_contrib(int p) {
        uint8_t t0 = ce[0][p].tier, t1 = ce[1][p].tier;
        if (t0 >= CT_LIVE2 && t1 >= CT_LIVE2) shared_hotspot++;
        if (t0 >= CT_LIVE3 && t1 >= CT_LIVE3) shared_killspot++;
        if (t0 >= CT_LIVE3 && t1 >= CT_LIVE2) opp_overlap[0]++;
        if (t1 >= CT_LIVE3 && t0 >= CT_LIVE2) opp_overlap[1]++;
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]++;
            fork_eval[s] += ce[s][p].fork_sc;
            uint16_t fb = ce[s][p].fork_bits;
            while (fb) {
                int bit = __builtin_ctz(fb);
                fb &= fb - 1;
                fork_feat_sum[s][bit]++;
            }
            if (cell_active_dirs[s][p] >= 3) multi3_dir[s]++;
        }
    }

    inline void recompute_cell(int p) {
        if (b[p] != 0) return;
        remove_empty_cell_contrib(p);

        for (int s = 0; s < 2; ++s) {
            int opp = s ^ 1;
            CellEval& cur = ce[s][p];
            int c_five = 0, c_l4 = 0, c_f = 0, c_l3 = 0, c_s3 = 0, c_l2 = 0, c_s2 = 0;
            int osc = 0;
            for (int d = 0; d < 4; ++d) {
                uint8_t lid = cell_lid[d][p];
                uint8_t pos = cell_pos[d][p];
                uint32_t s11 = (bb[s][d][lid] >> (pos - 5)) & 0x7FFu;
                uint32_t o11 = ((bb[opp][d][lid] | wall_bb[d][lid]) >> (pos - 5)) & 0x7FFu;
                uint32_t s10 = (s11 & 0x1Fu) | ((s11 >> 1) & 0x3E0u);
                uint32_t o10 = (o11 & 0x1Fu) | ((o11 >> 1) & 0x3E0u);
                const PatEntry& pe = pat_table[pow3_s[s10] + pow3_o[o10]];
                cur.pat[d] = pe.pat;
                cur.def_mask[d] = pe.def_mask;
                switch (pe.pat) {
                    case PAT_FIVE:   c_five++; osc += 20000; break;
                    case PAT_LIVE4:  c_l4++;   osc += 8000; break;
                    case PAT_FOUR:   c_f++;    osc += 900; break;
                    case PAT_LIVE3:  c_l3++;   osc += 780 + pe.sub * 80; break;
                    case PAT_SLEEP3: c_s3++;   osc += 230 + pe.sub * 35; break;
                    case PAT_LIVE2:  c_l2++;   osc += 170 + pe.sub * 35; break;
                    case PAT_SLEEP2: c_s2++;   osc += 30 + pe.sub * 8; break;
                    default: break;
                }
            }
            cell_active_dirs[s][p] = (uint8_t)(c_five + c_l4 + c_f + c_l3 + c_s3 + c_l2 + c_s2);

            uint8_t tier = CT_NONE;
            int fsc = 0;
            uint16_t fb = 0;
            if (c_five > 0) {
                tier = CT_FIVE; fb |= (1u << FB_FIVE);
            } else if (c_l4 > 0 || c_f >= 2) {
                tier = CT_WIN1; fb |= (1u << FB_WIN1); osc += 7000; fsc = 1200;
            } else if (c_f >= 1 && c_l3 >= 1) {
                tier = CT_FOUR_THREE; fb |= (1u << FB_FOUR_THREE); osc += 5000; fsc = 950;
            } else if (c_l3 >= 2) {
                tier = CT_DOUBLE_THREE; fb |= (1u << FB_DOUBLE_THREE); osc += 4600; fsc = 880;
            } else if (c_f >= 1) {
                tier = CT_FOUR; fb |= (1u << FB_PURE_FOUR);
                if (c_s3 >= 1) { fb |= (1u << FB_FOUR_SLEEP3); osc += 260; fsc += 180; }
                if (c_l2 >= 1) { fb |= (1u << FB_FOUR_LIVE2); osc += 240; fsc += 170; }
            } else if (c_l3 >= 1) {
                tier = CT_LIVE3; fb |= (1u << FB_PURE_LIVE3);
                if (c_l2 >= 2) { fb |= (1u << FB_LIVE3_2LIVE2); osc += 520; fsc += 420; }
                else if (c_l2 >= 1) { fb |= (1u << FB_LIVE3_LIVE2); osc += 360; fsc += 280; }
                if (c_s3 >= 1) { fb |= (1u << FB_LIVE3_SLEEP3); osc += 300; fsc += 230; }
                fsc += 120;
            } else if (c_l2 >= 2) {
                tier = CT_DOUBLE_LIVE2;
                if (c_l2 >= 3) fb |= (1u << FB_TRIPLE_LIVE2);
                else fb |= (1u << FB_DOUBLE_LIVE2);
                if (c_s3 >= 1) fb |= (1u << FB_DLIVE2_SLEEP3);
                osc += 480 + (c_l2 - 2) * 220 + c_s3 * 150;
                fsc = 280 + (c_l2 - 2) * 160 + c_s3 * 100;
            } else if (c_s3 >= 1) {
                tier = CT_SLEEP3;
                if (c_s3 >= 2) { fb |= (1u << FB_DOUBLE_SLEEP3); osc += 200; fsc += 130; }
                if (c_l2 >= 1) { fb |= (1u << FB_SLEEP3_LIVE2); osc += 220; fsc += 150; }
            } else if (c_l2 >= 1) {
                tier = CT_LIVE2;
            } else if (c_s2 >= 1) {
                tier = CT_SLEEP2;
            }

            if (osc > 0) osc += center_bonus[p];
            if (osc > 65000) osc = 65000;
            cur.tier = tier;
            cur.order_sc = (uint16_t)osc;
            cur.fork_sc = (uint16_t)fsc;
            cur.fork_bits = fb;
        }

        add_empty_cell_contrib(p);
    }

    inline void update_lines_at(int p) {
        for (int d = 0; d < 4; ++d) {
            uint8_t lid = cell_lid[d][p];
            int len = line_len[d][lid];
            if (len < 5) continue;
            bool is_diag = (d >= 2);
            uint32_t b0 = bb[0][d][lid];
            uint32_t b1 = bb[1][d][lid];
            LineFeat nf0, nf1;
            extract_line_feat(b0, b1, len, is_diag, nf0);
            extract_line_feat(b1, b0, len, is_diag, nf1);

            const LineFeat& of0 = lfeat[0][d][lid];
            const LineFeat& of1 = lfeat[1][d][lid];
            for (int k = 0; k < 16; ++k) {
                line_feat_sum[0][k] += (int)nf0.c[k] - (int)of0.c[k];
                line_feat_sum[1][k] += (int)nf1.c[k] - (int)of1.c[k];
            }
            line_eval[0] += (int)nf0.hce - (int)of0.hce;
            line_eval[1] += (int)nf1.hce - (int)of1.hce;
            lfeat[0][d][lid] = nf0;
            lfeat[1][d][lid] = nf1;
        }
    }

    inline void update_neighborhood(int p) {
        int r = p / N, c = p % N;
        for (int d = 0; d < 4; ++d) {
            int dr = DR[d], dc = DC[d];
            for (int k = -5; k <= 5; ++k) {
                if (k == 0) continue;
                int nr = r + k * dr, nc = c + k * dc;
                if ((unsigned)nr < N && (unsigned)nc < N) {
                    int np = nr * N + nc;
                    if (b[np] == 0) recompute_cell(np);
                }
            }
        }
    }

    void make_move(int p, int side) {
        remove_empty_cell_contrib(p);
        b[p] = (uint8_t)(side + 1);
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] |= (1u << cell_pos[d][p]);
        ring_cnt[side][cell_ring[p]]++;
        stone_pos_eval[side] += center_bonus[p];
        hash ^= zob_key[side][p];
        move_count++;

        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        uint8_t self_code = (uint8_t)(side + 1);
        for (int nr = r0; nr <= r1; ++nr) {
            int dr = abs(nr - r);
            for (int nc = c0; nc <= c1; ++nc) {
                int np = nr * N + nc;
                near_cnt[np]++;
                if (np == p) continue;
                int dc = abs(nc - c);
                int md = max(dr, dc);
                adj2[side][np]++;
                if (md == 1) adj1[side][np]++;
                if (b[np] == self_code) {
                    if (dr + dc == 1) shape_pairs[side][0]++;         // ortho adj
                    else if (dr == 1 && dc == 1) shape_pairs[side][1]++; // diag adj
                    else if (dr + dc == 3) shape_pairs[side][2]++;    // knight
                    else shape_pairs[side][3]++;                      // jump-1
                }
            }
        }
        update_lines_at(p);
        update_neighborhood(p);
    }

    void unmake_move(int p, int side) {
        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        uint8_t self_code = (uint8_t)(side + 1);
        for (int nr = r0; nr <= r1; ++nr) {
            int dr = abs(nr - r);
            for (int nc = c0; nc <= c1; ++nc) {
                int np = nr * N + nc;
                near_cnt[np]--;
                if (np == p) continue;
                int dc = abs(nc - c);
                int md = max(dr, dc);
                adj2[side][np]--;
                if (md == 1) adj1[side][np]--;
                if (b[np] == self_code) {
                    if (dr + dc == 1) shape_pairs[side][0]--;
                    else if (dr == 1 && dc == 1) shape_pairs[side][1]--;
                    else if (dr + dc == 3) shape_pairs[side][2]--;
                    else shape_pairs[side][3]--;
                }
            }
        }

        b[p] = 0;
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] &= ~(1u << cell_pos[d][p]);
        ring_cnt[side][cell_ring[p]]--;
        stone_pos_eval[side] -= center_bonus[p];
        hash ^= zob_key[side][p];
        move_count--;

        add_empty_cell_contrib(p);
        update_lines_at(p);
        recompute_cell(p);
        update_neighborhood(p);
    }

    // Build the 128-dim mover-relative NNUE feature vector!
    void extract_nnue_features(int side, float x[NN_IN]) const {
        int opp = side ^ 1;
        int sides[2] = {side, opp};

        // Spatial density & contact histograms across occupied stones (fast scan of stones)
        int iso[2] = {0}, loose[2] = {0}, conn1[2] = {0}, hub2[2] = {0}, core3[2] = {0};
        int d4[2] = {0}, d6[2] = {0}, d8[2] = {0};
        int atk_contact[2] = {0}, cramped[2] = {0}, free_st[2] = {0};
        int sum_adj2[2] = {0}, st_cnt[2] = {0};

        for (int p = 0; p < CELLS; ++p) {
            uint8_t v = b[p];
            if (v == 0) continue;
            int s = v - 1;
            int o = s ^ 1;
            st_cnt[s]++;
            int a1 = adj1[s][p];
            int a2 = adj2[s][p];
            int oa1 = adj1[o][p];
            sum_adj2[s] += a2;
            if (a2 == 0) iso[s]++;
            else if (a1 == 0) loose[s]++;
            else if (a1 == 1) conn1[s]++;
            else if (a1 == 2) hub2[s]++;
            else core3[s]++;
            if (a2 >= 4) d4[s]++;
            if (a2 >= 6) d6[s]++;
            if (a2 >= 8) d8[s]++;
            if (oa1 >= 2) atk_contact[s]++;
            if (oa1 >= 4) cramped[s]++;
            if (a1 + oa1 <= 2) free_st[s]++;
        }

        auto sc = [](int v, float div) -> float {
            return log1pf((float)max(0, v)) / div;
        };

        for (int si = 0; si < 2; ++si) {
            int s = sides[si];
            int o = s ^ 1;
            float* f = x + si * 64;

            // 0..15: Exact 72-line structural features
            for (int k = 0; k < 16; ++k) {
                f[k] = sc(line_feat_sum[s][k], 2.0f);
            }
            // 16..31: Exact multi-direction fork features
            for (int k = 0; k < 16; ++k) {
                f[16 + k] = sc(fork_feat_sum[s][k], 2.0f);
            }
            // 32..35: Contested hotspots & multi-dir cells
            f[32] = sc(shared_hotspot, 2.5f);
            f[33] = sc(shared_killspot, 1.5f);
            f[34] = sc(opp_overlap[s], 2.0f);
            f[35] = sc(multi3_dir[s], 2.5f);

            // 36..55: Spatial Cluster Cohesion, Density & Shape Geometry!
            f[36] = sc(iso[s], 2.0f);
            f[37] = sc(loose[s], 2.5f);
            f[38] = sc(conn1[s], 2.5f);
            f[39] = sc(hub2[s], 2.5f);
            f[40] = sc(core3[s], 2.0f);
            f[41] = sc(d4[s], 2.5f);
            f[42] = sc(d6[s], 2.0f);
            f[43] = sc(d8[s], 1.5f);
            f[44] = sc(shape_pairs[s][0], 2.5f);
            f[45] = sc(shape_pairs[s][1], 2.5f);
            f[46] = sc(shape_pairs[s][2], 2.5f);
            f[47] = sc(shape_pairs[s][3], 2.5f);
            f[48] = sc(ring_cnt[s][0], 2.5f);
            f[49] = sc(ring_cnt[s][1], 2.5f);
            f[50] = sc(ring_cnt[s][2], 2.5f);
            f[51] = sc(ring_cnt[s][3], 2.0f);
            f[52] = sc(atk_contact[s], 2.5f);
            f[53] = sc(free_st[s], 2.5f);
            f[54] = sc(cramped[s], 2.0f);
            f[55] = st_cnt[s] > 0 ? min(3.0f, (float)sum_adj2[s] / (float)(st_cnt[s] * 3)) : 0.0f;

            // 56..63: Game phase & tactical state indicators
            f[56] = min(2.0f, (float)move_count / 30.0f);
            f[57] = (move_count <= 10) ? 1.0f : 0.0f;
            f[58] = (move_count > 10 && move_count <= 30) ? 1.0f : 0.0f;
            f[59] = (move_count > 30) ? 1.0f : 0.0f;
            int s_l3 = line_feat_sum[s][2] + line_feat_sum[s][3];
            int s_s3 = line_feat_sum[s][4] + line_feat_sum[s][5];
            int s_l2 = line_feat_sum[s][6] + line_feat_sum[s][7] + line_feat_sum[s][8];
            f[60] = (s_l3 > 0 && s_s3 >= 1) ? 1.0f : 0.0f;
            f[61] = (s_l2 >= 3) ? 1.0f : 0.0f;
            f[62] = (d6[o] >= 2 && s_l3 == 0) ? 1.0f : 0.0f; // Enemy dense fortress alert!
            f[63] = (s == 0) ? 1.0f : 0.0f; // Black parity flag
        }
    }

    // Improved baseline HCE (used for Gen-0 bootstrap before NNUE weights exist)
    int evaluate_hce(int side) const {
        int opp = side ^ 1;
        int s_tot = line_eval[side] + (fork_eval[side] * 75) / 100 + stone_pos_eval[side]
                  + shape_pairs[side][1] * 48 + shape_pairs[side][0] * 36 + shape_pairs[side][2] * 24
                  + tier_cnt[side][CT_FOUR_THREE] * 1500 + tier_cnt[side][CT_DOUBLE_THREE] * 1350
                  + tier_cnt[side][CT_LIVE3] * 190 + tier_cnt[side][CT_DOUBLE_LIVE2] * 180;
        int o_tot = line_eval[opp] + (fork_eval[opp] * 55) / 100 + stone_pos_eval[opp]
                  + shape_pairs[opp][1] * 44 + shape_pairs[opp][0] * 34 + shape_pairs[opp][2] * 22
                  + tier_cnt[opp][CT_WIN1] * 950 + tier_cnt[opp][CT_FOUR_THREE] * 600
                  + tier_cnt[opp][CT_DOUBLE_THREE] * 520 + tier_cnt[opp][CT_LIVE3] * 100
                  + tier_cnt[opp][CT_DOUBLE_LIVE2] * 95;
        // Penalize opponent dense clusters & reward own cohesion!
        int s_d = 0, o_d = 0;
        for (int p = 0; p < CELLS; ++p) {
            if (b[p] == 0) continue;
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
                    int bit = __builtin_ctz(m);
                    m &= m - 1;
                    int k = bit - 5;
                    int np = (r + k * DR[d]) * N + (c + k * DC[d]);
                    bool dup = false;
                    for (int i = 0; i < cnt; ++i) if (out[i] == np) { dup = true; break; }
                    if (!dup) out[cnt++] = np;
                }
            }
        }
    }

    void get_urgent_live3_blocks(int opp, uint8_t mark[CELLS]) const {
        for (int p = 0; p < CELLS; ++p) {
            if (b[p] == 0 && ce[opp][p].tier == CT_WIN1) {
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

// ======================= VCF SOLVER =======================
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
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_FIVE) { win_move = p; return 1; }
        }
        if (depth <= 0) return 0;
        if (bd.tier_cnt[def][CT_FIVE] > 0) {
            if (bd.tier_cnt[def][CT_FIVE] >= 2) return 0;
            int must = -1;
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[def][p].tier == CT_FIVE) { must = p; break; }
            uint8_t t = bd.ce[att][must].tier;
            if (t == CT_WIN1) { win_move = must; return 1; }
            if (t == CT_FOUR || t == CT_FOUR_THREE) {
                int dsq = bd.get_four_def(must, att);
                bd.make_move(must, att);
                int res = 0;
                if (dsq >= 0 && bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                    bd.make_move(dsq, def);
                    int dm = -1;
                    res = search(bd, att, depth - 1, dm);
                    bd.unmake_move(dsq, def);
                }
                bd.unmake_move(must, att);
                if (res) { win_move = must; return 1; }
            }
            return 0;
        }
        if (bd.tier_cnt[att][CT_WIN1] > 0) {
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_WIN1) { win_move = p; return 1; }
        }
        uint64_t h = bd.hash ^ (att ? zob_side : 0ULL);
        VcfTTEntry& te = tt[h & MASK];
        if (te.key == h && te.depth >= depth) {
            if (te.result == 1) { win_move = te.move; return 1; }
            if (te.result == 2) return 0;
        }
        int moves[64], nm = 0;
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_FOUR_THREE) moves[nm++] = p;
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_FOUR) moves[nm++] = p;
        for (int i = 0; i < nm; ++i) {
            int m = moves[i];
            int dsq = bd.get_four_def(m, att);
            if (dsq < 0) continue;
            bd.make_move(m, att);
            int res = 0;
            if (bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                bd.make_move(dsq, def);
                int dm = -1;
                res = search(bd, att, depth - 1, dm);
                bd.unmake_move(dsq, def);
            }
            bd.unmake_move(m, att);
            if (timed_out) return 0;
            if (res) { te = {h, (uint8_t)depth, 1, (uint8_t)m}; win_move = m; return 1; }
        }
        if (!timed_out) te = {h, (uint8_t)depth, 2, 0};
        return 0;
    }

    int quick_vcf(Board& bd, int att, int depth) {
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
                    res = quick_vcf(bd, att, depth - 1);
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
                res = quick_vcf(bd, att, depth - 1);
                bd.unmake_move(dsq, def);
            }
            bd.unmake_move(p, att);
            if (res) return 1;
        }
        return 0;
    }
};

// ======================= DF-PN VCT SOLVER (100% SOUND) =======================
static constexpr uint32_t PN_INF = 100000000u;

struct DfpnEntry {
    uint64_t key;
    uint32_t pn;
    uint32_t dn;
    uint8_t best_move;
    uint8_t pad;
};

struct DfpnSolver {
    vector<DfpnEntry> tt;
    size_t mask;
    VcfSolver vcf;
    chrono::steady_clock::time_point deadline;
    bool timed_out = false;
    uint64_t nodes = 0;

    static uint64_t depth_salt[64];
    static void init_salts() {
        static bool done = false;
        if (done) return;
        uint64_t s = 0xfeedfacecafebeefULL;
        for (int i = 0; i < 64; ++i) depth_salt[i] = splitmix64(s);
        done = true;
    }

    explicit DfpnSolver(size_t pow2_entries = 19) {
        size_t sz = (size_t)1 << pow2_entries;
        tt.assign(sz, {0, 1, 1, 255, 0});
        mask = sz - 1;
    }

    void clear_tt() { memset(tt.data(), 0, tt.size() * sizeof(DfpnEntry)); }

    inline bool check_stop() {
        if ((++nodes & 1023u) == 0)
            if (chrono::steady_clock::now() >= deadline) timed_out = true;
        return timed_out;
    }

    inline void tt_lookup(uint64_t h, uint32_t& pn, uint32_t& dn, uint8_t& bm) const {
        const DfpnEntry& e = tt[h & mask];
        if (e.key == h) { pn = e.pn; dn = e.dn; bm = e.best_move; }
        else { pn = 1; dn = 1; bm = 255; }
    }

    inline void tt_store(uint64_t h, uint32_t pn, uint32_t dn, uint8_t bm) {
        DfpnEntry& e = tt[h & mask];
        e.key = h; e.pn = pn; e.dn = dn; e.best_move = bm;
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
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_FIVE) {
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
            int must = -1;
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[def][p].tier == CT_FIVE) { must = p; break; }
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
                    mid_and(bd, att, rem - 1, CT_LIVE3, -1, l3defs, nl3, th_pn, th_dn, npn, ndn);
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
                for (int p = 0; p < CELLS; ++p)
                    if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_WIN1) {
                        out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)p;
                        tt_store(h, 0, PN_INF, out_bm);
                        return;
                    }
            }
            if (bd.tier_cnt[att][CT_FOUR] + bd.tier_cnt[att][CT_FOUR_THREE] > 0) {
                vcf.deadline = deadline;
                vcf.timed_out = false;
                int wm = -1;
                if (vcf.search(bd, att, min(rem + 6, 20), wm)) {
                    out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)wm;
                    tt_store(h, 0, PN_INF, out_bm);
                    return;
                }
                if (vcf.timed_out) { timed_out = true; return; }
            }
            if (rem <= 1) { out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return; }

            for (int p = 0; p < CELLS; ++p) {
                if (bd.b[p] != 0) continue;
                uint8_t t = bd.ce[att][p].tier;
                if (t >= CT_LIVE3) {
                    int dsq = (t == CT_FOUR || t == CT_FOUR_THREE) ? bd.get_four_def(p, att) : -1;
                    int k = t * 10000 + bd.ce[att][p].order_sc + bd.ce[def][p].order_sc / 2;
                    cands[nc++] = {p, t, dsq, k};
                }
            }
            if (nc == 0) { out_pn = PN_INF; out_dn = 0; out_bm = 255; tt_store(h, PN_INF, 0, 255); return; }
            sort(cands, cands + nc, [](const MoveInfo& a, const MoveInfo& b) { return a.key > b.key; });
        }

        uint32_t c_pn[80], c_dn[80];
        for (int i = 0; i < nc; ++i) {
            int m = cands[i].m;
            uint64_t ch = (bd.hash ^ zob_key[att][m]) ^ (def ? zob_side : 0ULL) ^ depth_salt[(rem - 1) & 63];
            uint8_t dm;
            tt_lookup(ch, c_pn[i], c_dn[i], dm);
            if (c_pn[i] == 1 && c_dn[i] == 1 && tt[ch & mask].key != ch && cands[i].tier == CT_LIVE3) c_pn[i] = 2;
        }

        while (!timed_out) {
            uint32_t min_pn = PN_INF, second_pn = PN_INF, sum_dn = 0;
            int best_i = 0;
            for (int i = 0; i < nc; ++i) {
                sum_dn = add_sat(sum_dn, c_dn[i]);
                if (c_pn[i] < min_pn) { second_pn = min_pn; min_pn = c_pn[i]; best_i = i; }
                else if (c_pn[i] < second_pn) { second_pn = c_pn[i]; }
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
            int l3defs[16], nl3 = 0;
            if (t == CT_LIVE3 || t == CT_DOUBLE_THREE) bd.get_live3_defs(m, att, l3defs, nl3);

            bd.make_move(m, att);
            uint32_t npn = 1, ndn = 1;
            mid_and(bd, att, rem - 1, t, dsq, l3defs, nl3, child_th_pn, child_th_dn, npn, ndn);
            bd.unmake_move(m, att);
            if (timed_out) return;
            c_pn[best_i] = npn; c_dn[best_i] = ndn;
        }
    }

    void mid_and(Board& bd, int att, int rem, uint8_t att_tier, int four_dsq,
                 const int* l3defs, int nl3, uint32_t th_pn, uint32_t th_dn,
                 uint32_t& out_pn, uint32_t& out_dn) {
        if (check_stop()) { out_pn = 1; out_dn = 1; return; }
        int def = att ^ 1;
        uint64_t h = bd.hash ^ (def ? zob_side : 0ULL) ^ depth_salt[rem & 63];

        if (att_tier == CT_FOUR || att_tier == CT_FOUR_THREE) {
            if (four_dsq < 0 || bd.b[four_dsq] != 0 || bd.ce[def][four_dsq].tier == CT_FIVE) {
                out_pn = PN_INF; out_dn = 0; tt_store(h, PN_INF, 0, 255); return;
            }
            bd.make_move(four_dsq, def);
            uint8_t bm = 255;
            mid_or(bd, att, rem, th_pn, th_dn, out_pn, out_dn, bm);
            bd.unmake_move(four_dsq, def);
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
        for (int q = 0; q < CELLS; ++q) {
            if (bd.b[q] == 0 && (bd.ce[def][q].tier == CT_FOUR || bd.ce[def][q].tier == CT_FOUR_THREE)) {
                seen[q] = 1; dmoves[nd++] = q;
            }
        }
        int reg_start = nd;
        for (int i = 0; i < nl3; ++i) {
            int q = l3defs[i];
            if (bd.b[q] == 0 && !seen[q]) { seen[q] = 1; dmoves[nd++] = q; }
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
                else if (c_dn[i] < second_dn) { second_dn = c_dn[i]; }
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
            bd.make_move(q, def);
            uint32_t npn = 1, ndn = 1;
            uint8_t bm = 255;
            mid_or(bd, att, rem, child_th_pn, child_th_dn, npn, ndn, bm);
            bd.unmake_move(q, def);
            if (timed_out) return;
            c_pn[best_i] = npn; c_dn[best_i] = ndn;
        }
    }

    int solve(Board& bd, int att, int max_depth, int ms_limit, int& win_move) {
        init_salts();
        clear_tt();
        deadline = chrono::steady_clock::now() + chrono::milliseconds(ms_limit);
        timed_out = false;
        nodes = 0;
        uint32_t pn = 1, dn = 1;
        uint8_t bm = 255;
        mid_or(bd, att, max_depth, PN_INF, PN_INF, pn, dn, bm);
        if (pn == 0 && bm < CELLS) { win_move = bm; return 1; }
        if (dn == 0 && !timed_out) return -1;
        return 0;
    }
};

uint64_t DfpnSolver::depth_salt[64];

// ======================= SHARED TT & SEARCH =======================
static constexpr int INF = 10000000;
static constexpr int WIN_SCORE = 1000000;

struct SharedTTEntry {
    atomic<uint64_t> key_xor;
    atomic<uint64_t> data;
};

static constexpr size_t AB_TT_SIZE = 1u << 23; // 128 MB shared TT
static constexpr size_t AB_TT_MASK = AB_TT_SIZE - 1;
static unique_ptr<SharedTTEntry[]> ab_tt;

static inline uint64_t pack_tt(int32_t score, int8_t depth, uint8_t flag, uint8_t best_move) {
    return (uint64_t)(uint32_t)score | ((uint64_t)(uint8_t)depth << 32) |
           ((uint64_t)flag << 40) | ((uint64_t)best_move << 48);
}

static inline void unpack_tt(uint64_t val, int32_t& score, int8_t& depth, uint8_t& flag, uint8_t& best_move) {
    score = (int32_t)(uint32_t)(val & 0xFFFFFFFFULL);
    depth = (int8_t)(uint8_t)((val >> 32) & 0xFFu);
    flag = (uint8_t)((val >> 40) & 0xFFu);
    best_move = (uint8_t)((val >> 48) & 0xFFu);
}

static inline bool tt_probe(const SharedTTEntry* tbl, size_t mask, uint64_t h,
                            int32_t& score, int8_t& depth, uint8_t& flag, uint8_t& best_move) {
    const SharedTTEntry& e = tbl[h & mask];
    uint64_t d = e.data.load(memory_order_relaxed);
    uint64_t k = e.key_xor.load(memory_order_relaxed);
    if ((k ^ d) == h) { unpack_tt(d, score, depth, flag, best_move); return true; }
    return false;
}

static inline void tt_save(SharedTTEntry* tbl, size_t mask, uint64_t h,
                           int32_t score, int8_t depth, uint8_t flag, uint8_t best_move) {
    SharedTTEntry& e = tbl[h & mask];
    uint64_t od = e.data.load(memory_order_relaxed);
    uint64_t ok = e.key_xor.load(memory_order_relaxed);
    if ((ok ^ od) == h) {
        int32_t os; int8_t odep; uint8_t of, ob;
        unpack_tt(od, os, odep, of, ob);
        if (odep > depth && flag != 0) return;
    }
    uint64_t nd = pack_tt(score, depth, flag, best_move);
    e.data.store(nd, memory_order_relaxed);
    e.key_xor.store(h ^ nd, memory_order_relaxed);
}

static inline int evaluate_pos(const Board& bd, int side, const NnueNet* net) {
    int opp = side ^ 1;
    if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - 1;
    if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - 2);
    if (bd.tier_cnt[side][CT_WIN1] > 0 && bd.tier_cnt[opp][CT_FIVE] == 0) return WIN_SCORE - 3;

    if (net && net->loaded) {
        float x[NN_IN];
        bd.extract_nnue_features(side, x);
        float logit = net->forward(x);
        // Scale logit (~[-6..+6]) to centipawn range [-6000..+6000]
        int sc = (int)lroundf(logit * 1000.0f);
        return max(-50000, min(50000, sc));
    }
    return bd.evaluate_hce(side);
}

static atomic<bool> global_stop(false);
static atomic<uint64_t> global_nodes(0);

struct Worker {
    int tid;
    Board bd;
    VcfSolver vcf;
    const NnueNet* net;
    SharedTTEntry* tt_ptr;
    size_t tt_mask;
    atomic<bool>* stop_flag;
    int killer[64][2];
    int history[2][CELLS];
    uint64_t local_nodes = 0;
    bool track_global = true;

    Worker(int id, const Board& init_bd, const NnueNet* n,
           SharedTTEntry* tt, size_t mask, atomic<bool>* stop_f, bool tg = true)
        : tid(id), bd(init_bd), net(n), tt_ptr(tt), tt_mask(mask), stop_flag(stop_f), track_global(tg) {
        memset(killer, -1, sizeof(killer));
        memset(history, 0, sizeof(history));
    }

    inline bool check_stop() {
        if ((++local_nodes & 4095u) == 0) {
            if (track_global) global_nodes.fetch_add(4096, memory_order_relaxed);
            if (stop_flag && stop_flag->load(memory_order_relaxed)) return true;
        }
        return stop_flag && stop_flag->load(memory_order_relaxed);
    }

    int gen_moves(int side, int ply, int tt_move, int* moves, int max_moves, bool& forced_def) {
        int opp = side ^ 1;
        forced_def = false;
        if (bd.tier_cnt[side][CT_FIVE] > 0) {
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) { moves[0] = p; return 1; }
        }
        if (bd.tier_cnt[opp][CT_FIVE] > 0) {
            forced_def = true;
            int n = 0;
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[opp][p].tier == CT_FIVE) moves[n++] = p;
            return n;
        }
        if (bd.tier_cnt[side][CT_WIN1] > 0) {
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_WIN1) { moves[0] = p; return 1; }
        }

        struct Scored { int p; int sc; };
        Scored list[CELLS];
        int n = 0;

        if (bd.tier_cnt[opp][CT_WIN1] > 0) {
            forced_def = true;
            uint8_t mark[CELLS] = {0};
            bd.get_urgent_live3_blocks(opp, mark);
            for (int p = 0; p < CELLS; ++p) {
                if (bd.b[p] != 0) continue;
                uint8_t st = bd.ce[side][p].tier;
                if (mark[p] || st == CT_FOUR || st == CT_FOUR_THREE) {
                    int sc = (p == tt_move ? 10000000 : 0)
                           + (bd.ce[opp][p].tier == CT_WIN1 ? 500000 : 0)
                           + (st >= CT_FOUR ? 450000 : 0)
                           + bd.ce[side][p].order_sc * 2 + bd.ce[opp][p].order_sc * 3;
                    list[n++] = {p, sc};
                }
            }
            if (n > 0) {
                sort(list, list + n, [](const Scored& a, const Scored& b) { return a.sc > b.sc; });
                int lim = min(n, max_moves);
                for (int i = 0; i < lim; ++i) moves[i] = list[i].p;
                return lim;
            }
        }

        for (int p = 0; p < CELLS; ++p) {
            if (bd.b[p] != 0 || bd.near_cnt[p] == 0) continue;
            // Cohesion bonus in move ordering so active connected moves are searched FIRST!
            int coh = bd.adj1[side][p] * 45 + bd.adj2[side][p] * 14 + bd.adj1[opp][p] * 25;
            int sc = (bd.ce[side][p].order_sc * 13) / 10 + bd.ce[opp][p].order_sc + coh;
            if (p == tt_move) sc += 10000000;
            else if (ply < 64 && (p == killer[ply][0] || p == killer[ply][1])) sc += 80000;
            sc += history[side][p] / 8;
            if (tid > 0 && p != tt_move && bd.ce[side][p].tier < CT_LIVE3 && bd.ce[opp][p].tier < CT_LIVE3) {
                sc += (int)(((uint32_t)(p * 2654435761u ^ (tid * 97u))) & 63u) - 32;
            }
            list[n++] = {p, sc};
        }
        if (n == 0) { moves[0] = 7 * N + 7; return 1; }
        int lim = min(n, max_moves);
        partial_sort(list, list + lim, list + n, [](const Scored& a, const Scored& b) { return a.sc > b.sc; });
        for (int i = 0; i < lim; ++i) moves[i] = list[i].p;
        return lim;
    }

    int qsearch(int side, int alpha, int beta, int ply, int qply) {
        if (check_stop()) return 0;
        int opp = side ^ 1;
        if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - ply;
        if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - ply - 1);

        if (bd.tier_cnt[opp][CT_FIVE] == 1 && qply < 6) {
            int must = -1;
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[opp][p].tier == CT_FIVE) { must = p; break; }
            bd.make_move(must, side);
            int val = -qsearch(opp, -beta, -alpha, ply + 1, qply + 1);
            bd.unmake_move(must, side);
            return val;
        }
        if (bd.tier_cnt[side][CT_WIN1] > 0) return WIN_SCORE - ply - 2;

        if (bd.tier_cnt[opp][CT_WIN1] > 0 && qply < 4) {
            bool dummy = false;
            int moves[16];
            int n = gen_moves(side, ply, -1, moves, 10, dummy);
            int best = -INF;
            for (int i = 0; i < n; ++i) {
                bd.make_move(moves[i], side);
                int val = -qsearch(opp, -beta, -alpha, ply + 1, qply + 1);
                bd.unmake_move(moves[i], side);
                if (stop_flag && stop_flag->load(memory_order_relaxed)) return 0;
                if (val > best) best = val;
                if (val > alpha) { alpha = val; if (alpha >= beta) return alpha; }
            }
            return best;
        }

        if (qply == 0 && (bd.tier_cnt[side][CT_FOUR] + bd.tier_cnt[side][CT_FOUR_THREE] > 0)) {
            if (vcf.quick_vcf(bd, side, 2)) return WIN_SCORE - ply - 4;
        }
        return evaluate_pos(bd, side, net);
    }

    int pvs(int side, int depth, int alpha, int beta, int ply) {
        if (check_stop()) return 0;
        int opp = side ^ 1;
        if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - ply;
        if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - ply - 1);
        if (bd.move_count >= CELLS) return 0;
        if (depth <= 0) return qsearch(side, alpha, beta, ply, 0);

        uint64_t h = bd.hash ^ (side ? zob_side : 0ULL);
        int tt_move = -1;
        if (tt_ptr) {
            int32_t ts; int8_t td; uint8_t tf, tbm;
            if (tt_probe(tt_ptr, tt_mask, h, ts, td, tf, tbm)) {
                tt_move = tbm;
                if (td >= depth && ply > 0) {
                    int val = ts;
                    if (val > WIN_SCORE - 500) val -= ply;
                    else if (val < -(WIN_SCORE - 500)) val += ply;
                    if (tf == 0) return val;
                    if (tf == 1 && val >= beta) return val;
                    if (tf == 2 && val <= alpha) return val;
                }
            }
        }

        bool forced_def = false;
        int max_w = (ply == 0 ? 32 : (depth >= 7 ? 18 : (depth >= 4 ? 14 : 10)));
        int moves[40];
        int n = gen_moves(side, ply, tt_move, moves, max_w, forced_def);

        int orig_alpha = alpha;
        int best_val = -INF;
        int best_m = moves[0];

        for (int i = 0; i < n; ++i) {
            int m = moves[i];
            uint8_t st = bd.ce[side][m].tier;
            bool is_forcing = (st >= CT_FOUR || forced_def);
            int ext = (forced_def && n <= 2 && ply < 24) ? 1 : 0;

            bd.make_move(m, side);
            int val;
            if (i == 0) {
                val = -pvs(opp, depth - 1 + ext, -beta, -alpha, ply + 1);
            } else {
                int red = (i >= 4 && depth >= 3 && !is_forcing && ext == 0) ? (1 + (i >= 10 && depth >= 6 ? 1 : 0)) : 0;
                val = -pvs(opp, depth - 1 - red, -alpha - 1, -alpha, ply + 1);
                if (val > alpha && !(stop_flag && stop_flag->load(memory_order_relaxed))) {
                    if (red > 0) val = -pvs(opp, depth - 1, -alpha - 1, -alpha, ply + 1);
                    if (val > alpha && val < beta && !(stop_flag && stop_flag->load(memory_order_relaxed))) {
                        val = -pvs(opp, depth - 1 + ext, -beta, -alpha, ply + 1);
                    }
                }
            }
            bd.unmake_move(m, side);

            if (stop_flag && stop_flag->load(memory_order_relaxed)) return 0;
            if (val > best_val) {
                best_val = val; best_m = m;
                if (val > alpha) {
                    alpha = val;
                    if (alpha >= beta) {
                        if (ply < 64 && m != killer[ply][0]) {
                            killer[ply][1] = killer[ply][0];
                            killer[ply][0] = m;
                        }
                        history[side][m] += depth * depth;
                        break;
                    }
                }
            }
        }

        if (tt_ptr) {
            int store_val = best_val;
            if (store_val > WIN_SCORE - 500) store_val += ply;
            else if (store_val < -(WIN_SCORE - 500)) store_val -= ply;
            uint8_t flag = (best_val <= orig_alpha) ? 2 : ((best_val >= beta) ? 1 : 0);
            tt_save(tt_ptr, tt_mask, h, store_val, (int8_t)depth, flag, (uint8_t)best_m);
        }
        return best_val;
    }
};

// Extract PV from TT
static vector<int> extract_pv(Board bd, int side, int first_move, int max_len = 10) {
    vector<int> pv;
    if (first_move < 0 || first_move >= CELLS || bd.b[first_move] != 0) return pv;
    pv.push_back(first_move);
    bd.make_move(first_move, side);
    side ^= 1;
    for (int i = 1; i < max_len; ++i) {
        uint64_t h = bd.hash ^ (side ? zob_side : 0ULL);
        int32_t ts; int8_t td; uint8_t tf, tbm;
        if (!tt_probe(ab_tt.get(), AB_TT_MASK, h, ts, td, tf, tbm)) break;
        if (tbm >= CELLS || bd.b[tbm] != 0) break;
        pv.push_back(tbm);
        bd.make_move(tbm, side);
        side ^= 1;
    }
    return pv;
}

// ======================= SELF-PLAY DATA FORMAT & GENERATOR =======================
struct Sample {
    float x[NN_IN];
    float target; // blended outcome & search probability in [0, 1]
    float weight; // sample importance weight
};

static inline float sigmoidf(float z) {
    if (z > 15.0f) return 1.0f;
    if (z < -15.0f) return 0.0f;
    return 1.0f / (1.0f + expf(-z));
}

// Single-threaded fast search for self-play / benchmark
static int fast_search_move(Board& bd, int side, int depth, const NnueNet* net,
                            SharedTTEntry* ltt, size_t lmask,
                            mt19937_64* rng, float temp, int& out_score) {
    int opp = side ^ 1;
    if (bd.tier_cnt[side][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) { out_score = WIN_SCORE; return p; }
    }
    if (bd.tier_cnt[opp][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[opp][p].tier == CT_FIVE) { out_score = 0; return p; }
    }
    if (bd.tier_cnt[side][CT_WIN1] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_WIN1) { out_score = WIN_SCORE - 2; return p; }
    }

    // Quick VCF check
    VcfSolver vcf;
    vcf.deadline = chrono::steady_clock::now() + chrono::milliseconds(12);
    int wm = -1;
    if (vcf.search(bd, side, 12, wm)) { out_score = WIN_SCORE - 10; return wm; }

    Worker w(0, bd, net, ltt, lmask, nullptr, false);
    bool fdef = false;
    int moves[32];
    int n = w.gen_moves(side, 0, -1, moves, 16, fdef);
    if (n == 1) { out_score = 0; return moves[0]; }

    int scores[32];
    int best_m = moves[0], best_v = -INF;
    int alpha = -INF, beta = INF;
    // Full window for top 5 when temperature > 0 so softmax picks genuine good alternatives
    int full_k = (rng && temp > 0.01f) ? min(n, 5) : 1;
    for (int i = 0; i < n; ++i) {
        int m = moves[i];
        w.bd.make_move(m, side);
        int val;
        if (i < full_k) {
            val = -w.pvs(opp, depth - 1, -INF, INF, 1);
        } else {
            val = -w.pvs(opp, depth - 1, -alpha - 1, -alpha, 1);
            if (val > alpha) val = -w.pvs(opp, depth - 1, -beta, -alpha, 1);
        }
        w.bd.unmake_move(m, side);
        scores[i] = val;
        if (val > best_v) { best_v = val; best_m = m; }
        if (val > alpha) alpha = val;
    }

    if (rng && temp > 0.01f && best_v < WIN_SCORE - 500 && best_v > -(WIN_SCORE - 500)) {
        // Softmax over moves within 350 cp of best
        double probs[32], sum = 0.0;
        for (int i = 0; i < n; ++i) {
            if (scores[i] >= best_v - 350) {
                probs[i] = exp((double)(scores[i] - best_v) / (double)temp);
            } else probs[i] = 0.0;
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

// Check if a move completed 5-in-a-row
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

static void run_selfplay(int num_games, int depth, int threads, const string& weights_in,
                         const string& data_out, bool append_mode) {
    NnueNet net;
    if (!weights_in.empty()) {
        if (!net.load(weights_in)) {
            fprintf(stderr, "Failed to load weights %s, using HCE bootstrap\n", weights_in.c_str());
        } else {
            fprintf(stderr, "Self-play loaded NNUE weights: %s\n", weights_in.c_str());
        }
    }

    // Standard Freestyle diverse opening seeds (first 2-3 moves around center)
    vector<vector<pair<int,int>>> openings = {
        {{7,7}, {8,6}, {8,7}}, // Kagetsu
        {{7,7}, {8,6}, {8,8}}, // Hoetsu
        {{7,7}, {8,6}, {7,8}}, // Shingetsu
        {{7,7}, {8,6}, {6,8}}, // Zangetsu
        {{7,7}, {8,6}, {9,7}}, // Kansei
        {{7,7}, {8,7}, {8,8}}, // Kyogetsu (direct)
        {{7,7}, {8,7}, {7,8}}, // Shogetsu (direct)
        {{7,7}, {8,7}, {6,8}}, // Suigetsu (direct)
        {{7,7}, {8,7}, {8,8}, {7,8}}, // Cross (Game 2!)
        {{7,7}, {8,6}, {8,7}, {7,8}}, // Game 1 opening!
        {{7,7}, {6,8}},
        {{7,7}, {7,8}},
    };

    atomic<int> games_done(0);
    atomic<int> b_wins(0), w_wins(0), draws(0);
    mutex io_mtx;
    vector<Sample> all_samples;
    auto t0 = chrono::steady_clock::now();

    vector<thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back([&, t]() {
            mt19937_64 rng(0x55551234ULL + t * 999983ULL + (uint64_t)chrono::steady_clock::now().time_since_epoch().count());
            size_t lsz = 1u << 16;
            unique_ptr<SharedTTEntry[]> ltt(new SharedTTEntry[lsz]);
            DfpnSolver ldfpn(15); // tiny 32K dfpn for fast VCT adjudication

            vector<Sample> local_buf;
            local_buf.reserve(8000);

            while (true) {
                int gid = games_done.fetch_add(1);
                if (gid >= num_games) break;

                for (size_t i = 0; i < lsz; ++i) {
                    ltt[i].key_xor.store(0, memory_order_relaxed);
                    ltt[i].data.store(0, memory_order_relaxed);
                }

                Board bd;
                bd.clear();
                int side = 0;

                // Pick random opening + 0..2 random noisy near-center moves
                const auto& op = openings[rng() % openings.size()];
                for (auto [r, c] : op) {
                    bd.make_move(r * N + c, side);
                    side ^= 1;
                }

                struct Rec { float x[NN_IN]; int side; int q_score; int ply; };
                vector<Rec> traj;
                traj.reserve(80);

                int winner = -1; // 0=Black, 1=White, 2=Draw
                for (int ply = bd.move_count; ply < 95; ++ply) {
                    // Check quick VCT adjudication every move after ply 10
                    if (ply >= 10) {
                        int wm = -1;
                        if (ldfpn.solve(bd, side, 7, 15, wm) == 1) {
                            Rec rec;
                            bd.extract_nnue_features(side, rec.x);
                            rec.side = side;
                            rec.q_score = WIN_SCORE - 20;
                            rec.ply = ply;
                            traj.push_back(rec);
                            winner = side;
                            break;
                        }
                    }

                    // Exploration temperature in early moves (plies 2..10)
                    float temp = (ply < 8) ? 260.0f : ((ply < 14) ? 100.0f : 0.0f);
                    int sc = 0;
                    int m = fast_search_move(bd, side, depth, net.loaded ? &net : nullptr,
                                             ltt.get(), lsz - 1, &rng, temp, sc);

                    // Record training position BEFORE making move (skip trivial forced 1-move positions? keep informative ones!)
                    if (ply >= 4 && bd.tier_cnt[side][CT_FIVE] == 0 && bd.tier_cnt[side ^ 1][CT_FIVE] == 0) {
                        Rec rec;
                        bd.extract_nnue_features(side, rec.x);
                        rec.side = side;
                        rec.q_score = sc;
                        rec.ply = ply;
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

                // Label trajectory with blended game outcome + search score!
                for (const auto& r : traj) {
                    Sample smp;
                    memcpy(smp.x, r.x, sizeof(smp.x));
                    float z = (winner == 2) ? 0.5f : (winner == r.side ? 1.0f : 0.0f);
                    float q_prob;
                    if (r.q_score >= WIN_SCORE - 1000) q_prob = 0.99f;
                    else if (r.q_score <= -(WIN_SCORE - 1000)) q_prob = 0.01f;
                    else q_prob = sigmoidf((float)r.q_score / (net.loaded ? 1000.0f : 1800.0f));
                    // 75% true game result (VCT/win verified!) + 25% search target
                    smp.target = 0.75f * z + 0.25f * q_prob;
                    smp.weight = (winner == 2) ? 0.4f : 1.0f;
                    local_buf.push_back(smp);
                }
            }
            lock_guard<mutex> lk(io_mtx);
            all_samples.insert(all_samples.end(), local_buf.begin(), local_buf.end());
        });
    }
    for (auto& th : pool) th.join();

    // Inject critical RAPFI Game 1 & Game 2 lessons (weighted 5x so v3 learns RAPFI's exact patterns!)
    {
        auto add_rapfi_game = [&](const vector<pair<int,int>>& b_seq, const vector<pair<int,int>>& w_seq, int win_side) {
            Board bd; bd.clear();
            size_t mx = max(b_seq.size(), w_seq.size());
            for (size_t i = 0; i < mx; ++i) {
                if (i < b_seq.size()) {
                    if (i >= 3) {
                        Sample smp;
                        bd.extract_nnue_features(0, smp.x);
                        smp.target = (win_side == 0 ? 0.95f : 0.05f);
                        smp.weight = 4.0f;
                        all_samples.push_back(smp);
                    }
                    bd.make_move(b_seq[i].first * N + b_seq[i].second, 0);
                }
                if (i < w_seq.size()) {
                    if (i >= 3) {
                        Sample smp;
                        bd.extract_nnue_features(1, smp.x);
                        smp.target = (win_side == 1 ? 0.95f : 0.05f);
                        smp.weight = 4.0f;
                        all_samples.push_back(smp);
                    }
                    bd.make_move(w_seq[i].first * N + w_seq[i].second, 1);
                }
            }
        };
        // Game 2 vs RAPFI (exact sequence where White won via compact cluster + VCT)
        add_rapfi_game(
            {{7,7},{8,8},{6,9},{5,6},{6,5},{7,4},{7,5},{6,8},{4,8},{6,7},{1,8},{5,8},{0,3},{4,3},{6,3},{3,4}},
            {{8,7},{7,8},{7,9},{6,6},{4,7},{5,7},{4,6},{4,5},{2,7},{3,6},{2,5},{1,4},{4,4},{5,4},{2,4},{2,6}},
            1
        );
        // Game 1 vs RAPFI (White won via bottom cluster (9,6)-(11,8))
        add_rapfi_game(
            {{7,7},{8,7},{6,7},{7,5},{5,7},{5,8},{5,6},{4,6},{3,5},{7,9},{2,6},{4,4},{3,6},{3,8},{4,5},{2,5},{5,4},{7,3},{1,7},{2,3},{6,2},{8,5},{7,6},{9,5},{12,6},{8,4},{8,3},{10,7},{9,8}},
            {{8,6},{7,8},{9,7},{6,5},{4,7},{4,9},{5,5},{6,6},{2,4},{6,8},{5,10},{5,3},{1,6},{3,7},{4,3},{3,2},{6,3},{7,4},{0,8},{3,4},{9,6},{10,6},{9,4},{11,6},{10,5},{5,1},{10,8},{11,8},{11,9}},
            1
        );
    }

    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    ofstream f(data_out, ios::binary | (append_mode ? ios::app : ios::trunc));
    f.write((const char*)all_samples.data(), (streamsize)(all_samples.size() * sizeof(Sample)));
    fprintf(stderr, "SELFPLAY_DONE games=%d (B=%d W=%d D=%d) samples=%zu time=%.2fs file=%s\n",
            num_games, b_wins.load(), w_wins.load(), draws.load(), all_samples.size(), ms / 1000.0, data_out.c_str());
}

// ======================= MULTI-THREADED ADAMW NNUE TRAINER =======================
struct AdamState {
    NnueNet m, v;
    int t = 0;
    AdamState() {
        memset(&m, 0, sizeof(m));
        memset(&v, 0, sizeof(v));
    }
};

static void train_nnue(const string& data_path, const string& init_weights,
                       const string& out_weights, int epochs, float lr_init, int threads) {
    ifstream f(data_path, ios::binary | ios::ate);
    if (!f) { fprintf(stderr, "Cannot open training data %s\n", data_path.c_str()); return; }
    size_t fsize = (size_t)f.tellg();
    f.seekg(0);
    size_t n_samples = fsize / sizeof(Sample);
    vector<Sample> data(n_samples);
    f.read((char*)data.data(), (streamsize)(n_samples * sizeof(Sample)));
    f.close();

    if (n_samples < 100) { fprintf(stderr, "Too few samples: %zu\n", n_samples); return; }

    // 95% train / 5% val split
    mt19937_64 rng(0x20261217ULL);
    vector<size_t> order(n_samples);
    for (size_t i = 0; i < n_samples; ++i) order[i] = i;
    shuffle(order.begin(), order.end(), rng);
    size_t n_val = max((size_t)500, n_samples / 20);
    size_t n_train = n_samples - n_val;

    NnueNet net;
    if (!init_weights.empty() && net.load(init_weights)) {
        fprintf(stderr, "Fine-tuning from %s\n", init_weights.c_str());
    } else {
        net.init_random(0x1337C0DEULL);
    }

    AdamState adam;
    const int batch_size = 512;
    const float beta1 = 0.9f, beta2 = 0.999f, eps = 1e-8f, wd = 1e-4f;

    auto t0 = chrono::steady_clock::now();
    float best_val_loss = 1e9f;
    NnueNet best_net = net;

    for (int ep = 0; ep < epochs; ++ep) {
        shuffle(order.begin(), order.begin() + n_train, rng);
        float cos_mul = 0.5f * (1.0f + cosf(3.14159265f * (float)ep / (float)epochs));
        float lr = lr_init * (0.05f + 0.95f * cos_mul);

        double train_loss_sum = 0.0;
        double train_w_sum = 0.0;

        for (size_t start = 0; start < n_train; start += batch_size) {
            size_t end = min(n_train, start + batch_size);
            size_t bsz = end - start;

            // Parallel gradient accumulation across threads for large batches
            int nt = min(threads, max(1, (int)(bsz / 64)));
            vector<NnueNet> grads(nt);
            vector<double> tloss(nt, 0.0), twsum(nt, 0.0);
            for (int ti = 0; ti < nt; ++ti) memset(&grads[ti], 0, sizeof(NnueNet));

            vector<thread> pool;
            for (int ti = 0; ti < nt; ++ti) {
                pool.emplace_back([&, ti]() {
                    size_t s0 = start + (bsz * ti) / nt;
                    size_t s1 = start + (bsz * (ti + 1)) / nt;
                    NnueNet& g = grads[ti];
                    double lsum = 0.0, wsum = 0.0;

                    for (size_t idx = s0; idx < s1; ++idx) {
                        const Sample& smp = data[order[idx]];
                        const float* x = smp.x;
                        float h1[NN_H1], h2[NN_H2];

                        for (int j = 0; j < NN_H1; ++j) {
                            float s = net.b1[j];
                            const float* row = net.w1[j];
                            for (int i = 0; i < NN_IN; ++i) s += row[i] * x[i];
                            h1[j] = s > 0.0f ? s : 0.0f;
                        }
                        float out = net.b3;
                        for (int k = 0; k < NN_H2; ++k) {
                            float s = net.b2[k];
                            const float* row = net.w2[k];
                            for (int j = 0; j < NN_H1; ++j) s += row[j] * h1[j];
                            h2[k] = s > 0.0f ? s : 0.0f;
                            out += net.w3[k] * h2[k];
                        }
                        for (int i = 0; i < NN_IN; ++i) out += net.w_skip[i] * x[i];

                        float p = sigmoidf(out);
                        float y = smp.target;
                        float w = smp.weight;
                        // BCE loss
                        float pc = max(1e-6f, min(1.0f - 1e-6f, p));
                        lsum += w * (-(y * logf(pc) + (1.0f - y) * logf(1.0f - pc)));
                        wsum += w;

                        float d_out = w * (p - y);
                        g.b3 += d_out;
                        for (int i = 0; i < NN_IN; ++i) g.w_skip[i] += d_out * x[i];

                        float dh1[NN_H1] = {0};
                        for (int k = 0; k < NN_H2; ++k) {
                            if (h2[k] > 0.0f) {
                                g.w3[k] += d_out * h2[k];
                                float d_h2 = d_out * net.w3[k];
                                g.b2[k] += d_h2;
                                float* gw2 = g.w2[k];
                                const float* nw2 = net.w2[k];
                                for (int j = 0; j < NN_H1; ++j) {
                                    if (h1[j] > 0.0f) {
                                        gw2[j] += d_h2 * h1[j];
                                        dh1[j] += d_h2 * nw2[j];
                                    }
                                }
                            }
                        }
                        for (int j = 0; j < NN_H1; ++j) {
                            if (h1[j] > 0.0f && dh1[j] != 0.0f) {
                                float d1 = dh1[j];
                                g.b1[j] += d1;
                                float* gw1 = g.w1[j];
                                for (int i = 0; i < NN_IN; ++i) gw1[i] += d1 * x[i];
                            }
                        }
                    }
                    tloss[ti] = lsum;
                    twsum[ti] = wsum;
                });
            }
            for (auto& th : pool) th.join();

            // Merge gradients & AdamW step
            NnueNet& g = grads[0];
            double bw = twsum[0];
            train_loss_sum += tloss[0];
            for (int ti = 1; ti < nt; ++ti) {
                bw += twsum[ti];
                train_loss_sum += tloss[ti];
                g.b3 += grads[ti].b3;
                for (int i = 0; i < NN_IN; ++i) g.w_skip[i] += grads[ti].w_skip[i];
                for (int k = 0; k < NN_H2; ++k) {
                    g.w3[k] += grads[ti].w3[k];
                    g.b2[k] += grads[ti].b2[k];
                    for (int j = 0; j < NN_H1; ++j) g.w2[k][j] += grads[ti].w2[k][j];
                }
                for (int j = 0; j < NN_H1; ++j) {
                    g.b1[j] += grads[ti].b1[j];
                    for (int i = 0; i < NN_IN; ++i) g.w1[j][i] += grads[ti].w1[j][i];
                }
            }
            train_w_sum += bw;
            float inv_bw = 1.0f / (float)max(1.0, bw);
            adam.t++;
            float b1_corr = 1.0f - powf(beta1, (float)adam.t);
            float b2_corr = 1.0f - powf(beta2, (float)adam.t);

            auto step = [&](float& param, float& mt, float& vt, float grad, bool decay) {
                float gr = grad * inv_bw;
                mt = beta1 * mt + (1.0f - beta1) * gr;
                vt = beta2 * vt + (1.0f - beta2) * gr * gr;
                float mhat = mt / b1_corr;
                float vhat = vt / b2_corr;
                if (decay) param *= (1.0f - lr * wd);
                param -= lr * mhat / (sqrtf(vhat) + eps);
            };

            step(net.b3, adam.m.b3, adam.v.b3, g.b3, false);
            for (int i = 0; i < NN_IN; ++i) step(net.w_skip[i], adam.m.w_skip[i], adam.v.w_skip[i], g.w_skip[i], true);
            for (int k = 0; k < NN_H2; ++k) {
                step(net.w3[k], adam.m.w3[k], adam.v.w3[k], g.w3[k], true);
                step(net.b2[k], adam.m.b2[k], adam.v.b2[k], g.b2[k], false);
                for (int j = 0; j < NN_H1; ++j) step(net.w2[k][j], adam.m.w2[k][j], adam.v.w2[k][j], g.w2[k][j], true);
            }
            for (int j = 0; j < NN_H1; ++j) {
                step(net.b1[j], adam.m.b1[j], adam.v.b1[j], g.b1[j], false);
                for (int i = 0; i < NN_IN; ++i) step(net.w1[j][i], adam.m.w1[j][i], adam.v.w1[j][i], g.w1[j][i], true);
            }
        }

        // Validation loss & accuracy
        double vloss = 0.0, vw = 0.0;
        int vcorrect = 0, vtot = 0;
        for (size_t idx = n_train; idx < n_samples; ++idx) {
            const Sample& smp = data[order[idx]];
            float out = net.forward(smp.x);
            float p = max(1e-6f, min(1.0f - 1e-6f, sigmoidf(out)));
            float y = smp.target;
            vloss += smp.weight * (-(y * logf(p) + (1.0f - y) * logf(1.0f - p)));
            vw += smp.weight;
            if (fabsf(y - 0.5f) > 0.1f) {
                vtot++;
                if ((p > 0.5f) == (y > 0.5f)) vcorrect++;
            }
        }
        float vl = (float)(vloss / max(1.0, vw));
        if (vl < best_val_loss) { best_val_loss = vl; best_net = net; }
        if (ep == 0 || (ep + 1) % 5 == 0 || ep == epochs - 1) {
            fprintf(stderr, "EPOCH %2d/%d lr=%.5f train_loss=%.4f val_loss=%.4f val_acc=%.2f%%\n",
                    ep + 1, epochs, lr, train_loss_sum / max(1.0, train_w_sum), vl,
                    100.0 * vcorrect / max(1, vtot));
        }
    }

    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    best_net.save(out_weights);
    fprintf(stderr, "TRAIN_DONE samples=%zu best_val_loss=%.4f time=%.2fs saved=%s\n",
            n_samples, best_val_loss, ms / 1000.0, out_weights.c_str());
}

// ======================= HEAD-TO-HEAD BENCHMARK (NNUE vs BASELINE / PREV GEN) =======================
static void run_bench(const string& netA_path, const string& netB_path, int n_pairs, int depth, int threads) {
    NnueNet netA, netB;
    if (!netA_path.empty()) netA.load(netA_path);
    if (!netB_path.empty()) netB.load(netB_path);

    vector<vector<pair<int,int>>> openings = {
        {{7,7},{8,6},{8,7}}, {{7,7},{8,6},{8,8}}, {{7,7},{8,6},{7,8}},
        {{7,7},{8,6},{6,8}}, {{7,7},{8,6},{9,7}}, {{7,7},{8,7},{8,8}},
        {{7,7},{8,7},{7,8}}, {{7,7},{8,7},{6,8}}, {{7,7},{8,7},{8,8},{7,8}},
        {{7,7},{8,6},{8,7},{7,8}}, {{7,7},{8,6},{8,7},{6,7}}, {{7,7},{8,7},{7,8},{8,6}},
        {{7,7},{8,6},{9,8}}, {{7,7},{8,7},{9,6}}, {{7,7},{8,6},{6,6}},
    };

    atomic<int> next_game(0);
    atomic<int> a_win(0), b_win(0), draw_cnt(0);
    int total_games = n_pairs * 2;

    vector<thread> pool;
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back([&]() {
            size_t lsz = 1u << 16;
            unique_ptr<SharedTTEntry[]> lttA(new SharedTTEntry[lsz]);
            unique_ptr<SharedTTEntry[]> lttB(new SharedTTEntry[lsz]);
            while (true) {
                int gid = next_game.fetch_add(1);
                if (gid >= total_games) break;
                int pair_id = gid / 2;
                int a_side = gid % 2; // 0: A plays Black, 1: A plays White

                for (size_t i = 0; i < lsz; ++i) {
                    lttA[i].key_xor.store(0, memory_order_relaxed); lttA[i].data.store(0, memory_order_relaxed);
                    lttB[i].key_xor.store(0, memory_order_relaxed); lttB[i].data.store(0, memory_order_relaxed);
                }

                Board bd; bd.clear();
                int side = 0;
                const auto& op = openings[pair_id % openings.size()];
                for (auto [r, c] : op) { bd.make_move(r * N + c, side); side ^= 1; }

                int winner = 2;
                for (int ply = bd.move_count; ply < 110; ++ply) {
                    bool is_a = (side == a_side);
                    int sc = 0;
                    int m = fast_search_move(bd, side, depth,
                                             is_a ? (netA.loaded ? &netA : nullptr) : (netB.loaded ? &netB : nullptr),
                                             is_a ? lttA.get() : lttB.get(), lsz - 1, nullptr, 0.0f, sc);
                    bd.make_move(m, side);
                    if (is_win_after(bd, m, side)) { winner = side; break; }
                    if (bd.move_count >= CELLS) { winner = 2; break; }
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

// Incremental feature integrity test
static void verify_incremental() {
    Board bd; bd.clear();
    mt19937_64 rng(42);
    vector<pair<int,int>> hist;
    for (int step = 0; step < 300; ++step) {
        if (hist.size() > 35 || (hist.size() > 5 && rng() % 3 == 0)) {
            auto [p, s] = hist.back(); hist.pop_back();
            bd.unmake_move(p, s);
        } else {
            int p = rng() % CELLS;
            while (bd.b[p] != 0) p = (p + 1) % CELLS;
            int s = (int)(hist.size() & 1);
            bd.make_move(p, s);
            hist.push_back({p, s});
        }
        // Rebuild from scratch and compare feature vectors!
        Board ref; ref.clear();
        for (auto [p, s] : hist) ref.make_move(p, s);
        float x1[NN_IN], x2[NN_IN];
        bd.extract_nnue_features(0, x1);
        ref.extract_nnue_features(0, x2);
        for (int i = 0; i < NN_IN; ++i) {
            if (fabsf(x1[i] - x2[i]) > 1e-5f) {
                fprintf(stderr, "VERIFY_FAIL step=%d feat=%d inc=%.5f ref=%.5f\n", step, i, x1[i], x2[i]);
                exit(1);
            }
        }
    }
    printf("VERIFY_INC_OK (300 random make/unmake steps, 0 mismatches across 128 features!)\n");
}

int main(int argc, char** argv) {
    init_tables();
    init_geometry();
    DfpnSolver::init_salts();

    string cmd_mode = "play";
    string weights_path = "";
    string weights_b = "";
    string data_path = "selfplay.bin";
    bool append_data = false;
    int total_ms = 35000;
    int vct_ms = 12000;
    int vct_depth = 16;
    int def_vct_ms = 3500;
    int def_vct_depth = 14;
    int threads = max(1, (int)thread::hardware_concurrency());
    int side = 0;
    int n_games = 2000;
    int sp_depth = 4;
    int epochs = 25;
    float lr = 0.003f;

    Board bd;
    bd.clear();
    int parse_stones = 0;

    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--verify-inc") { verify_incremental(); return 0; }
        else if (a == "--selfplay") { cmd_mode = "selfplay"; parse_stones = 0; }
        else if (a == "--train") { cmd_mode = "train"; parse_stones = 0; }
        else if (a == "--bench") { cmd_mode = "bench"; parse_stones = 0; }
        else if (a == "--weights" && i + 1 < argc) { weights_path = argv[++i]; parse_stones = 0; }
        else if (a == "--weights-b" && i + 1 < argc) { weights_b = argv[++i]; parse_stones = 0; }
        else if (a == "--data" && i + 1 < argc) { data_path = argv[++i]; parse_stones = 0; }
        else if (a == "--append") { append_data = true; parse_stones = 0; }
        else if (a == "--games" && i + 1 < argc) { n_games = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--depth" && i + 1 < argc) { sp_depth = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--epochs" && i + 1 < argc) { epochs = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--lr" && i + 1 < argc) { lr = (float)atof(argv[++i]); parse_stones = 0; }
        else if (a == "--ms" && i + 1 < argc) { total_ms = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--vct-ms" && i + 1 < argc) { vct_ms = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--vct-depth" && i + 1 < argc) { vct_depth = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--def-vct-ms" && i + 1 < argc) { def_vct_ms = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--def-vct-depth" && i + 1 < argc) { def_vct_depth = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--threads" && i + 1 < argc) { threads = max(1, atoi(argv[++i])); parse_stones = 0; }
        else if (a == "--side" && i + 1 < argc) { side = atoi(argv[++i]); parse_stones = 0; }
        else if (a == "--black") { parse_stones = 1; }
        else if (a == "--white") { parse_stones = 2; }
        else if (parse_stones == 1 || parse_stones == 2) {
            int r = -1, c = -1;
            if (sscanf(a.c_str(), "%d,%d", &r, &c) == 2 && r >= 0 && r < N && c >= 0 && c < N) {
                bd.make_move(r * N + c, parse_stones - 1);
            }
        }
    }

    if (cmd_mode == "selfplay") {
        run_selfplay(n_games, sp_depth, threads, weights_path, data_path, append_data);
        return 0;
    }
    if (cmd_mode == "train") {
        train_nnue(data_path, weights_b, weights_path.empty() ? "v3.nnue" : weights_path, epochs, lr, threads);
        return 0;
    }
    if (cmd_mode == "bench") {
        run_bench(weights_path, weights_b, n_games, sp_depth, threads);
        return 0;
    }

    // Play mode!
    if (!weights_path.empty()) {
        if (g_nnue.load(weights_path)) {
            fprintf(stderr, "LOADED_NNUE=%s\n", weights_path.c_str());
        }
    }

    ab_tt.reset(new SharedTTEntry[AB_TT_SIZE]);
    for (size_t i = 0; i < AB_TT_SIZE; ++i) {
        ab_tt[i].key_xor.store(0, memory_order_relaxed);
        ab_tt[i].data.store(0, memory_order_relaxed);
    }

    if (bd.move_count == 0) { printf("BEST 7 7 SCORE 1000 REASON OPENING\n"); return 0; }
    int opp = side ^ 1;
    auto start_time = chrono::steady_clock::now();

    // 1. Immediate FIVE
    if (bd.tier_cnt[side][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) {
                printf("BEST %d %d SCORE %d REASON FIVE\n", p / N, p % N, WIN_SCORE);
                return 0;
            }
    }

    // 2. Immediate VCF (up to 28 attacker moves)
    {
        VcfSolver vcf;
        vcf.deadline = chrono::steady_clock::now() + chrono::milliseconds(1500);
        int wm = -1;
        if (vcf.search(bd, side, 28, wm)) {
            printf("BEST %d %d SCORE %d REASON VCF\n", wm / N, wm % N, WIN_SCORE - 10);
            return 0;
        }
    }

    // 3. Attacking DF-PN VCT (4M entries = 112 MB TT, up to 36 plies!)
    if (bd.move_count >= 5) {
        DfpnSolver dfpn(22);
        int wm = -1;
        int res = dfpn.solve(bd, side, vct_depth, vct_ms, wm);
        fprintf(stderr, "DFPN_ATT res=%d nodes=%llu\n", res, (unsigned long long)dfpn.nodes);
        if (res == 1 && wm >= 0) {
            printf("BEST %d %d SCORE %d REASON DFPN_VCT\n", wm / N, wm % N, WIN_SCORE - 25);
            return 0;
        }
    }

    // 4. Generate root candidates
    Worker root_w(0, bd, g_nnue.loaded ? &g_nnue : nullptr, ab_tt.get(), AB_TT_MASK, &global_stop);
    bool forced_def = false;
    int root_moves[40];
    int n_root = root_w.gen_moves(side, 0, -1, root_moves, 28, forced_def);
    if (n_root == 1) {
        printf("BEST %d %d SCORE 0 REASON FORCED\n", root_moves[0] / N, root_moves[0] % N);
        return 0;
    }

    // 5. Parallel 12-Core Opponent DF-PN Anti-Blunder Shield!
    vector<int> opp_vct_res(n_root, 0);
    vector<int> opp_vct_move(n_root, -1);
    if (bd.move_count >= 6) {
        atomic<int> next_idx(0);
        int n_thr = min(threads, n_root);
        vector<thread> pool;
        for (int t = 0; t < n_thr; ++t) {
            pool.emplace_back([&]() {
                Board lbd = bd;
                DfpnSolver ldfpn(18); // 256K entries per thread
                while (true) {
                    int idx = next_idx.fetch_add(1);
                    if (idx >= n_root) break;
                    int m = root_moves[idx];
                    lbd.make_move(m, side);
                    int owm = -1;
                    int r = ldfpn.solve(lbd, opp, def_vct_depth, def_vct_ms, owm);
                    lbd.unmake_move(m, side);
                    opp_vct_res[idx] = r;
                    opp_vct_move[idx] = owm;
                }
            });
        }
        for (auto& th : pool) th.join();
    }

    int safe_count = 0;
    for (int i = 0; i < n_root; ++i) if (opp_vct_res[i] != 1) safe_count++;
    vector<int> active_moves;
    for (int i = 0; i < n_root; ++i)
        if (safe_count == 0 || opp_vct_res[i] != 1) active_moves.push_back(root_moves[i]);
    int n_active = (int)active_moves.size();
    if (n_active == 1) {
        printf("BEST %d %d SCORE 0 REASON ONLY_SAFE\n", active_moves[0] / N, active_moves[0] % N);
        return 0;
    }

    // 6. 12-Threaded Lazy SMP Iterative Deepening PVS with NNUE!
    auto elapsed_ms = (int)chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - start_time).count();
    int ab_ms = max(4000, total_ms - elapsed_ms);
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
            this_thread::sleep_for(chrono::milliseconds(15));
        }
    });

    vector<thread> helpers;
    for (int t = 1; t < threads; ++t) {
        helpers.emplace_back([&, t]() {
            Worker w(t, bd, g_nnue.loaded ? &g_nnue : nullptr, ab_tt.get(), AB_TT_MASK, &global_stop);
            vector<int> lmoves = active_moves;
            for (int d = 2 + (t % 3); d <= 20 && !global_stop.load(memory_order_relaxed); ++d) {
                int alpha = -INF, beta = INF;
                for (int i = 0; i < n_active; ++i) {
                    int m = lmoves[i];
                    w.bd.make_move(m, side);
                    int val;
                    if (i == 0) val = -w.pvs(opp, d - 1, -beta, -alpha, 1);
                    else {
                        val = -w.pvs(opp, d - 1, -alpha - 1, -alpha, 1);
                        if (val > alpha && !global_stop.load(memory_order_relaxed))
                            val = -w.pvs(opp, d - 1, -beta, -alpha, 1);
                    }
                    w.bd.unmake_move(m, side);
                    if (global_stop.load(memory_order_relaxed)) break;
                    if (val > alpha) alpha = val;
                }
            }
        });
    }

    {
        Worker w(0, bd, g_nnue.loaded ? &g_nnue : nullptr, ab_tt.get(), AB_TT_MASK, &global_stop);
        vector<int> cur_moves = active_moves;
        for (int d = 2; d <= 20 && !global_stop.load(memory_order_relaxed); ++d) {
            int alpha = -INF, beta = INF;
            vector<pair<int, int>> d_res;
            d_res.reserve(n_active);
            bool aborted = false;
            for (int i = 0; i < n_active; ++i) {
                int m = cur_moves[i];
                w.bd.make_move(m, side);
                int val;
                if (i == 0) val = -w.pvs(opp, d - 1, -beta, -alpha, 1);
                else {
                    val = -w.pvs(opp, d - 1, -alpha - 1, -alpha, 1);
                    if (val > alpha && !global_stop.load(memory_order_relaxed))
                        val = -w.pvs(opp, d - 1, -beta, -alpha, 1);
                }
                w.bd.unmake_move(m, side);
                if (global_stop.load(memory_order_relaxed)) { aborted = true; break; }
                d_res.push_back({val, m});
                if (val > alpha) alpha = val;
            }
            if (aborted) break;
            stable_sort(d_res.begin(), d_res.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
            completed_ranking = d_res;
            best_score = d_res[0].first;
            best_move = d_res[0].second;
            max_completed_d = d;
            for (int i = 0; i < n_active; ++i) cur_moves[i] = d_res[i].second;
            if (best_score > WIN_SCORE - 500) {
                global_stop.store(true, memory_order_relaxed);
                break;
            }
        }
        global_stop.store(true, memory_order_relaxed);
    }

    for (auto& h : helpers) h.join();
    if (timer_thr.joinable()) timer_thr.join();

    // 7. Deep Final Opponent DF-PN Verification on top 4 moves (up to 32 plies, 4.5s each!)
    if (bd.move_count >= 8) {
        DfpnSolver deep_chk(21); // 2M entries (~56 MB)
        for (int i = 0; i < min((int)completed_ranking.size(), 4); ++i) {
            int m = completed_ranking[i].second;
            bd.make_move(m, side);
            int owm = -1;
            int r = deep_chk.solve(bd, opp, 16, 4500, owm);
            bd.unmake_move(m, side);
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

    auto pv = extract_pv(bd, side, best_move, 10);
    fprintf(stderr, "THREADS=%d DEPTH=%d NODES=%llu SAFE=%d/%d TOP5:",
            threads, max_completed_d, (unsigned long long)global_nodes.load(), safe_count, n_root);
    for (int i = 0; i < min((int)completed_ranking.size(), 5); ++i)
        fprintf(stderr, " (%d,%d)=%d", completed_ranking[i].second / N, completed_ranking[i].second % N,
                completed_ranking[i].first);
    fprintf(stderr, "\nPV:");
    for (int m : pv) fprintf(stderr, " (%d,%d)", m / N, m % N);
    fprintf(stderr, "\n");

    printf("BEST %d %d SCORE %d REASON NNUE_D%d\n", best_move / N, best_move % N, best_score, max_completed_d);
    return 0;
}
