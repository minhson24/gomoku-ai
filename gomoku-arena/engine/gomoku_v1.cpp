#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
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
    uint8_t sub;       // extra richness (e.g. number of continuations)
    uint16_t def_mask; // 11-bit mask relative to window [0..10], center=5
};

static PatEntry pat_table[59049];
static uint16_t pow3_s[1024];
static uint16_t pow3_o[1024];

static inline bool has_five_11(const int a[11]) {
    int run = 0;
    for (int i = 0; i < 11; ++i) {
        if (a[i] == 1) {
            if (++run >= 5) return true;
        } else {
            run = 0;
        }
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
            if (!has_five_11(a) && __builtin_popcount(win_spots_11(a)) >= 2) {
                mask |= (uint16_t)(1u << i);
            }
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
        for (int i = 0; i < 10; ++i) {
            if (m & (1 << i)) v += (uint16_t)p3[i];
        }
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
        if (has_five_11(a)) {
            e.pat = PAT_FIVE;
            pat_table[code] = e;
            continue;
        }
        uint16_t wm = win_spots_11(a);
        int wc = __builtin_popcount(wm);
        if (wc >= 2) {
            e.pat = PAT_LIVE4;
            e.def_mask = wm;
            pat_table[code] = e;
            continue;
        }
        if (wc == 1) {
            e.pat = PAT_FOUR;
            e.def_mask = wm;
            pat_table[code] = e;
            continue;
        }
        // Check LIVE3: exists empty m where placing 1 creates >=2 win spots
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
        // Check SLEEP3: exists empty m creating a FOUR
        int fcnt = 0;
        for (int m = 0; m < 11; ++m) {
            if (a[m] == 0) {
                a[m] = 1;
                if (__builtin_popcount(win_spots_11(a)) >= 1) fcnt++;
                a[m] = 0;
            }
        }
        if (fcnt > 0) {
            e.pat = PAT_SLEEP3;
            e.sub = (uint8_t)min(fcnt, 4);
            pat_table[code] = e;
            continue;
        }
        // Check LIVE2: exists empty m creating LIVE3 (within reachable span)
        int l3cnt = 0;
        for (int m = 1; m <= 9; ++m) {
            if (a[m] == 0) {
                a[m] = 1;
                if (live4_spots_11(a) != 0) l3cnt++;
                a[m] = 0;
            }
        }
        if (l3cnt > 0) {
            e.pat = PAT_LIVE2;
            e.sub = (uint8_t)min(l3cnt, 4);
            pat_table[code] = e;
            continue;
        }
        // Check SLEEP2: exists 5-window containing center with 2 self and 0 opp
        int s2cnt = 0;
        for (int st = 1; st <= 5; ++st) {
            int sc = 0, oc = 0;
            for (int j = st; j < st + 5; ++j) {
                if (a[j] == 1) sc++;
                else if (a[j] == 2) oc++;
            }
            if (oc == 0 && sc >= 2) s2cnt++;
        }
        if (s2cnt > 0) {
            e.pat = PAT_SLEEP2;
            e.sub = (uint8_t)min(s2cnt, 4);
        }
        pat_table[code] = e;
    }
}

// Line mapping metadata
static uint8_t cell_lid[4][CELLS];
static uint8_t cell_pos[4][CELLS];
static uint32_t wall_bb[4][29];
static uint64_t zob_key[2][CELLS];
static uint64_t zob_side;

static uint64_t splitmix64(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void init_geometry() {
    for (int d = 0; d < 4; ++d)
        for (int l = 0; l < 29; ++l) wall_bb[d][l] = ~0u;

    for (int r = 0; r < N; ++r) {
        for (int c = 0; c < N; ++c) {
            int p = r * N + c;
            // d=0: horiz
            cell_lid[0][p] = (uint8_t)r;
            cell_pos[0][p] = (uint8_t)(c + 5);
            // d=1: vert
            cell_lid[1][p] = (uint8_t)c;
            cell_pos[1][p] = (uint8_t)(r + 5);
            // d=2: diag \ (dr=+1, dc=+1)
            cell_lid[2][p] = (uint8_t)(r - c + 14);
            cell_pos[2][p] = (uint8_t)(min(r, c) + 5);
            // d=3: diag / (dr=+1, dc=-1)
            int s = r + c;
            cell_lid[3][p] = (uint8_t)s;
            cell_pos[3][p] = (uint8_t)((s < N ? r : (N - 1 - c)) + 5);

            for (int d = 0; d < 4; ++d) {
                wall_bb[d][cell_lid[d][p]] &= ~(1u << cell_pos[d][p]);
            }
        }
    }

    uint64_t seed = 0x123456789abcdef0ULL;
    for (int s = 0; s < 2; ++s)
        for (int p = 0; p < CELLS; ++p) zob_key[s][p] = splitmix64(seed);
    zob_side = splitmix64(seed);
}

// Combined cell tactical tier for empty cell p for a given side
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
    CT_WIN1 = 9,   // LIVE4 or DOUBLE_FOUR
    CT_FIVE = 10
};

struct CellEval {
    uint8_t tier;
    uint16_t score;
    uint8_t pat[4];
    uint16_t def_mask[4];
};

static int center_bonus[CELLS];

static void init_center() {
    for (int r = 0; r < N; ++r) {
        for (int c = 0; c < N; ++c) {
            int d = max(abs(r - 7), abs(c - 7));
            center_bonus[r * N + c] = (7 - d) * 4;
        }
    }
}

struct Board {
    uint8_t b[CELLS]; // 0=empty, 1=Black(side 0), 2=White(side 1)
    uint32_t bb[2][4][29];
    uint8_t near_cnt[CELLS]; // stones within dist 2
    CellEval ce[2][CELLS];
    int tier_cnt[2][11];
    int eval_sum[2];
    uint64_t hash;
    int move_count;

    void clear() {
        memset(b, 0, sizeof(b));
        memset(bb, 0, sizeof(bb));
        memset(near_cnt, 0, sizeof(near_cnt));
        memset(tier_cnt, 0, sizeof(tier_cnt));
        eval_sum[0] = eval_sum[1] = 0;
        hash = 0;
        move_count = 0;
        for (int s = 0; s < 2; ++s) {
            for (int p = 0; p < CELLS; ++p) {
                ce[s][p].tier = CT_NONE;
                ce[s][p].score = 0;
                for (int d = 0; d < 4; ++d) {
                    ce[s][p].pat[d] = PAT_NONE;
                    ce[s][p].def_mask[d] = 0;
                }
                tier_cnt[s][CT_NONE]++;
            }
        }
    }

    inline void recompute_cell(int p) {
        if (b[p] != 0) return;
        for (int s = 0; s < 2; ++s) {
            int opp = s ^ 1;
            CellEval& cur = ce[s][p];
            tier_cnt[s][cur.tier]--;
            eval_sum[s] -= cur.score;

            int c_five = 0, c_l4 = 0, c_f = 0, c_l3 = 0, c_s3 = 0, c_l2 = 0, c_s2 = 0;
            int sc = 0;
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
                    case PAT_FIVE:   c_five++; sc += 10000; break;
                    case PAT_LIVE4:  c_l4++;   sc += 4000; break;
                    case PAT_FOUR:   c_f++;    sc += 500; break;
                    case PAT_LIVE3:  c_l3++;   sc += 420 + pe.sub * 45; break;
                    case PAT_SLEEP3: c_s3++;   sc += 95 + pe.sub * 20; break;
                    case PAT_LIVE2:  c_l2++;   sc += 65 + pe.sub * 22; break;
                    case PAT_SLEEP2: c_s2++;   sc += 12 + pe.sub * 4; break;
                    default: break;
                }
            }
            // Combo bonuses
            uint8_t tier = CT_NONE;
            if (c_five > 0) tier = CT_FIVE;
            else if (c_l4 > 0 || c_f >= 2) { tier = CT_WIN1; sc += 3500; }
            else if (c_f >= 1 && c_l3 >= 1) { tier = CT_FOUR_THREE; sc += 2500; }
            else if (c_l3 >= 2) { tier = CT_DOUBLE_THREE; sc += 2200; }
            else if (c_f >= 1) {
                tier = CT_FOUR;
                if (c_s3 >= 1) sc += 140;
                if (c_l2 >= 1) sc += 120;
            } else if (c_l3 >= 1) {
                tier = CT_LIVE3;
                if (c_s3 >= 1) sc += 180;
                if (c_l2 >= 1) sc += 160;
            } else if (c_l2 >= 2) {
                tier = CT_DOUBLE_LIVE2;
                sc += 240 + (c_l2 - 2) * 120 + c_s3 * 90;
            } else if (c_s3 >= 1) {
                tier = CT_SLEEP3;
                if (c_s3 >= 2) sc += 110;
                if (c_l2 >= 1) sc += 110;
            } else if (c_l2 >= 1) {
                tier = CT_LIVE2;
            } else if (c_s2 >= 1) {
                tier = CT_SLEEP2;
            }

            if (sc > 0) sc += center_bonus[p];
            if (sc > 65000) sc = 65000;
            cur.tier = tier;
            cur.score = (uint16_t)sc;
            tier_cnt[s][tier]++;
            eval_sum[s] += sc;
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
        // Remove empty cell p from counts/eval
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]--;
            eval_sum[s] -= ce[s][p].score;
        }
        b[p] = (uint8_t)(side + 1);
        for (int d = 0; d < 4; ++d) {
            bb[side][d][cell_lid[d][p]] |= (1u << cell_pos[d][p]);
        }
        hash ^= zob_key[side][p];
        move_count++;

        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        for (int nr = r0; nr <= r1; ++nr)
            for (int nc = c0; nc <= c1; ++nc)
                near_cnt[nr * N + nc]++;

        update_neighborhood(p);
    }

    void unmake_move(int p, int side) {
        b[p] = 0;
        for (int d = 0; d < 4; ++d) {
            bb[side][d][cell_lid[d][p]] &= ~(1u << cell_pos[d][p]);
        }
        hash ^= zob_key[side][p];
        move_count--;

        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        for (int nr = r0; nr <= r1; ++nr)
            for (int nc = c0; nc <= c1; ++nc)
                near_cnt[nr * N + nc]--;

        // Restore cell p into counts/eval before recomputing
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]++;
            eval_sum[s] += ce[s][p].score;
        }
        recompute_cell(p);
        update_neighborhood(p);
    }

    // Collect defense squares for a move `p` just evaluated BEFORE playing p (using ce[side][p])
    // For PAT_FOUR in direction d: single defense square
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
};

// Transposition tables
struct VctTTEntry {
    uint64_t key;
    uint8_t depth;
    uint8_t result; // 1=win, 2=fail
    uint8_t best_move;
};

static constexpr int VCT_TT_SIZE = 1 << 20;
static constexpr int VCT_TT_MASK = VCT_TT_SIZE - 1;
static VctTTEntry vct_tt[VCT_TT_SIZE];

struct AbTTEntry {
    uint64_t key;
    int32_t score;
    int8_t depth;
    uint8_t flag; // 0=exact, 1=lower, 2=upper
    uint8_t best_move;
};

static constexpr int AB_TT_SIZE = 1 << 21;
static constexpr int AB_TT_MASK = AB_TT_SIZE - 1;
static AbTTEntry ab_tt[AB_TT_SIZE];

static chrono::steady_clock::time_point search_deadline;
static bool time_up = false;
static uint64_t nodes_visited = 0;

static inline bool check_time() {
    if ((++nodes_visited & 2047u) == 0) {
        if (chrono::steady_clock::now() >= search_deadline) {
            time_up = true;
        }
    }
    return time_up;
}

// ======================= VCF SOLVER =======================
// Returns winning move (0..224) or -1 if no VCF within max_depth (in attacker plies)
static int vcf_search(Board& bd, int att, int depth, int& win_move) {
    if (check_time()) return 0;
    int def = att ^ 1;

    // 1. Immediate FIVE for attacker
    if (bd.tier_cnt[att][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_FIVE) {
                win_move = p;
                return 1;
            }
    }
    if (depth <= 0) return 0;

    // 2. If defender has FIVE, attacker MUST block it; only wins if that block is ALSO a four/win1
    if (bd.tier_cnt[def][CT_FIVE] > 0) {
        if (bd.tier_cnt[def][CT_FIVE] >= 2) return 0; // double five threat -> attacker loses
        int must = -1;
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[def][p].tier == CT_FIVE) { must = p; break; }
        uint8_t t = bd.ce[att][must].tier;
        if (t == CT_WIN1) { win_move = must; return 1; }
        if (t == CT_FOUR || t == CT_FOUR_THREE) {
            int dsq = bd.get_four_def(must, att);
            bd.make_move(must, att);
            // Defender plays forced block dsq (unless defender already has a FIVE elsewhere? No, we just blocked the only one)
            int res = 0;
            if (bd.b[dsq] == 0) {
                if (bd.ce[def][dsq].tier == CT_FIVE) {
                    res = 0;
                } else {
                    bd.make_move(dsq, def);
                    int dummy = -1;
                    res = vcf_search(bd, att, depth - 1, dummy);
                    bd.unmake_move(dsq, def);
                }
            }
            bd.unmake_move(must, att);
            if (res) { win_move = must; return 1; }
        }
        return 0;
    }

    // 3. Attacker has LIVE4 or DOUBLE_FOUR -> immediate win!
    if (bd.tier_cnt[att][CT_WIN1] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_WIN1) {
                win_move = p;
                return 1;
            }
    }

    // TT lookup (mix depth/att)
    uint64_t h = bd.hash ^ (att ? zob_side : 0ULL) ^ 0x55aa55aa55aa55aaULL;
    VctTTEntry& te = vct_tt[h & VCT_TT_MASK];
    if (te.key == h && te.depth >= depth) {
        if (te.result == 1) { win_move = te.best_move; return 1; }
        if (te.result == 2) return 0;
    }

    // 4. Try all FOUR and FOUR_THREE moves (order FOUR_THREE first)
    int moves[64], n_moves = 0;
    for (int p = 0; p < CELLS; ++p) {
        if (bd.b[p] != 0) continue;
        uint8_t t = bd.ce[att][p].tier;
        if (t == CT_FOUR_THREE) moves[n_moves++] = p;
    }
    for (int p = 0; p < CELLS; ++p) {
        if (bd.b[p] != 0) continue;
        uint8_t t = bd.ce[att][p].tier;
        if (t == CT_FOUR) moves[n_moves++] = p;
    }

    for (int i = 0; i < n_moves; ++i) {
        int m = moves[i];
        int dsq = bd.get_four_def(m, att);
        if (dsq < 0) continue;
        bd.make_move(m, att);
        int res = 0;
        if (bd.b[dsq] == 0) {
            if (bd.ce[def][dsq].tier == CT_FIVE) {
                res = 0; // defender wins on the forced block!
            } else {
                bd.make_move(dsq, def);
                int dummy = -1;
                res = vcf_search(bd, att, depth - 1, dummy);
                bd.unmake_move(dsq, def);
            }
        }
        bd.unmake_move(m, att);
        if (time_up) return 0;
        if (res) {
            te.key = h;
            te.depth = (uint8_t)depth;
            te.result = 1;
            te.best_move = (uint8_t)m;
            win_move = m;
            return 1;
        }
    }

    if (!time_up) {
        te.key = h;
        te.depth = (uint8_t)depth;
        te.result = 2;
        te.best_move = 0;
    }
    return 0;
}

// ======================= VCT SOLVER =======================
// AND-OR search for Victory by Continuous Threats (Fours + Live Threes).
// depth = remaining attacker threat moves allowed.
static int vct_or(Board& bd, int att, int depth, int& win_move) {
    if (check_time()) return 0;
    int def = att ^ 1;

    // 1. Immediate FIVE
    if (bd.tier_cnt[att][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_FIVE) {
                win_move = p;
                return 1;
            }
    }
    if (depth <= 0) return 0;

    // 2. If defender has FIVE, attacker MUST block!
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
            if (bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                bd.make_move(dsq, def);
                int dummy = -1;
                res = vct_or(bd, att, depth - 1, dummy);
                bd.unmake_move(dsq, def);
            }
            bd.unmake_move(must, att);
            if (res) { win_move = must; return 1; }
        } else if (t == CT_LIVE3 || t == CT_DOUBLE_THREE) {
            // Only valid if defender has no LIVE4/DOUBLE_FOUR after must
            int l3defs[16], ndefs = 0;
            bd.get_live3_defs(must, att, l3defs, ndefs);
            bd.make_move(must, att);
            int res = 1;
            if (bd.tier_cnt[def][CT_FIVE] > 0 || bd.tier_cnt[def][CT_WIN1] > 0) {
                res = 0;
            } else {
                // Defender can block live3 OR counter-four
                int dmoves[64], nd = 0;
                uint8_t seen[CELLS] = {0};
                for (int i = 0; i < ndefs; ++i) {
                    int q = l3defs[i];
                    if (bd.b[q] == 0 && !seen[q]) { seen[q] = 1; dmoves[nd++] = q; }
                }
                for (int q = 0; q < CELLS; ++q) {
                    if (bd.b[q] == 0 && !seen[q] &&
                        (bd.ce[def][q].tier == CT_FOUR || bd.ce[def][q].tier == CT_FOUR_THREE)) {
                        seen[q] = 1; dmoves[nd++] = q;
                    }
                }
                for (int i = 0; i < nd; ++i) {
                    int q = dmoves[i];
                    bd.make_move(q, def);
                    int dummy = -1;
                    int sub = vct_or(bd, att, depth - 1, dummy);
                    bd.unmake_move(q, def);
                    if (time_up || !sub) { res = 0; break; }
                }
            }
            bd.unmake_move(must, att);
            if (res) { win_move = must; return 1; }
        }
        return 0;
    }

    // 3. Attacker has LIVE4 or DOUBLE_FOUR -> immediate win!
    if (bd.tier_cnt[att][CT_WIN1] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_WIN1) {
                win_move = p;
                return 1;
            }
    }

    // Fast VCF check first (depth up to 14)
    if (vcf_search(bd, att, min(depth + 6, 16), win_move)) return 1;
    if (time_up || depth <= 1) return 0;

    // TT lookup
    uint64_t h = bd.hash ^ (att ? zob_side : 0ULL) ^ 0x13579bdf2468ace0ULL;
    VctTTEntry& te = vct_tt[h & VCT_TT_MASK];
    if (te.key == h && te.depth >= depth) {
        if (te.result == 1) { win_move = te.best_move; return 1; }
        if (te.result == 2) return 0;
    }

    // Generate attacker threat moves ordered by strength:
    // FOUR_THREE -> DOUBLE_THREE -> FOUR -> LIVE3
    struct Cand { int p; int key; uint8_t tier; };
    Cand cands[96];
    int nc = 0;
    for (int p = 0; p < CELLS; ++p) {
        if (bd.b[p] != 0) continue;
        uint8_t t = bd.ce[att][p].tier;
        if (t >= CT_LIVE3) {
            int k = t * 10000 + bd.ce[att][p].score + bd.ce[def][p].score / 2;
            cands[nc++] = {p, k, t};
        }
    }
    sort(cands, cands + nc, [](const Cand& a, const Cand& b) { return a.key > b.key; });

    for (int ci = 0; ci < nc; ++ci) {
        int m = cands[ci].p;
        uint8_t t = cands[ci].tier;

        if (t == CT_FOUR || t == CT_FOUR_THREE) {
            int dsq = bd.get_four_def(m, att);
            if (dsq < 0) continue;
            bd.make_move(m, att);
            int res = 0;
            if (bd.b[dsq] == 0 && bd.ce[def][dsq].tier != CT_FIVE) {
                bd.make_move(dsq, def);
                int dummy = -1;
                // Fours don't branch, so keep depth high (cost 1)
                res = vct_or(bd, att, depth - 1, dummy);
                bd.unmake_move(dsq, def);
            }
            bd.unmake_move(m, att);
            if (time_up) return 0;
            if (res) {
                te = {h, (uint8_t)depth, 1, (uint8_t)m};
                win_move = m;
                return 1;
            }
        } else {
            // LIVE3 or DOUBLE_THREE
            // If defender ALREADY has WIN1 (LIVE4/4-4) and our move doesn't block it, skip!
            int l3defs[16], ndefs = 0;
            bd.get_live3_defs(m, att, l3defs, ndefs);
            bd.make_move(m, att);
            int res = 1;
            if (bd.tier_cnt[def][CT_FIVE] > 0 || bd.tier_cnt[def][CT_WIN1] > 0) {
                res = 0;
            } else {
                // If DOUBLE_THREE, defender can ONLY survive via counter-four OR a cell blocking BOTH live3s!
                int dmoves[64], nd = 0;
                uint8_t seen[CELLS] = {0};
                if (t == CT_DOUBLE_THREE) {
                    // Any cell in l3defs that blocks at least one live3; actually check all l3defs?
                    // Only a cell that leaves attacker without CT_WIN1! Wait: just test counter-fours + cells in l3defs
                    // (usually 0 cells block both, so if defender has no counter-four, instant win!)
                    // To be 100% sound, include l3defs that actually prevent immediate CT_WIN1 after playing q!
                    for (int i = 0; i < ndefs; ++i) {
                        int q = l3defs[i];
                        if (bd.b[q] == 0 && !seen[q]) {
                            seen[q] = 1;
                            dmoves[nd++] = q;
                        }
                    }
                } else {
                    for (int i = 0; i < ndefs; ++i) {
                        int q = l3defs[i];
                        if (bd.b[q] == 0 && !seen[q]) {
                            seen[q] = 1;
                            dmoves[nd++] = q;
                        }
                    }
                }
                // Defender counter-fours! Order counter-fours FIRST (most likely refutations -> fast fail-low!)
                int ordered[64], no = 0;
                for (int q = 0; q < CELLS; ++q) {
                    if (bd.b[q] == 0 &&
                        (bd.ce[def][q].tier == CT_FOUR || bd.ce[def][q].tier == CT_FOUR_THREE)) {
                        if (!seen[q]) seen[q] = 2;
                        else seen[q] = 3;
                        ordered[no++] = q;
                    }
                }
                // Then regular blocks (sort by highest opponent score / center to refute fastest)
                sort(dmoves, dmoves + nd, [&](int a, int b) {
                    return (bd.ce[def][a].score + bd.ce[att][a].score) >
                           (bd.ce[def][b].score + bd.ce[att][b].score);
                });
                for (int i = 0; i < nd; ++i) {
                    if (seen[dmoves[i]] == 1) ordered[no++] = dmoves[i];
                }

                for (int i = 0; i < no; ++i) {
                    int q = ordered[i];
                    bd.make_move(q, def);
                    int dummy = -1;
                    int sub = vct_or(bd, att, depth - 1, dummy);
                    bd.unmake_move(q, def);
                    if (time_up || !sub) { res = 0; break; }
                }
            }
            bd.unmake_move(m, att);
            if (time_up) return 0;
            if (res) {
                te = {h, (uint8_t)depth, 1, (uint8_t)m};
                win_move = m;
                return 1;
            }
        }
    }

    if (!time_up) {
        te = {h, (uint8_t)depth, 2, 0};
    }
    return 0;
}

static int find_vct(Board& bd, int att, int max_depth, int ms_limit, int& win_move) {
    auto saved_deadline = search_deadline;
    bool saved_tu = time_up;
    search_deadline = chrono::steady_clock::now() + chrono::milliseconds(ms_limit);
    time_up = false;
    int found = 0;
    for (int d = 1; d <= max_depth; d += 2) {
        int m = -1;
        if (vct_or(bd, att, d, m)) {
            win_move = m;
            found = d;
            break;
        }
        if (time_up) break;
    }
    search_deadline = saved_deadline;
    time_up = saved_tu;
    return found;
}

// ======================= ALPHA-BETA PVS =======================
static constexpr int INF = 10000000;
static constexpr int WIN_SCORE = 1000000;

static int killer[64][2];
static int history_tbl[2][CELLS];

static inline int evaluate(const Board& bd, int side) {
    int opp = side ^ 1;

    // Immediate tactical overrides (ONLY 100% proven immediate wins/losses!)
    if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - 1;
    if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - 2);
    if (bd.tier_cnt[opp][CT_FIVE] == 1) {
        return (bd.eval_sum[side] - bd.eval_sum[opp]) - 1200;
    }
    if (bd.tier_cnt[side][CT_WIN1] > 0) return WIN_SCORE - 3;

    // Positional + initiative evaluation (Freestyle favors attacker tempo heavily!)
    int s_val = bd.eval_sum[side];
    int o_val = bd.eval_sum[opp];

    // Extra bonuses for high-tier active shapes (tempo weighted!)
    s_val += bd.tier_cnt[side][CT_FOUR_THREE] * 2600
           + bd.tier_cnt[side][CT_DOUBLE_THREE] * 2200
           + bd.tier_cnt[side][CT_FOUR] * 240
           + bd.tier_cnt[side][CT_LIVE3] * 360
           + bd.tier_cnt[side][CT_DOUBLE_LIVE2] * 280;

    o_val += bd.tier_cnt[opp][CT_WIN1] * 1400
           + bd.tier_cnt[opp][CT_FOUR_THREE] * 800
           + bd.tier_cnt[opp][CT_DOUBLE_THREE] * 700
           + bd.tier_cnt[opp][CT_FOUR] * 120
           + bd.tier_cnt[opp][CT_LIVE3] * 180
           + bd.tier_cnt[opp][CT_DOUBLE_LIVE2] * 160;

    // Tempo scaling: side to move has ~1.18x initiative weight in Freestyle Gomoku
    return (s_val * 118) / 100 - o_val;
}

static int gen_moves(const Board& bd, int side, int ply, int tt_move, int* moves, int max_moves) {
    int opp = side ^ 1;

    // 1. Immediate FIVE
    if (bd.tier_cnt[side][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) {
                moves[0] = p;
                return 1;
            }
    }

    // 2. Must block opponent FIVE
    if (bd.tier_cnt[opp][CT_FIVE] > 0) {
        int n = 0;
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[opp][p].tier == CT_FIVE) moves[n++] = p;
        return n;
    }

    // 3. Immediate WIN1 (LIVE4 or DOUBLE_FOUR)
    if (bd.tier_cnt[side][CT_WIN1] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_WIN1) {
                moves[0] = p;
                return 1;
            }
    }

    // 4. If opponent has WIN1 (LIVE4/4-4), we MUST either play a FOUR/FOUR_THREE or block opp's WIN1/FOUR
    bool opp_urgent = (bd.tier_cnt[opp][CT_WIN1] > 0);
    struct Scored { int p; int sc; };
    Scored list[CELLS];
    int n = 0;

    if (opp_urgent) {
        for (int p = 0; p < CELLS; ++p) {
            if (bd.b[p] != 0 || bd.near_cnt[p] == 0) continue;
            uint8_t st = bd.ce[side][p].tier;
            uint8_t ot = bd.ce[opp][p].tier;
            if (ot >= CT_SLEEP3 || st >= CT_FOUR) {
                int sc = (p == tt_move ? 10000000 : 0) +
                         (ot == CT_WIN1 ? 500000 : 0) +
                         (st >= CT_FOUR ? 400000 : 0) +
                         bd.ce[side][p].score * 2 + bd.ce[opp][p].score * 3;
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

    // Normal candidate generation: cells within distance 2 of existing stones
    for (int p = 0; p < CELLS; ++p) {
        if (bd.b[p] != 0 || bd.near_cnt[p] == 0) continue;
        int sc = bd.ce[side][p].score * 13 / 10 + bd.ce[opp][p].score;
        if (p == tt_move) sc += 10000000;
        else if (ply < 64 && (p == killer[ply][0] || p == killer[ply][1])) sc += 50000;
        sc += history_tbl[side][p] / 16;
        list[n++] = {p, sc};
    }

    if (n == 0) {
        moves[0] = 7 * N + 7;
        return 1;
    }

    int lim = min(n, max_moves);
    partial_sort(list, list + lim, list + n, [](const Scored& a, const Scored& b) {
        return a.sc > b.sc;
    });
    for (int i = 0; i < lim; ++i) moves[i] = list[i].p;
    return lim;
}

static int pvs(Board& bd, int side, int depth, int alpha, int beta, int ply) {
    if (check_time()) return 0;

    // Immediate terminal checks
    if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - ply;
    int opp = side ^ 1;
    if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - ply - 1);
    if (bd.move_count >= CELLS) return 0;

    if (depth <= 0) {
        // Quick tactical VCF check at leaf if promising
        if (bd.tier_cnt[side][CT_WIN1] > 0 && bd.tier_cnt[opp][CT_FIVE] == 0)
            return WIN_SCORE - ply - 2;
        return evaluate(bd, side);
    }

    uint64_t h = bd.hash ^ (side ? zob_side : 0ULL);
    AbTTEntry& te = ab_tt[h & AB_TT_MASK];
    int tt_move = -1;
    if (te.key == h) {
        tt_move = te.best_move;
        if (te.depth >= depth) {
            int val = te.score;
            if (val > WIN_SCORE - 500) val -= ply;
            else if (val < -(WIN_SCORE - 500)) val += ply;
            if (te.flag == 0) return val;
            if (te.flag == 1 && val >= beta) return val;
            if (te.flag == 2 && val <= alpha) return val;
        }
    }

    int max_w = (ply == 0 ? 32 : (depth >= 5 ? 16 : (depth >= 3 ? 13 : 10)));
    int moves[40];
    int n = gen_moves(bd, side, ply, tt_move, moves, max_w);

    int orig_alpha = alpha;
    int best_val = -INF;
    int best_m = moves[0];

    for (int i = 0; i < n; ++i) {
        int m = moves[i];
        bool is_forcing = (bd.ce[side][m].tier == CT_FOUR || bd.ce[side][m].tier == CT_FOUR_THREE ||
                           bd.ce[opp][m].tier == CT_FIVE);
        int ext = (is_forcing && ply < 18 && n <= 4) ? 1 : 0;

        bd.make_move(m, side);
        int val;
        if (i == 0) {
            val = -pvs(bd, opp, depth - 1 + ext, -beta, -alpha, ply + 1);
        } else {
            // LMR for quiet late moves
            int red = (i >= 5 && depth >= 3 && !is_forcing && ext == 0) ? 1 : 0;
            val = -pvs(bd, opp, depth - 1 - red, -alpha - 1, -alpha, ply + 1);
            if (val > alpha && !time_up) {
                if (red > 0) val = -pvs(bd, opp, depth - 1, -alpha - 1, -alpha, ply + 1);
                if (val > alpha && val < beta && !time_up) {
                    val = -pvs(bd, opp, depth - 1 + ext, -beta, -alpha, ply + 1);
                }
            }
        }
        bd.unmake_move(m, side);

        if (time_up) return 0;
        if (val > best_val) {
            best_val = val;
            best_m = m;
            if (val > alpha) {
                alpha = val;
                if (alpha >= beta) {
                    if (ply < 64 && m != killer[ply][0]) {
                        killer[ply][1] = killer[ply][0];
                        killer[ply][0] = m;
                    }
                    history_tbl[side][m] += depth * depth;
                    break;
                }
            }
        }
    }

    int store_val = best_val;
    if (store_val > WIN_SCORE - 500) store_val += ply;
    else if (store_val < -(WIN_SCORE - 500)) store_val -= ply;

    uint8_t flag = 0;
    if (best_val <= orig_alpha) flag = 2;
    else if (best_val >= beta) flag = 1;
    te = {h, store_val, (int8_t)depth, flag, (uint8_t)best_m};
    return best_val;
}

int main(int argc, char** argv) {
    init_tables();
    init_geometry();
    init_center();

    int total_ms = 6000;
    int side = 0; // 0=Black, 1=White
    Board bd;
    bd.clear();

    // Parse args: --ms <N> --side <0|1> --black r,c ... --white r,c ...
    int mode = 0; // 1=black, 2=white
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--ms" && i + 1 < argc) { total_ms = atoi(argv[++i]); mode = 0; }
        else if (a == "--side" && i + 1 < argc) { side = atoi(argv[++i]); mode = 0; }
        else if (a == "--black") { mode = 1; }
        else if (a == "--white") { mode = 2; }
        else if (mode == 1 || mode == 2) {
            int r = -1, c = -1;
            if (sscanf(a.c_str(), "%d,%d", &r, &c) == 2 && r >= 0 && r < N && c >= 0 && c < N) {
                bd.make_move(r * N + c, mode - 1);
            }
        }
    }

    if (bd.move_count == 0) {
        printf("BEST 7 7 SCORE 1000 REASON OPENING\n");
        return 0;
    }

    int opp = side ^ 1;

    // Step 1: Immediate FIVE
    if (bd.tier_cnt[side][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) {
                printf("BEST %d %d SCORE %d REASON FIVE\n", p / N, p % N, WIN_SCORE);
                return 0;
            }
    }

    // Step 2: Check immediate VCF win for us
    {
        search_deadline = chrono::steady_clock::now() + chrono::milliseconds(400);
        time_up = false;
        int wm = -1;
        if (vcf_search(bd, side, 20, wm)) {
            printf("BEST %d %d SCORE %d REASON VCF\n", wm / N, wm % N, WIN_SCORE - 10);
            return 0;
        }
    }

    // Step 3: Check VCT win for us (up to 1500ms, depth 11)
    {
        int wm = -1;
        int d = find_vct(bd, side, 11, min(1800, total_ms / 3), wm);
        if (d > 0 && wm >= 0) {
            printf("BEST %d %d SCORE %d REASON VCT_D%d\n", wm / N, wm % N, WIN_SCORE - 50 - d, d);
            return 0;
        }
    }

    // Step 4: Iterative Deepening PVS with Root Anti-VCT Verification
    int root_moves[40];
    int n_root = gen_moves(bd, side, 0, -1, root_moves, 24);
    if (n_root == 1) {
        printf("BEST %d %d SCORE 0 REASON FORCED\n", root_moves[0] / N, root_moves[0] % N);
        return 0;
    }

    // Pre-filter root moves against opponent VCF + shallow VCT!
    bool opp_wins_after[40] = {false};
    int safe_count = 0;
    int vct_budget = min(1500, total_ms / 4);
    int per_move_ms = max(25, vct_budget / max(1, n_root));
    for (int i = 0; i < n_root; ++i) {
        int m = root_moves[i];
        bd.make_move(m, side);
        int owm = -1;
        int od = find_vct(bd, opp, 9, per_move_ms, owm);
        bd.unmake_move(m, side);
        if (od > 0) {
            opp_wins_after[i] = true;
        } else {
            safe_count++;
        }
    }

    // Keep safe moves if any exist; otherwise keep all (play longest resistance)
    int active_moves[40], n_active = 0;
    for (int i = 0; i < n_root; ++i) {
        if (safe_count == 0 || !opp_wins_after[i]) active_moves[n_active++] = root_moves[i];
    }

    int best_move = active_moves[0];
    int best_score = -INF;
    int root_scores[40];
    memset(root_scores, 0, sizeof(root_scores));
    memset(killer, -1, sizeof(killer));
    memset(history_tbl, 0, sizeof(history_tbl));

    int ab_ms = max(1000, total_ms - 2500);
    search_deadline = chrono::steady_clock::now() + chrono::milliseconds(ab_ms);
    time_up = false;
    nodes_visited = 0;

    int max_completed_d = 0;
    for (int d = 2; d <= 16; ++d) {
        int cur_best_m = active_moves[0];
        int cur_best_v = -INF;
        int alpha = -INF, beta = INF;

        for (int i = 0; i < n_active; ++i) {
            int m = active_moves[i];
            bd.make_move(m, side);
            int val;
            if (i == 0) {
                val = -pvs(bd, opp, d - 1, -beta, -alpha, 1);
            } else {
                val = -pvs(bd, opp, d - 1, -alpha - 1, -alpha, 1);
                if (val > alpha && !time_up) {
                    val = -pvs(bd, opp, d - 1, -beta, -alpha, 1);
                }
            }
            bd.unmake_move(m, side);
            if (time_up) break;
            root_scores[i] = val;
            if (val > cur_best_v) {
                cur_best_v = val;
                cur_best_m = m;
                if (val > alpha) alpha = val;
            }
        }
        if (time_up) break;

        best_move = cur_best_m;
        best_score = cur_best_v;
        max_completed_d = d;

        // Re-order active_moves by score for next iteration
        vector<pair<int, int>> ord;
        for (int i = 0; i < n_active; ++i) ord.push_back({root_scores[i], active_moves[i]});
        sort(ord.begin(), ord.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
        for (int i = 0; i < n_active; ++i) {
            active_moves[i] = ord[i].second;
            root_scores[i] = ord[i].first;
        }

        if (best_score > WIN_SCORE - 500) break;
    }

    // Final deep opponent-VCT double-check on top 3 moves
    for (int i = 0; i < min(n_active, 5); ++i) {
        int m = active_moves[i];
        bd.make_move(m, side);
        int owm = -1;
        int od = find_vct(bd, opp, 11, 250, owm);
        bd.unmake_move(m, side);
        if (od == 0) {
            best_move = m;
            best_score = root_scores[i];
            break;
        } else {
            fprintf(stderr, "FILTERED (%d,%d) opp VCT d=%d via (%d,%d)\n",
                    m / N, m % N, od, owm / N, owm % N);
        }
    }

    fprintf(stderr, "DEPTH=%d NODES=%llu SAFE=%d/%d TOP3:",
            max_completed_d, (unsigned long long)nodes_visited, safe_count, n_root);
    for (int i = 0; i < min(n_active, 5); ++i) {
        fprintf(stderr, " (%d,%d)=%d", active_moves[i] / N, active_moves[i] % N, root_scores[i]);
    }
    fprintf(stderr, "\n");

    printf("BEST %d %d SCORE %d REASON PVS_D%d\n",
           best_move / N, best_move % N, best_score, max_completed_d);
    return 0;
}
