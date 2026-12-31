#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <memory>
#include <mutex>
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
    uint8_t sub;       // richness count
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
        if (fcnt > 0) {
            e.pat = PAT_SLEEP3;
            e.sub = (uint8_t)min(fcnt, 4);
            pat_table[code] = e;
            continue;
        }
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

// Geometry & line descriptors (72 active lines of length >= 5, indexed within [4][29])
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
    for (int d = 0; d < 4; ++d) {
        for (int l = 0; l < 29; ++l) {
            wall_bb[d][l] = ~0u;
            line_len[d][l] = 0;
        }
    }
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
    uint64_t seed = 0x987654321fedcba0ULL;
    for (int s = 0; s < 2; ++s)
        for (int p = 0; p < CELLS; ++p) zob_key[s][p] = splitmix64(seed);
    zob_side = splitmix64(seed);
}

// Fast exact 1D line evaluator for a single line (length 5..15) for `side`.
// Scores ACTUAL existing non-overlapping segment threats on the line,
// naturally assigning 0 to blocked/dead segments (<5 cells) and properly valuing
// saved Sleep-3s, Live-3s, Live-2s, and flexible multi-stone open segments!
static inline int eval_single_line(uint32_t s_bits, uint32_t o_bits, int len) {
    if (len < 5) return 0;
    // Bits 5 .. 5+len-1 are the board cells
    s_bits >>= 5;
    o_bits >>= 5;
    if (s_bits == 0) return 0;

    int total = 0;
    int i = 0;
    while (i < len) {
        // Skip opponent stones
        while (i < len && ((o_bits >> i) & 1u)) ++i;
        int start = i;
        int stones = 0;
        while (i < len && !((o_bits >> i) & 1u)) {
            if ((s_bits >> i) & 1u) stones++;
            ++i;
        }
        int seg_len = i - start;
        if (seg_len < 5 || stones == 0) continue; // DEAD segment -> 0!
        if (stones == 1) {
            total += (seg_len >= 7 ? 2 : 0);
            continue;
        }

        // Segment [start, i) has seg_len >= 5 and stones >= 2, zero opp stones!
        // Compute exact threat profile of this segment in O(seg_len):
        uint32_t seg = (s_bits >> start) & ((1u << seg_len) - 1u);
        int win_spots = 0;
        bool has_five = false;
        int max_w5 = 0;
        int w5_cnt[6] = {0};

        // Check 5-windows
        for (int p = 0; p <= seg_len - 5; ++p) {
            int c = __builtin_popcount((seg >> p) & 0x1Fu);
            if (c > max_w5) max_w5 = c;
            w5_cnt[c]++;
            if (c == 5) has_five = true;
        }
        if (has_five) {
            total += 50000;
            continue;
        }

        // Count exact distinct empty spots in segment that complete a 5
        if (max_w5 == 4) {
            for (int p = 0; p < seg_len; ++p) {
                if (!((seg >> p) & 1u)) {
                    uint32_t t = seg | (1u << p);
                    // Check if t has 5 consecutive 1s around p
                    int lo = max(0, p - 4), hi = min(seg_len - 5, p);
                    for (int st = lo; st <= hi; ++st) {
                        if (((t >> st) & 0x1Fu) == 0x1Fu) {
                            win_spots++;
                            break;
                        }
                    }
                }
            }
            if (win_spots >= 2) {
                total += 25000; // LIVE4 / inline double-four!
            } else {
                // Single FOUR (blocked 4 / jump 4). Modest bonus + extra if also has 3s
                total += 720 + (w5_cnt[3] > 1 ? 120 : 0);
            }
            continue;
        }

        if (max_w5 == 3) {
            // Exact O(seg_len) LIVE3 check: a 6-window can become .XXXX. (0x1E) in 1 move
            // iff outer bits are 0 and popcount == 3 (0x0E, 0x1C, 0x16, 0x1A).
            int l3_wins = 0;
            if (seg_len >= 6) {
                for (int p = 0; p <= seg_len - 6; ++p) {
                    uint32_t w6 = (seg >> p) & 0x3Fu;
                    if (w6 == 0x0Eu || w6 == 0x1Cu || w6 == 0x16u || w6 == 0x1Au) l3_wins++;
                }
            }
            if (l3_wins >= 2) {
                total += 1750; // pure open three ..XXX..
            } else if (l3_wins == 1) {
                total += 1350; // broken live three .X.XX. or 1-sided O.XXX..
            } else {
                // Saved SLEEP3 (valuable threat ammo â€” lost if prematurely burned!)
                total += 390 + min(w5_cnt[3] - 1, 2) * 85;
            }
            continue;
        }

        if (max_w5 == 2) {
            // Distinguish strong LIVE2 (..XX.., .X.X., .X..X.) from SLEEP2 (OXX...)
            // Check if there exists a 6-window with 2 stones and both outer ends empty!
            int open2_score = 0;
            if (seg_len >= 6) {
                for (int p = 0; p <= seg_len - 6; ++p) {
                    uint32_t w6 = (seg >> p) & 0x3Fu;
                    if ((w6 & 1u) == 0 && (w6 & 32u) == 0) {
                        int c = __builtin_popcount(w6);
                        if (c == 2) {
                            // ..XX.. has inner bits 0b001100 (12), 0b011000 (24), 0b000110 (6)
                            if (w6 == 0x0Cu || w6 == 0x18u || w6 == 0x06u) open2_score = max(open2_score, 260);
                            else if (w6 == 0x14u || w6 == 0x0Au) open2_score = max(open2_score, 210); // .X.X..
                            else open2_score = max(open2_score, 145); // .X..X.
                        }
                    }
                }
            }
            if (open2_score > 0) {
                total += open2_score + min(w5_cnt[2] - 1, 3) * 28;
            } else {
                total += 55 + min(w5_cnt[2] - 1, 2) * 18;
            }
        }
    }
    return total;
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

struct CellEval {
    uint8_t tier;
    uint16_t order_sc; // move ordering score
    uint16_t fork_sc;  // positional fork-synergy score (ONLY real multi-line combos!)
    uint8_t pat[4];
    uint16_t def_mask[4];
};

struct Board {
    uint8_t b[CELLS]; // 0=empty, 1=Black(0), 2=White(1)
    uint32_t bb[2][4][29];
    int16_t line_sc[2][4][29];
    int line_eval[2];
    int fork_eval[2];
    int stone_pos_eval[2];
    uint8_t near_cnt[CELLS];
    CellEval ce[2][CELLS];
    int tier_cnt[2][11];
    uint64_t hash;
    int move_count;

    void clear() {
        memset(b, 0, sizeof(b));
        memset(bb, 0, sizeof(bb));
        memset(line_sc, 0, sizeof(line_sc));
        memset(near_cnt, 0, sizeof(near_cnt));
        memset(tier_cnt, 0, sizeof(tier_cnt));
        line_eval[0] = line_eval[1] = 0;
        fork_eval[0] = fork_eval[1] = 0;
        stone_pos_eval[0] = stone_pos_eval[1] = 0;
        hash = 0;
        move_count = 0;
        for (int s = 0; s < 2; ++s) {
            for (int p = 0; p < CELLS; ++p) {
                ce[s][p].tier = CT_NONE;
                ce[s][p].order_sc = 0;
                ce[s][p].fork_sc = 0;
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
            fork_eval[s] -= cur.fork_sc;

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
                    case PAT_LIVE3:  c_l3++;   osc += 750 + pe.sub * 80; break;
                    case PAT_SLEEP3: c_s3++;   osc += 220 + pe.sub * 35; break;
                    case PAT_LIVE2:  c_l2++;   osc += 160 + pe.sub * 35; break;
                    case PAT_SLEEP2: c_s2++;   osc += 30 + pe.sub * 8; break;
                    default: break;
                }
            }

            uint8_t tier = CT_NONE;
            int fsc = 0; // ONLY multi-direction tactical fork synergy!
            if (c_five > 0) {
                tier = CT_FIVE;
            } else if (c_l4 > 0 || c_f >= 2) {
                tier = CT_WIN1;
                osc += 7000;
                fsc = 1200;
            } else if (c_f >= 1 && c_l3 >= 1) {
                tier = CT_FOUR_THREE;
                osc += 5000;
                fsc = 950;
            } else if (c_l3 >= 2) {
                tier = CT_DOUBLE_THREE;
                osc += 4600;
                fsc = 880;
            } else if (c_f >= 1) {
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
                osc += 450 + (c_l2 - 2) * 200 + c_s3 * 140;
                fsc = 260 + (c_l2 - 2) * 140 + c_s3 * 90;
            } else if (c_s3 >= 1) {
                tier = CT_SLEEP3;
                if (c_s3 >= 2) { osc += 200; fsc += 130; }
                if (c_l2 >= 1) { osc += 220; fsc += 150; }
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
            tier_cnt[s][tier]++;
            fork_eval[s] += fsc;
        }
    }

    inline void update_lines_at(int p) {
        for (int d = 0; d < 4; ++d) {
            uint8_t lid = cell_lid[d][p];
            int len = line_len[d][lid];
            if (len < 5) continue;
            uint32_t b0 = bb[0][d][lid];
            uint32_t b1 = bb[1][d][lid];
            int s0 = eval_single_line(b0, b1, len);
            int s1 = eval_single_line(b1, b0, len);
            line_eval[0] += s0 - line_sc[0][d][lid];
            line_eval[1] += s1 - line_sc[1][d][lid];
            line_sc[0][d][lid] = (int16_t)s0;
            line_sc[1][d][lid] = (int16_t)s1;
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
        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]--;
            fork_eval[s] -= ce[s][p].fork_sc;
        }
        b[p] = (uint8_t)(side + 1);
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] |= (1u << cell_pos[d][p]);
        stone_pos_eval[side] += center_bonus[p];
        hash ^= zob_key[side][p];
        move_count++;

        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        for (int nr = r0; nr <= r1; ++nr)
            for (int nc = c0; nc <= c1; ++nc)
                near_cnt[nr * N + nc]++;

        update_lines_at(p);
        update_neighborhood(p);
    }

    void unmake_move(int p, int side) {
        b[p] = 0;
        for (int d = 0; d < 4; ++d)
            bb[side][d][cell_lid[d][p]] &= ~(1u << cell_pos[d][p]);
        stone_pos_eval[side] -= center_bonus[p];
        hash ^= zob_key[side][p];
        move_count--;

        int r = p / N, c = p % N;
        int r0 = max(0, r - 2), r1 = min(N - 1, r + 2);
        int c0 = max(0, c - 2), c1 = min(N - 1, c + 2);
        for (int nr = r0; nr <= r1; ++nr)
            for (int nc = c0; nc <= c1; ++nc)
                near_cnt[nr * N + nc]--;

        for (int s = 0; s < 2; ++s) {
            tier_cnt[s][ce[s][p].tier]++;
            fork_eval[s] += ce[s][p].fork_sc;
        }
        update_lines_at(p);
        recompute_cell(p);
        update_neighborhood(p);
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

    // Collect ALL exact defense squares when `opp` ALREADY has CT_WIN1 on the board
    // (i.e., `opp` has an unblocked live-3 on the board!)
    void get_urgent_live3_blocks(int opp, uint8_t mark[CELLS]) const {
        for (int p = 0; p < CELLS; ++p) {
            if (b[p] == 0 && ce[opp][p].tier == CT_WIN1) {
                mark[p] = 1;
                // Also mark empty cells on the same line within distance 4 that belong to that live-3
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

// ======================= VCF SOLVER (Thread-Local) =======================
struct VcfTTEntry {
    uint64_t key;
    uint8_t depth;
    uint8_t result; // 1=win, 2=fail
    uint8_t move;
};

struct VcfSolver {
    static constexpr int SIZE = 1 << 18;
    static constexpr int MASK = SIZE - 1;
    vector<VcfTTEntry> tt;
    chrono::steady_clock::time_point deadline;
    bool timed_out = false;
    uint64_t nodes = 0;

    VcfSolver() : tt(SIZE, {0, 0, 0, 0}) {}

    inline bool tick() {
        if ((++nodes & 4095u) == 0) {
            if (chrono::steady_clock::now() >= deadline) timed_out = true;
        }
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
            if (res) {
                te = {h, (uint8_t)depth, 1, (uint8_t)m};
                win_move = m;
                return 1;
            }
        }
        if (!timed_out) te = {h, (uint8_t)depth, 2, 0};
        return 0;
    }

    // Fast depth-limited VCF without TT clearing (for leaf quiescence)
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

// ======================= DF-PN VCT SOLVER =======================
// 100% mathematically sound Depth-First Proof-Number Search for Freestyle VCT.
static constexpr uint32_t PN_INF = 100000000u;

struct DfpnEntry {
    uint64_t key;
    uint32_t pn;
    uint32_t dn;
    uint8_t best_move;
    uint8_t flags;
};

struct DfpnSolver {
    vector<DfpnEntry> tt;
    size_t mask;
    VcfSolver vcf;
    chrono::steady_clock::time_point deadline;
    bool timed_out = false;
    uint64_t nodes = 0;
    int max_att_depth = 14; // attacker threat moves (= 28 plies!)

    explicit DfpnSolver(size_t pow2_entries = 19) {
        size_t sz = (size_t)1 << pow2_entries;
        tt.assign(sz, {0, 1, 1, 0, 0});
        mask = sz - 1;
    }

    void clear_tt() {
        memset(tt.data(), 0, tt.size() * sizeof(DfpnEntry));
    }

    inline bool check_stop() {
        if ((++nodes & 1023u) == 0) {
            if (chrono::steady_clock::now() >= deadline) timed_out = true;
        }
        return timed_out;
    }

    inline void tt_lookup(uint64_t h, uint32_t& pn, uint32_t& dn, uint8_t& bm) const {
        const DfpnEntry& e = tt[h & mask];
        if (e.key == h) {
            pn = e.pn;
            dn = e.dn;
            bm = e.best_move;
        } else {
            pn = 1;
            dn = 1;
            bm = 255;
        }
    }

    inline void tt_store(uint64_t h, uint32_t pn, uint32_t dn, uint8_t bm) {
        DfpnEntry& e = tt[h & mask];
        // Prefer keeping proven/disproven entries or deeper entries; overwrite freely in same search
        e.key = h;
        e.pn = pn;
        e.dn = dn;
        e.best_move = bm;
    }

    static inline uint32_t add_sat(uint32_t a, uint32_t b) {
        uint64_t s = (uint64_t)a + b;
        return s >= PN_INF ? PN_INF : (uint32_t)s;
    }

    // Mix depth into key ONLY when disproven by depth cap? Better: include remaining depth bucket?
    // Actually in fixed max_att_depth search, keying by (hash ^ (att ? zob_side : 0) ^ depth_salt[rem_d])
    // guarantees 100% soundness with zero depth-limit GHI artifacts!
    static uint64_t depth_salt[64];
    static void init_salts() {
        static bool done = false;
        if (done) return;
        uint64_t s = 0xdeadbeefcafebabeULL;
        for (int i = 0; i < 64; ++i) depth_salt[i] = splitmix64(s);
        done = true;
    }

    // OR node: attacker `att` to move, `rem` attacker moves remaining.
    void mid_or(Board& bd, int att, int rem, uint32_t th_pn, uint32_t th_dn,
                uint32_t& out_pn, uint32_t& out_dn, uint8_t& out_bm) {
        if (check_stop()) { out_pn = 1; out_dn = 1; out_bm = 255; return; }
        int def = att ^ 1;
        uint64_t h = bd.hash ^ (att ? zob_side : 0ULL) ^ depth_salt[rem & 63];

        // 1. Immediate FIVE
        if (bd.tier_cnt[att][CT_FIVE] > 0) {
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_FIVE) {
                    out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)p;
                    tt_store(h, 0, PN_INF, out_bm);
                    return;
                }
        }
        if (rem <= 0) {
            out_pn = PN_INF; out_dn = 0; out_bm = 255;
            tt_store(h, PN_INF, 0, 255);
            return;
        }

        // 2. Check TT
        tt_lookup(h, out_pn, out_dn, out_bm);
        if (out_pn >= th_pn || out_dn >= th_dn) return;

        // 3. If defender has FIVE, attacker MUST block it
        struct MoveInfo { int m; uint8_t tier; int dsq; int key; };
        MoveInfo cands[80];
        int nc = 0;

        if (bd.tier_cnt[def][CT_FIVE] > 0) {
            if (bd.tier_cnt[def][CT_FIVE] >= 2) {
                out_pn = PN_INF; out_dn = 0; out_bm = 255;
                tt_store(h, PN_INF, 0, 255);
                return;
            }
            int must = -1;
            for (int p = 0; p < CELLS; ++p)
                if (bd.b[p] == 0 && bd.ce[def][p].tier == CT_FIVE) { must = p; break; }
            uint8_t t = bd.ce[att][must].tier;
            if (t == CT_WIN1) {
                out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)must;
                tt_store(h, 0, PN_INF, out_bm);
                return;
            }
            if (t >= CT_LIVE3) {
                int dsq = (t == CT_FOUR || t == CT_FOUR_THREE) ? bd.get_four_def(must, att) : -1;
                cands[nc++] = {must, t, dsq, 100000};
            } else {
                // Even if the forced block itself isn't a new threat, attacker may STILL have an
                // unblocked Live-3 on the board (i.e. tier_cnt[att][CT_WIN1] > 0 after playing must)!
                bd.make_move(must, att);
                bool still_has_live3 = (bd.tier_cnt[att][CT_WIN1] > 0);
                if (still_has_live3 && bd.tier_cnt[def][CT_FIVE] == 0 && bd.tier_cnt[def][CT_WIN1] == 0) {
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
                out_pn = PN_INF; out_dn = 0; out_bm = 255;
                tt_store(h, PN_INF, 0, 255);
                return;
            }
        } else {
            // 4. Attacker has LIVE4 / DOUBLE_FOUR -> immediate win!
            if (bd.tier_cnt[att][CT_WIN1] > 0) {
                for (int p = 0; p < CELLS; ++p)
                    if (bd.b[p] == 0 && bd.ce[att][p].tier == CT_WIN1) {
                        out_pn = 0; out_dn = PN_INF; out_bm = (uint8_t)p;
                        tt_store(h, 0, PN_INF, out_bm);
                        return;
                    }
            }
            // 5. Fast VCF check! (Finds forced 4-sequences immediately!)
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

            if (rem <= 1) {
                // Only 1 attacker move left and no immediate WIN1/VCF -> cannot win with a LIVE3
                out_pn = PN_INF; out_dn = 0; out_bm = 255;
                tt_store(h, PN_INF, 0, 255);
                return;
            }

            // Generate all threat moves: FOUR_THREE, DOUBLE_THREE, FOUR, LIVE3
            for (int p = 0; p < CELLS; ++p) {
                if (bd.b[p] != 0) continue;
                uint8_t t = bd.ce[att][p].tier;
                if (t >= CT_LIVE3) {
                    int dsq = (t == CT_FOUR || t == CT_FOUR_THREE) ? bd.get_four_def(p, att) : -1;
                    int k = t * 10000 + bd.ce[att][p].order_sc + bd.ce[def][p].order_sc / 2;
                    cands[nc++] = {p, t, dsq, k};
                }
            }
            if (nc == 0) {
                out_pn = PN_INF; out_dn = 0; out_bm = 255;
                tt_store(h, PN_INF, 0, 255);
                return;
            }
            sort(cands, cands + nc, [](const MoveInfo& a, const MoveInfo& b) { return a.key > b.key; });
        }

        // Precompute child AND-node hashes and lookup initial (pn, dn)
        uint32_t c_pn[80], c_dn[80];
        for (int i = 0; i < nc; ++i) {
            int m = cands[i].m;
            // Hash after attacker plays m (defender to move, rem-1 attacker moves left)
            uint64_t ch = (bd.hash ^ zob_key[att][m]) ^ (def ? zob_side : 0ULL) ^ depth_salt[(rem - 1) & 63];
            uint8_t dummy;
            tt_lookup(ch, c_pn[i], c_dn[i], dummy);
            // Slight initial bias favoring Fours/Double-threes over wide Live-3s when unseen
            if (c_pn[i] == 1 && c_dn[i] == 1 && tt[ch & mask].key != ch) {
                if (cands[i].tier == CT_LIVE3) c_pn[i] = 2;
            }
        }

        while (!timed_out) {
            uint32_t min_pn = PN_INF, second_pn = PN_INF;
            uint32_t sum_dn = 0;
            int best_i = 0;
            for (int i = 0; i < nc; ++i) {
                sum_dn = add_sat(sum_dn, c_dn[i]);
                if (c_pn[i] < min_pn) {
                    second_pn = min_pn;
                    min_pn = c_pn[i];
                    best_i = i;
                } else if (c_pn[i] < second_pn) {
                    second_pn = c_pn[i];
                }
            }

            out_pn = min_pn;
            out_dn = sum_dn;
            out_bm = (uint8_t)cands[best_i].m;

            if (min_pn == 0 || sum_dn == 0 || min_pn >= th_pn || sum_dn >= th_dn) {
                tt_store(h, out_pn, out_dn, out_bm);
                return;
            }

            // 1 + epsilon threshold for best child
            uint32_t eps_pn = (second_pn >= PN_INF) ? PN_INF : add_sat(second_pn, max(1u, second_pn / 4u));
            uint32_t child_th_pn = min(th_pn, eps_pn);
            uint32_t child_th_dn = (th_dn >= PN_INF) ? PN_INF : add_sat(th_dn - sum_dn, c_dn[best_i]);

            int m = cands[best_i].m;
            uint8_t t = cands[best_i].tier;
            int dsq = cands[best_i].dsq;

            int l3defs[16], nl3 = 0;
            if (t == CT_LIVE3 || t == CT_DOUBLE_THREE) {
                bd.get_live3_defs(m, att, l3defs, nl3);
            }

            bd.make_move(m, att);
            uint32_t npn = 1, ndn = 1;
            mid_and(bd, att, rem - 1, t, dsq, l3defs, nl3, child_th_pn, child_th_dn, npn, ndn);
            bd.unmake_move(m, att);

            if (timed_out) return;
            c_pn[best_i] = npn;
            c_dn[best_i] = ndn;
        }
    }

    // AND node: defender `def = att^1` to move against attacker's threat `tier`.
    void mid_and(Board& bd, int att, int rem, uint8_t att_tier, int four_dsq,
                 const int* l3defs, int nl3,
                 uint32_t th_pn, uint32_t th_dn,
                 uint32_t& out_pn, uint32_t& out_dn) {
        if (check_stop()) { out_pn = 1; out_dn = 1; return; }
        int def = att ^ 1;
        uint64_t h = bd.hash ^ (def ? zob_side : 0ULL) ^ depth_salt[rem & 63];

        // 1. Check defender immediate win/refutation
        if (att_tier == CT_FOUR || att_tier == CT_FOUR_THREE) {
            if (four_dsq < 0 || bd.b[four_dsq] != 0 || bd.ce[def][four_dsq].tier == CT_FIVE) {
                out_pn = PN_INF; out_dn = 0;
                tt_store(h, PN_INF, 0, 255);
                return;
            }
            // Defender has ONLY ONE forced move: four_dsq!
            bd.make_move(four_dsq, def);
            uint8_t bm = 255;
            mid_or(bd, att, rem, th_pn, th_dn, out_pn, out_dn, bm);
            bd.unmake_move(four_dsq, def);
            if (!timed_out) tt_store(h, out_pn, out_dn, (uint8_t)four_dsq);
            return;
        }

        // Attacker played LIVE3 or DOUBLE_THREE:
        // If defender ALREADY has FIVE or WIN1 (LIVE4/4-4), defender refutes immediately!
        if (bd.tier_cnt[def][CT_FIVE] > 0 || bd.tier_cnt[def][CT_WIN1] > 0) {
            out_pn = PN_INF; out_dn = 0;
            tt_store(h, PN_INF, 0, 255);
            return;
        }

        uint8_t dummy_bm = 255;
        tt_lookup(h, out_pn, out_dn, dummy_bm);
        if (out_pn >= th_pn || out_dn >= th_dn) return;

        // Collect ALL legal defenses for defender:
        // (a) Counter-fours (ordered first â€” fastest disproofs!)
        // (b) Exact live-3 block squares from l3defs
        int dmoves[64], nd = 0;
        uint8_t seen[CELLS] = {0};

        for (int q = 0; q < CELLS; ++q) {
            if (bd.b[q] == 0 && (bd.ce[def][q].tier == CT_FOUR || bd.ce[def][q].tier == CT_FOUR_THREE)) {
                seen[q] = 1;
                dmoves[nd++] = q;
            }
        }
        int reg_start = nd;
        for (int i = 0; i < nl3; ++i) {
            int q = l3defs[i];
            if (bd.b[q] == 0 && !seen[q]) {
                seen[q] = 1;
                dmoves[nd++] = q;
            }
        }
        if (nd == 0) {
            // Defender has ZERO defenses! Proven win!
            out_pn = 0; out_dn = PN_INF;
            tt_store(h, 0, PN_INF, 255);
            return;
        }
        sort(dmoves + reg_start, dmoves + nd, [&](int a, int b) {
            return (bd.ce[def][a].order_sc + bd.ce[att][a].order_sc) >
                   (bd.ce[def][b].order_sc + bd.ce[att][b].order_sc);
        });

        uint32_t c_pn[64], c_dn[64];
        for (int i = 0; i < nd; ++i) {
            int q = dmoves[i];
            uint64_t ch = (bd.hash ^ zob_key[def][q]) ^ (att ? zob_side : 0ULL) ^ depth_salt[rem & 63];
            uint8_t dm;
            tt_lookup(ch, c_pn[i], c_dn[i], dm);
        }

        while (!timed_out) {
            uint32_t sum_pn = 0;
            uint32_t min_dn = PN_INF, second_dn = PN_INF;
            int best_i = 0;
            for (int i = 0; i < nd; ++i) {
                sum_pn = add_sat(sum_pn, c_pn[i]);
                if (c_dn[i] < min_dn) {
                    second_dn = min_dn;
                    min_dn = c_dn[i];
                    best_i = i;
                } else if (c_dn[i] < second_dn) {
                    second_dn = c_dn[i];
                }
            }

            out_pn = sum_pn;
            out_dn = min_dn;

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
            c_pn[best_i] = npn;
            c_dn[best_i] = ndn;
        }
    }

    // Returns 1 if PROVEN WIN (sets win_move), -1 if PROVEN NO-WIN within max_depth, 0 if timeout/unknown
    int solve(Board& bd, int att, int max_depth, int ms_limit, int& win_move) {
        init_salts();
        clear_tt();
        deadline = chrono::steady_clock::now() + chrono::milliseconds(ms_limit);
        timed_out = false;
        nodes = 0;
        max_att_depth = max_depth;

        uint32_t pn = 1, dn = 1;
        uint8_t bm = 255;
        mid_or(bd, att, max_depth, PN_INF, PN_INF, pn, dn, bm);
        if (pn == 0 && bm < CELLS) {
            win_move = bm;
            return 1;
        }
        if (dn == 0 && !timed_out) return -1;
        return 0;
    }
};

uint64_t DfpnSolver::depth_salt[64];

// ======================= SHARED LOCKLESS TT FOR LAZY SMP PVS =======================
static constexpr int INF = 10000000;
static constexpr int WIN_SCORE = 1000000;

struct SharedTTEntry {
    atomic<uint64_t> key_xor;
    atomic<uint64_t> data;
};

static constexpr size_t AB_TT_SIZE = 1u << 23; // 8,388,608 entries = 128 MB!
static constexpr size_t AB_TT_MASK = AB_TT_SIZE - 1;
static unique_ptr<SharedTTEntry[]> ab_tt;

static inline uint64_t pack_tt(int32_t score, int8_t depth, uint8_t flag, uint8_t best_move) {
    uint64_t s = (uint32_t)score;
    uint64_t d = (uint8_t)depth;
    return s | (d << 32) | ((uint64_t)flag << 40) | ((uint64_t)best_move << 48);
}

static inline void unpack_tt(uint64_t val, int32_t& score, int8_t& depth, uint8_t& flag, uint8_t& best_move) {
    score = (int32_t)(uint32_t)(val & 0xFFFFFFFFULL);
    depth = (int8_t)(uint8_t)((val >> 32) & 0xFFu);
    flag = (uint8_t)((val >> 40) & 0xFFu);
    best_move = (uint8_t)((val >> 48) & 0xFFu);
}

static inline bool tt_probe(uint64_t h, int32_t& score, int8_t& depth, uint8_t& flag, uint8_t& best_move) {
    const SharedTTEntry& e = ab_tt[h & AB_TT_MASK];
    uint64_t d = e.data.load(memory_order_relaxed);
    uint64_t k = e.key_xor.load(memory_order_relaxed);
    if ((k ^ d) == h) {
        unpack_tt(d, score, depth, flag, best_move);
        return true;
    }
    return false;
}

static inline void tt_save(uint64_t h, int32_t score, int8_t depth, uint8_t flag, uint8_t best_move) {
    SharedTTEntry& e = ab_tt[h & AB_TT_MASK];
    uint64_t old_d = e.data.load(memory_order_relaxed);
    uint64_t old_k = e.key_xor.load(memory_order_relaxed);
    if ((old_k ^ old_d) == h) {
        int32_t os; int8_t od; uint8_t of, ob;
        unpack_tt(old_d, os, od, of, ob);
        if (od > depth && flag != 0) return;
    }
    uint64_t nd = pack_tt(score, depth, flag, best_move);
    e.data.store(nd, memory_order_relaxed);
    e.key_xor.store(h ^ nd, memory_order_relaxed);
}

// ======================= EVALUATION FUNCTION (v2) =======================
static inline int evaluate_v2(const Board& bd, int side) {
    int opp = side ^ 1;
    if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - 1;
    if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - 2);
    if (bd.tier_cnt[side][CT_WIN1] > 0 && bd.tier_cnt[opp][CT_FIVE] == 0) return WIN_SCORE - 3;

    // 1. Exact 72-line existing structural patterns
    int s_line = bd.line_eval[side];
    int o_line = bd.line_eval[opp];

    // 2. Multi-direction fork synergies (3-3, 4-3, 3-2, 2-2)
    int s_fork = bd.fork_eval[side];
    int o_fork = bd.fork_eval[opp];

    // 3. Extra immediate tactical potential for side to move
    int s_tact = bd.tier_cnt[side][CT_FOUR_THREE] * 1400
               + bd.tier_cnt[side][CT_DOUBLE_THREE] * 1250
               + bd.tier_cnt[side][CT_LIVE3] * 180
               + bd.tier_cnt[side][CT_DOUBLE_LIVE2] * 160;

    int o_tact = bd.tier_cnt[opp][CT_WIN1] * 900
               + bd.tier_cnt[opp][CT_FOUR_THREE] * 550
               + bd.tier_cnt[opp][CT_DOUBLE_THREE] * 480
               + bd.tier_cnt[opp][CT_LIVE3] * 90
               + bd.tier_cnt[opp][CT_DOUBLE_LIVE2] * 80;

    int s_tot = s_line + (s_fork * 7) / 10 + s_tact + bd.stone_pos_eval[side];
    int o_tot = o_line + (o_fork * 5) / 10 + o_tact + bd.stone_pos_eval[opp];

    // Freestyle initiative tempo multiplier (~1.16x for side to move)
    return (s_tot * 116) / 100 - o_tot;
}

// ======================= PARALLEL WORKER (LAZY SMP PVS + QSEARCH) =======================
static atomic<bool> global_stop(false);
static atomic<uint64_t> global_nodes(0);

struct Worker {
    int tid;
    Board bd;
    VcfSolver vcf;
    int killer[64][2];
    int history[2][CELLS];
    uint64_t local_nodes = 0;

    explicit Worker(int id, const Board& init_bd) : tid(id), bd(init_bd) {
        memset(killer, -1, sizeof(killer));
        memset(history, 0, sizeof(history));
    }

    inline bool check_stop() {
        if ((++local_nodes & 4095u) == 0) {
            global_nodes.fetch_add(4096, memory_order_relaxed);
            if (global_stop.load(memory_order_relaxed)) return true;
        }
        return global_stop.load(memory_order_relaxed);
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

        // If opponent has an active Live-3 (CT_WIN1 > 0), ONLY exact blocks + counter-fours are legal survivals!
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

        // Normal candidate generation: distance <= 2 from existing stones
        for (int p = 0; p < CELLS; ++p) {
            if (bd.b[p] != 0 || bd.near_cnt[p] == 0) continue;
            int sc = (bd.ce[side][p].order_sc * 13) / 10 + bd.ce[opp][p].order_sc;
            if (p == tt_move) sc += 10000000;
            else if (ply < 64 && (p == killer[ply][0] || p == killer[ply][1])) sc += 80000;
            sc += history[side][p] / 8;
            // Mild diversity jitter for helper threads on quiet moves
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

    // Tactical quiescence: resolve forced Four blocks, Live-3 defenses, and quick VCFs!
    int qsearch(int side, int alpha, int beta, int ply, int qply) {
        if (check_stop()) return 0;
        int opp = side ^ 1;

        if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - ply;
        if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - ply - 1);

        // Must resolve forced block of opponent FIVE!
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

        // If opponent has an unblocked Live-3 (CT_WIN1), resolve it before static eval!
        if (bd.tier_cnt[opp][CT_WIN1] > 0 && qply < 4) {
            bool dummy = false;
            int moves[16];
            int n = gen_moves(side, ply, -1, moves, 10, dummy);
            int best = -INF;
            for (int i = 0; i < n; ++i) {
                bd.make_move(moves[i], side);
                int val = -qsearch(opp, -beta, -alpha, ply + 1, qply + 1);
                bd.unmake_move(moves[i], side);
                if (global_stop.load(memory_order_relaxed)) return 0;
                if (val > best) best = val;
                if (val > alpha) {
                    alpha = val;
                    if (alpha >= beta) return alpha;
                }
            }
            return best;
        }

        // Fast depth-2 leaf VCF check (catches immediate 4 -> LIVE4/4-4 combos in O(1))
        if (qply == 0 && (bd.tier_cnt[side][CT_FOUR] + bd.tier_cnt[side][CT_FOUR_THREE] > 0)) {
            if (vcf.quick_vcf(bd, side, 2)) return WIN_SCORE - ply - 4;
        }

        return evaluate_v2(bd, side);
    }

    int pvs(int side, int depth, int alpha, int beta, int ply) {
        if (check_stop()) return 0;
        int opp = side ^ 1;

        if (bd.tier_cnt[side][CT_FIVE] > 0) return WIN_SCORE - ply;
        if (bd.tier_cnt[opp][CT_FIVE] >= 2) return -(WIN_SCORE - ply - 1);
        if (bd.move_count >= CELLS) return 0;

        if (depth <= 0) {
            return qsearch(side, alpha, beta, ply, 0);
        }

        uint64_t h = bd.hash ^ (side ? zob_side : 0ULL);
        int tt_move = -1;
        {
            int32_t ts; int8_t td; uint8_t tf, tbm;
            if (tt_probe(h, ts, td, tf, tbm)) {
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
        int max_w = (ply == 0 ? 32 : (depth >= 7 ? 18 : (depth >= 4 ? 15 : 11)));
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
                int red = 0;
                if (i >= 4 && depth >= 3 && !is_forcing && ext == 0) {
                    red = 1 + (i >= 10 && depth >= 6 ? 1 : 0);
                }
                val = -pvs(opp, depth - 1 - red, -alpha - 1, -alpha, ply + 1);
                if (val > alpha && !global_stop.load(memory_order_relaxed)) {
                    if (red > 0) val = -pvs(opp, depth - 1, -alpha - 1, -alpha, ply + 1);
                    if (val > alpha && val < beta && !global_stop.load(memory_order_relaxed)) {
                        val = -pvs(opp, depth - 1 + ext, -beta, -alpha, ply + 1);
                    }
                }
            }
            bd.unmake_move(m, side);

            if (global_stop.load(memory_order_relaxed)) return 0;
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
                        history[side][m] += depth * depth;
                        break;
                    }
                }
            }
        }

        int store_val = best_val;
        if (store_val > WIN_SCORE - 500) store_val += ply;
        else if (store_val < -(WIN_SCORE - 500)) store_val -= ply;
        uint8_t flag = (best_val <= orig_alpha) ? 2 : ((best_val >= beta) ? 1 : 0);
        tt_save(h, store_val, (int8_t)depth, flag, (uint8_t)best_m);
        return best_val;
    }
};

int main(int argc, char** argv) {
    init_tables();
    init_geometry();
    DfpnSolver::init_salts();
    ab_tt.reset(new SharedTTEntry[AB_TT_SIZE]);
    for (size_t i = 0; i < AB_TT_SIZE; ++i) {
        ab_tt[i].key_xor.store(0, memory_order_relaxed);
        ab_tt[i].data.store(0, memory_order_relaxed);
    }

    int total_ms = 25000;
    int threads = max(1, (int)thread::hardware_concurrency());
    int side = 0;
    int vct_ms = 8000;
    int vct_depth = 14; // 14 attacker moves = 28 plies!
    int def_vct_depth = 10; // 20 plies opponent defense check
    Board bd;
    bd.clear();

    int mode = 0;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (a == "--ms" && i + 1 < argc) { total_ms = atoi(argv[++i]); mode = 0; }
        else if (a == "--vct-ms" && i + 1 < argc) { vct_ms = atoi(argv[++i]); mode = 0; }
        else if (a == "--vct-depth" && i + 1 < argc) { vct_depth = atoi(argv[++i]); mode = 0; }
        else if (a == "--threads" && i + 1 < argc) { threads = max(1, atoi(argv[++i])); mode = 0; }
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
    auto start_time = chrono::steady_clock::now();

    // 1. Immediate FIVE
    if (bd.tier_cnt[side][CT_FIVE] > 0) {
        for (int p = 0; p < CELLS; ++p)
            if (bd.b[p] == 0 && bd.ce[side][p].tier == CT_FIVE) {
                printf("BEST %d %d SCORE %d REASON FIVE\n", p / N, p % N, WIN_SCORE);
                return 0;
            }
    }

    // 2. Immediate VCF (up to 28 attacker plies)
    {
        VcfSolver vcf;
        vcf.deadline = chrono::steady_clock::now() + chrono::milliseconds(1500);
        int wm = -1;
        if (vcf.search(bd, side, 28, wm)) {
            printf("BEST %d %d SCORE %d REASON VCF\n", wm / N, wm % N, WIN_SCORE - 10);
            return 0;
        }
    }

    // 3. DF-PN VCT Solver for US (only when board has enough stones to form a VCT)
    if (bd.move_count >= 5) {
        DfpnSolver dfpn(22); // 4M entries (~112 MB)
        int wm = -1;
        int res = dfpn.solve(bd, side, vct_depth, vct_ms, wm);
        fprintf(stderr, "DFPN_ATT res=%d nodes=%llu\n", res, (unsigned long long)dfpn.nodes);
        if (res == 1 && wm >= 0) {
            printf("BEST %d %d SCORE %d REASON DFPN_VCT\n", wm / N, wm % N, WIN_SCORE - 25);
            return 0;
        }
    }

    // 4. Generate root candidates
    Worker root_w(0, bd);
    bool forced_def = false;
    int root_moves[40];
    int n_root = root_w.gen_moves(side, 0, -1, root_moves, 28, forced_def);
    if (n_root == 1) {
        printf("BEST %d %d SCORE 0 REASON FORCED\n", root_moves[0] / N, root_moves[0] % N);
        return 0;
    }

    // 5. Parallel Opponent DF-PN VCT Anti-Blunder Filter across all CPU cores!
    vector<int> opp_vct_res(n_root, 0);
    vector<int> opp_vct_move(n_root, -1);
    if (bd.move_count >= 6) {
        atomic<int> next_idx(0);
        int filter_ms_each = max(250, min(1500, (total_ms / 5) * threads / max(1, n_root)));
        int n_thr = min(threads, n_root);
        vector<thread> pool;
        for (int t = 0; t < n_thr; ++t) {
            pool.emplace_back([&]() {
                Board lbd = bd;
                DfpnSolver ldfpn(17); // 128K entries (~4 MB per thread)
                while (true) {
                    int idx = next_idx.fetch_add(1);
                    if (idx >= n_root) break;
                    int m = root_moves[idx];
                    lbd.make_move(m, side);
                    int owm = -1;
                    int r = ldfpn.solve(lbd, opp, def_vct_depth, filter_ms_each, owm);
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
    for (int i = 0; i < n_root; ++i) {
        if (safe_count == 0 || opp_vct_res[i] != 1) active_moves.push_back(root_moves[i]);
    }
    int n_active = (int)active_moves.size();
    if (n_active == 1) {
        printf("BEST %d %d SCORE 0 REASON ONLY_SAFE\n", active_moves[0] / N, active_moves[0] % N);
        return 0;
    }

    // 6. 12-Threaded Lazy SMP Iterative Deepening PVS!
    auto elapsed_ms = (int)chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - start_time).count();
    int ab_ms = max(2000, total_ms - elapsed_ms - 2500);
    global_stop.store(false);
    global_nodes.store(0);

    // Master results (ONLY updated on fully completed depths â€” no half-depth score overwrite bug!)
    int best_move = active_moves[0];
    int best_score = -INF;
    int max_completed_d = 0;
    vector<pair<int, int>> completed_ranking;
    for (int m : active_moves) completed_ranking.push_back({0, m});

    // Timer thread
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

    // Launch helper threads (1 .. threads-1)
    vector<thread> helpers;
    for (int t = 1; t < threads; ++t) {
        helpers.emplace_back([&, t]() {
            Worker w(t, bd);
            vector<int> lmoves = active_moves;
            int start_d = 2 + (t % 3);
            for (int d = start_d; d <= 20 && !global_stop.load(memory_order_relaxed); ++d) {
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

    // Main thread (tid=0): manages root ordering and clean completed depth results
    {
        Worker w(0, bd);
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
                if (i == 0) {
                    val = -w.pvs(opp, d - 1, -beta, -alpha, 1);
                } else {
                    val = -w.pvs(opp, d - 1, -alpha - 1, -alpha, 1);
                    if (val > alpha && !global_stop.load(memory_order_relaxed)) {
                        val = -w.pvs(opp, d - 1, -beta, -alpha, 1);
                    }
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

    // 7. Final Deep Opponent DF-PN Verification on top 4 PVS moves (up to 28 plies!)
    if (bd.move_count >= 8) {
        DfpnSolver deep_chk(20);
        for (int i = 0; i < min((int)completed_ranking.size(), 4); ++i) {
            int m = completed_ranking[i].second;
            bd.make_move(m, side);
            int owm = -1;
            int r = deep_chk.solve(bd, opp, 14, 1500, owm);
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

    fprintf(stderr, "THREADS=%d DEPTH=%d NODES=%llu SAFE=%d/%d TOP5:",
            threads, max_completed_d, (unsigned long long)global_nodes.load(), safe_count, n_root);
    for (int i = 0; i < min((int)completed_ranking.size(), 5); ++i) {
        fprintf(stderr, " (%d,%d)=%d", completed_ranking[i].second / N, completed_ranking[i].second % N,
                completed_ranking[i].first);
    }
    fprintf(stderr, "\n");

    printf("BEST %d %d SCORE %d REASON SMP_PVS_D%d\n",
           best_move / N, best_move % N, best_score, max_completed_d);
    return 0;
}

