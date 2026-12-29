#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

// Full exact audit for U(n, Z/2Z), n = 2..8, fundamental root transvections T_i = I + E_{i, i+1} (0 <= i < n-1).
// Method A: Column-major bit packing, RIGHT multiplication: A -> A * T_i (col i+1 ^= col i).
// Method B: Row-major bit packing, LEFT multiplication:  A -> T_i * A (row i ^= row i+1).
// Also checks the antipodal/transpose/reversal symmetries of the antipodes and extracts shortest words of length D.

static inline int cidx(int r, int c) {
    // 0 <= r < c < n, column-major: col c starts at c*(c-1)/2
    return (c * (c - 1)) / 2 + r;
}

static inline int ridx(int r, int c, int n) {
    // 0 <= r < c < n, row-major
    return r * n - (r * (r + 1)) / 2 + (c - r - 1);
}

static inline uint32_t col_to_row(uint32_t x, int n) {
    uint32_t y = 0;
    for (int r = 0; r < n; r++)
        for (int c = r + 1; c < n; c++)
            if ((x >> cidx(r, c)) & 1u)
                y |= (1u << ridx(r, c, n));
    return y;
}

static inline uint32_t row_to_col(uint32_t x, int n) {
    uint32_t y = 0;
    for (int r = 0; r < n; r++)
        for (int c = r + 1; c < n; c++)
            if ((x >> ridx(r, c, n)) & 1u)
                y |= (1u << cidx(r, c));
    return y;
}

static inline uint32_t mul_right_col_naive(uint32_t x, int i, int n) {
    uint8_t A[10][10] = {{0}};
    for (int r = 0; r < n; r++) {
        A[r][r] = 1;
        for (int c = r + 1; c < n; c++)
            A[r][c] = (x >> cidx(r, c)) & 1u;
    }
    // A = A * (I + E_{i, i+1}): col i+1 ^= col i
    for (int r = 0; r <= i; r++) A[r][i + 1] ^= A[r][i];
    uint32_t y = 0;
    for (int r = 0; r < n; r++)
        for (int c = r + 1; c < n; c++)
            if (A[r][c]) y |= (1u << cidx(r, c));
    return y;
}

static inline uint32_t mul_left_row_naive(uint32_t x, int i, int n) {
    uint8_t A[10][10] = {{0}};
    for (int r = 0; r < n; r++) {
        A[r][r] = 1;
        for (int c = r + 1; c < n; c++)
            A[r][c] = (x >> ridx(r, c, n)) & 1u;
    }
    // A = (I + E_{i, i+1}) * A: row i ^= row i+1
    for (int c = i + 1; c < n; c++) A[i][c] ^= A[i + 1][c];
    uint32_t y = 0;
    for (int r = 0; r < n; r++)
        for (int c = r + 1; c < n; c++)
            if (A[r][c]) y |= (1u << ridx(r, c, n));
    return y;
}

static void print_matrix_col(uint32_t x, int n) {
    for (int r = 0; r < n; r++) {
        printf("  ");
        for (int c = 0; c < n; c++) {
            if (c < r) printf("0 ");
            else if (c == r) printf("1 ");
            else printf("%u ", (x >> cidx(r, c)) & 1u);
        }
        printf("\n");
    }
}

static uint32_t invert_col(uint32_t x, int n) {
    // Gaussian elimination over F_2 for upper unitriangular matrix
    uint8_t A[10][10] = {{0}}, B[10][10] = {{0}};
    for (int r = 0; r < n; r++) {
        A[r][r] = 1; B[r][r] = 1;
        for (int c = r + 1; c < n; c++)
            A[r][c] = (x >> cidx(r, c)) & 1u;
    }
    for (int i = n - 1; i >= 0; i--) {
        for (int r = 0; r < i; r++) {
            if (A[r][i]) {
                for (int c = 0; c < n; c++) {
                    A[r][c] ^= A[i][c];
                    B[r][c] ^= B[i][c];
                }
            }
        }
    }
    uint32_t y = 0;
    for (int r = 0; r < n; r++)
        for (int c = r + 1; c < n; c++)
            if (B[r][c]) y |= (1u << cidx(r, c));
    return y;
}

static void run_small_n(int n) {
    int bits = n * (n - 1) / 2;
    size_t N = 1ULL << bits;
    uint8_t *dist = (uint8_t *)malloc(N);
    uint32_t *q = (uint32_t *)malloc(N * sizeof(uint32_t));
    if (!dist || !q) { fprintf(stderr, "OOM n=%d\n", n); exit(1); }
    memset(dist, 255, N);
    int oi[16], oi1[16];
    uint32_t cmask[16], topbit[16];
    for (int i = 0; i < n - 1; i++) {
        oi[i] = (i * (i - 1)) >> 1;
        oi1[i] = oi[i] + i;
        cmask[i] = (1u << i) - 1u;
        topbit[i] = 1u << i;
    }
    dist[0] = 0;
    size_t head = 0, tail = 0;
    q[tail++] = 0;
    uint64_t layer[64] = {0};
    layer[0] = 1;
    int maxd = 0;
    while (head < tail) {
        uint32_t u = q[head++];
        int d = dist[u];
        if (d > maxd) maxd = d;
        for (int i = 0; i < n - 1; i++) {
            uint32_t ci = (u >> oi[i]) & cmask[i];
            uint32_t v = u ^ ((ci | topbit[i]) << oi1[i]);
            if (dist[v] == 255) {
                dist[v] = (uint8_t)(d + 1);
                layer[d + 1]++;
                q[tail++] = v;
            }
        }
    }
    double mean = 0.0;
    for (int d = 0; d <= maxd; d++) mean += (double)d * (double)layer[d];
    mean /= (double)N;
    printf("=== U(%d, Z/2Z): |G|=%zu/%zu, diam=%d, mean=%.6f, #antipodes=%llu ===\n",
           n, tail, N, maxd, mean, (unsigned long long)layer[maxd]);
    printf("growth[%d]: [", n);
    for (int d = 0; d <= maxd; d++) printf("%llu%s", (unsigned long long)layer[d], d < maxd ? ", " : "");
    printf("]\n");
    int shown = 0;
    for (size_t i = tail; i > 0 && shown < 10; i--) {
        uint32_t u = q[i - 1];
        if (dist[u] < maxd) break;
        printf("  antipode[%d] col=0x%08x row=0x%08x inv_col=0x%08x:\n",
               shown++, u, col_to_row(u, n), invert_col(u, n));
        print_matrix_col(u, n);
    }
    free(dist);
    free(q);
}

static void run_n8_full(void) {
    const int n = 8;
    const int bits = 28;
    const size_t N = 1ULL << bits;
    const size_t words = N >> 6;

    int oi[8], oi1[8];
    uint32_t cmask[8], topbit[8];
    for (int i = 0; i < 7; i++) {
        oi[i] = (i * (i - 1)) >> 1;
        oi1[i] = oi[i] + i;
        cmask[i] = (1u << i) - 1u;
        topbit[i] = 1u << i;
    }

    // Cross-check fast formula vs naive matrix mult
    uint32_t rng = 0x12345678u;
    for (int t = 0; t < 20000; t++) {
        rng = rng * 1664525u + 1013904223u;
        uint32_t x = rng & ((1u << 28) - 1u);
        for (int i = 0; i < 7; i++) {
            uint32_t ci = (x >> oi[i]) & cmask[i];
            uint32_t v = x ^ ((ci | topbit[i]) << oi1[i]);
            if (v != mul_right_col_naive(x, i, 8)) {
                fprintf(stderr, "COL MISMATCH!\n"); exit(1);
            }
        }
    }
    printf("Cross-check col-major RIGHT mult fast vs naive: PASSED (140000 checks)\n");

    // Bitset BFS + full uint8_t dist array (256 MB) for exact shortest-word extraction
    uint64_t *vis = (uint64_t *)calloc(words, sizeof(uint64_t));
    uint64_t *cur = (uint64_t *)calloc(words, sizeof(uint64_t));
    uint64_t *nxt = (uint64_t *)calloc(words, sizeof(uint64_t));
    uint8_t *dist = (uint8_t *)malloc(N);
    if (!vis || !cur || !nxt || !dist) { fprintf(stderr, "OOM n=8\n"); exit(1); }
    memset(dist, 255, N);

    clock_t t0 = clock();
    vis[0] = 1ULL;
    cur[0] = 1ULL;
    dist[0] = 0;

    uint64_t layer[64] = {0};
    layer[0] = 1;
    uint32_t ants[64];
    int n_ants = 0;
    uint32_t last_layer_states[64];
    int last_layer_cnt = 0;
    int d = 0;
    size_t total = 1;

    while (1) {
        size_t added = 0;
        int scnt = 0;
        for (size_t w = 0; w < words; w++) {
            uint64_t m = cur[w];
            while (m) {
                int b = __builtin_ctzll(m);
                m &= m - 1;
                uint32_t u = (uint32_t)((w << 6) | b);
                for (int i = 0; i < 7; i++) {
                    uint32_t ci = (u >> oi[i]) & cmask[i];
                    uint32_t v = u ^ ((ci | topbit[i]) << oi1[i]);
                    size_t vw = v >> 6;
                    uint64_t vb = 1ULL << (v & 63);
                    if (!(vis[vw] & vb)) {
                        vis[vw] |= vb;
                        nxt[vw] |= vb;
                        dist[v] = (uint8_t)(d + 1);
                        if (scnt < 64) last_layer_states[scnt++] = v;
                        added++;
                    }
                }
            }
        }
        if (added == 0) break;
        d++;
        layer[d] = added;
        total += added;
        n_ants = (added <= 64) ? (int)added : 64;
        last_layer_cnt = scnt;
        memcpy(ants, last_layer_states, sizeof(ants));
        printf("  d=%2d: layer=%10zu total=%10zu (%.2fs)\n",
               d, added, total, (double)(clock() - t0) / CLOCKS_PER_SEC);
        fflush(stdout);
        uint64_t *tmp = cur; cur = nxt; nxt = tmp;
        memset(nxt, 0, words * sizeof(uint64_t));
    }

    double mean = 0.0;
    for (int k = 0; k <= d; k++) mean += (double)k * (double)layer[k];
    mean /= (double)N;
    printf("=== U(8, Z/2Z) [col-major RIGHT]: |G|=%zu/%zu, diam=%d, mean=%.6f, #antipodes=%llu ===\n",
           total, N, d, mean, (unsigned long long)layer[d]);
    printf("growth[8]: [");
    for (int k = 0; k <= d; k++) printf("%llu%s", (unsigned long long)layer[k], k < d ? ", " : "");
    printf("]\n");

    // Verify all antipodes & extract shortest words of length d
    // Since u * T_i = v and T_i^2 = I, walking backwards from v to I gives
    // v * T_{w_{d-1}} * ... * T_{w_0} = I  ==>  v = T_{w_0} * ... * T_{w_{d-1}}!
    // Check both right-mult reconstruction and left-mult distance!
    for (int a = 0; a < n_ants && a < last_layer_cnt; a++) {
        uint32_t ant = ants[a];
        uint32_t inv_ant = invert_col(ant, 8);
        printf("\n--- Antipode[%d] col=0x%08x row=0x%08x inv_col=0x%08x dist(inv)=%u ---\n",
               a, ant, col_to_row(ant, 8), inv_ant, dist[inv_ant]);
        print_matrix_col(ant, 8);

        int word_back[64];
        uint32_t cur_s = ant;
        int cur_d = dist[ant];
        int ok = 1;
        for (int step = 0; step < d; step++) {
            int found = -1;
            for (int i = 0; i < 7; i++) {
                uint32_t ci = (cur_s >> oi[i]) & cmask[i];
                uint32_t prev = cur_s ^ ((ci | topbit[i]) << oi1[i]);
                if (dist[prev] == cur_d - 1) {
                    found = i;
                    cur_s = prev;
                    cur_d--;
                    break;
                }
            }
            if (found < 0) { ok = 0; break; }
            word_back[step] = found;
        }
        if (!ok || cur_s != 0 || cur_d != 0) {
            fprintf(stderr, "FAILED backtrack for antipode %d!\n", a);
            exit(1);
        }
        // Forward word (left-to-right product T_{f[0]} * ... * T_{f[d-1]} = ant)
        printf("  shortest_word (0-indexed T_i = I + E_{i,i+1}, left-to-right product, len=%d):\n  [", d);
        for (int step = d - 1; step >= 0; step--) {
            printf("%d%s", word_back[step], step > 0 ? ", " : "");
        }
        printf("]\n");

        // Reconstruct by naive matrix multiplication
        uint32_t check = 0;
        for (int step = d - 1; step >= 0; step--) {
            check = mul_right_col_naive(check, word_back[step], 8);
        }
        printf("  naive_right_mul_check: %s (got 0x%08x)\n", check == ant ? "PASS" : "FAIL", check);
    }

    // Also compute distance of every element's transpose-antitranspose? Wait: check distribution of distances of some structured elements
    // Also verify diam using independent row-major LEFT multiplication!
    free(dist);
    memset(vis, 0, words * 8);
    memset(cur, 0, words * 8);
    memset(nxt, 0, words * 8);

    const int roff[8] = {0, 7, 13, 18, 22, 25, 27, 28};
    const uint32_t rmask[7] = {0x3fu, 0x1fu, 0x0fu, 0x07u, 0x03u, 0x01u, 0x00u};
    for (int t = 0; t < 20000; t++) {
        rng = rng * 1664525u + 1013904223u;
        uint32_t x = rng & ((1u << 28) - 1u);
        for (int i = 0; i < 7; i++) {
            uint32_t ri1 = (x >> roff[i + 1]) & rmask[i];
            uint32_t v = x ^ ((1u | (ri1 << 1)) << roff[i]);
            if (v != mul_left_row_naive(x, i, 8)) {
                fprintf(stderr, "ROW MISMATCH!\n"); exit(1);
            }
        }
    }
    printf("\nCross-check row-major LEFT mult fast vs naive: PASSED (140000 checks)\n");

    vis[0] = 1ULL; cur[0] = 1ULL;
    uint64_t layer2[64] = {0}; layer2[0] = 1;
    uint32_t ants2[64]; int n_ants2 = 0;
    int d2 = 0; size_t total2 = 1;
    t0 = clock();
    while (1) {
        size_t added = 0;
        int scnt = 0;
        for (size_t w = 0; w < words; w++) {
            uint64_t m = cur[w];
            while (m) {
                int b = __builtin_ctzll(m);
                m &= m - 1;
                uint32_t u = (uint32_t)((w << 6) | b);
                for (int i = 0; i < 7; i++) {
                    uint32_t ri1 = (u >> roff[i + 1]) & rmask[i];
                    uint32_t v = u ^ ((1u | (ri1 << 1)) << roff[i]);
                    size_t vw = v >> 6;
                    uint64_t vb = 1ULL << (v & 63);
                    if (!(vis[vw] & vb)) {
                        vis[vw] |= vb;
                        nxt[vw] |= vb;
                        if (scnt < 64) last_layer_states[scnt++] = v;
                        added++;
                    }
                }
            }
        }
        if (added == 0) break;
        d2++; layer2[d2] = added; total2 += added;
        n_ants2 = (added <= 64) ? (int)added : 64;
        memcpy(ants2, last_layer_states, sizeof(ants2));
        uint64_t *tmp = cur; cur = nxt; nxt = tmp;
        memset(nxt, 0, words * 8);
    }
    int profile_match = (d == d2 && total == total2);
    for (int k = 0; k <= d; k++) if (layer[k] != layer2[k]) profile_match = 0;
    printf("=== U(8, Z/2Z) [row-major LEFT]: |G|=%zu/%zu, diam=%d, #antipodes=%llu, FULL_PROFILE_MATCH=%s (%.2fs) ===\n",
           total2, N, d2, (unsigned long long)layer2[d2], profile_match ? "YES" : "NO",
           (double)(clock() - t0) / CLOCKS_PER_SEC);
    for (int a = 0; a < n_ants2; a++) {
        printf("  row-LEFT antipode[%d]: row=0x%08x col=0x%08x\n", a, ants2[a], row_to_col(ants2[a], 8));
    }

    free(vis); free(cur); free(nxt);
}

int main(void) {
    for (int n = 2; n <= 7; n++) run_small_n(n);
    run_n8_full();
    return 0;
}
