/*
 * count_candidates.c -- count the m <= X+2 with rad(m)^3 < 2*C*m and the
 * squarefree radicals visited, without factoring anything.
 * Used to check that the parts of a split run of radical_enum.c add up to
 * the whole candidate set.
 *
 * Usage: count_candidates X C [XLO]     (with XLO, only candidates m > XLO are counted)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

static u64 LIM, C, rmax, *P, NP, radicals, total, XLO;
static u64 ps[16], r0, hi;
static int k;

static void gen_u(int i, u64 u) {
    if (i == k) { if ((u128)2 * C * u > (u128)r0 * r0 && r0 * u > XLO) total++; return; }
    u64 p = ps[i];
    for (;;) { gen_u(i + 1, u); if (u > hi / p) break; u *= p; }
}

static void gen_r(u64 start, u64 r, int kk) {
    radicals++;
    r0 = r; k = kk; hi = LIM / r;
    gen_u(0, 1);
    for (u64 j = start; j < NP; j++) {
        u64 p = P[j];
        if (r > rmax / p) break;
        ps[kk] = p;
        gen_r(j + 1, r * p, kk + 1);
    }
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) { fprintf(stderr, "usage: %s X C [XLO]\n", argv[0]); return 2; }
    if (argc == 4) XLO = strtoull(argv[3], 0, 10);
    LIM = strtoull(argv[1], 0, 10) + 2;
    C = strtoull(argv[2], 0, 10);
    rmax = 1;
    while ((u128)(rmax + 1) * (rmax + 1) * (rmax + 1) < (u128)2 * C * LIM) rmax++;
    char *s = calloc(rmax + 1, 1);
    P = malloc(sizeof(u64) * (rmax + 1));
    for (u64 i = 2; i <= rmax; i++) if (!s[i]) {
        P[NP++] = i;
        for (u64 j = i * i; j <= rmax; j += i) s[j] = 1;
    }
    gen_r(0, 1, 0);
    printf("X=%s XLO=%llu C=%llu radical bound r<=%llu squarefree radicals=%llu candidates m=%llu\n",
           argv[1], (unsigned long long)XLO, (unsigned long long)C, (unsigned long long)rmax,
           (unsigned long long)radicals, (unsigned long long)total);
    return 0;
}
