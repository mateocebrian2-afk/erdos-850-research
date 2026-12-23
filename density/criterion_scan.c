/*
 * criterion_scan.c -- numerical companion to DENSITY_THEOREM.md (evidence only).
 *
 * For 1 <= x <= X and each position i in {0,1,2} put n = x+i.  Position i
 * "fails" (event E_i of the manuscript) if some squarefree d > 1 with
 * d | n satisfies (d/q) = 1 for every odd prime q dividing the other two
 * terms.  Over F_2 this is: the matrix with columns = primes p | n and
 * rows = odd primes q | (other terms), entry 1 iff (p/q) = -1, has a
 * nonzero kernel vector, i.e. rank < number of columns.
 *
 * Lemmas 1.1-1.2 and Corollary 1.3 of the manuscript: a start x with a partner fails at
 * >= 2 positions.  We print, at checkpoints X = 10^3 ... , the counts
 *   E0, E1, E2          starts failing at that position
 *   two                 starts failing at >= 2 positions (necessary for a partner)
 * and the ratio two/X together with two/X * (log X)^delta for comparison.
 *
 * Build: gcc -O3 -march=native -o criterion_scan criterion_scan.c -lm
 * Run:   ./criterion_scan 30000000
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

static uint32_t *spf;

static uint64_t powmod(uint64_t b, uint64_t e, uint64_t m) {
    uint64_t r = 1; b %= m;
    while (e) { if (e & 1) r = (r * b) % m; b = (b * b) % m; e >>= 1; }
    return r;
}
/* Legendre symbol (p/q) for odd prime q not dividing p: returns 1 or -1 */
static int legendre(uint64_t p, uint64_t q) {
    uint64_t r = powmod(p % q, (q - 1) / 2, q);
    return r == 1 ? 1 : -1;
}
static int primes_of(uint64_t n, uint64_t *out) {
    int k = 0;
    while (n > 1) { uint64_t p = spf[n]; out[k++] = p; while (n % p == 0) n /= p; }
    return k;
}
/* does position with term n and neighbour terms a,b fail? */
static int fails(uint64_t n, uint64_t a, uint64_t b) {
    uint64_t cols[16], ra[16], rb[16], rows[32];
    int c = primes_of(n, cols);
    if (c == 0) return 0;
    int na = primes_of(a, ra), nb = primes_of(b, rb), r = 0;
    for (int i = 0; i < na; i++) if (ra[i] != 2) rows[r++] = ra[i];
    for (int i = 0; i < nb; i++) if (rb[i] != 2) rows[r++] = rb[i];
    /* row vectors as bitmasks over columns; rank over F_2 */
    uint32_t basis[16] = {0}; int rank = 0;
    for (int j = 0; j < r; j++) {
        uint32_t v = 0;
        for (int i = 0; i < c; i++) if (legendre(cols[i], rows[j]) == -1) v |= 1u << i;
        for (int t = c - 1; t >= 0 && v; t--) {
            if (!(v >> t & 1)) continue;
            if (basis[t]) v ^= basis[t]; else { basis[t] = v; rank++; v = 0; }
        }
        if (rank == c) return 0;
    }
    return rank < c;
}

int main(int argc, char **argv) {
    uint64_t X = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000;
    uint64_t N = X + 3;
    spf = calloc(N + 1, sizeof *spf);
    for (uint64_t i = 2; i <= N; i++) if (!spf[i])
        for (uint64_t j = i; j <= N; j += i) if (!spf[j]) spf[j] = (uint32_t)i;
    const double delta = (3 - 2 * sqrt(2.0)) / (7 - 2 * sqrt(2.0));
    uint64_t cnt[3] = {0}, two = 0, next = 1000;
    printf("# delta = %.6f\n# X E0 E1 E2 two two/X (two/X)*(logX)^delta\n", delta);
    for (uint64_t x = 1; x <= X; x++) {
        int f0 = fails(x, x + 1, x + 2), f1 = fails(x + 1, x, x + 2), f2 = fails(x + 2, x, x + 1);
        cnt[0] += f0; cnt[1] += f1; cnt[2] += f2;
        if (f0 + f1 + f2 >= 2) two++;
        if (x == next || x == X) {
            double r = (double)two / x;
            printf("%llu %llu %llu %llu %llu %.6f %.6f\n", (unsigned long long)x,
                   (unsigned long long)cnt[0], (unsigned long long)cnt[1], (unsigned long long)cnt[2],
                   (unsigned long long)two, r, r * pow(log((double)x), delta));
            fflush(stdout);
            if (x == next) next *= 10;
        }
    }
    return 0;
}
