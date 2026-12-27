/*
 * radical_enum.c -- find every n <= X with R(n) = rad(n(n+1)(n+2)) < C*n.
 *
 * Reduction.  Among n, n+1, n+2 only n and n+2 can share a prime, namely 2.
 * Hence rad(n) rad(n+1) rad(n+2) = g R(n) with g = 2 for even n and g = 1
 * for odd n.  If R(n) < C n, the smallest of the three radicals, r, satisfies
 * r^3 <= g R(n) < 2 C n, so the member m with rad(m) = r has
 *
 *      rad(m)^3 < 2 C m,         m <= X + 2.                      (*)
 *
 * The program enumerates every m <= X+2 satisfying (*), by its radical:
 * m = r u with r squarefree, rad(u) | r and r^2 < 2 C u.  For each such m and
 * each n in {m-2, m-1, m} with 1 <= n <= X it decides R(n) < C n exactly,
 * factoring the two other members completely (trial division, deterministic
 * Miller-Rabin, Pollard-Brent in Montgomery form).  A factor of a neighbour is
 * computed only when the radicals found so far still allow R(n) < C n.
 *
 * Usage: radical_enum X C [PARTS PART [XLO]]   (X <= 4e18, 1 <= C <= 20)
 * With XLO only the starts XLO < n <= X are tested (candidates m <= XLO are skipped;
 * they cannot serve a start n > XLO because n <= m).
 * With PARTS > 1 the run handles every PARTS-th squarefree radical, starting
 * at index PART, so PARTS runs with PART = 0..PARTS-1 together cover all m.
 * Output: counts, and every n <= X with R(n) < C n together with R(n).
 *
 * Erdős #850: every pair x < y has R(y) <= y - x < y (PARTNER_HEIGHT_SCAN.md),
 * so a run with C = 1 and no output line "hit" proves y > X.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

static u64 X, C, LIM;          /* LIM = X + 2 */
static u64 PARTS = 1, PART = 0, rcount = 0;   /* work split over squarefree radicals */
static u64 XLO = 0;            /* test only starts n > XLO */
static u64 *P;                 /* primes up to the radical bound */
static int NP;
static u64 rmax;               /* largest r with r^3 < 2 C LIM */

/* statistics */
static u64 st_r, st_m, st_n, st_fact, st_hits;

/* ---------------- arithmetic ---------------- */

static u64 icbrt_floor(u128 v) {            /* floor(v^(1/3)) for v < 2^128 */
    u64 lo = 0, hi = 1ULL << 40;
    while (lo < hi) {
        u64 mid = lo + (hi - lo + 1) / 2;
        if ((u128)mid * mid * mid <= v) lo = mid; else hi = mid - 1;
    }
    return lo;
}

typedef struct { u64 n, ni, r2, one; } mont;

static inline u64 redc(const mont *M, u128 T) {
    u64 t = (u64)T * M->ni;
    u128 s = T + (u128)t * M->n;          /* no overflow: n < 2^63 */
    u64 r = (u64)(s >> 64);
    return r >= M->n ? r - M->n : r;
}
static inline u64 mmul(const mont *M, u64 a, u64 b) { return redc(M, (u128)a * b); }
static void mont_init(mont *M, u64 n) {     /* n odd, n < 2^63 */
    u64 x = n;
    for (int i = 0; i < 6; i++) x *= 2 - n * x;   /* x = n^-1 mod 2^64 */
    M->n = n; M->ni = (u64)0 - x;
    u64 R = ((u64)0 - n) % n;                     /* 2^64 mod n */
    M->r2 = (u64)((u128)R * R % n);
    M->one = R;
}
static inline u64 to_m(const mont *M, u64 a) { return mmul(M, a % M->n, M->r2); }

static u64 mpow(const mont *M, u64 a, u64 e) {   /* a in Montgomery form */
    u64 r = M->one;
    while (e) { if (e & 1) r = mmul(M, r, a); a = mmul(M, a, a); e >>= 1; }
    return r;
}

static int is_prime(u64 n) {                     /* deterministic for n < 2^64 */
    static const u64 small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) { if (n == small[i]) return 1; if (n % small[i] == 0) return 0; }
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    mont M; mont_init(&M, n);
    u64 mone = to_m(&M, n - 1);
    for (int i = 0; i < 12; i++) {
        u64 x = mpow(&M, to_m(&M, small[i]), d);
        if (x == M.one || x == mone) continue;
        int ok = 0;
        for (int j = 1; j < s; j++) { x = mmul(&M, x, x); if (x == mone) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}

static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }

static u64 rho(u64 n) {                          /* nontrivial factor of odd composite n */
    mont M; mont_init(&M, n);
    for (u64 c0 = 1;; c0++) {
        u64 c = to_m(&M, c0), y = to_m(&M, 2), x = y, q = M.one, ys = y, g = 1;
        u64 r = 1;
        const u64 m = 128;
        do {
            x = y;
            for (u64 i = 0; i < r; i++) { y = mmul(&M, y, y) + c; if (y >= n) y -= n; }
            u64 k = 0;
            do {
                ys = y;
                for (u64 i = 0; i < m && i < r - k; i++) {
                    y = mmul(&M, y, y) + c; if (y >= n) y -= n;
                    q = mmul(&M, q, x > y ? x - y : y - x);
                }
                g = gcd64(q, n);
                k += m;
            } while (k < r && g == 1);
            r <<= 1;
        } while (g == 1);
        if (g == n) {
            do { ys = mmul(&M, ys, ys) + c; if (ys >= n) ys -= n;
                 g = gcd64(x > ys ? x - ys : ys - x, n); } while (g == 1);
        }
        if (g != n) return g;
    }
}

/* collect prime factors (with repetition) of odd n > 1 with no prime < 1000 */
static void big_factors(u64 n, u64 *out, int *k) {
    if (n == 1) return;
    if (n < 1009ULL * 1009ULL || is_prime(n)) { out[(*k)++] = n; return; }
    u64 d = rho(n);
    big_factors(d, out, k);
    big_factors(n / d, out, k);
}

static u64 TD[200]; static int NTD;              /* primes below 1000 */

static u64 rad_exact(u64 n) {
    st_fact++;
    u64 r = 1;
    for (int i = 0; i < NTD; i++) {
        u64 p = TD[i];
        if (p * p > n) break;
        if (n % p == 0) { r *= p; do n /= p; while (n % p == 0); }
    }
    if (n == 1) return r;
    u64 f[64]; int k = 0;
    big_factors(n, f, &k);
    for (int i = 0; i < k; i++) {                /* multiply distinct factors */
        int seen = 0;
        for (int j = 0; j < i; j++) if (f[j] == f[i]) { seen = 1; break; }
        if (!seen) r *= f[i];
    }
    return r;
}

/* ---------------- testing one m ---------------- */

/* cache of radicals of m-2..m+2; 0 = unknown */
static u64 cache[5], cache_m;
static u64 rad_near(u64 k) {
    int idx = (int)(k + 2 - cache_m);
    if (!cache[idx]) cache[idx] = rad_exact(k);
    return cache[idx];
}

static void test_m(u64 m, u64 r) {
    st_m++;
    cache_m = m; memset(cache, 0, sizeof cache);
    cache[2] = r;
    for (int off = 0; off <= 2; off++) {
        if (m < (u64)off + 1) continue;
        u64 n = m - off;
        if (n > X || n <= XLO) continue;
        st_n++;
        u128 bound = (u128)(n % 2 == 0 ? 2 : 1) * C * n;   /* need product < bound */
        u64 oth[2]; int no = 0;
        for (u64 k = n; k <= n + 2; k++) if (k != m) oth[no++] = k;
        if (!cache[oth[0] + 2 - m] && cache[oth[1] + 2 - m]) { u64 t = oth[0]; oth[0] = oth[1]; oth[1] = t; }
        u128 prod = r;
        for (int j = 0; j < 2; j++) {
            prod *= rad_near(oth[j]);
            if (prod >= bound) break;
        }
        if (prod < bound) {
            /* report n once: from the smallest member m' of {n,n+1,n+2} with
               rad(m')^3 < 2 C m', which the enumeration visits exactly once */
            int earlier = 0;
            for (u64 k = n; k < m; k++) {
                u64 rk = rad_near(k);
                if (rk <= rmax && (u128)rk * rk * rk < (u128)2 * C * k) earlier = 1;
            }
            if (earlier) continue;
            u64 g = (n % 2 == 0) ? 2 : 1;
            u128 R = prod / g;
            st_hits++;
            printf("hit n=%llu R=%llu R/n=%.6f\n", (unsigned long long)n,
                   (unsigned long long)R, (double)R / (double)n);
        }
    }
}

/* ---------------- enumeration ---------------- */

static u64 cur_r, cur_hi, cur_ps[16]; static int cur_k;
static u128 cur_need;            /* need u with 2 C u > r^2 */

static void gen_u(int i, u64 u) {
    if (i == cur_k) {
        if ((u128)2 * C * u > cur_need && cur_r * u > XLO) test_m(cur_r * u, cur_r);
        return;
    }
    u64 p = cur_ps[i];
    for (;;) {
        gen_u(i + 1, u);
        if (u > cur_hi / p) break;
        u *= p;
    }
}

static void process_r(u64 r, const u64 *ps, int k) {
    if (rcount++ % PARTS != PART) return;
    st_r++;
    cur_r = r; cur_k = k; memcpy(cur_ps, ps, k * sizeof(u64));
    cur_hi = LIM / r;
    cur_need = (u128)r * r;
    gen_u(0, 1);
}

static u64 stack_ps[16];
static void gen_r(int start, u64 r, int k) {
    process_r(r, stack_ps, k);
    for (int j = start; j < NP; j++) {
        u64 p = P[j];
        if (r > rmax / p) break;
        stack_ps[k] = p;
        gen_r(j + 1, r * p, k + 1);
    }
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 5 && argc != 6) { fprintf(stderr, "usage: %s X C [PARTS PART [XLO]]\n", argv[0]); return 2; }
    X = strtoull(argv[1], 0, 10);
    C = strtoull(argv[2], 0, 10);
    if (argc >= 5) { PARTS = strtoull(argv[3], 0, 10); PART = strtoull(argv[4], 0, 10); }
    if (argc == 6) XLO = strtoull(argv[5], 0, 10);
    if (XLO >= X) { fprintf(stderr, "XLO must be below X\n"); return 2; }
    if (PARTS < 1 || PART >= PARTS) { fprintf(stderr, "bad part\n"); return 2; }
    if (X < 1 || X > 4000000000000000000ULL || C < 1 || C > 20) { fprintf(stderr, "range\n"); return 2; }
    LIM = X + 2;
    rmax = icbrt_floor((u128)2 * C * LIM);
    if ((u128)rmax * rmax * rmax == (u128)2 * C * LIM) rmax--;   /* strict inequality */
    /* the exact test multiplies a product below 2*C*n by a radical <= X+4 */
    if ((u128)2 * C * LIM > (~(u128)0) / (LIM + 2)) { fprintf(stderr, "C*X too large for 128-bit products\n"); return 2; }
    /* sieve primes up to rmax */
    char *s = calloc(rmax + 1, 1);
    P = malloc(sizeof(u64) * (rmax / 2 + 10));
    for (u64 i = 2; i <= rmax; i++) if (!s[i]) {
        P[NP++] = i;
        for (u64 j = i * i; j <= rmax; j += i) s[j] = 1;
    }
    free(s);
    for (u64 p = 2; p < 1000; p++) {
        int pr = 1;
        for (u64 d = 2; d * d <= p; d++) if (p % d == 0) { pr = 0; break; }
        if (pr) TD[NTD++] = p;
    }
    /* self-test of the factoring routine against trial division */
    for (u64 t = 1; t <= 200000; t++) {
        u64 n = t, rr = 1;
        for (u64 d = 2; d * d <= n; d++) if (n % d == 0) { rr *= d; while (n % d == 0) n /= d; }
        if (n > 1) rr *= n;
        if (rad_exact(t) != rr) { fprintf(stderr, "self-test failed at %llu\n", (unsigned long long)t); return 3; }
    }
    {   /* products of two large primes and prime squares near 2^61 */
        u64 a = 1000000007ULL, b = 998244353ULL, c = 2305843009213693951ULL;  /* 2^61-1 prime */
        if (rad_exact(a * b) != a * b || rad_exact(c) != c || rad_exact(a * a) != a ||
            rad_exact(b * b * 4) != 2 * b || rad_exact(3ULL * a * a) != 3 * a) {
            fprintf(stderr, "self-test (large) failed\n"); return 3;
        }
    }
    st_fact = 0;
    printf("X=%llu XLO=%llu C=%llu part %llu of %llu radical bound r<=%llu primes=%d\n", (unsigned long long)X, (unsigned long long)XLO,
           (unsigned long long)C, (unsigned long long)PART, (unsigned long long)PARTS,
           (unsigned long long)rmax, NP);
    fflush(stdout);
    gen_r(0, 1, 0);
    printf("squarefree radicals=%llu candidates m=%llu starts n tested=%llu "
           "neighbour factorisations=%llu hits=%llu\n",
           (unsigned long long)st_r, (unsigned long long)st_m, (unsigned long long)st_n,
           (unsigned long long)st_fact, (unsigned long long)st_hits);
    printf("%s\n", st_hits ? "DONE (hits listed above)" : "DONE: no n <= X with R(n) < C n");
    return 0;
}
