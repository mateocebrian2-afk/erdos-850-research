# Inverse generation by complete middle rank sets

22 December 2026. Contribution prepared with ChatGPT at the request of Luis
Cebrian Fraile for Mateo Cebrian Fraile's project. External review pending.

We use the notation and elementary index and lifting lemmas of
[MIDDLE_RANK_RECONSTRUCTION.md](MIDDLE_RANK_RECONSTRUCTION.md).
Fix squarefree d>1 and write T_n+U_n sqrt(d) = epsilon^n for powers of
the fundamental positive integral Pell unit. A prime has rank r if it
first divides T_r. Its occurrence indices are exactly the odd multiples
of r. Write supp for the set of distinct prime factors.

## Complete rank set

For k=2^a u with u odd, the set of ranks of the primes dividing T_k is exactly

    H(k) = {2^a v : v divides u}.

In particular the maximum rank is k, every odd-part divisor is represented,
and the number of central primes is at least tau(u). This strengthens
the lcm compatibility screen before valuation reconstruction. It implies
no improvement to the exact decision once reconstruction has finished.

The key fact is a classical primitive-divisor phenomenon for the first
Pell component. For context see Yabuta, Theorem 1,
https://www.fq.math.ca/Scanned/39-5/yabuta.pdf .
We give a direct argument to cover small indices without invoking
a primitive-divisor theorem. We make no priority claim.

### Every index has a prime of exactly that rank

If u=1, every prime of T_k has rank k by the occurrence rule. For u>1 form
the positive rational number

    B = product over v|u of T_(2^a v) ^ mu(u/v),

where mu is the Möbius function. Any prime occurring in the product has
rank r=2^a w with w|u. Put N=u/w. By valuation lifting at odd multipliers,

    v_p(B) = sum over j|N of mu(N/j) (v_p(T_r) + v_p(j)).

For N=1 this equals v_p(T_k). For N>1 the constant cancels and the
sum is 1 if N is a positive power of p and 0 otherwise. Indeed expand
v_p(j) as the sum of indicators p^b|j for b>=1. For each b the inner
Möbius sum is 1 precisely if N=p^b. Hence if rank k were absent, B
would divide rad(u) and in particular B<=u.

On the other hand, using T_n=epsilon^n(1+epsilon^(-2n))/2, the factors
of 2 cancel and the natural logarithm satisfies

    log B >= 2^a phi(u) log epsilon - sum_{n>=1} epsilon^(-2n)
          > sqrt(u) - 1/8.

Here phi is Euler's totient, epsilon>=2+sqrt(3)>3, and phi(u)>=sqrt(u)
by multiplying p^(b-1)(p-1)>=p^(b/2) for odd prime powers p^b.
The error bound uses log(1+t)<=t and distinct positive indices.
For z>=1, z-2 log z has minimum 2-2 log 2>1/8 at z=2.
Taking z=sqrt(u) gives B>u, a contradiction.

For every r in H(k), a rank-r prime now exists and divides T_k because
k/r is odd. The converse follows from the occurrence rule. This proves
the complete rank formula.

### Infinite family missed by the lcm compatibility screen

Fix d and distinct odd primes a,b. Prescribe the middle support
supp(T_a T_b). Its ranks are exactly {1,a,b}, all having the same
2-adic valuation, with lcm ab. If this were the full support of some
T_k, its rank set would have to contain the lcm itself. Rank ab is absent.
Thus every such prescribed fibre is empty. The sets are distinct for
distinct unordered pairs by their rank sets. For example d=3 gives
T_1=2, T_3=26, T_5=362, and support {2,13,181} lacks rank 15.

This excludes infinitely many (d,R) inputs. It does not exclude a given
R for all other d, or assert that any input in this family would pass
the earlier exact reconstruction.

## Inverse algorithm

Let A be a finite pool of permitted middle primes. For fixed d compute
the ranks of all members of A for which a rank exists. Each distinct
rank k is one possible index. Require H(k) to be contained in the
available ranks. The only possible middle support at that index is

    R_k = {p in A : r_p in H(k)}.

In particular there are at most |A| centers with support contained in A
for fixed d. The algorithm never enumerates subsets of A. Compute

    M = product over p in R_k of p^(v_p(T_(r_p)) + v_p(k/r_p)).

This is the A-smooth part of T_k by the lifting lemma. If M^2-1 is
d times a square, M=T_j for some j>=1. A prime of rank k occurs in M,
so j>=k. As M divides T_k, monotonicity forces j=k. Conversely, when
T_k has all its prime factors in A, M=T_k and the square test passes.
This proves exact generation with no height cutoff.

Given a second finite pool P for the union of endpoint primes, run this
procedure for each nonempty subset of P with product d. This covers
every possible sf(t(t+2)), since (t+1)^2-1 is nonsquare. Remove primes
of d from A, then retain M only when M-1 and M+1 factor completely
over P. Group by the three ordered supports. Every repeated group would
give a collision. There are at most (2^|P|-1)|A| index trials before
filtering. The exponential dependence on the endpoint pool remains.
No bound on all possible pools is known from this argument.

## Reproduction

Run in the repository root with unoptimized Python 3.10+.

    python3 inverse_supports.py > rerun.log
    diff -u inverse_supports.log rerun.log
    python3 inverse_controls.py

The demonstration uses P = primes through 19 and A = primes through 97.
All 255 squarefree endpoint parameters give together 97 starts in 97
distinct ordered support groups. The largest start is 74358. These
are realized triples, including singleton supports, not 97 collisions.
The control directly computes the first 24 center powers for each d
by recurrence, using the same fundamental-unit routine. This suffices
since each rank for an odd p divides (p-(-1/p))/4 by the upstream rank
bound, and rank 2 for the prime 2 is impossible (its only possible
rank is 1). The 6120 direct comparisons check all center outputs and
the endpoint grouping. Also checked 3000 first-occurrence instances
and the missing-rank example. The comparison shares the fundamental
unit routine and uses the proved rank bound. No independent external
review or extension of the smaller-start limit is claimed.
