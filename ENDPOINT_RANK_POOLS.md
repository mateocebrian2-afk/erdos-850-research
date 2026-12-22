# Complete endpoint ranks and inverse pair generation

22 December 2026. Prepared with ChatGPT at Luis Cebrian Fraile's request
for Mateo Cebrian Fraile's project. Computer-assisted partial result
pending external review. No priority claim.

**Proposed consequence for #850.** In any collision, at least two of
the three positions have a prime divisor greater than 31. This places
no upper bound on the starts or on the primes in the remaining position.

This is an application of classical smooth-neighbor theory. See
D. H. Lehmer, [On a problem of Størmer](https://doi.org/10.1215/ijm/1256067456),
Theorem 1 and its primitive-divisor argument. We give details for our
integral Pell normalization, including small indices. The project-specific
steps are the rank-set filter and the ordered comparison for all three pairs.

## Endpoint ranks

Write T_n + U_n sqrt(d) = epsilon^n for the fundamental positive integral
Pell unit, d>1 squarefree. For p not dividing d let lambda(p) be the
first positive index with p dividing U_n. The occurrence indices are
its multiples by the order argument in SMALLER_START_BOUND.md. For
2 not dividing d the rank is 1 if U_1 is even and 2 otherwise.

**Claim.** For every n>1 there is a prime outside d of rank n.
Consequently the ranks of primes dividing U_k outside d, with rank 1
omitted, are precisely all divisors of k greater than 1. In particular

    omega(rad(T_k^2-1)/d) >= tau(k)-1.

For even n=2r take a prime of first T-rank r by INVERSE_RANK_CLOSURE.md.
It divides U_(2r)=2T_r U_r and is coprime to d U_r. For an odd prime
the order of epsilon squared modulo that prime is 2r, since its r-th
power is -1 and r is the first such index. If the chosen prime is 2
then r=1, T_1 is even, d and U_1 are odd and lambda(2)=2.

For n=3 use U_3/U_1=(2T_1-1)(2T_1+1). Both factors are odd and
greater than one, and at least one avoids 3. Any prime p of that
factor avoids d U_1 since 4T_1^2-1 is 3 modulo p if p divides d U_1.
It has rank 3.

For odd n>=5 consider B = product over j|n of U_j raised to mu(n/j).
We show that without a rank-n prime outside d, B divides rad(n).

For an odd p outside d of rank r dividing n, expansion of the second
Pell component gives v_p(U_(rm)) = v_p(U_r)+v_p(m). Indeed the term
linear in U_r has exactly that valuation, and for odd h>=3 the h-th
term gains at least (h-1)v_p(U_r)-v_p(h)>0 over it, by the binomial
coefficient identity h binom(m,h)=m binom(m-1,h-1).
The Möbius sum for r<n is therefore 1 if n/r is a positive power of p
and zero otherwise, as in the middle-rank proof. For 2, odd multiples
preserve the valuation if U_1 is even, by the same expansion. Otherwise
all odd-index U_j are odd by the recurrence, so 2 contributes zero.

For an odd p dividing d the linear term argument works at U_1 with
gain at least (h-1)/2-v_p(h), strictly positive for p>=5.
For p=3 it also works for multipliers prime to 3, since then the
linear term has valuation v_3(U_1) and all other terms have a factor d.
At multiples of 3 expand instead at U_3, divisible by 3 since
U_3=U_1(4T_1^2-1). This gives
v_3(U_j)=v_3(U_1)+v_3(j)+c times the indicator of 3 dividing j,
where c=v_3(U_3)-v_3(U_1)-1. The indicator contributes zero to the
Möbius sum for n>3. Thus ramified odd primes contribute only when
n is a power of that prime and then with exponent one.
If 2 divides d, T_1 is odd and the same odd-index recurrence or
valuation argument above applies. This proves the claimed divisibility.

But U_j=epsilon^j(1-epsilon^(-2j))/(2 sqrt(d)). Constants cancel.
Since epsilon>3, the absolute logarithmic error in log B relative to
phi(n) log epsilon is at most the sum over j>=1 of
epsilon^(-2j)/(1-epsilon^(-2j)), less than 9/64.
Thus log B > sqrt(n)-9/64 > log n, using phi(n)>=sqrt(n) for odd n
and the minimum of z-2 log z at z=2. This contradiction proves the claim.

## Inverse enumeration

Fix a finite prime pool P for a pair. For each nonempty subset with
product d, discard it if U_1 has a prime outside P, since U_1 divides U_k.
Compute the distinct ranks for P outside d. Try only 1 and ranks k
for which every divisor greater than 1 also appears. Check U_k directly
by stripping P. This is exact by the claim and T_k^2-1=d U_k^2.
For each d there are at most 1+|P|-omega(d) trials. This avoids
enumerating all possible complementary supports but still enumerates
the nonempty subsets for d. The unfiltered upper bound on index trials
for m=|P| is 2^m-1 + m(2^(m-1)-1) for m>=1.

For gap two use (T_k-1,T_k+1). For gap one and odd T_k use
((T_k-1)/2,(T_k+1)/2). Conversely both representations are exhaustive,
since a consecutive pair always contains an even number. Group each
gap by ordered supports, compare every unordered pair of different
starts, then check the missing positions on both sides when positive
for adjacent pairs and the middle for gap two. Equality of missing
supports is tested by stripping primes of the gcd, with no restriction
on those primes. A successful extension stops the program.

## Finite computation and limits

Run from the root using Python 3.10+ without optimization.

    python3 endpoint_pool.py > rerun.log && diff -u endpoint_pool.log rerun.log
    python3 endpoint_controls.py

For P the primes through 31, 474 of 2,047 parameters pass the U_1
test. There are 1,906 distinct index trials across those parameters,
versus 80,152 raw complementary subset choices before other pruning.
These are counts of different operations, not a timing comparison.
The 591 centers yield 591 gap-two pairs and 482 adjacent pairs.
There are 17 and 6 repeated ordered-support comparisons respectively.
All 29 positive extensions fail. If two positions were both 31-smooth
they would occur among these comparisons. This proves the stated
consequence subject to correctness of the computation.

The control recomputes fundamental units by testing convergent norms
and uses the direct T recurrence, stripping both neighbors. It tests
indices 1 through 16 because for odd p the rank divides
(p-(d/p))/2 by the norm-one group order, and the rank at 2 is at most
2. The rank existence theorem thus covers every possible index.
It checks exact equality of center lists and factors the missing terms
directly. The control shares the mathematical rank bound. It also
checks four smaller pools. The smooth-neighbor enumeration is classical.
The calculation does not improve the prior smaller-start cutoff.
