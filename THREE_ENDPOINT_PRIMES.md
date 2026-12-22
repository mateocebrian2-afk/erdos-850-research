# Even starts with at most three endpoint primes

22 December 2026 · Erdős #850 · Analytic result proposed for review

Write $P(t)$ for the set of primes of $t$, and $\omega(t)=|P(t)|$. We classify a whole class of endpoint coincidences independently of the height searches.

**Theorem.** Suppose $3\le M<N$ are odd centers, $P(M-1)=P(N-1)$ and $P(M+1)=P(N+1)$. If $\omega((M-1)(M+1))\le3$, then the complete list is

| Centers | Left radical | Right radical | Center radicals |
|---|---:|---:|---|
| 5, 17 | 2 | 6 | 5, 17 |
| 11, 161 | 10 | 6 | 11, 161 |
| 13, 55 | 6 | 14 | 13, 55 |
| 13, 97 | 6 | 14 | 13, 97 |
| 19, 49 | 6 | 10 | 19, 7 |
| 23, 485 | 22 | 6 | 23, 485 |
| 55, 97 | 6 | 14 | 55, 97 |

None extends to the middle. These numbers denote centers, so the starts are one less.

**Corollary for #850.** Each pair of coordinates must involve at least four distinct primes, and the triple at least six. Indeed the [known singleton exclusion](SMALLER_START_BOUND.md) gives at least two primes per position. Adjacent positions are coprime. Odd endpoints are coprime too, and the theorem handles even endpoints. The center is coprime to both. All six or more primes divide the gap.

## Proof

We use [Zsigmondy's theorem](https://bartmichels.github.io/files/zsigmondy_en.pdf) for $z^j-1$, $z>1$, $j\ge2$. A primitive divisor has order $j$ for $z$. The exceptions are $j=2$ with $z+1$ a power of 2, and $(z,j)=(2,6)$. We also use [Ljunggren's square theorem, quoted as Lemma 4 here](https://math.colgate.edu/~integers/m34/m34.pdf).

**A side containing only 2.** If the left entries are $2^a,2^b$, $a<b$, compare the odd prime divisors of $2^{a-1}+1$ and $2^{b-1}+1$. For $b=2$ they differ. For $b>2$ a primitive prime at index $2(b-1)$ belongs to the latter and cannot belong to the former. The exceptional $b=4$ leaves just $a=2$, giving centers 5 and 17. On the right, $2^a,2^b$ with $2\le a<b$ would require the same odd primes in $2^{a-1}-1,2^{b-1}-1$. The only exception to primitivity here is $b-1=6$. The larger half-neighbor has factors 3 and 7, requiring $6\mid a-1$, impossible.

We may now assume the supports are $\{2,p\}$ on the left and $\{2,q\}$ on the right, with distinct odd primes $p,q$. They are forced by the three-prime budget since the endpoints share just 2 after taking radicals.

**Same orientation.** If both centers are 3 modulo 4, the left entries are twice powers of $p$. Their right halves have the form $p^j+1$. The larger exponent $j\ge2$ gives a primitive divisor at index $2j$ absent from the smaller half. If both centers are 1 modulo 4, the right entries are twice powers of $q$. Comparing $q^j-1$ on the left leaves only exponents 1 and 2, with $q+1=2^h$. Then $q-1=2(2^{h-1}-1)$ must contain just one odd prime. Here $h$ is prime since $q$ is prime, and $h=2$ gives no odd factor. For odd $h\ge5$ the factors $2^{(h-1)/2}\pm1$ are coprime and both exceed 1. Thus $h=3$, giving centers 13 and 97.

**Opposite orientations.** Label the center congruent to 1 modulo 4 by $A$, and the other by $B$, in either order. Then

$$
A=2q^d-1,\qquad B=2p^e+1,\qquad
q^d-1=2^k p^b,\qquad p^e+1=2^l q^f,
$$

where all exponents are positive. If $e>1$, the primitive divisor for $p^{2e}-1$ must be $q$, so $\operatorname{ord}_q(p)=2e$. For odd $e>1$, $p+1$ divides $p^e+1$ but is not divisible by $q$, hence $p+1=2^l$ (the alternating quotient is odd).

1. **$d>2$.** Primitivity gives $\operatorname{ord}_p(q)=d$. If $d$ is odd, $q-1$ is a power of 2 and
   $$(q^d-1)/(q-1)=p^b.$$
   Modulo $q$, $p^b=1$ whereas $p^e=-1$. Thus the order of $p$ is even and $b$ is even. Ljunggren's theorem for $(z^j-1)/(z-1)$ square, $j>2$, leaves $(z,j)=(3,5),(7,4)$ for positive bases. Only $q=3,d=5,p=11$ survives. Since $2e\mid q-1$ if $e>1$, here $e=1$, giving 23 and 485.

   If $d$ is even, $p$ divides neither $q-1$ nor $q+1$, so both are powers of 2 and $q=3$. Also $3^{d/2}-1$ must be a power of 2. For an odd exponent greater than 1 its geometric quotient is odd and greater than 1. For an even exponent the two factors $3^{d/4}\pm1$ must be powers of 2. Thus $d=4$, $p=5$, $e=1$, giving 11 and 161.

2. **$d=1$ or 2.** We have $p\le(q+1)/2<q$, excluding $e=1$ since $p+1$ is a multiple of $2q$. For even $e$, $l=1$ and $q^f\equiv2^{-1}\pmod{p^e}$. Raise to $d$ and use $q^d\equiv1\bmod p^b$. Then $p^{\min(b,e)}\mid2^d-1$, forcing $d=2$, $p=3$, $b=1$. The order $2e$ implies $q\equiv1\bmod4$, so $q+1=2p^b=6$ and $e=2$. This gives 19 and 49.

   For odd $e>1$, $q-1$ has an odd factor since $2e\mid q-1$. Thus $q-1=2^j p^b$ for some $j\ge1$. Now
   $$q^f-1=p(p^{e-1}-1)/(p+1).$$
   The valuation at $p$ is 1, giving $b=1$, and $e\mid q-1$ gives $e=p$. Since $p+1=2^l$ and $p\equiv3\bmod4$, $(p-1)/2$ is odd. Factoring $p^{p-1}-1$ as a multiple of $p^2-1$ with odd quotient shows $v_2(q^f-1)=v_2(p-1)=1$. Thus $j=1$ and $q=2p+1$. Both $2^l-1$ and $2^{l+1}-1$ are prime, requiring $l=2$. Hence $(p,q,e)=(3,7,3)$, giving 13 and 55 or 55 and 97.

Direct substitution verifies the table. The proof uses no bound on the centers.

## Consequences for reduced odd-power ratios

For $U/V=M^r/N$ in lowest terms with $r$ positive odd and $U\ne V$, every endpoint prime divides $U-V$ by [PR 10](GROWTH_SCREEN.md). Hence $\omega(|U-V|)\ge4$ in a full match. In particular all 863 cubic survivors of the [growth comparison](UNIT_GROWTH.md) fail. Of them 400 have two pool primes and 463 have three. Just 27 also pass the earlier default shared-residue test with the full mandatory center set. The earlier [pair radical bound](PAIR_RADICAL_BOUND.md) already excluded the small box by size.

The distinction persists for arbitrarily large prime pools by **product size**. For every prime $z>3$ take $U=1+18z,V=1,r=3$. The [coupled growth code](unit_growth.py) retains the choice $(3,2)$. At 3 it allows the unknown own exponent and skips the opposite prime 2. On the right the fixed factor is 2 and the foreign target is 2 modulo 3, attainable with neutral exponents. The new count excludes all such ratios with only three pool primes, including when $6z$ exceeds the previous numerical cutoff. This comparison concerns the growth filter alone.

Run `python3 three_endpoint_primes.py` for a [direct check](three_endpoint_primes.log) through center one million and the comparison. The check is illustrative and does not replace the proof. Prepared with ChatGPT for Mateo Cebrian Fraile's project. External review and novelty assessment pending.
