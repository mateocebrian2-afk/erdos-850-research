# A third full-range check of PR 110

27 December 2026 · Computational cross-check for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6)
developed and ran the check. Independent mathematical review is pending.

This tests the finite exclusion in [PR 110](../gap-one/README.md).
For a pair of entries $l,l+h$ in a triple centered at $C$, put
$D=\operatorname{sf}(l(l+h))$, the product of primes of odd exponent,
and $u=(2l+h)/h$. The scope is centers having some pair with
$D\le2^{20}$ and either $C<2^{256}$ or index one, meaning that
$u+\sqrt{u^2-1}$ is the least totally positive unit above one in the
full integer ring of $\mathbb Q(\sqrt D)$. The pair may differ at the
two centers.

The [program](full110.cpp) reads no candidate list or output from the two
earlier runs. It uses a ceiling continued fraction, multiplication in the
quadratic ring, an exact key built from a radical and a residue, and a
divisibility test against the common difference. The three programs share
the GMP arithmetic library.

## Candidate generation

Take every squarefree $2\le D\le2^{20}$, screened by smallest prime
divisors. To find the least positive solution of $u^2-Dv^2=1$, start at
$x=\sqrt D$ and repeat
$$
a=\lceil x\rceil,\qquad x'=1/(a-x).
$$
All $a\ge2$. For $x=(P+\sqrt D)/Q$, initially $(P,Q)=(0,1)$, the next state is
$$
P'=aQ-P,\qquad Q'=(P'^2-D)/Q.
$$
This is exact since $P'>\sqrt D$ and $Q\mid P^2-D$. The code verifies the
integer square root used to compute each ceiling.

Initialize $(u,v)=(1,0)$ and $(s,t)=(0,-1)$. Update the two columns to
$(au-s,av-t)$ and $(u,v)$. After each update $vs-ut=1$ and
$$
\sqrt D=\frac{u x'-s}{v x'-t}.
$$
Equating rational and irrational parts gives $u^2-Dv^2=Q'$.
Thus every convergent $u/v$ is above $\sqrt D$. The positive numerators
and denominators strictly increase from the first finite convergent,
and the fractions strictly decrease to $\sqrt D$. Indeed, rearranging
the last identity gives an error $1/[v(vx'-t)]\le1/v$.

No norm-one solution can lie strictly above the first convergent
$\lceil\sqrt D\rceil$, since the numerator would exceed the denominator
times that integer by at least one. None can lie strictly between
consecutive convergents. The determinant there has absolute value one,
so any integer point strictly inside their cone is a positive integer
combination of the two vectors. Both linear forms $u\pm v\sqrt D$ are
positive on both vectors, so their product on such a combination is
strictly larger than one. A solution on a convergent ray must be the
primitive vector. Consequently the first $Q'=1$ finds the least solution.

**Skipping consecutive 2s.** Write $h=Q-P$. In a step with $a=2$,
the program checks $|h|<\sqrt D$ and integrality of $e=(D-h^2)/Q>0$.
The update is
$h'=h-e$, $Q'=(D-h'^2)/e$, preserving $e$. The condition for another
2 is $e<h'+\sqrt D$. Hence the run length from $h$ is
$\lfloor(h+\sqrt D)/e\rfloor$. The differences of the two columns
remain constant throughout the run. No intermediate $Q'=1$ is missed,
since the next digit after that would exceed 2. At each block boundary
the program checks $0<P,Q\le2^{22}$. This keeps the next $P'$ below
$2^{23}$ by the ceiling formula. The accelerated update has
$|h|<\sqrt D$ before and after the run. The state operations fit signed
64-bit integers. All convergent and unit coefficients use GMP.

Multiply by the least unit repeatedly in $\mathbb Z[\sqrt D]$. Its powers
give all positive solutions by division into the interval from 1 up to
the least unit. Keep the first power unconditionally and later real
parts $u<2^{257}$. If the bit lengths of the current real part and
the least real part sum to more than 258, their product alone is at
least $2^{257}$, so we stop before multiplying. Include $u$
and, for odd $u$, $(u\pm1)/2$, keeping only centers at least 3. This
covers all three placements of a pair from PR 110. In particular every
pair of index one in the full ring gives a least unit in the subring,
and $C<2^{256}$ implies $2C+1<2^{257}$.

## A sieve by the radical of the whole triple

Let $F(C)=C(C^2-1)$ and $\delta=M-N>0$. The three corresponding prime
supports match if and only if
$$
\operatorname{rad}(F(N)F(M))\mid\delta.
$$
A prime dividing any one entry must divide its counterpart, so it
divides the difference. Conversely divisibility of the difference
transfers every prime to the same position in the other triple, in
both directions. This includes 2 at even endpoints.

Let $B$ be the product of the primes up to 1301. For a center $C$ set
$S=\gcd(F(C),B)$. Matching forces equal $S$ and equal residues modulo
$S$. The key $S^2+(C\bmod S)$ encodes these data exactly, since its
integer square root is $S$. Sort by key and center, discard duplicate
records and test every pair of distinct centers in each class.

For each of $T=N,N^2-1,M^2-1,M$, start at $a=\gcd(T,\delta)$ and
replace $a$ by $\gcd(T,a^2)$ until stable. Each positive valuation
doubles up to its exponent in $T$, and zeros remain zero. Thus the
terminal value equals $T$ exactly when $\operatorname{rad}(T)\mid\delta$.
These four tests together are equivalent to the displayed criterion.

## Results and reproduction

The [complete log](full110.log) gives 637,460 squarefree inputs, a
largest fundamental real part of 8,805 bits, 1,311,228 Pell solutions,
3,490,458 center records and **3,473,400 distinct centers**. The sum
of the records modulo 1,000,000,007 is 616,767,712. These diagnostics
agree with both earlier programs. The actual exclusion follows from
the exhaustive test within 3,257,489 classes.

| Cumulative condition | Remaining pairs |
|---|---:|
| Same truncated radical and residue | 5,491,946 |
| $\operatorname{rad}(N)\mid\delta$ | 80,829 |
| $\operatorname{rad}(N^2-1)\mid\delta$ | 20,082 |
| $\operatorname{rad}(M^2-1)\mid\delta$ | 0 |
| $\operatorname{rad}(M)\mid\delta$ | 0 |

No candidate triple matches another under the conditions of PR 110.
The restriction on $D$ applies to both centers, even for the finite
height alternative.

Run in this directory with 64-bit Linux, C++17, GNU MP and Bash.

```sh
set -eo pipefail
g++ -O3 -std=c++17 full110.cpp -lgmpxx -lgmp -o /tmp/full110
/tmp/full110 | diff -u full110.log -
```
