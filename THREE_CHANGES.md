# Three changing primes in Erdős problem 850

24 December 2026 · Mateo Cebrián Fraile · Partial result for review

Suppose positive integers $x<y$ have identical sets of prime divisors at corresponding offsets $i=0,1,2$. Write
$$
 X_i=x+i,\quad Y_i=y+i,\quad D=y-x,\quad
 R_i=Y_i/X_i=\prod_{p\in E_i} p^{e_{ip}},
 \qquad e_{ip}=v_p(Y_i)-v_p(X_i),
$$
where $E_i$ contains exactly the primes with **nonzero** change. Put $S=\bigcup_i E_i$.

**Proposed computer-assisted theorem.** If $|S|=3$, then $\max S>100000$. In particular a pair with all changing primes at most 100000 would need at least four of them. There is no bound on $x,y$, on the exponents, or on primes whose exponents stay fixed. The unrestricted existence question remains open.

The advance over [PR 37](https://github.com/mateocebrian2-afk/erdos-850-research/pull/37) for three primes is from 251 to 100000 on the **largest prime**. Its separate cutoff on the product is a different condition. This proof uses neither abc nor a lower bound on the smaller start.

## 1. Two possible forms

Every prime in $S$ divides $D$ because it divides both entries at the corresponding offset. An odd prime occurs at only one offset. Only 2 can change at two offsets, necessarily both endpoints. In that case the endpoint having valuation 1 switches sides between the two triples. Thus one change at 2 is positive and the other negative. Each $R_i>1$ needs a positive change, so $|S|\ge3$.

With equality every prime supplies exactly one increase. There are only two possibilities.

* **Pure.** The three ratios in some order are $p^{a_p},q^{a_q},r^{a_r}$ for distinct primes and positive exponents.
* **Mixed.** Up to reversing endpoints the ratios are $2^a,q^b,r^c/2^d$ with $q,r$ distinct odd primes and all four exponents positive.

We need the following degree obstruction. For any two offsets, the gcds of their respective exponent changes are coprime. Equivalently, two ratios cannot both be rational powers of the same prime degree.

Here are details of the inputs, also given in [THUE_RANK.md](THUE_RANK.md). For degree 2 multiply the two entries of each triple, including a factor 4 for adjacent offsets. The products are $u^2-1,v^2-1$ with $u<v$. If both ratios are squares, these products have the same prime set and matching exponent parities. Give each prime exponent 1 for odd parity and 2 for even parity in $h$. Then $u^2-1=hA^2$ and $v^2-1=hB^2$ with every prime of $AB$ dividing $h$, contrary to [Størmer's uniqueness theorem, Klazar, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf).

For odd prime degree $t$, extracting powers gives two different positive solutions to $|aU^t-bV^t|=j-i\le2$ with the same power-free coefficients. The variables in each solution are coprime since their common divisor to power $t$ divides the gap. Equal coefficients are impossible by the spacing of powers. Order the coefficients $a<b$. By [Bennett, Pink and Rábai, Theorem 1.4 and the beginning of Section 3](https://personal.math.ubc.ca/~bennett/BePiRa-PMD-2013.pdf), the only exceptions to uniqueness for the inequality with bound 3 that need checking are as follows.

* At $t=3$ the pairs $(1,2),(1,3),(2,5)$ each have only two solutions, one being $(1,1)$. That solution gives entry 1 or gap 3. Entry 1 is impossible by support equality and $x<y$.
* For possible exceptional primes $37\le t\le347$ the pairs are $(1,3),(2,5)$. The deduction from Lemma 2.2 in Section 3 allows at most one solution with $U\ge2$. For $U=1$ the inequality forces $V=1$, again impossible.

## 2. Sieve by orders

At an odd $s\in S$ outside $E_i$, we have $s\nmid X_i$ and hence $R_i\equiv1\pmod{s}$. For a pure power $p^a$ this forces $\operatorname{ord}_s(p)\mid a$. We use order 1 for odd bases modulo 2.

In the pure case define
$$
 L_p=\operatorname{lcm}_{s\in S\setminus\{p\}}\operatorname{ord}_s(p).
$$
The three $L_p$ must be pairwise coprime since they divide the three exponents. For example $\{2,5,31\}$ gives $20,3,1$ and needs a further test.

**Why the search is smaller.** At the largest prime $r$, the two smaller primes have coprime orders modulo $r$. For some divisor $d\mid r-1$, the first order divides $d$ and the second divides $(r-1)/d$. There are at most $d$ and $(r-1)/d$ respective roots of unity, and primes below $r$ give distinct residues. Thus at most $(r-1)\tau(r-1)$ ordered pairs pass at $r$. Summing through $B$ gives $O(B^2\log B)$ candidates using $\sum_{n\le B}\tau(n)\le B(1+\log B)$. This bound concerns candidates before lifting. The same coprimality at $r$ applies with more changes whenever the other two positions each have one changing prime smaller than $r$.

In the mixed case $D\equiv2\pmod4$, so $q^b\equiv3\pmod4$ and both $b$ and $\operatorname{ord}_r(q)$ are odd, with $q\equiv3\pmod4$. The pure endpoint and center force
$$
 \gcd\big(\operatorname{lcm}(\operatorname{ord}_q(2),\operatorname{ord}_r(2)),\operatorname{ord}_r(q)\big)=1.
$$
This uses only $\gcd(a,b)=1$. No coprimality of $c$ with $a$ or $b$ is assumed. The mixed test scans all ordered pairs of odd primes, including $q>r$.

## 3. Finite tests for unbounded exponents

We spell out the congruences from [the earlier sieve](https://github.com/mateocebrian2-afk/erdos-850-research/blob/d7a68ae3fea283f083a5fac91d5e6084e77ccc6e/CHANGING_SIEVE.md). Use successive periods $2,4,12,60,120,240,720$. At each period $M$ lift each signed exponent through **every** residue compatible with the preceding period, starting from modulus 1. Zero is allowed. Write $s_i$ for the product with the new digits. Modulo any modulus coprime to its bases, $R_i/s_i$ is an $M$-th power of a unit.

1. Reject two columns with all digits even by Section 1. If 2 changes at an endpoint, require $s_1\equiv3\pmod4$ when it changes at both, and $1$ otherwise. In the latter case the endpoint of valuation 1 stays fixed, so $4\mid D$.
2. At each odd $p\in S$ and every nonowner $j$ require $s_j^{(p-1)/\gcd(p-1,M)}\equiv1\pmod p$, since $R_j\equiv1\pmod p$. Once $p(p-1)\mid M$, the two nonowner values are exact modulo $p^2$. If $i$ owns $p$, require
$$
 (j-i)(s_j-1)\equiv(k-i)(s_k-1)\pmod{p^2}.
$$
Indeed $X_j(R_j-1)=D=X_k(R_k-1)$ and the discarded terms $X_i(R_j-1),X_i(R_k-1)$ vanish modulo $p^2$.
3. At each odd prime $\ell\notin S$ with $\ell-1\mid M$, all values are exact modulo $\ell$. Clearing the progression of $1/(R_i-1)=X_i/D$ gives
$$
 2s_0s_2-s_0s_1-s_1s_2-s_0-s_2+2s_1\equiv0\pmod\ell.
$$
Two equal residues other than 1 are impossible since $(i-j)(s_i-1)$ would vanish. This remains true when an unchanged factor of an entry is $\ell$.

Tests with exact residues need only be imposed at the first qualifying period. All tests are invariant under reversing the endpoints, including the linear test whose two sides change sign under reflection of the indices. Thus three choices of center suffice per pure set and one orientation per ordered mixed pair. No assumption that the reversed ratios come from another positive match is needed.

## 4. Reproduction

Among the 9592 primes up to 100000 there are 147041667080 unordered triples. In the pure case 13612059 pass coprimality at the largest prime and 16 pass all three order tests. The mixed case counts ordered pairs separately. Entries after each period count assignments together with exponent residues, so counts can increase.

| Case | Candidates | Assignments | 2 | 4 | 12 | 60 | 120 | 240 | 720 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pure | 16 | 48 | 38 | 54 | 0 | 0 | 0 | 0 | 0 |
| Mixed | 16362 | 16362 | 16792 | 57508 | 84310 | 59594 | 79912 | 1816 | 0 |

Every genuine match would give a surviving path. The last column therefore gives the stated exclusion.

* [Primary code](three_changes.cpp) reduces orders from $p-1$ by modular exponentiation, groups smaller primes by exact order, forms 64-bit lcms and evaluates the polynomial in Section 3.
* [Cross-check](audit_three_changes.cpp) enumerates residues by a generator, groups orders by the sets of prime divisors, checks cross-gcds directly and uses the progression of modular inverses. For the latter, exactly one residue 1 fails, two or three pass, and with none the progression must be nonconstant.
* [Expected output](three_changes.log). Run sequentially with C++17 and about 1 GiB of available memory.

~~~sh
for src in three_changes audit_three_changes
do
  g++ -O3 -std=c++17 -Wall -Wextra "$src.cpp" -o "/tmp/$src" || exit 1
  "/tmp/$src" > "/tmp/$src.log" || exit 1
  diff -u three_changes.log "/tmp/$src.log" || exit 1
done
~~~

Both implementations adapt code from PR 37. The derivation, writing, programming and automated checks for this extension were carried out with OpenAI ChatGPT (Codex, GPT-6). They share the mathematical assumptions and have not received independent human review. No priority claim is made. A separate [counting argument](COUNT_CHANGES.md) treats an arbitrary bounded number of changing primes.
