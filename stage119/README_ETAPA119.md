# Stage 119 — What the two identities force together

Partial results on [Erdős #850](https://www.erdosproblems.com/850). A match consists of $0<x<y$ with the same prime divisors at $x+i$ and $y+i$ separately for $i=0,1,2$.

**Main finding.** For a hypothetical surviving system, one cannot arrange even the first digits of the central exponents to equal a single rational vector outside a set of primes with convergent reciprocal sum. The same holds for each endpoint. At a set of exterior primes of density one, at least two of the three rows must each contain an irrational local exponent. These restrictions use both identities at the same exponents. The proof uses external arithmetic results as specified below.

**Open point.** We have not proved that the identities always force rationality. The remaining systems must evade every such rational pattern. The existence of a finite obstruction at every step and the exclusion of all bounded integer candidates remain open.

## 1. Starting point

Use the [Stage 118 definitions and exact equivalence](../stage118/README_ETAPA118.md). The reduced step and associated integers are

$$
 \frac uv=\frac{y-x}{x(x+1)(x+2)},\qquad D=|u-v|,\qquad E=2u+v,\qquad P=uvDE.
$$

Assume $u,v>0$, $\gcd(u,v)=1$ and $u\ne v$. The three bases are $(B_0,B_1,B_2)=(E,D,E)$. An anchor triple consists of distinct primes $q_i\mid B_i$. Survival means that a rooted layer passes at every positive multiple of $P$, possibly with different lower variables.

Survival is equivalent to fixed nonempty disjoint prime sets $q_i\in S_i\subseteq\operatorname{supp}(B_i)$, fixed coefficients $a_i=c_i d_i$, a finite initial test, and compatible exponent residues $\epsilon_{is}(L)\in[0,L)$ at every period $L\ge1$. Here $c_i\mid v$ and $d_i$ is supported on $B_i$ away from $S_i$. Keep the disjointness and initial conditions of [seedProfile118](../stage118/SeedProfile118.lean). The values

$$
 A_i(M)=a_i\prod_{s\in S_i}s^{\epsilon_{is}(\varphi(M))+M\varphi(M)}
$$

satisfy, simultaneously at every positive modulus,

$$
 A_0+A_2=2A_1+2u,\qquad A_0 A_2=A_1^2+uA_1+uv. \tag{1}
$$

The formal profile uses the squared difference. Subtracting squares at $4M$ and cancelling 4 gives the product modulo $M$, even at 2. At an exterior prime $r\nmid P$ one may simply evaluate the powers at $\epsilon_{is}(r-1)$. See [product119 and exterior119](Sparse119.lean).

## 2. Results and proof status

| Result | Scope and dependencies |
|---|---|
| [One progression for signed exponents](DESCENT119.md) | Fully checked in Lean. Set $B=2uvP$, $H=B+\sum_i2a_i$ and $L_*=\varphi(B)\varphi(P^H)$. For every multiple $L>0$ of $L_*$ there are simultaneous local solutions with exponents in the given classes modulo $L$. Any signed exact solution in those classes gives a genuine match. No finiteness input is needed. |
| [Uniqueness from the center](UNIQUE119.md) | With the growing supports fixed, central agreement modulo all but finitely many exterior primes determines all the coefficients, active exponents, row values and compatible lower residues. The Lean proof uses a separation lemma proved in the note by Chebotarev. |
| [First exponent digits](GLOBAL119.md) | A general rigidity theorem for (1) at almost all first-power primes. It uses Kummer theory, Chebotarev and a sieve for the factors of $r-1$ outside Lean. [Digits119](Digits119.lean) and [Factor119](Factor119.lean) prove the squarefree and power congruences. [Conic119](Conic119.lean) and [Mirror119](Mirror119.lean) bound the complex solutions at fixed absolute values. |
| [Density-one consequences](DENSITY119.md) | For each surviving profile the primes at which a row hits any fixed finite algebraic list have density zero. The order of each fixed nontrivial monomial has arbitrarily many prime factors in the density-one sense. Two rational exponent rows can coexist only on a set of density zero. The field degree bound of eight is in [Radical119](Radical119.lean). The density, unit equation and transcendence arguments are outside Lean. |

### Why first digits matter

For one row $i$ and any rational vector $t=(t_s)_{s\in S_i}$, ignore the denominator primes and define

$$
 T_i(t)=\{\ell\text{ prime}:\epsilon_{is}(\ell)\ne t_s\bmod\ell
                       \text{ for some }s\in S_i\}.
$$

The new necessary condition is

$$
 \boxed{\displaystyle\sum_{\ell\in T_i(t)}\frac1\ell=\infty
        \quad\text{for every }i\text{ and every }t.}
$$

For example, even if the higher digits are unrestricted at every prime, disagreement with a fixed vector only on primes $\ell_j\ge2^j$ would be impossible. This concerns the distribution across primes. Stage 118 separately rules out rationality at specified complete local components.

Here is the mechanism. If the reciprocal sum converges, sieve for primes $r$ at which the uncontrolled part of $r-1$ divides $2N$ and the remaining part is squarefree with known first digits. A positive relative proportion in the progression $1\bmod N$ qualify, uniformly when the number of prime factors of $N$ is bounded. A Kummer density bound transfers the first-digit condition to the other two rows. At each fixed $N$, the three values then lift from finite residue lists to algebraic numbers of prescribed complex absolute values, outside finitely many primes. Eliminating the complex conjugates in (1) leaves a degree-eight polynomial **independent of $N$**. A second Kummer comparison now forces all three full exponent vectors to come from signed integers. This contradicts the central irrationality at an endpoint prime from Stage 118.

### What Lean checks at the interface

[Main119](Main119.lean) proves that a common finite auxiliary obstruction exists exactly when there is no profile satisfying the new divergence and signed descent requirements, with the original seed and prime-power equations retained. Its explicit input [rigidity119](Sparse119.lean) is the external theorem of [GLOBAL119](GLOBAL119.md). In Lean a rational vector is represented by $(a_s-b_s)/D'$ with a positive common denominator. Adding its finitely many denominator primes to the exceptional set preserves summability.

The independent [alternativeDescent119](AlternativeDescent119.lean) does not use this external theorem. In particular it distinguishes modular solutions at every modulus from a signed exact solution, whose existence is the missing implication in that route.

## 3. Next question

Can the product constraint force **one** row to hit a fixed algebraic list at a set of exterior primes of positive upper density? Even a positive upper density along a subsequence of cutoffs would contradict Section 1 of [DENSITY119](DENSITY119.md). The list may depend on the fixed profile. A list growing with the prime would need a separate uniform estimate. The uniqueness theorem allows the center to be used as the variable when the growing supports are fixed.

## 4. Verification

With Lean and Mathlib 4.24.0, leanc available, Mathlib and its packages on LEAN_PATH, and Python 3.10+, run from the repository root

~~~sh
python3 stage119/verify119.py --jobs 4
python3 stage119/check119.py
~~~

The [recorded run](verification.log) of [verify119.py](verify119.py) used --prebuilt for earlier dependencies, rebuilt the 26 new modules in isolation, and checked 58 public theorem signatures and axiom reports. Only propext, Classical.choice and Quot.sound, or subsets, occurred. The [independent checks](check119.log) cover the conic elimination, the residue classes for favorable primes, the exact power cosets, and the valuation bound with signed exponents. They supply no premises to Lean.

