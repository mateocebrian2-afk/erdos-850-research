# Coupling the power classes in Erdős #850

Mateo Cebrián Fraile · Computer-assisted result and a local obstruction for review

For positive starts $x\ne y$ let $X_i=x+i$, $Y_i=y+i$ and suppose their prime supports agree, position by position, for $i=0,1,2$. We use the [pairwise coprimality result](THUE_RANK.md), the [lifted quadratic test](PAIRWISE_SUPPORT_RANK.md) and [reciprocity for odd starts](ODD_ENDPOINTS.md). No restriction on the size or direction of the partner is imposed.

**Result.** The 1,654 residual starts in the earlier sample are all excluded by the tests below. This gives another way to certify the 72,189 starts through 100,000 having at least two distinct prime factors in each entry. The interval was already covered by other methods. Three individual starts above $10^{22}$ also have no partner. A [separate theorem](PRIMITIVE_BARRIER.md) explains a limitation even if every prime degree is considered.

## 1. Using one residue of the partner for different degrees

At prime degree $r$ represent $Y_i/X_i$ by $B_i(r)$ modulo rational $r$-th powers. The representative uses each prime of $S_i=P(X_i)$ to the least nonnegative residue of its change in valuation. All but at most one position must have a nontrivial representative, by [the previous theorem](THUE_RANK.md).

* For $r=2$, enumerate the earlier lifted parity kernels. Require the three representatives to be distinct. Two equal ones would give a square ratio of the two-position products, ruled out by Størmer. For odd $x$ require both endpoint representatives to be 1 modulo 8, since $y\equiv x\bmod 8$.
* For $r=3,5,7$, use the support rows and the common shift modulo $r^2$ in sections 2 and 3 of the previous theorem, with no cutoff on the number of vectors here.
* For any squarefree product $d$ of the degrees in use, join the exponent residues by CRT, prime by prime, giving $B_i(d)$. For instance the degree-six representative is $B_i(2)^3 B_i(3)^4$ up to a sixth power. Changing negative exponents to these residues is valid for rational ratios.

For each prime $q<500$ outside all three supports, set $k=\gcd(d,q-1)$, $h=(q-1)/k$. A necessary condition is
$$
\big((X_i B_i(d))^h\big)_{i=0}^2\in
\left\{\big((u+i)^h\big)_{i=0}^2:1\le u\le q-3\right\}\pmod q .
$$
Indeed $Y_i/(X_iB_i(d))$ is a rational $d$-th power of a unit at $q$, and the $d$-th powers form the kernel of raising to $h$ in the unit group. All degrees must use the **same** $u$ at that prime. It is safe to permit different $u$ at different primes. The same change vectors must be used at every prime.

## 2. Results and scope

Rebuild the previous residual list with [thue_rank.py](thue_rank.py). In order $2,3,5,7$, first test the current degree alone, then join its survivors with the accumulated survivors. Stop at the first exclusion. The counts by first successful test are

| Test | Starts excluded |
|---|---:|
| Quadratic with external primes | 936 |
| Cubic alone, without the previous enumeration cutoff | 19 |
| Joint degree 6 | 695 |
| Degree 5 alone at 241 | 1 |
| Joint degree 30 at 11 | 1 |
| Degree 7 alone at 113 | 1 |
| Degree 66 using one internal prime and two external primes | 1 |
| **Total** | **1,654** |

The four remaining after degree six are $414,6654,27848,67711$. Respectively the final degrees used are $66,5,7,30$. This order of testing makes no claim of minimality. At $10^{22}+c$ the following starts pass the previous method and each of the two individual tests, then fail their joint test. The complete factorizations are checked by trial division from the supports in the code.

| $c$ | Quadratic triples | Cubic triples | Last prime in degree 6 |
|---:|---:|---:|---:|
| 3,180 | 1 | 8 | 31 |
| 3,718 | 1 | 104 | 37 |
| 3,980 | 1 | 4 | 13 |

## 3. Why 414 survives, and a short certificate

The lower triple factors as
$$
414=2\cdot3^2\cdot23,\qquad415=5\cdot83,\qquad416=2^5\cdot13 .
$$
At each of the accumulated degrees $2,6,30,210$ the sole remaining class of **upper** exponents is represented by $(24,25,26)$. This misses 23 and 83. It explains how a different triple can supply consistent external residues. In particular every external prime, including one above the test cutoff, accepts those changes simultaneously at all four degrees. The gcds of the changes from the lower triple to this subset triple are $1,1,4$.

Only the degree-six conclusion is needed now. Write
$$
Y_1=25\cdot5^{6a}83^{6b},\qquad Y_2=26\cdot2^{6c}13^{6f}
$$
with integer exponents $a,b,c,f$. Since $23\mid Y_0$, require $Y_1=1$ and $Y_2=2$ modulo 23. These conditions depend only on $a,b,c,f$ modulo 11. Of $11^4$ assignments, 121 remain. At 67 and 89 allow each upper entry independently to absorb any unit 66th power, and require $Y_2-Y_1=1$. At 67 this leaves $(a,b,c,f)=(5,9,0,9),(9,2,9,3)$. Neither passes at 89. This removes the final class.

## 4. A shorter proof at 414, and why the square of 13 matters

In fact the unique degree-six class suffices with higher powers of support primes. Write
$$
Y_0=2^A3^G23^C,\quad Y_1=5^B83^D,\quad Y_2=2^E13^F,
$$
where $(A,G,C,B,D,E,F)\equiv(3,1,0,2,0,1,1)\bmod 6$.

1. Since $A\ge3$, $Y_2=2\bmod4$, forcing $E=1$. Then $F$ odd gives $Y_2=10\bmod16$ and $Y_0=8\bmod16$, so $A=3$.
2. As $5^6=83^6=1\bmod9$, $Y_1=25\bmod9$, hence $Y_0=24\bmod9$ and $G=1$.
3. Now $23^6=1\bmod169$ gives $Y_0=24\bmod169$ and $Y_2=26\bmod169$. Thus $F=1$ and $Y_2=26$ exactly. This contradicts $Y_2=2\bmod23$.

Conversely, let $m=23^\alpha83^\beta n$ with $n$ coprime to $23\cdot83$, **$13^2\nmid n$**, and $\varphi(n)$ coprime to $11\cdot23\cdot41\cdot83$. There are arbitrarily large individual integers $Y_i$ with exactly the required prime supports, consecutive modulo $m$, with the three change gcds pairwise coprime and upper exponents matching $(24,25,26)$ modulo 210. This permits 13 to the first power and all other support primes to arbitrary powers. The integers need not be consecutive over the integers.

Enlarge both depths $\alpha,\beta$ to at least 1. Put $L=\operatorname{lcm}(210,\varphi(n))$, $H=11\cdot23^{\alpha-1}$, $K=41\cdot83^{\beta-1}$. These three moduli are pairwise coprime. Use
$$
Y_0=24\cdot23^C,\quad Y_1=25\cdot83^D,\quad Y_2=2\cdot13^F
$$
with $C,D,F$ arbitrarily large, congruent to $0,0,1$ modulo $L$. This gives the desired subset residues at $n$ by Euler's theorem, with the possible single factor 13 handled directly. Relative to $414,415,416$ the first two change gcds are 1, from the change at 3 and 5 respectively. At the third position the change at 2 is $-4$.

* At $23^\alpha$ require $Y_1=1$, $Y_2=2$. The orders of $83,13$ there are $2H,H$ respectively, by direct calculation modulo 23 and $23^2$ followed by lifting. The target $25^{-1}$ for $83^D$ is a square, so the required $D$ is even. For $13^F=1$ use $F=0\bmod H$.
* At $83^\beta$ require $Y_0=-1$, $Y_2=1$. The orders of $23,13$ are $K,2K$. The target $-1/24$ is a square modulo 83 and $1/2$ is a nonsquare. Thus $C$ is determined modulo $K$ and $F$ has a compatible odd residue modulo $2K$.

These conditions agree in parity with the prescriptions modulo $L$. CRT completes the construction. At their own primes 23 and 83 the large exponents give zero. This demonstrates a real distinction between testing a support prime and testing its square.

## 5. Reproduction

The [main program](joint_degrees.py) uses powered residues. The [recheck](audit_joint_degrees.py) uses Luis Cebrian Fraile's [affine feasibility solver](linked_exponent_sieve.py) instead of the parity kernel enumeration, lists odd-degree changes directly, and intersects sets of possible starts at each modulus. It rechecks exclusion using the indicated degrees and all available external primes below 500, without claiming to reproduce the first failing prime in the same order. For 414 it separately enumerates the last two positions modulo 66. Both programs use the same earlier residual-list definition. See the [log](joint_degrees.log).

~~~bash
set -eo pipefail
python3 joint_degrees.py | diff -u joint_degrees.log -
~~~

Run from the repository root with Python 3.10+ and assertions enabled. Developed with OpenAI ChatGPT (GPT-6, Codex). Independent mathematical review and priority assessment are pending.
