# Stage 98 — A common multiplier, finite certificates and multiplicative rank

**Partial results for [Erdős #850](https://www.erdosproblems.com/850).** We have not proved that every upper block admits a rejection certificate. We prove that whenever rejection is true it has a certificate of subpower size. We also obtain restrictions on the six entries of a putative counterexample independently of the certificate method.

## 1. What must be synchronized

Let $0<x<y$, $a_i=x+i$, $b_i=y+i$ for $0\le i\le2$. Write $\mathrm{supp}(z)$ for the set of primes of $z$. A match means $\mathrm{supp}(a_i)=\mathrm{supp}(b_i)$ at each position. Put

$$
Q=y(y+1)(y+2),\quad R=\mathrm{rad}(Q),\quad \Delta=y-x,\quad
g_i=\gcd(a_i,b_i),\quad d_i=a_i/g_i,\quad n_i=b_i/g_i,\quad D=d_0d_1d_2.
$$

Every match has $\Delta=mR$. Conversely, given $\Delta=mR$, the primes of each upper entry already divide the aligned lower entry. Failure of the reverse inclusion is equivalent to the existence of a prime $p\mid D$ with $p\nmid mR$. These implications are from [Stages 95](../stage95/RadicalTest95.lean) and [96](../stage96/Heavy96.lean).

Take $F=R$ or any positive multiple of $R$ forced to divide $\Delta$ in a match, for example by [Stage 97](../stage97/Force97.lean). Write $\Delta=Fu$ and set

$$
G_i=\gcd(F,b_i),\quad B_i=b_i/G_i,\quad L_i=F/G_i,\quad
U_i=\{u>0:\ \exists A>0,\ A+L_i u=B_i,\ \mathrm{supp}(A)\subseteq\mathrm{supp}(b_i)\}.
$$

The set $U_i$ uses only upper data. Each choice gives the whole lower entry $G_i A=b_i-Fu$ and fixes the signs and magnitudes of all changes in that row. In particular for $h>0$ the two possibilities satisfy

$$
\begin{aligned}
\nu_p(b_i)-\nu_p(a_i)=h
&\iff \nu_p(u)+h=\nu_p(B_i),\\
\nu_p(a_i)-\nu_p(b_i)=h
&\iff L_i u\equiv B_i\pmod{p^{\nu_p(B_i)+h}}
\quad\text{and the next lift fails}.
\end{aligned}
$$

See [Sync98](Sync98.lean). A match exists for this $y$ exactly when the three $U_i$ have a common element. The reconstruction is $x=y-Fu$. See [Fibre98](Fibre98.lean). Nonempty individual lists need not suffice.

## 2. One prime power suffices at every height

For $k>0$ define the residue test

$$
J_k(y,F)\quad\Longleftrightarrow\quad
\bigcap_{i=0}^2\{u\bmod k:u\in U_i\}\ne\varnothing.
$$

* Failure at **any** $k$ rejects the block. At $F=R$, `jointEscape98` in [Exact98](Exact98.lean) supplies the outside prime for every admissible $x$.
* Put $S_0=\bigcup_i U_i$, $s=|S_0|$ and $Y=y+2$. Some prime power
  $k\le2((\lfloor\log_2 Y\rfloor+1)s^2+1)$ separates all elements of $S_0$. At such a modulus a shared residue forces the very same integer in all rows.
* For every integer $n\ge1$ a separating prime power can be chosen with $k^n\le C_n(y+2)$. With $r=5n$ we take $C_n=(36r(r^{r^r})^2)^n2^r$. See `upperExact98` in [Small98](Small98.lean). [Lift98](Lift98.lean) proves the version with a certified $F$ and the independence tests in section 4.

Here $k$ may depend on $y,F,n$. Nothing shows that a fixed modulus, such as 3, works universally.

### Separation argument

Multiply all positive differences of distinct elements of $S_0$, once per unordered pair, to obtain $T$. Then $1\le T\le Y^{s^2}<2^N$ for $N=(\lfloor\log_2 Y\rfloor+1)s^2+1$. The central binomial coefficient $\binom{2N}{N}$ is at least $2^N$, and each of its exact prime powers is at most $2N$. If all such powers divided $T$, their product would divide $T$. Thus one of them misses $T$ and cannot divide any individual difference. This proves [Separate98](Separate98.lean), including the singleton and empty cases.

To bound $s$, write each supported $A<U^r$ uniquely as $z^r\prod_{p\mid b}p^{e_p}$ with $0\le e_p<r$. Then $z<U$ and there are at most $U r^{\omega(b)}$ possibilities. For $w\ge1$, $w^{\omega(b)}\le w^w b$ by splitting at $p=w$. Taking $w=r^r$ and $Y\le U^r$ gives $s\le3r^{r^r}U^2$. The choice $U=2^{\lfloor(\log_2 Y)/r\rfloor+1}$ satisfies $U^r\le2^rY$ and $\lfloor\log_2 Y\rfloor+1\le rU$. Substitution gives $k\le36r(r^{r^r})^2U^5$. See [Count98](Count98.lean) and [Bound98](Bound98.lean).

## 3. A finite certificate without a dense table

Take $F=R$, $H=y+3$ and $M=Rk$. The verifier receives $k>0$ and a finite list $S\subseteq[1,H)$. It checks the following two conditions, using only the prime factors of $Q$ and elementary arithmetic.

1. **Closure.** Require $1\in S$. For every $a\in S$ and every prime $p\mid R$ with $pa<H$, some $b\in S$ satisfies $b\le pa$ and $b\equiv pa\pmod M$.
2. **Rejection.** For every $1\le c\le k$ with $Rc<y$, some $i\in\{0,1,2\}$ has no $a\in S$ with $a\le z_i$ and $a\equiv z_i\pmod M$, where $z_i=y+i-Rc$.

The entries of a supplied list need not be factored. Condition 1 implies that every positive integer below $H$ supported on $R$ has a representative in its class at most as large. In a match take $c$ to be the least **positive** representative of $m$ modulo $k$. Each $x+i$ is supported on $R$, lies below $H$ and satisfies $x+i\le z_i$ in that class. This contradicts condition 2. See `sparseEscape98` in [Sparse98](Sparse98.lean).

The underlying weight $w(z)$ is the least entry of $S$ in the class of $z$, with default $H$. It is periodic modulo $M$, $w(1)\le1$ and $w(pa)\le p w(a)$ for $p\mid R$. Induction gives $w(a)\le a$ on all positive supported integers. Conversely, if $J_k$ fails, take all supported integers below $H$. A representative $a\le z_i$ in the required class would have $a=b_i-R(c+kt)$ for some $t\ge0$. Every prime of $a$ divides $R$, hence also $b_i$. Representatives at all three positions would give a shared residue. This proves completeness at fixed $k$ in [Potential98](Potential98.lean) and [Dual98](Dual98.lean).

**Size theorem.** For every $n\ge1$ and $y>0$, the absence of a match is equivalent to the existence of a certificate as above with $k$ a prime power and

$$
 k^n\le C_n(y+2),\qquad |S|^n\le C'_n(y+3),\qquad
 C'_n=(r^{r^r})^n2^r\ \text{ with }\ r=4n.
$$

This is `sparseIff98` in [Size98](Size98.lean). Apply the counting argument to $R\le(y+3)^3$ to obtain $|S|\le r^{r^r}U^4$ with $U$ chosen for $y+3$. The theorem bounds the number of entries and the auxiliary factor $k$. The full modulus is $Rk$. The constants are very large. There is no assertion of a polynomial time algorithm in the bit length or a bound on factoring the input.

## 4. Multiplicative independence and signs

Every match satisfies the following restrictions.

* Each pair $a_i,b_i$ is multiplicatively independent. In particular every position has at least two distinct primes. See [GapRank98](GapRank98.lean) and [GapIndependent98](GapIndependent98.lean).
* At an even endpoint the halves $a_i/2,b_i/2$ are also independent. When both entries are $2\bmod4$, there must be two distinct odd primes. For every odd $p$ there dividing $a_i$ there is an odd $q$ of the same support with $\nu_p(b_i)\nu_q(a_i)\ne\nu_p(a_i)\nu_q(b_i)$. Thus a forced divisor $4\mid F$ rules out any endpoint $b_i\equiv2\bmod4$ with at most one odd prime. See [GapHalf98](GapHalf98.lean) and `singleOddEscape98` in [Lift98](Lift98.lean).
* The six entries have multiplicative rank at least five. Removing any one endpoint entry leaves five independent numbers. **All six are independent** if $x$ is odd or $x\equiv y\pmod4$. Any nontrivial relation has zero coefficients at both centers and opposite nonzero coefficients within each endpoint pair. Here “opposite” refers to the signs. See `rankFive98`, `rankSix98` and `rankAlternative98` in [RankProduct98](RankProduct98.lean).

The local proof reduces a power relation to a common base. For the right endpoint or center the preceding position forces the upper exponent to be twice the lower one, by lifting valuations of $z^j-1$ and comparing growth. Neighboring supports exclude the resulting square. At the left endpoint use the plus version with $z^j+1$ dividing $(z^2-1)j$ under the required support containment. Only $j=2$ or $(z,j)=(2,3)$ can remain, and the other positions exclude these. Details are in [GapPower98](GapPower98.lean), [GapReject98](GapReject98.lean) and [GapPlus98](GapPlus98.lean). For the six-entry argument, the center support is disjoint from the endpoints. The only possible shared prime between endpoints is 2. Equal even start residues modulo 4 give one endpoint whose odd halves are coprime to the opposite endpoint, so its exponents can be separated first.

For the signs, set $M_i=n_i-d_i$, $\epsilon=\gcd(x,2)$ and $t=\gcd(M_0,M_1,M_2)$. For a permutation $i,j,l$ of $0,1,2$ and odd $p\mid g_i$, suppose

$$
\left(\frac{\epsilon M_i t(j-i)(l-i)}p\right)=-1.
$$

Then **one** of $j,l$ has both an odd rise and an odd drop, at two distinct primes which are quadratic nonresidues modulo $p$. See `signed98` in [PairSigns98](PairSigns98.lean). There are refinements for a known direction in [PairDirection98](PairDirection98.lean), [PairThree98](PairThree98.lean) and [PairSeven98](PairSeven98.lean). Independently, if every odd change at an odd prime is confined to one position and $m$ is even, then $8\mid m$, strengthened to $16\mid m$ for the center by [PairPower98](PairPower98.lean).

## 5. Two other ways to organize the search

### Recover the lower start from one group of primes

Assign the upper primes to **any** three groups. In a match let $A_i=a_i/G_i$ and for a fixed group let $c_i$ be the full part of $A_i$ supported in that group. Write $C=\prod_i c_i$. The three group products multiply to $\prod_i A_i$. For the largest one,

$$
x^3<x(x+1)(x+2)=\left(\prod_i G_i\right)\left(\prod_i A_i\right)
\le 2F C^3\le (FC)^3.
$$

Here $F$ is even. The linear congruences $L_i v\equiv B_i\pmod{c_i}$ determine $v$ modulo $C$ whenever consistent. Adjacent row moduli are coprime. A shared factor 2 between the endpoint moduli would force both lower endpoints to be divisible by 4, which is impossible. The lower start is therefore

$$
x=(y-F(v\bmod C))\bmod (FC).
$$

For the true assignment the inner difference is positive. Implementations discard proposed values with $F(v\bmod C)\ge y$. Testing the reconstructed start against all three supports is essential. Try the three groups separately, with exponents bounded by $\lfloor\log_p(B_i-1)\rfloor$ when $B_i>1$. A balanced partition uses at most $\lceil\omega(Q)/3\rceil$ distinct prime bases per group. The prime 2 can occur in two upper entries. This bound counts bases, not exponent assignments.

[SyncThird98](SyncThird98.lean) proves recovery, [SyncEscape98](SyncEscape98.lean) proves the equivalence at $F=R$, and [SyncHeight98](SyncHeight98.lean) gives restrictions on two starts sharing partial rows. [colors98.py](colors98.py) implements the congruence solver.

### Eliminate the starts using two adjacent ratios

Let $n/d$ and $u/v$ denote positive reduced fractions greater than 1. In this paragraph $u$ denotes a numerator. Write

$$
C=nv-ud,\qquad M=n-d,\qquad H=u-v.
$$

These fractions occur as $y/x,(y+1)/(x+1)$ in a match if and only if all of the following hold.

* $C>0$, $C\mid M$ and $C\mid H$.
* $\mathrm{supp}(nd)\subseteq\mathrm{supp}(H)$ and $\mathrm{supp}(uv)\subseteq\mathrm{supp}(M)$.
* $\mathrm{supp}((dH+2C)(nH+2C))\subseteq\mathrm{supp}(2C)$.

Then $C=\gcd(M,H)$, $\Delta=\mathrm{lcm}(M,H)$, $x=dH/C$ and $y=nH/C$. The determinant for each consecutive pair of rows is the gcd of their two steps. The gcd of the two determinants is $t$ and $\epsilon C_{01}C_{12}=tM_1$. See [GapDet98](GapDet98.lean), [GapCommon98](GapCommon98.lean), [GapRatio98](GapRatio98.lean) and `exactRatio98` in [GapExact98](GapExact98.lean). By `detPrimes98`, $2C$ must have at least two distinct prime divisors, both dividing $C$ when $x$ is odd.

## 6. Reproduction and limits

With Lean 4.24.0, Mathlib v4.24.0 on `LEAN_PATH` and Python 3.10 or later, run from the repository root.

```sh
python3 stage98/verify98.py
python3 stage98/check98.py
```

The verifier compiles the entire local dependency graph in a temporary directory, tests the exported statements together and checks the axioms of every public theorem in this stage. No `sorry`, `native_decide` or additional axioms are required. See [verification.log](verification.log) and [checks98.log](checks98.log).

**Two positions.** Through $y=10^6$ there are 135 upper starts with $\mathrm{rad}(y(y+1))<y$. The Stage 97 forced-divisor test retained 31. At the original radical step, 21 of those 31 have an empty row. One further case has two nonempty incompatible lists. The remaining nine are genuine pairs, including $(75,1215)$. Sparse certificates at $k=3$ reject exactly 126 of the original 135. [Example98](Example98.lean) proves the exceptional calculation independently in Lean.

| Upper start | Step | Row 0 | Row 1 | Common residues mod 2 | Common residues mod 3 |
|---|---|---|---|---|---|
| 4374 | 210 | 19 | 15, 20 | 1 | None |

**Three positions.** No upper start through $10^6$ even passes $R<y$. This range cannot measure the strength of the new rejection test on triples. To exercise reconstruction on positive instances we instead test the one-sided condition $\mathrm{supp}(a_i)\subseteq\mathrm{supp}(b_i)$ with $F\mid\Delta$ for $F=2,4,6$ and $1\le y\le500$. The program checks 2,304 small congruence systems and recovers exactly the same 621 pairs as direct search. These are controls for one-sided inclusion only.

**Remaining objective.** Prove that for every $y$ with $R<y$ a list satisfying both conditions of section 3 exists, or rule out the determinant system in section 5. The size theorem supplies bounds conditional on rejection. It does not construct a contradiction for every upper block. An independent external approach to bounding the height is the [Hexagon preprint, version 1](https://hexagonmath.org/pdf/2612.05329v1), which uses the length comparison stated in its section 5. None of the Lean arguments here uses that comparison.
