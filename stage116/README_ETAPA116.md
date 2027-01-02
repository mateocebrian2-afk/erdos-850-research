# Stage 116 — Simultaneous auxiliary primes and a fixed triple

Partial results on [Erdős #850](https://www.erdosproblems.com/850). A match consists of $0<x<y$ with the same prime divisors at $x+i$ and $y+i$ separately for $i=0,1,2$. Fix the reduced positive step

$$
\frac uv=\frac{y-x}{x(x+1)(x+2)},\qquad D=|u-v|,\qquad E=2u+v,\qquad P=uvDE.
$$

Assume $u\ne v$ as required by [Stage 114](../stage114/README_ETAPA114.md). Three results guide the search.

* **An exact two-prime obstruction.** At $u=16777217,\ v=1$, either 47 or 139 alone can be adjoined to all primes of $P$ at arbitrary depths. Adjoining both fails already at their first powers. See [MainPair116](MainPair116.lean).
* **A uniform cutoff.** For any finite choice of exterior primes, all their powers reduce to one explicit simultaneous modulus, provided the internal primes are tested at arbitrary depth. See [Joint116](Joint116.lean).
* **A fixed triple.** If all tests pass without an actual match, three distinct primes can be chosen once and for all, one per position. Their entire prime powers in every modulus must divide the corresponding targets simultaneously. See [Main116](Main116.lean).

The step in the example was already excluded by 3 in [Stage 115](../stage115/README_ETAPA115.md). The example separates joint testing from testing those two primes individually. It leaves open whether every impossible step admits a single exterior obstruction. **The general problem remains open.**

## The layer used throughout

Write $Z_0=u(z+1)(z+2)+v,\ Z_1=uz(z+2)+v,\ Z_2=uz(z+1)+v$. Set $c_i=\gcd(Z_i,v)$, $T_i=Z_i/c_i$, $B_0=B_2=E$, $B_1=D$. A positive integer is supported on $B$ when all its prime factors divide $B$.

For $P\mid M$ with $M>0$, write $L(M,z)$ for [layer114](../stage114/Layer114.lean). It requires $v\mid z(z+1)(z+2)$ and all the following at one $z$.

1. For each row a positive $B_i$-supported representative $n_i\equiv T_i\bmod M$ exists, by [exactScreen114](../stage114/Reduce114.lean).
2. The three $\gcd(T_i,M)$ exceed one and are pairwise coprime.
3. For each $p\mid M$ prime, $p\mid z+i$ exactly when $p\mid z+uz(z+1)(z+2)/v+i$.

The representatives here are modular witnesses. The actual reduced numerators of a match provide such witnesses at every modulus. Write $L(M)$ when some $z$ works. Testing $z$ modulo $vM$ suffices. Layers project to divisors that are multiples of $P$, and reflection $z\mapsto -z-2$ switches the endpoints. See [Rebuild116](Rebuild116.lean), [Direct116](Direct116.lean) and [Reflect116](Reflect116.lean).

## 1. Why 47 and 139 interact

Put $u=2^{24}+1,\ v=1$. Then $D=2^{24}$ and $E=5r$ with $r=6710887$ prime. Each endpoint has a prime in its target gcd. Disjointness leaves a single possible base at each endpoint, in either order. The center has base 2. As $97\mid u$, each power must be 1 modulo 97. Each exponent is divisible by 6, proved in [ForcePair116](ForcePair116.lean).

For $p=47$ or 139 the following data prescribe $Z_i$ at the extra prime in base order $(5,2,r)$.

| $p$ | $z\bmod p$ | $(Z_0,Z_1,Z_2)\bmod p$ | Exponents |
|---|---|---|---|
| 47 | 0 | $(7,1,1)$ | $(78,0,0)$ |
| 139 | 47 | $(80,116,125)$ | $(54,96,60)$ |

The exponents in the table are residue choices. Start with the [Stage 115 construction](../stage115/MainModel115.lean) at $P^h$ and exponents at least $24h$. The three bases raised to 138 are 1 modulo $6533=47\cdot139$. For each exponent $i$, prescribe $i'/6$ modulo 23 from the table and keep it equal to $i/6$ modulo $\varphi(P)P^h$. This is possible since $23\nmid P\varphi(P)$. Take $i'$ large. Its power agrees on the complementary prime powers by Euler's theorem, and both powers vanish on the base's own part of $P^h$. Combine the lower values by CRT. [GluePair116](GluePair116.lean) and [NeutralPair116](NeutralPair116.lean) do this for the full layer. [SinglePair116](SinglePair116.lean) verifies the one-digit hypotheses of Section 3 for each prime. Thus for each $h\ge1$ and either $p$ there is one $z$ working for **all** $P^hp^d$.

For both primes together, put $a=Z_0$ or $Z_2$ and $b=Z_1$. Then

$$
 (a-b-u)^2=u(b+u-1).
$$

For either endpoint base $t\in\{5,r\}$, substitute $a=(t^6)^i$, $b=(2^6)^j$ modulo 6533. Reducing $i,j$ modulo 23 gives only $(0,0)$, as checked by the kernel on $2\cdot23^2$ cases in [EdgePair116](EdgePair116.lean). Hence all three values are 1, contradicting $Z_0+Z_2-2Z_1=2u$ modulo 6533. [FailPair116](FailPair116.lean) excludes every multiple of $6533P$. In particular, if $P\mid M$ and $M$ is supported on $6533P$, then

$$
 L(M)\quad\Longleftrightarrow\quad 6533\nmid M.
$$

## 2. One bounded row recovers an integer match

Let $P\mid A$, $A>0$. Suppose a layer at $A^k$ has a representative $n_i\le L$. Define

$$
 B=(vL)^2+3uvL+4uv+vL+1,\quad T=2vB,\quad
 H=T+uT(T+1)(T+2)+2,\quad r=1+\lfloor\log_2(B+H)\rfloor .
$$

If $k\ge r+2$, there is an actual match with lower value at most $T$. The proof uses the following three steps.

1. For $j\ne i$, set $m=\gcd(n_j,A^k)$ and $c=c_i n_i$. Then $m\mid Z_j$ and $Z_i\equiv c\bmod m$. Eliminating $z$ shows that $m$ divides the indicated integer.

| Fixed row $i$ | Other row $j$ | Integer |
|---|---|---|
| Endpoint | Center | $c^2-2uc+uv$ |
| Center | Endpoint | $c^2+uc+uv$ |
| Endpoint | Endpoint | $c^2-2uc+4uv$ |

Since $c\equiv v\bmod u$, equality to zero forces $u=1$, whence $v\ge2$ and none vanishes. Thus $m\le B<2^k$. All factors of $n_j$ divide $A$. If $n_j\nmid A^k$, a prime $q$ of its excess has $q^k\mid m$, impossible. Consequently every $n_j\le B$. See [Eliminate116](Eliminate116.lean) and [BoundRows116](BoundRows116.lean).

2. Write $a=c_0n_0$, $b=c_2n_2$. The modulus is divisible by $2uvP^r$. Since $Z_0-Z_2=2u(z+1)$, $X=|a-b|/(2u)$ is integral, $X\le T$ and $z+1\equiv\pm X\bmod vP^r$. The gcd conditions exclude $X=0,1$. Transfer or reflect the layer to $X-1$ modulo $P^r$.

3. The upper candidate plus two is at most $H<2^r$, so [recover114](../stage114/Main114.lean) proves the match. See [Recover116](Recover116.lean), [Rigid116](Rigid116.lean) and [Branch116](Branch116.lean). In particular, a match exists exactly when some uniform $L$ allows one small representative at every internal depth. The position of that representative may vary.

## 3. Uniform control of exterior powers

For $P\mid A$, $A>0$, $p$ prime outside $A$, put

$$
 b(A,p)=\max\left(\{1\}\cup\{\nu_p(q^{(p-1)\varphi(A)}-1):q\mid DE,\ q\text{ prime}\}\right).
$$

Here $p$ is odd because $P$ is even. [cutoff116](Raise116.lean) proves

$$
 \big(\forall k\ge1,\ L(A^kp^{b(A,p)})\big)
 \quad\Longleftrightarrow\quad
 \big(\forall h\ge1,\ \exists z,\ \forall d\ge0,\ L(A^hp^d,z)\big).
$$

In particular $b=1$ if $p\nmid\varphi(A)$ and every allowed $q$ satisfies $q^{p-1}\not\equiv1\bmod p^2$ by [Simple116](Simple116.lean). The cap is sufficient and may exceed the minimal precision.

**Proof.** At target modulus $M$ divisible by $P$, a row is saturated at $q\mid B_i$ if $q$ is coprime to $c=M/\gcd(T_i,M)$. Equivalently the whole $q$-part of $M$ divides $T_i$. A supported representative that does not divide $M$ supplies such a prime. Otherwise a representative dividing $M$ is small enough for Section 2 with $L=M$, provided the input layer also contains $P^{r+2}$. An actual match then works at all moduli.

For $M\mid A^s$, multiplying a representative by powers of $q^{(p-1)\varphi(c)}$ preserves the row modulo $M$. The valuation at $p$ of this multiplier minus one is at most $b(A,p)$ since $\varphi(c)\mid\varphi(A)A^s$ and $p\nmid A$. The [digit lemma](../stage113/DigitProbe113.lean) therefore corrects every further digit at $p$. All three corrections keep $z$ fixed. The remaining layer conditions persist because $p$ is outside the supports. See [CapLift116](CapLift116.lean), [UniformLift116](UniformLift116.lean) and [Raise116](Raise116.lean).

**Simultaneous form.** For any $W>0$ coprime to $P$, write $W_p=W/p^{\nu_p(W)}$ and set

$$
 C(W)=\prod_{p\mid W}p^{b(PW_p,p)}.
$$

Then [Joint116](Joint116.lean) gives

$$
 \big(\forall h\ge1,\ L(P^h C(W))\big)
 \quad\Longleftrightarrow\quad
 \big(\forall t>0\text{ supported on }W,\ \forall h\ge1,\ L(P^h t)\big).
$$

To multiply a previously admitted exterior factor by one more $p$, remove its whole $p$-part temporarily. The remaining modulus divides a power of $PW_p$, so the same cap applies throughout the induction. [Propagate116](Propagate116.lean) uses higher internal precision as needed. This accounts for interactions between different primes. The theorem does not bound the internal depth or the number of exterior primes needed.

## 4. A fixed triple for all moduli

If every capped test passes, [Global116](Global116.lean) gives $L(M)$ for every positive multiple of $P$. Suppose there is no match. Section 2 applied at sufficiently high precision forces every row to have a saturated prime at the required lower precision. Pairwise coprimality makes the three primes distinct. There are finitely many possible triples $(q_0,q_1,q_2)$ with $q_i\mid B_i$. If each failed somewhere, the product of those moduli times $P$ would defeat all triples simultaneously, by downward projection. See [Fixed116](Fixed116.lean).

Hence one fixed triple works at every $M$, meaning that for each $M$ there is a common $z$ with $L(M,z)$ and

$$
 q_i^{\nu_{q_i}(M)}\mid T_i(z)\qquad(i=0,1,2).
$$

The value $z$ can vary. This conclusion does not assert that the triple and a match are mutually exclusive. If a modulus $M$ excludes every triple, [Tight116](Tight116.lean) gives a finite residual test for genuine matches. Some reduced numerator $n_i$ must divide $M$, forcing $u x(x+1)+v\le vM$. The full layer may still pass at that modulus.

## 5. Additional results

* [FAMILY116.md](FAMILY116.md) gives a character criterion using the prime assigned to the opposite endpoint. It includes a two-parameter exclusion and a separate infinitude proof outside Lean.
* [MainLift116](MainLift116.lean) and [SignLift116](SignLift116.lean) study the central sign condition when $u=D+1$ and $v=1$. For odd $m$ coprime to $D$, a single supported $n\equiv1\bmod u$ with $m\mid n+D$ yields representatives for every $m^h$ divisible by arbitrarily high powers of $D$. When $m$ is also coprime to $u$, failure is equivalent to a cyclic character of 2-power order modulo $um$ trivial on all primes of $D$ and nontrivial on $-1$. Restricting the available primes can destroy lifting.
* For an actual match, use $n=n_1,\ d=d_1,\ N=n_0n_2$ and $R=N/\gcd(N,n-d)=\operatorname{lcm}(N/\gcd(N,E),\operatorname{ord}_N(n/d))>18u^2$ from Stage 115. [OuterGap116](OuterGap116.lean) proves $3u^2m<R$ for every $m\mid y-x$ coprime to $P$. [PowerGap116](PowerGap116.lean) supplies $m\mid y-x$ if $m$ is coprime to $48D$ and all three reduced ratios have equal numerator and denominator powers modulo $m$ at one common exponent in $\{1,2,3,4\}$. No proof that such $m$ must be large enough for a contradiction is given.
* [Adjust116](Adjust116.lean) reconstructs all three quadratic values at an exterior prime power from exact quadratic identities and one linear congruence.

## 6. Reproduction

Use Lean 4.24.0, leanc, Mathlib v4.24.0 and its packages on LEAN_PATH, and Python 3.10+.

~~~sh
python3 verify116.py
python3 check116.py
~~~

The [verifier](verify116.py) follows 375 earlier modules and 46 new modules. The [recorded run](verification.log) used --prebuilt for earlier dependencies, rebuilt the 46 new modules in isolation and checked all 85 public theorem signatures and axiom reports. Only propext, Classical.choice and Quot.sound, or subsets, occurred. The new modules emitted no warnings. The [independent checks](check116.log) enumerate the local residues, test the quadratic identities and the affine family, and construct simultaneous representatives for each individual exterior prime through depth ten. They supply no input to Lean.

**Next question.** Can every possible fixed triple be defeated by an explicit choice of auxiliary primes sharing an exponent constraint, and can the remaining bounded candidates be excluded uniformly? The two-prime example gives a model for the first step.
