# Stage 118 — One central exponent and the simultaneous obstruction

Partial results on [Erdős #850](https://www.erdosproblems.com/850). A match consists of $0<x<y$ such that $x+i$ and $y+i$ have the same set of prime divisors separately for $i=0,1,2$.

**Question from [Stage 117](../stage117/README_ETAPA117.md).** For a fixed reduced step, can some finite set of auxiliary primes obstruct every triple of internal primes? Here we give an exact description of what would prevent this. We do **not** prove the existence of the obstruction for every step.

* [MainProfile118](MainProfile118.lean) replaces a different witness at every modulus by one compatible system of exponents on three disjoint prime sets. Only two polynomial identities and a finite initial test remain.
* [Irrational118](Irrational118.lean) forces an irrational $p$-adic exponent in **each** complementary row at every prime in either endpoint set. A logarithmic argument below gives transcendence, also at central primes, outside Lean.
* [Signed118](Signed118.lean) isolates a single central exponent. A surviving triple would force a three-term exponential equation with one exponent restricted to a progression, soluble modulo every positive integer but insoluble even with signed integer exponents. This conclusion uses a known finiteness theorem as an explicit input. [Skolem118](Skolem118.lean) states exactly the remaining local-global hypothesis that would suffice.
* [DENSITY118](DENSITY118.md) proves by Kummer theory and Chebotarev that one auxiliary prime can force simultaneous avoidance of any prescribed finite list of algebraic values. The prime depends on the list. This does not exclude every point of the curve.

## 1. The test and its exact finite extension

Fix

$$
 \frac uv=\frac{y-x}{x(x+1)(x+2)},\qquad D=|u-v|,\qquad E=2u+v,\qquad P=uvDE,
$$

where $u,v$ are coprime positive integers and $u\ne v$. Write $B_0=B_2=E$, $B_1=D$. Use

$$
 Z_i(z)=u\prod_{0\le j\le 2,\ j\ne i}(z+j)+v,\qquad
 c_i=\gcd(Z_i(z),v),\qquad T_i(z)=Z_i(z)/c_i.
$$

At $M>0$ with $P\mid M$, a [layer](../stage114/Layer114.lean) at $z\ge0$ requires the following.

1. $v\mid z(z+1)(z+2)$. Put $w=z+uz(z+1)(z+2)/v$.
2. Each $T_i$ has a positive representative $n_i\bmod M$ supported on $B_i$, meaning that all primes of $n_i$ divide $B_i$. See [exactScreen114](../stage114/Reduce114.lean).
3. The numbers $\gcd(T_i,M)$ exceed one and are pairwise coprime. For each prime $\ell\mid M$, one has $\ell\mid z+i$ exactly when $\ell\mid w+i$.

Fix distinct primes $f=(q_0,q_1,q_2)$ with $q_i\mid B_i$. A rooted layer also requires $q_i^{\nu_{q_i}(M)}\mid T_i$. Say that $f$ **survives** if such a layer exists for every positive multiple of $P$. The witness $z$ may vary.

### Exact cosets for a new modulus

Take $C>0$ coprime to $M$, possibly composite. Fix a rooted layer at $M$ and choose any representatives $n_i$. Set $g_i=\gcd(T_i,M)$ and $L_i=M/g_i$. Define

$$
 H_i=\{a\bmod C:\ a>0,\ a\text{ supported on }g_i,\ a\equiv1\bmod L_i\}.
$$

This is a finite subgroup of the units modulo $C$. Generate the subgroup modulo $L_i C$ using all primes dividing $g_i$ but not $L_i$, keep values equal to 1 modulo $L_i$, and project to $C$. It is important to impose the condition on the **product** of the generators.

The exterior residues of possible representatives are exactly $n_i H_i$. Indeed, both $n_i/g_i$ and any alternative $n'_i/g_i$ are supported on $g_i$, are units modulo $L_i C$, and agree modulo $L_i$. Multiply the latter by the inverse of the former, represented by a nonnegative power using Euler's theorem. Conversely any such multiplier preserves $n_i\bmod M$. This proves [fiber118](Fiber118.lean).

A lift to $MC$ with the lower variable fixed modulo $vM$ exists exactly when some $A_i\in c_i n_i H_i$ satisfy the two congruences

$$
 A_0+A_2\equiv 2A_1+2u,\qquad
 (A_0-A_2)^2\equiv4u(A_1+u-v)\pmod C. \tag{1}
$$

Indeed $2u$ is a unit modulo $C$ since $2\mid P$. Recover the exterior variable as $(A_0-A_2)/(2u)-1$ and combine it with $z$ by the Chinese remainder theorem. The new row values are units at primes of $C$, which preserves the divisibility requirements. See [Quad118](Quad118.lean), [Attach118](Attach118.lean) and [Coset118](Coset118.lean).

Let $\operatorname{hit}(f,M,C)$ mean that some $z<vM$ permits this test. By [exact118](Exact118.lean) this is equivalent to a rooted layer at $MC$. For $W>0$ coprime to $P$, put $b=\operatorname{depth117}(u,v,PW)$ using the [explicit bound](../stage117/Depth117.lean). Then

$$
 \operatorname{hit}(f,P^{4b},W^{4b})
$$

decides persistence at **all** depths on the primes of $PW$. [Exact118](Exact118.lean) also gives the test over an enlarged internal modulus and a first-power version for regular auxiliary primes.

By [common118](Common118.lean), no triple survives if and only if a **single** such $W$ makes this test fail for all triples. Take the product of one failing modulus for each of the finitely many triples and remove the primes of $P$. If such $W$ is found, [bounded118](Common118.lean) reduces the existence of a match at this step to a finite test. It suffices to check matches with

$$
 u x(x+1)+v\le v P^{4b},\qquad
 \frac{y+i}{\gcd(x+i,y+i)}\mid P^{4b}\quad\text{for some }i.
$$

The bound depends on the step and the obstruction. The bounded candidates still require exclusion.

## 2. A single compatible exponent system

Here is the unconditional equivalence in [mainProfile118](MainProfile118.lean). The triple $f$ survives if and only if the following data exist.

* For each $i$, a finite set $S_i$ of primes dividing $B_i$ with $q_i\in S_i$, a positive divisor $c_i\mid v$ and a positive $d_i$ supported on $B_i$. No prime in $S_i$ divides $d_i$. The three sets $S_i\cup\operatorname{supp}(d_i)$ are pairwise disjoint.
* For every $r\in S_i$ and $L\ge1$, an exponent residue $0\le\epsilon_{ir}(L)<L$. These satisfy $\epsilon_{ir}(L')\equiv\epsilon_{ir}(L)\bmod L$ whenever $L\mid L'$. They can be extended by zero off the supports.
* Put $a_i=c_i d_i$ and, for $M>0$, set

$$
 A_i(M)=a_i\prod_{r\in S_i}r^{\epsilon_{ir}(\varphi(M))+M\varphi(M)}.
$$

Require (1) with $C=M$ and $A_i=A_i(M)$ at **every prime power** $M$. Also require one [seed](SeedProfile118.lean) at $L_0=2uvP$. This is a $z<L_0$ passing the original layer at $P$, with $\gcd(Z_i(z),v)=c_i$ and $A_i(L_0)\equiv Z_i(z)\bmod L_0$.

**Necessity.** Use layers at $P n!$ and a nonprincipal ultrafilter. Each prime valuation of a representative either stabilizes at a finite value or exceeds every threshold along the filter. Freeze the former into $d_i$ and let the latter form $S_i$. The anchors belong to the latter sets. The coprimality tests force disjointness. A second simultaneous selection fixes the residues of the unbounded exponents and the lower variable compatibly at all moduli. See [FixedProfile118](FixedProfile118.lean), [JointProfile118](JointProfile118.lean) and [PeriodicProfile118](PeriodicProfile118.lean).

**Sufficiency.** The exponents in $A_i(M)$ are large enough to give zero on the prime-power part belonging to their base and have the desired residues on the remaining unit parts. Thus $A_i$ is compatible under reduction, and the prime-power equations give (1) at composite moduli. Given $P\mid M$, work first at $N=4uvM$. The seed makes $2u(w+1)\equiv A_0(N)-A_2(N)\bmod N$ soluble with $w\equiv z\bmod vP$. Multiplying the polynomial identities by $4u$ before cancellation recovers $Z_i(w)\equiv A_i(N)\bmod vM$. Now division by $c_i\mid v$ is legitimate. The seed retains the initial tests and the large powers provide all three anchors. See [SeedProfile118](SeedProfile118.lean) and [LocalProfile118](LocalProfile118.lean).

Consequently, a fixed triple has a finite obstruction precisely if every such system with a seed fails at some prime power. The failing prime power may depend on the system. [Main118](Main118.lean) retains the same exponents for the next two consequences.

## 3. Irrationality at the complementary rows

Let $j$ be an endpoint, $i\ne j$ and $m\mid T_j(z)$. Put $\kappa=-1$ for $i=1$ and $\kappa=2$ otherwise. Then

$$
 Z_i^2-\kappa u Z_i+\kappa^2 uv\equiv0\pmod m.
$$

Put $P_0=2$, $P_1=u$, $P_{n+2}=uP_{n+1}-uvP_n$ and

$$
 K_n=v^{2n}+2^n|P_n|v^n+(4uv)^n.
$$

For $n,t>0$, $s\ge0$, $\gcd(s,u)=1$, [mainRigid118](MainRigid118.lean) gives

$$
 s\equiv t T_i^n\pmod m\quad\Longrightarrow\quad
 m\le K_n\max(s,t)^2. \tag{2}
$$

Indeed $m$ divides

$$
 (c_i^ns)^2-\kappa^nP_n(c_i^ns)t+(\kappa^2uv)^nt^2.
$$

This integer cannot vanish. When $u>1$ reduce modulo a prime dividing $u$, using $u\mid P_n$. For $u=1$, $v>1$ the discriminant is negative by the [trace identity](TraceRigid118.lean) $P_n^2-4v^n=(1-4v)Q_n^2$, where $Q_n\equiv1\bmod v$ for $n>0$. Bounding its absolute value gives (2). [CenterRigid118](CenterRigid118.lean) permits every $m\mid Z_0 Z_2$ for the central row. [JointRigid118](JointRigid118.lean) treats products of powers of the two complementary rows, with the balanced case at $u=1$ excepted.

Now choose a prime $p\in S_j$. If $N>0$ and $a_r,b_r\ge0$ satisfy

$$
 N\epsilon_{ir}(p^h)+b_r\equiv a_r\pmod{p^h}\qquad(r\in S_i),
$$

then [exponentBound118](Bound118.lean) gives

$$
 p^{h+1}\le K_{N(p-1)}
 \max\left(\left(d_i^N\prod_{r\in S_i}r^{a_r}\right)^{p-1},
           \left(\prod_{r\in S_i}r^{b_r}\right)^{p-1}\right)^2.
$$

The extra factor $p-1$ makes the congruence valid on unit powers modulo $p^{h+1}$. The distinct supports make every base of the complementary row a unit there. If all the $p$-adic exponent components of row $i$ were rational, clearing their denominators would give the same $N,a_r,b_r$ for all $h$, contradicting the bound. This proves [irrationalRow118](Irrational118.lean). The conclusion is existential in $r$ for each choice of $i,j,p$.

### Transcendence, outside Lean

In fact for **any** $j$, including $j=1$, and $p\in S_j$, each $i\ne j$ has an exponent component transcendental over $\mathbb Q$. Let $z_p$ be the lower variable in the compatible limit at $p$. Then $Z_j(z_p)=0$ and $Z_i(z_p)=x$ is a nonzero algebraic root of $f_{ij}$ in [DENSITY118, Section 1](DENSITY118.md). The limit of the products of powers of $r\in S_i$ is $x/a_i$, a $p$-adic unit even if $p\mid c_i$. One may first pass to the limit before dividing by the fixed nonzero $a_i$. For $\epsilon_{ir,p}=\lim_h\epsilon_{ir}(p^h)$ continuity gives

$$
 \log_p(x/a_i)=\sum_{r\in S_i}\epsilon_{ir,p}\log_p r.
$$

Indeed $\varphi(p^h)$ is divisible by $p^{h-1}$, so the exponents used in $A_i(p^h)$ have these limits. The logarithms on the two sides together are linearly independent over $\mathbb Q$. A relation involving only the primes is impossible by unique factorization and the root-of-unity kernel on $p$-adic units. Any other rational relation, after clearing denominators and killing the root of unity, makes a positive power of $x$ rational and a unit at every prime of $u$. This uses $\gcd(a_i,u)=1$ and $\gcd(r,u)=1$ for $r\mid B_i$. [DENSITY118, Section 3, Step 1](DENSITY118.md) rules this out.

By [Baker–Brumer, Theorem 4.3 in Dasgupta's exposition](https://sites.math.duke.edu/~dasgupta/papers/Baker.pdf#page=21), these logarithms are also independent over the algebraic numbers. Hence the coefficients $\epsilon_{ir,p}$ cannot all be algebraic. Compatible residue systems can have transcendental components, so this conclusion alone gives no contradiction.

## 4. A single exponent suffices for a local-global reduction

For the data of Section 2 consider the equation

$$
 U_0+U_2-2U_1=2u,\qquad
 U_i=a_i\prod_{r\in S_i}r^{e_{ir}}. \tag{3}
$$

**Local solutions.** For every $L\ge1$ and $k\ge0$, restrict all exponents to

$$
 e_{ir}=\epsilon_{ir}(L)+L(k+y_{ir}),\qquad y_{ir}\ge0. \tag{4}
$$

Equation (3) then has a solution modulo every $M\ge1$. In the simultaneous selection in Section 2 prescribe precision $PM$, residues modulo $L$ and a lower bound $L(k+1)$ for the growing valuations. The resulting integer terms give (3) modulo $M$ by the linear identity of the three polynomials. This is [shiftLocal118](Shift118.lean).

**Finiteness input.** For fixed positive coefficients and disjoint finite prime supports, the triples of terms in (3) form a finite set of exact solutions even with $e_{ir}\in\mathbb Z$. For the nondegenerate triples, divide by $2u$, absorb the $a_i$ into the coefficients and use [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04) on the group generated by the primes in their respective coordinates. Its rank is $\sum_i |S_i|$. Each term determines all its exponents on the support. A vanishing proper subsum must have $U_i=2U_1$ for an endpoint $i$. The other endpoint is then $2u$. Since $S_i$ and $S_1$ are disjoint, taking valuations in the equality $U_i=2U_1$ fixes every exponent of these two rows as well. This gives at most one solution on the supports for each degeneracy.

In Lean, [finiteTerms118](Finiteness118.lean) asks only for the nondegenerate nonnegative part. [signedFinite118](Skolem118.lean) asks for finiteness of the possible values of a specified central exponent among signed solutions. Both are explicit hypotheses, discharged mathematically by the preceding argument outside Lean.

**A single progression.** Fix either endpoint $j$ and any $p\in S_j$. By Section 3, some $r\in S_1$ has $\epsilon_{1r,p}$ irrational. Let $F_r$ be the finite set of values of $e_{1r}$ in signed integer solutions of (3). For every $t\in F_r$ there is some $p$-power at which the exponent differs from $t$. Taking the largest required precision and using compatibility proves [avoid118](Avoid118.lean).

It follows that there is $h$ such that for **every** $L>0$ divisible by $p^h$, the restriction

$$
 e_{1r}=b+Ly,\qquad b=\epsilon_{1r}(L)
$$

has both properties below, leaving all other variables unrestricted.

* Modulo every $M\ge1$, (3) is soluble with $y$ and all other exponents nonnegative, by (4).
* Equation (3) has no exact solution even with $y$ and all other exponents in $\mathbb Z$, since $b$ misses the reduction of $F_r$.

See [signedSurvivor118](Signed118.lean). In the equation with variable $y$, only the central coefficient and one base need changing, to $a_1r^b$ and $r^L$ respectively. This would give counterexamples to case (i) of the [Bertók–Hajdu conjecture, p. 2](https://math.unideb.hu/sites/default/files/inline-files/submitted_bcshl_1.pdf#page=2) over $\mathbb Q$. Missing bases in shorter rows may be filled with 1. The conjecture is **not** assumed as a known result.

[Skolem118](Skolem118.lean) makes a weaker sufficient condition explicit. For each admissible family it would suffice to find one endpoint prime $p$ such that for every central $r$, at arbitrarily large $n$, **every** locally soluble class $b\bmod p^n$ of that one exponent contains a signed solution of (3). The required $n$ may depend on $r$. Together with the finiteness input this implies a common obstruction and the bounded test of Section 1.

**A second route.** Keep all restrictions (4). For $k>2u$ every term exceeds $2u$, excluding degeneracy. Finiteness of the nondegenerate terms gives a common threshold $K$ beyond which (3) has no nonnegative solution of (4), simultaneously for every $L\ge1$, including $L=1$. This gives the other reduction in [Escape118](Escape118.lean) and [Dichotomy118](Dichotomy118.lean), corresponding to case (ii) in the same paper.

## 5. The remaining gap and reproduction

Neither local-global condition is proved here. The exact profile imposes more than (3). At the same exponents the limiting values also satisfy

$$
 A_0 A_2=A_1^2+uA_1+uv.
$$

This follows directly from the polynomial representation. A narrower next question is whether, **among classes that lift with both identities**, the central exponent must agree to arbitrarily high precision with one of the finitely many signed solutions of (3). For an endpoint prime this would contradict Section 3. A proof must keep the same exponents in both identities. Passing separate tests at different primes can lose that information.

With Python 3.10+, Lean and Mathlib 4.24.0, leanc available and Mathlib on LEAN_PATH, run from the repository root

```sh
python3 stage118/verify118.py --jobs 4
python3 stage118/check118.py
```

The [verifier](verify118.py) starts at [Skolem118](Skolem118.lean). The [recorded run](verification.log) uses --prebuilt for earlier dependencies and rebuilds all new modules in a temporary directory. It checks theorem signatures and accepts only propext, Classical.choice and Quot.sound in the axiom reports. External theorems used in the notes are separate from that audit.

The [independent checks](check118.log) cover the cosets, curve parametrization, the joint projection at $47\cdot139$ from [Stage 116](../stage116/README_ETAPA116.md), and (2). For example, with $M=30,B=6,C=7,t=12$ one has $g=6,L=5$. The joint kernel projects to all six units modulo 7. Multiplying the kernels for the separate generators yields only $\{1,2,4\}$. This example concerns a single fiber. The computations supply no premises to Lean.

