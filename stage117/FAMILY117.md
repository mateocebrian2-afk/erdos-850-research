# An unbounded family with a joint obstruction at 47 and 139

Use $P=uvDE$, $D=|u-v|$, $E=2u+v$, the three quadratic polynomials $Z_i$ and the reduced targets $T_i=Z_i/\gcd(Z_i,v)$ from [Stage 116](../stage116/README_ETAPA116.md). Set

$$
 R=6710887,\quad m=97\cdot47\cdot139=633701,\quad W=8m^2=3212615659208 .
$$

For nonnegative integers $a,b$ put

$$
\begin{aligned}
 d&=1+W(2+3b), & v&=d+5W(2+3a),\\
 r&=Rd+3W(2+3a), & u&=v+2^{24}d .
\end{aligned}
$$

**Whenever $d,v,r$ are prime, the reduced step $u/v$ is impossible.** Both one-prime projections with the 97 component pass at every precision, with the three permitted prime bases assigned to distinct rows. The simultaneous test fails already at $m$. In particular, every full layer modulo a positive multiple of $6533P$ fails.

The quantified implication is [mainFamily117](FinalFamily117.lean). The one-prime assertions here concern the displayed projected target tests only. They leave open whether the full layers involving every internal prime can pass for the new family.

For $a=150,b=5$ this gives
$$
 (u,v)=(916286011397627877609,7315125856016617),\qquad
 (d,r)=(54614466206537,366515867584222354367).
$$
[ConcreteFamily117](ConcreteFamily117.lean) checks the three required primality certificates by Lucas's criterion and verifies the exclusion for this step in Lean.

## Why the product fails

We have $\gcd(u,v)=1$, $D=2^{24}d$, $E=5r$ and $3\cdot97\mid u$. Both 47 and 139 are exterior to $P$. The numbers $d$ and $u$ are both 1 modulo 8, meeting the central binary square condition. By construction,

$$
 d\equiv v\equiv1,\qquad r\equiv R,\qquad u\equiv16777217\pmod{m^2}.
$$

In a passing full layer, multiply each supported representative by $\gcd(Z_i,v)$. This produces a representative of $Z_i$. Its prime divisors from $v$ and $d$ are neutral modulo $m$. Each endpoint must omit at least one of $5,r$ by disjointness with the other endpoint's nontrivial gcd. Consequently each endpoint is represented modulo $m$ by powers of 5 or of $R$, and the center by powers of 2. [ModelFamily117](ModelFamily117.lean) and [ShadowFamily117](ShadowFamily117.lean) allow more general supports, requiring each prime in the chosen support to be congruent to a nonnegative power of the corresponding generator.

Since all three values are 1 modulo 97, each exponent is a multiple of 6. The same exponent must work at 47 and 139, and sixth powers of the three generators have period 23 at their product. The coefficients reduce to those in [EdgePair116](../stage116/EdgePair116.lean), so its two certified tables force both endpoint values and the center to be 1 modulo 6533. This contradicts $Z_0+Z_2-2Z_1=2u$. [ProgressFamily117](ProgressFamily117.lean) verifies the hypotheses for the affine forms.

## Why the separate projections pass

For each $p\in\{47,139\}$ the following choices give the three reduced targets modulo $97p$ with bases $5,2,r$ in that order. Indeed $\gcd(Z_i,v)$ is 1 or $v$ and both are 1 modulo $97p$.

| $p$ | $z\bmod 97p$ | Three exponents |
|---|---|---|
| 47 | 0 | 768, 2208, 2208 |
| 139 | 47 | 192, 96, 1440 |

CRT also permits $v\mid z$, $5\mid z$, $2\mid z+1$, $r\mid z+2$. With this same lower value $z$ and any $n,B\ge0$, there exist $i,j,k\ge B$ satisfying

$$
 5^i\equiv T_0,\qquad 2^j\equiv T_1,\qquad r^k\equiv T_2\pmod{(97p)^n}.
$$

For each base $c=5,2,r$, the power $c^{2208}$ is 1 modulo both 97 and $p$, and differs from 1 modulo each corresponding square. Here the congruence $r\equiv R\bmod m^2$ is used. Thus powers of $c^{2208}$ cover all classes equal to 1 modulo $97p$ at arbitrary higher precision. This allows correction of each initial exponent while preserving its first digits. See [LiftFamily117](LiftFamily117.lean), [LocalFamily117](LocalFamily117.lean) and [CrtFamily117](CrtFamily117.lean).

## Infinitude outside Lean

The linear parts of $d,v,r$ in $(a,b)$ are respectively $W(0,3),W(15,3),W(9,3R)$. They are pairwise nonparallel. Each other form can be placed in its own class, giving complexity at most one. For each prime dividing $W$ the three forms have constant nonzero residues, since $R$ is coprime to $W$. Their residues modulo 3 are $2,1,2$. At any other prime $q\ge5$ each form has a nonzero linear part modulo $q$, so the three zero sets occupy at most $3q<q^2$ points. This proves local admissibility.

The unconditional complexity-one case of Green and Tao, [Linear equations in primes, Corollary 1.7](https://arxiv.org/abs/math/0606088), applied to boxes $N\le a,b\le 2N$, now gives infinitely many simultaneous prime triples. All forms are positive there and grow linearly in $N$. The reduced denominators $v$ are unbounded. The formalized exclusion does not assume this analytic theorem.

### Extension to arbitrarily many prime factors in the center and denominator

This construction is also outside Lean. Given integers $j\ge2$ and $k\ge1$, choose coprime squarefree $F,H$ with respectively $j-2$ and $k-1$ prime factors, each prime $1\bmod 75W$, by Dirichlet's theorem. Allow empty products. Keep $d$ as above, put $t=d+5W(2+3a)$ and use

$$
 v=Ht,\qquad D=2^{24}Fd,\qquad u=v+D,\qquad
 r=\frac{3Ht+2^{25}Fd}{5}.
$$

The form $r$ has integer coefficients. Its difference from the original form is $3(H-1)t/5+2^{25}(F-1)d/5$, with coefficients divisible by $15W$. The forms $d,t,r$ therefore have the same local tests at primes dividing $3W$ as before. At 5 the two forms $d,t$ coincide modulo 5 and are nonconstant, while $r$ has a nonzero coefficient of $a$ modulo 5. At any other prime outside $3W$, the linear parts of $d,t$ are independent modulo that prime and at least one of $F,H$ is a unit. Thus $r$ has nonzero linear part as well. The same counting argument verifies admissibility. The three forms are pairwise nonparallel over the rationals, so Corollary 1.7 again applies. Restrict to a fixed positive rectangle and its dilates where their linear parts are pairwise different to obtain distinct large prime values avoiding all fixed factors.

Now $\omega(D)=j$, $\omega(v)=k$, $\omega(E)=2$ and $\gcd(u,v)=1$. All prime factors of $v$ and all odd prime factors of $D$ are 1 modulo $m^2$. The support criterion [sufficientFamily117](ProgressFamily117.lean) and the joint obstruction still apply. In the separate projections every divisor of $v$ is 1 modulo $m$, so the argument for $\gcd(Z_i,v)$ is unchanged. This extension retains two primes in $E$.
