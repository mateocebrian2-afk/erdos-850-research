# What must happen at a set of primes of density one

Use a **single** surviving profile extracted in [Stage 118](../stage118/README_ETAPA118.md), with the same exponents at every modulus. Here density means natural density relative to the primes. All conclusions about density are written mathematics outside Lean. The finite algebraic ingredients [Factor119](Factor119.lean), [Mirror119](Mirror119.lean) and [Radical119](Radical119.lean) have been checked in Lean.

## 1. A fixed algebraic list can be hit only on a set of density zero

For each row, let $A(r)$ denote its value modulo the exterior prime $r$. By [GLOBAL119, Section 1](GLOBAL119.md), for **every** rational vector $t$ the primes $\ell$ at which the first exponent digits differ from $t$ have divergent reciprocal sum.

Take a finite list of nonzero algebraic numbers. Include all conjugates and consider one Galois orbit $\mathcal F$ at a time. With the notation of [GLOBAL119, Section 2](GLOBAL119.md), the vector $b(\alpha)$ obtained from the norm is the same for the entire orbit. Choose the divergent set of discrepancies for this vector, discarding the finitely many bad primes of the construction and those dividing $2m$.

For a finite set $B$ of these discrepancies $\ell>Y>2$, a hit either occurs at a prime $r$ with no $\ell\in B$ dividing $r-1$, or at a prime in at least one progression $1\bmod\ell$. The first set has relative density $\prod_{\ell\in B}(1-1/(\ell-1))$ by the Chinese remainder theorem and the prime number theorem in arithmetic progressions. In the progression for $\ell$, each Kummer order $d_\alpha$ is divisible by $\ell$. The density lemma there, applied at $N=\ell$, shows that the upper density of hits among **all** primes is at most

$$
 \prod_{\ell\in B}\left(1-\frac1{\ell-1}\right)
   +|\mathcal F|\sum_{\ell\in B}\frac1{\ell(\ell-1)}. \tag{1}
$$

For fixed $Y$, choose $B$ large enough to make the first term arbitrarily small. The second is bounded by $|\mathcal F|/\lfloor Y\rfloor$. Letting $Y$ grow proves the claim. The proof uses the union bound, without any independence of Kummer extensions. Each application of a density theorem involves only finitely many fixed number fields.

For example, for any nonzero polynomial $G\in\mathbb Z[X]$ the lower residue $z_r$ satisfies $G(z_r)\ne0\bmod r$ at density one. Apply the result to the nonzero values $Z_0(t)$ at all roots $t$ of $G$. Outside bad reduction primes, factorization over a splitting field lifts each root of $G$ modulo $r$ to one of these roots in the sense of reduction. A zero value of $Z_0$ is already impossible because the row is a unit.

### Many prime factors of the orders

There is more information in the proof. Fix any nonzero integral exponent vector $(h_0,h_1,h_2)$, a nonzero rational $\lambda$, an integer $k\ge1$ and a threshold $Y$. Put

$$
 V(r)=\lambda\prod_i A_i(r)^{h_i}.
$$

At a set of primes $r$ of density one, the multiplicative order of $V(r)$ contains **at least $k$ distinct prime factors larger than $Y$**.

Indeed choose $i$ with $h_i\ne0$. At an active prime $s\in S_i$, the total exponent of the rational representative is the fixed valuation of $\lambda\prod_j a_j^{h_j}$ plus $h_i\epsilon_{is}(\ell)$ modulo $\ell$. No other growing support contains $s$. Apply the first-digit theorem with targets equal to the negatives of these fixed valuations divided by $h_i$. Away from the primes of $2h_i$ this gives a divergent set of $\ell$ for which at least one total valuation is nonzero modulo $\ell$.

For $r\equiv1\bmod\ell$, compatibility makes $V(r)$ equal to the representative obtained with exponents modulo $\ell$, times an $\ell$th power. This is the identity of [cosetFactor119](Factor119.lean) on each row, with division in the unit group for negative $h_i$. The Kummer argument at $N=\ell$ with target 1 bounds the relative density of $r$ where $V(r)$ is an $\ell$th power in this progression by $1/\ell$. It works for rational representatives by excluding their fixed support primes. Whenever $V(r)$ is not an $\ell$th power, its order is divisible by $\ell$ by cyclicity.

Partition a finite subset of the divergent set above an arbitrarily large cutoff into $k$ disjoint blocks, making the first term in (1) small for every block. The sum of the $k$ error bounds can be made arbitrarily small. Each successful block supplies a distinct prime factor. The same argument applies to any fixed finite collection of monomials by a union bound. It gives no rate in $r$.

## 2. At most one row can have entirely rational local exponents at density one

Write $x_i=A_{i,r}$ for the limiting values in $\mathbb Z_r$ at an exterior prime $r$. All three are units. They satisfy the two exact identities in $\mathbb Q_r$ by the polynomial description. A **radical** here means a number with some positive power in $\mathbb Q^\times$.

If every $\epsilon_{is,r}$ of row $i$ is rational, then $x_i$ is a radical, and some power of $x_i$ is a rational unit outside the primes of $P$. Indeed write $\epsilon_{is,r}=b_s/D$ with common $D>0$ and signed integers $b_s$. Taking limits of the exponents on the unit group after killing torsion gives

$$
 x_i^{D(r-1)}
 =\left(a_i^D\prod_{s\in S_i}s^{b_s}\right)^{r-1}.
$$

This also follows by Euler's theorem at each $r^n$, using the compatibility modulo $r^{n-1}$.

Suppose two rows have this property. Order the two values $x,y$ with the endpoint first if the center occurs. They solve

$$
 (x-y)^2+A x+B y+D_0=0,
$$

where $(A,B,D_0)=(-2u,u,uv)$ for a pair containing the center and $(-2u,-2u,4uv)$ for the endpoints. This is [pairs119](Conic119.lean). Write $d=x-y$, $L=-(A+B)$. Then

$$
 x=(d^2-Bd+D_0)/L,\qquad y=(d^2+Ad+D_0)/L. \tag{2}
$$

In every complex embedding the two absolute values are fixed since the entries are radicals. Writing $s=|x|^2,t=|y|^2$, the conjugate conic gives

$$
 (sy-tx)^2+A s x y^2+B t y x^2+D_0 x^2 y^2=0.
$$

Substitution of (2) and multiplication by $L^4$ gives a polynomial in $d$ of degree eight with leading coefficient $D_0\ne0$. Hence $[\mathbb Q(x,y):\mathbb Q]\le8$. See [radicalDegree119](Radical119.lean), applied to the field generated by $d$. It is generated as an algebra too, since $d$ is algebraic.

**Why only finitely many possibilities occur.** If $x^n$ is rational and supported on the primes of $P$ with signed valuations, take the norm from $\mathbb Q(x,y)$ of degree $m\le8$. The equality $N(x)^n=(x^n)^m$ shows that $x^m/N(x)$ is a root of unity in a field of degree at most eight. Only finitely many orders are possible, since a primitive root of order $b$ has degree $\varphi(b)$ and $\varphi(b)$ tends to infinity. Also $N(x)$ is a rational unit away from $P$. After taking a single fixed common multiple of the possible products of degrees and orders, every such $x$ and $y$ therefore belongs to one fixed finitely generated group in $\overline{\mathbb Q}^\times$. It suffices to take the group generated by roots of unity of that common order and the corresponding roots of the primes of $P$.

Apply the [finite-rank unit equation theorem of Evertse, Schlickewei and Schmidt](https://annals.math.princeton.edu/2002/155-3/p04) to the conic expanded into its six nonzero terms. In any solution select a minimal vanishing subsum containing the constant $D_0$. Divide the remaining terms by $-D_0$. There are finitely many choices of subsum and, for each, only finitely many tuples of monomial values by nondegeneracy. A single remaining term needs only the trivial one-term equation. Thus some member of $x,y,x^2,xy,y^2$ belongs to a fixed finite set. Every member is a nonconstant polynomial in $d$ by (2), giving finitely many $d$ and hence finitely many triples. This argument includes degenerate solutions of the original six-term equation.

Reduce this fixed list at $r$ and use Section 1. The primes at which two rows have entirely rational local exponents have density zero. Equivalently, **for a fixed survivor, at a set of exterior primes of density one, at least two rows each have an irrational exponent component**. The two rows need not be the same at different primes.

If one row has only rational components at such a prime, each remaining row actually has a transcendental component. The first value is algebraic, so the conic makes both other values algebraic. For another row $j$,

$$
 \log_r(x_j/a_j)=\sum_{s\in S_j}\epsilon_{js,r}\log_r s.
$$

The prime logarithms are rationally independent, by unique factorization and the root-of-unity kernel on units. If all coefficients were algebraic, [Baker–Brumer, Theorem 4.3](https://sites.math.duke.edu/~dasgupta/papers/Baker.pdf#page=21) first forces the left side to be in the rational span of these logarithms and then forces all coefficients to equal those rational coordinates. This contradicts the preceding exclusion of a second rational row.

## 3. Quantifiers

For fixed $S,c,d,f,z$, the bound on the **proportion** of hits in Section 1 tends to zero uniformly over the compatible profiles with those data. Their exponent space is compact, being a closed subset of a product of finite sets. For each orbit and each required error, the finite blocks in (1) work on an open neighborhood given by their digit values. A finite subcover suffices, so only finitely many progressions and Kummer estimates are used for that error. This bounds the supremum of the proportions for individual profiles. It gives no density bound on the union of the sets of primes hit by different profiles.

The bound of eight concerns a pair of fixed complex moduli or the degree of a radical pair. It does not bound the number of all local solutions. None of these results implies a contradiction for exponents whose first digits deviate from every rational vector on a set of primes of divergent reciprocal sum.

