# A rigidity theorem using only the first exponent digits

This note studies a **fixed** compatible exponent system from [Stage 118](../stage118/README_ETAPA118.md). The theorem uses both equations at the same primes. It asks for congruences modulo individual primes without assuming rationality of any complete local exponent. Its conclusion rules out concentrating all deviations from a rational vector on a set of primes having convergent reciprocal sum.

The argument below is outside Lean except for the linked algebraic steps. It uses the uniform upper-bound sieve and the Chebotarev density theorem. It does not assume an exponential local-global conjecture.

## 1. Statement

Fix positive integers $u,v$ and, for $i=0,1,2$, positive integer coefficients $a_i$, finite sets $S_i$ of primes and vectors

$$
 \epsilon_i=(\epsilon_{is})_{s\in S_i}\in\widehat{\mathbb Z}^{S_i}.
$$

Write $\epsilon_{is}(n)$ for the representative modulo $n$ between $0$ and $n-1$, and $\epsilon_{is,\ell}$ for the $\mathbb Z_\ell$ component. At all but finitely many rational primes $r$ define

$$
 A_i(r)=a_i\prod_{s\in S_i}s^{\epsilon_{is}(r-1)}\in\mathbb F_r^\times .
$$

Suppose these residues satisfy

$$
 A_0+A_2=2A_1+2u,\qquad A_0 A_2=A_1^2+uA_1+uv. \tag{1}
$$

For a rational vector $t$ indexed by $S_i$, let $T_i(t)$ be the set of primes $\ell$ away from its denominators for which $\epsilon_i(\ell)\ne t\bmod\ell$ in at least one entry.

**Rigidity theorem.** If for even one row $i$ and one rational vector $t$ we have

$$
 \sum_{\ell\in T_i(t)}\frac1\ell<\infty, \tag{2}
$$

then **all three vectors are diagonal integer vectors**. In other words, there are fixed $e_{js}\in\mathbb Z$ such that $\epsilon_{js}(n)\equiv e_{js}\bmod n$ for all $n\ge1$. The corresponding rational monomials solve (1) exactly.

Consequently, in a surviving profile for Erdős #850, the sum in (2) must **diverge for every row and every rational vector**. Indeed [irrationalRow118](../stage118/Irrational118.lean) already rules out a diagonal integer vector in the central row at an endpoint prime. That earlier result is used only for this last consequence. The rigidity theorem itself requires neither disjointness of the supports nor any anchor conditions.

The first-digit hypothesis leaves all higher digits free. It is not asserted that the exceptional set in a surviving profile must have positive density.

## 2. A finite-list test in progressions

Consider a single row with coefficient $a$, support $S$ and exponent vector $\epsilon$. Let $\mathcal F$ be a nonempty finite Galois-stable set of nonzero algebraic numbers in a finite Galois extension $K/\mathbb Q$ of degree $m$. Define a rational vector for each $\alpha\in\mathcal F$ by

$$
 b_s(\alpha)=\frac1m\nu_s\bigl(N_{K/\mathbb Q}(\alpha)\bigr)-\nu_s(a),\qquad s\in S.
$$

A hit means that $A(r)$ equals the reduction of some $\alpha\in\mathcal F$ at a prime above $r$. We exclude bad reduction primes of the list. The set being Galois-stable, one can equivalently test all members at any one prime above $r$.

For a fixed $N\ge1$, put

$$
 C=a\prod_{s\in S}s^{\epsilon_s(N)},\qquad L=K(\mu_N),\qquad
 d_\alpha=\operatorname{ord}_{L^\times/L^{\times N}}(C/\alpha).
$$

**Lemma.** Among rational primes $r\equiv1\pmod N$, the upper relative natural density of hits is at most $\sum_{\alpha\in\mathcal F}1/d_\alpha$. Moreover, for every $s\in S$,

$$
 N\mid 2m d_\alpha\left(m\nu_s(C)-\nu_s(N_{K/\mathbb Q}(\alpha))\right). \tag{3}
$$

**Proof.** At such $r$, compatibility gives $A(r)/C\in(\mathbb F_r^\times)^N$. A hit therefore forces $C/\alpha$ to reduce to an $N$th power in $\mathbb F_r^\times$. Take the finite Galois extension

$$
 E=L\bigl((C/\alpha)^{1/N}:\alpha\in\mathcal F\bigr)
$$

of $\mathbb Q$. Apart from finitely many primes, arithmetic Frobenius at a prime of $E$ above a hit fixes a root of $X^N-C/\alpha$ for some $\alpha$. Indeed one of the roots reduces to an element of $\mathbb F_r^\times$, and their reductions are distinct for that $\alpha$. Such Frobenius elements fix $\mu_N$.

In $\operatorname{Gal}(E/\mathbb Q(\mu_N))$, fix any restriction to $L$. Among lifts of that restriction, at most the fraction $1/d_\alpha$ can fix a root for a given $\alpha$. Fixing one root fixes them all, since $\mu_N$ is fixed. If a lift fixes a chosen root, the other such lifts form its coset of the stabilizer in $\operatorname{Gal}(E/L)$. The orbit under this latter group has size $d_\alpha$ by the [Kummer pairing, Theorem 24.1](https://web.maths.unsw.edu.au/~danielch/galois07b/qinnotes.pdf#page=18). Taking the union over $\alpha$ gives a conjugacy-stable condition. [Chebotarev's theorem, Theorem 28.9 and Remark 28.12](https://math.mit.edu/classes/18.785/2019fa/LectureNotes28.pdf#page=6) now gives the relative density bound. We do not require $r$ to split in $K$.

To check (3), write $R=C^m/N_{K/\mathbb Q}(\alpha)$. Since $(C/\alpha)^{d_\alpha}$ is an $N$th power in $L$, so is $R^{d_\alpha}$ by multiplying its conjugates using extensions of the automorphisms of $K$. Write $j=[L:\mathbb Q(\mu_N)]$, which divides $m$. Taking the norm to the cyclotomic field gives $R^{j d_\alpha}=\delta^N$ there. All complex conjugates of $\delta$ have the same modulus. Complex conjugation commutes with the Galois group of the cyclotomic field, so $\delta\bar\delta\in\mathbb Q^\times$. Consequently $R^{2j d_\alpha}$ is an $N$th power in $\mathbb Q$. Taking valuations gives (3).

Two consequences will be used.

* If a large prime $\ell\mid N$ away from $2m$ and the denominators satisfies $\epsilon(\ell)\ne b(\alpha)\bmod\ell$, then $\ell\mid d_\alpha$. Choose a differing entry $s$ in (3).
* If $\epsilon_{s,\ell}\ne b_s(\alpha)$ in $\mathbb Q_\ell$ for some fixed $s,\ell$, then $d_\alpha\to\infty$ as $\nu_\ell(N)\to\infty$. The parenthesis in (3) converges $\ell$-adically to a nonzero value, so its valuation eventually stays fixed.

No uniform error estimate for Chebotarev in varying fields is used. Densities here and below are taken for each fixed $N$ before changing $N$.

## 3. Controlling all prime divisors of $r-1$

Let $T$ contain 2 and satisfy $\sum_{q\in T}1/q<\infty$. For fixed $N$ use primes $r\equiv1\pmod N$ with the following additional requirements.

* For $q\mid N$, require $\nu_q(r-1)=\nu_q(N)$.
* For $q\nmid N$ in $T$, require $q\nmid r-1$ for odd $q$, and $\nu_2(r-1)=1$ if $q=2$.
* For $q\nmid N$ outside $T$, require $q^2\nmid r-1$.

Call these primes favorable for $N$. Their relative natural density among primes $1\bmod N$ is

$$
 \left(\prod_{q\mid N}(1-1/q)\right)
 \left(\prod_{q\in T,\ q\nmid N}\delta_q\right)
 \left(\prod_{q\notin T,\ q\nmid N}\left(1-\frac1{q(q-1)}\right)\right), \tag{4}
$$

where $\delta_2=1/2$ and $\delta_q=1-1/(q-1)$ for odd $q$. In particular, if $N$ has at most $b$ distinct prime factors the density is bounded below by a positive constant depending only on $T,b$.

For finitely many conditions (4) follows from the Chinese remainder theorem and the prime number theorem in arithmetic progressions. Both infinite products converge to positive numbers. The following tail check justifies using their values for actual primes. The bounds used here are [Ford, *Sieve Methods*, Theorems 2.5 and 2.7](https://ford126.web.illinois.edu/sieve2023.pdf#page=19).

Fix $N$, take $Y$ larger than its prime divisors, and count primes $r\le X$. For the square restrictions with $Y<q\le X^{1/4}$, Brun–Titchmarsh at modulus $Nq^2$ bounds the count of violations by

$$
 \ll \frac{X}{\varphi(N)\log X}\sum_{q>Y}\frac1{q(q-1)}.
$$

Larger squares give $O(X^{3/4})$ by counting multiples of $q^2$. For the first-power restrictions choose $0<\delta<1/2$. For $Y<q\le X^{1-\delta}$ in $T$, Brun–Titchmarsh at modulus $Nq$ gives

$$
 \ll \frac{X}{\delta\varphi(N)\log X}\sum_{q\in T,\ q>Y}\frac1{q-1}.
$$

For $q>X^{1-\delta}$ write $r=kq+1$ with $k\le X^\delta$. Here $k$ is even. Ignoring the progression condition, apply the uniform two-linear-form sieve to $n,kn+1$ up to $X/k$. Its determinant factor is $k$, and the two forms have just one forbidden class at each prime dividing $k$. The middle bound in Ford's Theorem 2.5 gives

$$
 \ll \sum_{k\le X^\delta}\frac{X}{\varphi(k)\log^2(X/k)}
 \ll \frac{X(1+\delta\log X)}{\log^2 X}.
$$

The final estimate uses $\sum_{k\le Z}1/\varphi(k)\ll1+\log Z$, obtained by expanding $k/\varphi(k)=\sum_{d\mid k}\mu^2(d)/\varphi(d)$ and using the convergent Euler product for $\sum_d\mu^2(d)/(d\varphi(d))$. Divide by the progression count, take the upper limit in $X$, then let $Y\to\infty$ for fixed $\delta,N$, then $\delta\to0$ for fixed $N$. The relative tail disappears. Uniformity over different $N$ is needed only for the lower bound deduced from (4).

## 4. Propagation from one row to three

Assume (2), and put its exceptional set, the denominator primes and 2 into $T$. Choose $D\ge1$ clearing the given vector $t$. For the distinguished row set

$$
 Q_i=a_i^D\prod_{s\in S_i}s^{Dt_s}\in\mathbb Q_{>0}.
$$

For every favorable $r$ with squarefree $N$ supported outside $T$, we have $A_i(r)^{2D}=Q_i^2\bmod r$. Indeed every odd prime dividing $r-1$ occurs just once and lies outside $T$, and the single factor 2 is absorbed by squaring. This finite list of roots is independent of $N$. By (1), each of the other rows belongs modulo $r$ to the reduction of a fixed finite algebraic list as well. If the center is given, the endpoints are roots of a fixed quadratic. If an endpoint is given, substituting the linear equation into the product gives a monic quadratic for the center and then determines the remaining endpoint. Taking all conjugates and omitting zero gives the required lists outside finitely many bad primes. Equivalently one can take the coordinate projections of this zero-dimensional system over $\overline{\mathbb Q}$ and reduce its factorizations.

For any other row, take its list $\mathcal F$ from this construction. If no single $b(\alpha)$ in Section 2 agrees with its first digits at all but finitely many primes outside $T$, then for each $\alpha$ we can choose a distinct arbitrarily large prime $\ell_\alpha$ outside $T$ with a mismatch. Take $N=\prod_\alpha\ell_\alpha$. This row hits the list at every favorable prime up to finite exceptions. Its relative upper density of hits is at most $\sum_\alpha1/\ell_\alpha$ by Section 2. This contradicts the uniform lower bound in (4) as the chosen primes grow.

Enlarge $T$ by the finitely many exceptions and denominators from these two applications. Thus every row $j$ agrees modulo every $\ell\notin T$ with a fixed rational vector $t_j$. Choose a common denominator $D$ and define $Q_j$ as above for all three rows.

## 5. Removing the exceptional set and all higher-digit freedom

For arbitrary $N$ and favorable primes $r$, all three rows satisfy

$$
 (A_j(r)^D/Q_j)^{2N}=1\pmod r. \tag{5}
$$

Indeed $2N$ absorbs the entire part of $r-1$ on primes dividing $N$ and the possible extra factor 2. Each remaining prime occurs only once, outside $T$, so the known first digit suffices.

Fix $N$. Equations (5) restrict each coordinate to a finite set of algebraic numbers in characteristic zero, all of complex absolute value $Q_j^{1/D}$. For all but finitely many $r$ at this $N$, any triple satisfying (1) and (5) lifts to a triple satisfying them exactly in $\overline{\mathbb Q}$. To see this, reduce all three finite root sets at one prime above $r$ in a common splitting field. Exclude denominators and bad reduction primes. For every candidate triple violating an equation in characteristic zero, exclude the finitely many primes where a nonzero residual value reduces to zero. This argument allows the finite exclusions to depend on $N$.

**The complex triples lie in a fixed finite set independent of $N$.** Write $x=A_0$, $y=A_1$, $d=x-y$, $s=Q_0^{2/D}$ and $t=Q_1^{2/D}$. Equations (1) give

$$
 (x-y)^2-2ux+uy+uv=0,\qquad
 y=(d^2-2ud+uv)/u,\qquad x=y+d.
$$

Conjugating and using $\bar x=s/x$, $\bar y=t/y$ yields

$$
 (sy-tx)^2-2usxy^2+utx^2y+uvx^2y^2=0.
$$

After substitution this has degree eight in $d$, with leading coefficient $uv/u^4\ne0$. At most eight complex possibilities occur before taking Galois closure. See [Conic119](Conic119.lean) and [Mirror119](Mirror119.lean). The second endpoint follows from the linear identity. Taking the finite union of all conjugates gives fixed lists to which Section 2 applies.

For a given row suppose that none of the finitely many rational vectors $b(\alpha)$ from this last list equals its full profile at every prime component. For each $\alpha$ choose one witnessing prime $\ell_\alpha$ and differing entry. Let $N$ be the product of the $h$th powers of the **distinct** chosen primes, with $h\to\infty$. By (3) every $d_\alpha$ tends to infinity. The relative density bound of Section 2 therefore tends to zero, contradicting (4) and the preceding lifting argument for each $N$. Thus one rational vector agrees at all prime components. Its entries lie in $\mathbb Z_\ell$ for every $\ell$, so they are integers. Applying this to each row proves the theorem, since rational identities holding modulo almost all primes hold over $\mathbb Q$.

## 6. Scope

This proves that any surviving system has first digits that differ from every fixed rational vector on a set of primes of divergent reciprocal sum, separately in each row. It does not exclude such systems. For example, the abstract compatibility of exponent residues alone allows arbitrary independent first digits at distinct primes. The unresolved step is to force enough agreement from the simultaneous polynomial identities themselves, or to derive a contradiction for systems with the divergence just proved.
