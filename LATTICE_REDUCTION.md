# Lattice reduction for a fixed set of changing primes: bounds, and why they stop short

24 December 2026 · Erdős #850 · Computed bounds (rigorous modulo the code), with a quantified negative result

**Result.** Let $S$ be a set of three primes up to 13. Every pair whose changing primes lie in $S$ has $x<6.2\cdot10^{18}$ and $\log(y+2)<3.5\cdot10^{17}$. For four primes up to 13 the bounds are $x<1.1\cdot10^{32}$ and $\log(y+2)<8.7\cdot10^{19}$. A changing prime at offset $i$ is a prime whose exponent in $y+i$ differs from its exponent in $x+i$. The table is in [lattice_reduction.log](lattice_reduction.log).

These bounds improve the explicit bound of [CHANGING_PRIMES.md](CHANGING_PRIMES.md) by many orders of magnitude; for $S=\{2,3,5\}$, $\log(y+2)$ drops from $6\cdot10^{31}$ to $3.1\cdot10^{16}$. **They exclude nothing.** The starts below $1.4\cdot10^8$ are excluded, but every bound on $x$ here is above $4\cdot10^{17}$. The note explains why lattice reduction with Matveev's constants cannot close this gap. With present constants, therefore, the route through a fixed set of changing primes does not lead to a proof of nonexistence.

## 1. The pure form

Put $X_i=x+i$, $Y_i=y+i$ and $r_i=Y_i/X_i>1$. The primes in the support of $r_i$ form the set $E_i$ of changing primes at offset $i$. These sets are nonempty, since $y\ne x$, and pairwise disjoint, except that $2$ may lie in $E_0\cap E_2$.

**Lemma 1.** $|E_0\cup E_1\cup E_2|\ge3$.

*Proof.* $E_1$ is disjoint from $E_0\cup E_2$. Suppose $E_0\cup E_2$ were a single prime. It would lie in both sets, so it would be $2$. Then $r_0=2^a$ and $r_2=2^c$ with $a>c$, since $r_0>r_2$. But $r_0/r_2-1=2(y-x)/(X_0Y_2)<2/x$, while $2^{a-c}\ge2$; this is impossible for $x\ge2$. ∎

Set $Q=r_0r_2/r_1^2$. Then
$$
Q=\frac{1-(y+1)^{-2}}{1-(x+1)^{-2}},\qquad
0<\Lambda_Q:=\log Q<\frac1{x(x+2)} .
$$
$\Lambda_Q=\sum_{p\in S}c_p\log p$ is a linear form in the logarithms of the changing primes alone, with $|c_p|\le2H/\log2$, where $H=\log(y+2)$.

**No pure form is more precise.** Suppose $r_0^{e_0}r_1^{e_1}r_2^{e_2}$ is close to 1. Then $e_0+e_1+e_2=0$, to remove $\log(y/x)$, and $e_1+2e_2=0$, to remove the $1/x$ term. Up to a multiple, this forces $(1,-2,1)$. Any form precise to order $1/y$ must involve $X_j/X_i$, which is not an $S$-unit.

## 2. The two stages

* **Lattice.** For all nonzero $c\in\mathbb Z^S$ with $|c_p|\le X_0$, a rigorous lower bound $|\sum c_p\log p|\ge\lambda$ gives $x(x+2)<1/\lambda$. We use the lattice with basis $(e_i,\varphi_i)$, $i<f$, and $(0,\varphi_f)$, where $\varphi_i=\operatorname{round}(K\log p_i)$ and $f=|S|$. A lattice vector of norm $\ge\ell$ has $|\sum c_i\varphi_i|\ge T=\sqrt{\ell^2-(f-1)X_0^2}$. Hence $K|\Lambda|\ge T-fX_0/2$. Here $\ell=\max(\min_j\|b_j^*\|,\ \|b_1\|2^{-(f-1)/2})$ for an LLL-reduced basis, and the scan runs over $K=(kX_0)^f$.
* **Matveev.** The second comparison of CHANGING_PRIMES.md, $H<\log6+L\,C(1+\log3H)$, has $L=\log(x+2)$ and $C=1.4\cdot30^{f+4}(f+1)^{4.5}\prod_{p\in S}\log p$. It turns the bound on $x$ into a bound on $H$.

We start from CHANGING_PRIMES' explicit $H<(12C\log(12eC))^2$ and iterate until the bounds stabilise, in four to eight rounds. Every round's bounds are valid. The bound $H<(12C\log(12eC))^2$ uses $C$ for all of $S$, so a pair whose changing primes form a proper subset of $S$ is covered as well.

## 3. Checks

[lattice_reduction_check.py](lattice_reduction_check.py) ([log](lattice_reduction_check.log)) makes two checks.

1. **Brute force on small instances.** For four sets $S$ and $X_0\in\{10,30,60\}$, the lattice lower bound lies below the true minimum of $|\sum c_p\log p|$, found by complete enumeration.
2. **Independent recomputation at the final $X_0$.** This was done for six sets, of three and four primes. Exact integer arithmetic confirms that the reduced basis spans the same lattice: the transformation is integral with determinant $\pm1$. The lower bound is then recomputed from Gram–Schmidt lengths in 600-digit arithmetic, using $\min_j\|b_j^*\|$, which is valid for any basis. The LLL routine is therefore not trusted. Both computations agree to six digits. The recomputation uses each set's last round; the table reports the smallest bound over all rounds, which can be slightly smaller. A first attempt with sympy's LLL stopped on an internal assertion with these large entries, so it was replaced by this check.

## 4. Why the gap cannot be closed this way

The final bounds have the shape
$$
x\lesssim X_0^{(f-1)/2},\qquad X_0\approx3H,\qquad H\approx L\,C\log(3H),
$$
with $C\approx2\cdot10^{13}$ for $f=3$. Excluding $x\ge1.4\cdot10^8$ for $f=3$ would need $X_0\lesssim10^{8}$, that is $H\lesssim3\cdot10^7$. That is a second-stage constant about $10^6$ times smaller than Matveev's, or else a search of starts up to about $10^{18}$; the existing search, which recovers every partner, reaches $1.4\cdot10^8$. For $f=4$ the gap is larger. Better bounds for three or four logarithms would shrink $C$ by perhaps a few orders of magnitude, not six.

The obstacle is structural. A form precise to order $1/y$ must contain $\log(X_j/X_i)$. Its height grows with $x$, so lattice reduction cannot treat it uniformly in $x$. This is the "missing second stage" of the twenty-first step, now measured.

## 5. What this leaves

Fixing the changing primes gives effective finiteness with moderate numbers. It does not exclude anything unless the start search reaches about $10^{18}$. Nonexistence for an infinite family therefore needs a second ingredient that controls $\log(X_j/X_i)$ uniformly in $x$, or a different decomposition. We have no candidate for either.
