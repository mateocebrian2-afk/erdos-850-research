# A simultaneous inequality for all third-position multiplicities

25 December 2026 · Erdős #850 · Proposed mathematical argument for review

Use the hypotheses and notation of [THIRD_LIMIT.md, §1](THIRD_LIMIT.md), including $|h|\ge2$. The remaining entries are $A=X_k$, $B=Y_k$. The two ratios are $R=p^a$, $U=q^b$ and $\Lambda=\max(a/v,b/w)$. Write

$$
 P=R+U-2=zh,\quad t=\log_P|z|,\quad
 \alpha=\min(1,v/a),\quad\beta=\min(1,w/b).
$$

For each prime $\ell$ let $a_\ell=\nu_\ell(A)\log_P\ell$ and $b_\ell=\nu_\ell(B)\log_P\ell$. Define

$$
 E=\sum_{\ell,m}\min(a_\ell b_m,b_\ell a_m),
$$

summing over **ordered** pairs, including the diagonal. Only primes dividing both numbers contribute. This argument uses no abc input. It depends on the fixed-curve lemma proposed in [THIRD_LIMIT.md, §2](THIRD_LIMIT.md), independently of the finite computations.

**Proposed theorem.** For every rational $\lambda\ge1$ and rational $\eta>0$, whenever $\Lambda\le\lambda$ and $P$ exceeds an effective bound depending only on those parameters,

$$
 \boxed{\alpha+\beta+E\le t(1-t)+\eta.} \tag{1}
$$

## 1. Consequences

For each positive integer $m$ put $L_m=\gcd(A,B^m)$ and $U_m=\gcd(B,A^m)$. Then

$$
 E\ge \frac{(\log_P L_m)^2}{m},\qquad
 E\ge \frac{(\log_P U_m)^2}{m}.
$$

Indeed $c_\ell=\min(a_\ell,m b_\ell)$ satisfies $a_\ell\ge c_\ell$ and $b_\ell\ge c_\ell/m$. Each ordered term is at least $c_\ell c_j/m$. Interchange the entries for the second bound. The case $m=1$ recovers the ordinary gcd term in the earlier argument.

Since $\log_P A=t+o(1)$ and $\log_P B=1+t+o(1)$, we get the following effective finiteness statements for each fixed rational cutoff $\lambda$ on $\Lambda$.

- If $A\mid B^m$, every cutoff $\lambda<8(1+1/m)$ works. Indeed $t(1-t)-t^2/m\le m/(4(m+1))$.
- If $B\mid A^m$ and $m>8$, every cutoff $\lambda<8(m+1)/(m-8)$ works. For $m\le8$ every fixed cutoff works. Completing the square gives $t(1-t)-(1+t)^2/m\le(m-8)/(4(m+1))$.

Both conclusions use $\alpha+\beta\ge2/\lambda$ and an $\eta$ below the strict margin. For instance, $A\mid B^3$ gives all cutoffs below $32/3$, and $B\mid A^{16}$ gives all cutoffs below $17$. These are sufficient thresholds, with no assertion of sharpness. [The explicit certificates](MULTIPLICITY_GAP.md) address the cutoff 8 without leaving a finite range unchecked.

At $\Lambda\le8$, (1) forces $E=o(1)$ along any hypothetical unbounded sequence. For each fixed $m$ this means $L_m,U_m=P^{o(1)}$. In particular the entire mass of $A$ apart from $P^{o(1)}$ comes from primes with $\nu_\ell(A)>m\nu_\ell(B)$, and likewise in the reverse direction for $B$. For fixed $m$ the latter conclusion also follows from $L_m,U_m\le\gcd(A,B)^m$ and the earlier limiting result. The improvement here lies in the quantitative inequality away from equality.

## 2. A local polynomial construction

Use the rational chart $T=A$, $S=B$,

$$
 Z=z_0+2T/d,\qquad
 H=d(S-T)/W(T),\qquad W(T)=(T+j-k)(T+i-k),\qquad d=j-i.
$$

At the actual point this follows from $hX_iX_j=d(y-x)$. Since $W(0)\ne0$, any polynomial $F$ has a power series expansion at the origin. Multiplication by $W^{\deg_H F}$ clears denominators. All exponent regions used below are closed under adding the positive quadrant, so multiplication by this polynomial preserves the required vanishing.

For a **fixed finite list** of rational pairs $(u_i,v_i)$ with both coordinates positive form the Minkowski sum

$$
 \mathcal N=\sum_i\left(\operatorname{conv}\{(v_i,0),(0,u_i)\}+\mathbb R_{\ge0}^2\right).
$$

For the empty list use the full quadrant. Its minimum weight for positive weights $(a,b)$ is $\sum_i\min(a v_i,b u_i)$ by additivity of minima. The area of the region in the quadrant below this polygon is

$$
 \tfrac12 E_0,\qquad E_0=\sum_{i,j}\min(u_i v_j,v_i u_j).
$$

Indeed start at $(0,\sum u_i)$ and concatenate vectors $(v_i,-u_i)$ in decreasing order of $u_i/v_i$. These are the lower edges by the minimum-weight formula. The trapezoids contribute $\sum_i u_i v_i/2+\sum_{i<j}v_i u_j$, as claimed.

Require the support of the local expansion to lie in $N\mathcal N$. This costs at most $E_0N^2/2+O(N+1)$ rational linear conditions, by counting integral points under the finitely many segments. If the cleared polynomial evaluates to a nonzero integer, the logarithm to base $P$ of its prime contribution at $\ell$ is at least

$$
 N\sum_i\min(a_\ell v_i,b_\ell u_i).
$$

For odd common primes $W(A)$ is a unit and neither selected base occurs. Indeed the positions are at distances one or two and each selected base divides its own lower entry. At 2 we use the following convention.

- If $A$ or $B$ has 2-adic valuation at most one, omit the prime 2 entirely from the construction. Its row and column in $E$ contribute $O(1/\log P)$ since the coordinate sums are bounded.
- Otherwise $4\mid A,B$. Neither selected base can be 2, and $\nu_2(W(A))\le1$. Clearing $W$ costs at most a fixed factor $2^{\deg_H F}$ when passing back to $F(z,h)$.

Thus these local contributions can be multiplied with the two selected prime bounds. Fixed rational coefficients may be cleared once by a constant.

## 3. Uniform choice of the polygon

Here the number and sizes of the prime divisors can vary. We explain why only finitely many rational polygons are needed. Write $a_\ell+b_\ell=s_\ell$ and $a_\ell/s_\ell=\theta_\ell$ for positive $s_\ell$. The sum of the $s_\ell$ is at most 4 for large $P$. Ignore zero contributions as in §2. Partition $[0,1]$ into $J$ intervals of length $1/J$. For a bin $[l,r]$ take the **lower** direction $(l,1-r)$. Assign endpoints to just one bin. Multiply this direction by the total mass in the bin rounded down to a multiple of $1/J^2$. Drop pairs with a zero coordinate, which contribute zero to $E_0$.

For clarity, distribute the rounded mass proportionally among the primes in that bin, retaining zero-coordinate vectors temporarily. Each resulting vector $(a'_\ell,b'_\ell)$ is coordinatewise dominated by the original. The total coordinate loss is at most $4/J+1/J$ apart from the separate treatment of 2. Combining proportional vectors preserves every sum of minima by homogeneity. Consequently

$$
 E-O(1/\log P)-40/J\le E_0\le E,\qquad
 \sum_\ell\sum_i\min(a_\ell v_i,b_\ell u_i)\ge E_0,
$$

where the last sum omits any discarded 2. For the error bound, changing one argument of $\min(a v,b u)$ costs at most the sum of its coordinate losses times the other vector's coordinate sum. Apply this twice. The sum-of-masses bound 4 then gives $2\cdot4\cdot5/J$. This discretization supplies a finite, computable set of candidate lists.

## 4. Global comparison

If (1) fails, choose $J$ sufficiently large and round $\alpha,\beta$ down on a sufficiently fine positive rational grid to $u,v$. For large $P$ we have

$$
 M=u+v+E_0>t(1-t)+\eta/2.
$$

At a fixed value of $t$ put $c=t(1-t)$ and choose a rational $D$ with $\sqrt{cM}<D<M$. For polynomials of weighted degree $\max(it+j(1-t))\le DN$, the number of monomials is $D^2N^2/(2c)+O(N+1)$. Impose the two selected prime conditions of [THIRD_LIMIT.md, §3](THIRD_LIMIT.md) with weights $ui+j$, $vi+j$ and orders $uN,vN$, respectively. These cost at most $(u+v)N^2/2+O(N+1)$ conditions. Add the polygon conditions from §2. The strict comparison yields a nonzero integer polynomial for some sufficiently large $N$.

Its nonzero value would have absolute value at least a constant times $P^{MN}$ by §§2–3 and the two selected prime valuations. This contradicts the upper bound $O(P^{DN})$. Vanishing is excluded for large $P$ by the fixed-curve lemma. For uniformity, the lists and weights take finitely many values. For each, the set of possible $t$ with $c\le M-\eta/2$ lies in the compact interval from [THIRD_LIMIT.md, §2](THIRD_LIMIT.md). Each polynomial still satisfies the strict degree test on a neighborhood. Enumerating closed rational intervals with the strict test at both ends, together with the polynomials, yields a finite cover as in that proof. This gives effectivity and proves (1).

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument under Mateo's direction. It awaits independent mathematical review. No conclusion of nonexistence for the unrestricted problem is claimed.
