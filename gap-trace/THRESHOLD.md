# Large exponents in trace polynomials of varying degree

27 December 2026 · Analytic appendix to [the Pell index argument](README.md)

## 1. Statement

Write $P_0=2$, $P_1=X$, $P_{j+1}=XP_j-P_{j-1}$, $x=\log M$, $y=\log x$, $H=y^2/\log y$. Suppose as $M\to\infty$ that

* $q$ is an odd prime with $\limsup(\log q)/\log y\le\eta<1/2$,
* $t$ is a positive integer with $\log t=x/q+O(1)$,
* $|P_q(t)\pm6|=4m$ and $\log\operatorname{rad}(m)=O(H)$.

Then for every fixed $0<u<1$ we propose

$$
\liminf\frac{\log y}{y}\#\{p:\nu_p(m)>\exp(uy)\}
\ge \frac{1-u}{1+2\eta}. \tag{1}
$$

This includes fixed odd primes with $\eta=0$. A short proof for fixed primes also covers $q=2$.

The starting point is the archimedean ratio of algebraic factors in [J. Cuevas Barrientos and H. Pastén, §3](https://arxiv.org/pdf/2504.15971#page=4). We use a single factor divided, after powering, by its norm. This keeps us in one root field. For varying degrees we group the primes before choosing generators to control the cost of the class number.

## 2. A root and a ratio

Take an irreducible monic factor $F$ of $P_q(X)\pm6$ over the rationals with a real root $\beta$ for odd $q$. For $q=2$ take either root, allowing a complex one. There is no integral root. For $|z|\le2$ real, $|P_q(z)|\le2$. For integers $|z|\ge3$, $|P_q(z)|\ge P_2(3)=7$. Thus $L=\mathbb Q(\beta)$ has degree $2\le d\le q$. All the roots have modulus less than 4, by writing them as $w+w^{-1}$ with $w^q$ among $\pm(3\pm2\sqrt2)$.

The absolute discriminant of $P_q(X)\pm6$ for odd $q$ equals $q^q 32^{(q-1)/2}$. Indeed $P_q'$ has leading coefficient $q$, roots $2\cos(j\pi/q)$ for $1\le j<q$ and critical values $2(-1)^j$ for $P_q$. Take the resultant. Hence the field discriminant and the discriminant of $F$ both divide this integer in absolute value. Away from $2,q$, any prime ideal over $p$ dividing $t-\beta$ is unique and of degree one, by the factor $X-t$ modulo $p$ and the index criterion. Its exponent is $\nu_p(F(t))\le\nu_p(m)$.

Set $\alpha=t-\beta$, $\Phi(z)=z^d/N_{L/\mathbb Q}(z)$, and $\xi=\Phi(\alpha)$. At the chosen embedding
$$
\xi=1+\frac{\operatorname{Tr}_{L/\mathbb Q}(\beta)-d\beta}{t}
+O(d^2/t^2).
$$
The numerator of the correction is a nonzero algebraic integer with all conjugates of absolute value at most $8d$. Its absolute value at this embedding is at least $(8d)^{1-d}$. Consequently $\xi\ne1$ eventually and $|1-\xi|\ll d/t$. For odd $q$ we have $\xi>0$. For fixed $q$ even in the complex case, raising to any fixed positive power preserves nonvanishing of the difference from 1 eventually.

### Short proof for a fixed prime

For fixed $q$, let $h_L$ be the class number. For each prime ideal dividing $\alpha$ choose a generator $\pi$ for its $h_L$-th power. By translating the logarithmic vector by the fixed unit lattice one can arrange $h(\pi)\ll_q\log p$, where $h$ denotes absolute logarithmic height. Indeed the archimedean coordinates can be balanced up to a bounded error depending only on the field. Thus $\xi^{h_L}$ is a product of the $\Phi(\pi)$ to their ideal exponents and powers of a fixed set of units, up to torsion. For $q=2$ include primes over the fixed discriminant in the exceptional set.

Keep the boundedly many exceptional generators. Combine the nonexceptional ones whose ideal exponents are at most $\exp(uy)$ into one element of height $O_q(H\exp(uy))$. The other $l$ generators have sum of heights $O_q(H)$ and each corresponds to a distinct prime counted in (1). The archimedean multiplicative-group estimate [Pastén, Theorem 2.1(i)](https://arxiv.org/pdf/2312.03566#page=3) applies in this fixed field. The height of the whole product is $O_q(x)$ and is positive eventually. Taking logs of the estimate and using the arithmetic-geometric mean gives

$$
(1-u)y\le O_q(\log y)+l\log(C_q H/l),
$$
with the convention that the last term is zero for $l=0$. This proves (1) with $\eta=0$ for fixed $q$.

**Normalized version for $q=2,3$.** The polynomials are irreducible since they have degree two or three and no rational root. Their discriminants are supported on $\{2,3\}$. Write $d_0=\gcd_{p\ge5,\ p\mid m}\nu_p(m)$, taking 1 for an empty list. Then (1) still holds with the count restricted to $p\ge5$ and with $\nu_p(m)$ replaced by $\nu_p(m)/d_0$. Indeed the corresponding ideal exponents now equal $\nu_p(m)$. Put the generators over 2 and 3 among the fixed ones. When combining low exponents use $\prod \Phi(\pi)^{\nu_p(m)/d_0}$ over the low normalized list and raise this one generator to $d_0$ in the expression for $\xi^{h_L}$. Its height is $O(H\exp(uy))$ before that final power. The quoted bound uses the height of the full product and the heights of the generators. Hence the same proof works without a separate bound on $d_0$.

## 3. Ideals in groups of controlled size

We now prove (1) uniformly for odd primes. Work along any subsequence on which the counts after normalization by $\log y/y$ are bounded, since this suffices for the lower limit. List the following nontrivial, pairwise coprime integral ideals.

1. For $p\nmid 2q$ keep each prime ideal of $\alpha$ of exponent above $\exp(uy)$. Their number $l$ is $O(y/\log y)$ and the sum of their log norms is $O(H)$.
2. Keep each prime ideal of $\alpha$ over $2,q$ individually, regardless of exponent. There are at most $2d$.
3. Put all the remaining prime powers of $(\alpha)$ into **one ideal** $\mathfrak a_0$, dropping it if trivial. Then $\log N\mathfrak a_0\ll H\exp(uy)$.

Partition this list into groups of size $B=\lceil q(\log y)^2\rceil$, with the last group possibly shorter. For any one group of $v$ ideals $\mathfrak a_j$, use the group of elements $\pi\in L^\times$ with
$$
(\pi)=\prod_j\mathfrak a_j^{z_j},\qquad z_j\in\mathbb Z.
$$
Write $r_0$ for the unit rank. The logarithm lattice modulo roots of unity has rank $n=r_0+v$. Use the archimedean coordinates with complex logs counted twice, and the finite coordinates $-z_j\log N\mathfrak a_j$. Their sum is zero. Because the ideals have disjoint support, the full $\ell^1$ norm is $2d h(\pi)$. Delete the same one archimedean coordinate throughout. For the projected norm $L_1(\pi)$ we have
$$
d h(\pi)\le L_1(\pi)\le 2d h(\pi).
$$

The projected determinant is at most
$$
R_L h_L\prod_j\log N\mathfrak a_j,
$$
where $R_L$ is the ordinary regulator. Indeed the possible exponent vectors have index at most $h_L$ in $\mathbb Z^v$ by the class group map. The kernel of the exponent projection consists of the units, with projected determinant $R_L$. This argument works for the composite ideal in item 3 as well.

We use $\log^+(R_Lh_L)=O(q\log(2q))$. This follows from the discriminant calculation and [Louboutin's upper bound via the class number formula](https://ramare-olivier.github.io/TME-EMT/Latex/booklet.pdf#page=99), since $L$ has a real embedding. In particular $w_L=2$. Even the weaker upper bound $\sqrt{|\Delta_L|}(C\log(2|\Delta_L|))^{d}$ suffices here.

By Minkowski's second theorem on the $\ell^1$ ball of volume $2^n/n!$ there are $n$ independent elements in this group with
$$
\prod_{\pi} d h(\pi)\le n!\, R_L h_L\prod_j\log N\mathfrak a_j. \tag{2}
$$

## 4. Passing to the full group

Embed every group lattice into the lattice for the entire list by adding zero coordinates. The union of the independent sets from (2) spans the full real space. Each set spans its own finite coordinates and all the archimedean unit directions. If the list is empty, take a single group with $v=0$. Define $W(\pi)=\max(1,d h(\pi))$.

We use [Voutier's lower bound](https://arxiv.org/abs/1211.3110) in the weak form $d h(z)\gg(\log(2d))^{-3}$ for nontorsion $z$ of degree at most $d$. Bounded degrees are included by the finiteness of numbers of bounded degree and height. Thus changing $d h$ to $W$ in (2) costs $O(n\log\log(3d))$ on the log scale. Choose a full independent subset $\pi_1,\ldots,\pi_a$ from the union. Dropping factors $W\ge1$ is harmless. Here $a=l+O(q)$ and the sum of ranks over all groups is at most
$$
l+O(q+l/(\log y)^2).
$$
The total contribution of the class number and regulator to the logarithm is
$$
O\big((1+l/B)q\log(2q)\big)=o(y).
$$
For the factorials use $\log(n!)\le n\log(B+q)$, giving a total at most $l\log q+o(y)$. The exceptional ideals contribute $O(q\log(2q))$ at most, since their norms are at most $q^d$ for odd $q$. The single combined ideal costs at most $uy+O(\log y)$. By arithmetic-geometric mean on the $l$ ordinary log norms we obtain
$$
\sum_{j=1}^a\log W(\pi_j)
\le uy+l\log(C H/l)+l\log q+o(y). \tag{3}
$$

For clarity, these elements may generate a subgroup of finite index. In the full projected lattice every nonzero vector has norm at least $c(\log(2d))^{-3}$ by the same height bound. Minkowski's first theorem applied to a smaller $\ell^1$ ball bounds the determinant below by $\exp(-O(y))$, since $a=O(y/\log y)$. The determinant of the selected vectors is $\le\prod_j 2W(\pi_j)\le\exp(O(y))$ by (3). Thus their index $I$ is at most $\exp(O(y))$. The projected vector of $\alpha$ has norm $O(d\log t)=\exp(O(y))$. Cramer's rule, bounding each determinant by the product of column norms, gives
$$
\alpha^I=\zeta\prod_{j=1}^a\pi_j^{b_j},\qquad
\log\max(2,|b_1|,\ldots,|b_a|)=O(y),
$$
where $\zeta$ is a root of unity. This uses the fact that $(\alpha)$ is a product of integer powers of the listed ideals.

## 5. The real estimate

Apply $\Phi$ and take absolute values at the real embedding. Thus $\xi^I=\prod_j|\Phi(\pi_j)|^{b_j}$. This is positive and distinct from 1. As $I\le\exp(O(y))$ and $\log t=x/q+O(1)$, we have
$$
-\log|1-\xi^I|\ge x/(2q)
$$
eventually, by the bound in §2. Use [Matveev's real logarithm estimate, as stated in Theorem 2 here](https://math.colgate.edu/~integers/n33/n33.pdf#page=3) in the real field of degree $d$. Omit trivial factors. Each $\gamma_j=|\Phi(\pi_j)|$ equals either $\Phi(\pi_j)$ or its negative in this embedding. Since $h(N\pi_j)\le d h(\pi_j)$, the required parameters $\max\{d h(\gamma_j),|\log\gamma_j|,0.16\}$ are bounded by $2d W(\pi_j)$. All factors in Matveev's estimate outside the height product cost $O(a+\log y)=o(y)$ after taking logs, including the factor $1+\log\max(2,|b_j|)$. From (3) and $d\le q$,
$$
(1-u)y\le l\log(C H/l)+2l\log q+o(y). \tag{4}
$$
In particular, on a subsequence with $l\log y/y\to L_0$ the right side divided by $y$ has upper limit at most $(1+2\eta)L_0$. This holds also at $L_0=0$ since $z\log(1/z)\to0$ as $z\downarrow0$. This proves (1).

The argument incurs one $\log q$ per retained prime from group size and a second from using the norm ratio. At $\eta=1/2$ the resulting count no longer gives a strict gain in the application. This is a limitation of the estimate.
