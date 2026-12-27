# A restricted valuation product estimate for the application to Erdős #850

27 December 2026 · Mathematical note for review

## 1. Scope and attribution

This appendix gives a restricted derivation of the analytic estimate used in [the application to #850](README.md). The exponent is prior work. Our proposed application concerns matching triples and the interaction with the Pell index.

* H. Pastén, [Shimura curves and the abc conjecture](https://arxiv.org/pdf/1705.09251), J. Number Theory 254 (2024). We use the numbering of the linked arXiv manuscript throughout, in particular §§3, 4, 6, 10, 11, 13, 14 and 16. The published paper has some different numbering.
* R. Zhang, [An Aggregate CM-Pair Estimate and a 5/3 Bound for Valuation Products of abc Triples](https://ryzfsu.github.io/html/abc-valuation-product-5over3/), [preprint](https://doi.org/10.5281/zenodo.23247744), §§2–5. We follow Zhang's count of close pairs, first moment and complete-orbit argument. His theorem, if taken as input, implies our lemma immediately.
* A. Younso, [Effective Shimura-Curve Integrality Bounds and an Effective 5/3 Divisor-Product Estimate for abc-Triples](https://hexagonmath.org/pdf/2612.00251v1), preprint, gives another route. The divisor function dominates the product needed here. We do not use the effectivity assertion.

For ease of review we specialize the first route below. We can put a bounded number of small primes into the Eichler level and forget that level when counting pairs. A primitive right ideal suffices for the count, including at 2. This avoids any need for the all-level estimate, a bounded-support theorem, or the effective constants in the preprints. The argument still uses Pastén's deep arithmetic results. We give no independent verification of those results and make no claim of priority for the exponent.

**Restricted lemma.** Let $a+b=c$ be pairwise coprime positive integers along a sequence, $R=\operatorname{rad}(abc)$ and $E=\max_{p\mid abc}\nu_p(abc)$. Suppose $\omega(R)\to\infty$. Then

$$
\sum_{p\mid abc}\log\nu_p(abc)
\le (5/3+o(1))\log R+4\log E. \tag{1}
$$

The additional term is harmless in the application, where $\log E=O(\log\log M)=o(H)$. All asymptotics below are along the sequence.

## 2. Reduction to an integral differential

Write $L$ for the conductor of the Frey curve $y^2=x(x-a)(x+b)$ and $\Delta_E$ for its minimal discriminant. By Pastén §3, $L=2^{O(1)}R$ with squarefree odd part, and $\nu_p(\Delta_E)=2\nu_p(abc)$ for odd $p\mid R$. Write $L=dm$ with $m$ containing the full 2-part of $L$ and the smallest two odd primes of $L$ if their total number is even, or the smallest three if it is odd. Then $d>1$ eventually is squarefree with an even number of prime factors and $(d,m)=1$. Also $m=L^{o(1)}$ since the number of primes tends to infinity.

On the indefinite Shimura curve $X_0^d(m)$ there is a nonzero integral weight-two form $f$ for which

$$
\sum_{p\mid d}\log\nu_p(\Delta_E)
\le (1+o(1))\log L-2\log\|f\|_2. \tag{2}
$$

For precision, use Pastén's Theorem 6.1(b.2), applicable because $m$ contains at least two odd primes, and the proof of Theorem 16.4 **before** bounding the quaternionic norm. The degree ratio contributes $\log\delta_{1,L}-\log\delta_{d,m}+O(\omega(d))$. Equations (51)–(53) of §16.1 give the integral pullback of a Néron differential on the smooth locus, with degree loss $O(\log\log L)$ on a logarithmic scale. The Faltings heights differ by $O(1)$ as there, and the classical normalized newform has squared norm $O(L\log L)$. The Manin constant is bounded by Corollary 10.2 with exceptional set $\{2\}$. This gives (2). The extra $\log d$ in the general version (54) is absent by the use of (b.2).

In the notation of Pastén §4 the curve is connected, with complex uniformization $\Gamma\backslash\mathbb H$, where $\Gamma$ is the projective norm-one group of an Eichler order $\mathcal A$ of level $m$ in the indefinite quaternion algebra $B$ of discriminant $d$. With $F(z)=|f(z)|\operatorname{Im} z$, the norm squared is $\int F^2\,d\mu$ for ordinary hyperbolic area on this quotient, **without** dividing by its volume. We prove

$$
-\log\|f\|_2\le (1/3+o(1))\log L. \tag{3}
$$

## 3. Keep all conjugates at which the form does not vanish

Fix $0<\eta<1/20$, set $X=L^{2/3+\eta}$ and $\vartheta=\eta/10$. Use the following inputs as in Pastén's proof of Theorem 14.1.

1. Theorem 11.1 gives at least $X L^{-o(1)}$ odd fundamental discriminants $-u$, $X<u\le2X$, satisfying the Heegner conditions for $(d,m)$, with class numbers $>u^{1/2-\vartheta}$ and absolute logarithmic derivative of the associated quadratic $L$-function at 1 bounded by $O(\log\log u)$. Indeed the main term is $X L^{-o(1)}$ and the error $O(X^{1/2}L^{1/4}\sqrt{\log L})$ is smaller.
2. Take for each field the complete orbit used in §§13–14. We only need between $h_K$ and $2h_K$ distinct conjugates, where $h_K$ is the class number. This follows already from the degree $h_K$ over the imaginary quadratic field. In the average over the embeddings of its Hilbert class field every distinct conjugate occurs equally often. Each point is represented by an embedding of the full quadratic order in $\mathcal A$. For the optimal embedding $\psi$ of the initial point, the ideal-class action in Shimura reciprocity uses a finite idele $t$ of the field. Write $\psi(t)=\gamma u_0$ with $\gamma\in B^\times(\mathbb Q)$ and $u_0\in\widehat{\mathcal A}^{\times}$ by connected uniformization. Since $\psi(t)$ centralizes the field, $\gamma^{-1}\psi(\mathcal O_K)\gamma=u_0\psi(\mathcal O_K)u_0^{-1}\subseteq\widehat{\mathcal A}\cap B=\mathcal A$. Complex conjugation exchanges the two half-planes and one uses the corresponding opposite norm sign to return to the upper half-plane. See Pastén §§4.4 and 13.1 and Zhang §2. Distinct fundamental discriminants cannot give the same center, since the noncentral rational elements fixing a given lift belong to a single quadratic subfield.
3. By Lemma 14.3 entire orbits vanish or survive together and at most $L^{1+\eta/2}$ distinct points vanish for large $L$. This is negligible since $(2/3+\eta)(3/2-\vartheta)>1+\eta/2$. Write $\mathcal P$ for the union of surviving orbits, $P=|\mathcal P|$. Thus $P\ge X^{3/2-\vartheta} L^{-o(1)}$.
4. For each surviving orbit Proposition 14.2 and Theorem 13.2 in the form (40) give
$$
\operatorname{avg}_{\rm orbit}\log F
\ge -\log(2m)-\tfrac12\log(ud)-O(\log\log L).
$$
Since $m=L^{o(1)}$, averaging with orbit sizes as weights and applying the arithmetic-geometric mean inequality yields
$$
P^{-1}\sum_{z\in\mathcal P} F(z)\ge L^{-1/2-o(1)}X^{-1/2}. \tag{4}
$$

## 4. Counting nearby pairs at the maximal order

We give details of the reduction from the quotient to a divisor count. The local facts used below are the usual structure of maximal orders over $\mathbb Z_p$, also used in [Zhang §3](https://ryzfsu.github.io/html/abc-valuation-product-5over3/). Write $\mathcal O\supset\mathcal A$ for a maximal order. Since $m\mathcal O\subseteq\mathcal A$, the subgroup of $\mathcal O^1$ congruent to 1 modulo $m\mathcal O$ is in $\mathcal A^1$. Thus passing from full maximal-order unit orbits of ordered vectors to $\mathcal A^1$-orbits costs at most $2m^4=L^{o(1)}$, using the two possible signs of the norm. This is the reason for choosing the small level in §2.

Lift each ordered pair of distinct points at quotient distance at most a fixed $b_0$ to two points at distance at most $b_0$ in $\mathbb H$. Their order generators yield trace-zero elements $x,y$ of $\mathcal A$ satisfying

$$
x^2=-u,\qquad y^2=-v,\qquad
(1+x)/2,(1+y)/2\in\mathcal A,\qquad
b=\tfrac12\operatorname{trd}(xy)\in\mathbb Z .
$$

Indeed $b=2\operatorname{trd}(((1+x)/2)((1+y)/2))-1$. Each vector determines its fixed point in $\mathbb H$. In particular distinct ordered pairs of quotient points cannot give the same simultaneous $\mathcal A^1$-orbit. For the hyperbolic distance $b'$ of the lifts one has $|b|=\sqrt{uv}\cosh b'$. To see this, move the first point to $\mathrm i$ and the second to $\mathrm i e^{b'}$. Up to signs the normalized matrices are then $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and its conjugate by $\operatorname{diag}(e^{b'/2},e^{-b'/2})$.

Consequently $0<b^2-uv\ll_{b_0}X^2$. At any $p\mid d$, reduction of the maximal order modulo its maximal two-sided ideal gives $\mathbb F_{p^2}$, with conjugation inducing Frobenius. The trace-zero reductions lie on a one-dimensional $\mathbb F_p$-line, so their Gram determinant vanishes modulo $p$ (all such $p$ are odd). Hence

$$
b^2-uv=dj,\qquad 1\le j\ll_{b_0}X^2/d. \tag{5}
$$

There are $O_{b_0}(X)$ choices of $b$. For given $b,j$, the positive product $uv=b^2-dj$ gives $L^{o(1)}$ possible ordered factor pairs by the divisor bound.

### Bounding the multiplicity of one triple $(u,v,b)$

Fix a reference pair $x_0,y_0$ when one exists. Every other pair is obtained by simultaneous conjugation by some $q\in B^\times(\mathbb Q)$, where $B$ denotes the quaternion algebra. Indeed $x_0,y_0$ generate the algebra: the component of $y_0$ orthogonal to $x_0$ is nonzero and anticommutes with $x_0$, and $B$ is a division algebra. The relations $x_0^2=-u,y_0^2=-v,x_0y_0+y_0x_0=2b$ therefore give a basis-preserving isomorphism to the other pair's algebra. Apply Skolem–Noether.

Use $x=q^{-1}x_0q,y=q^{-1}y_0q$. Scaling by a rational number makes $q$ integral in $\mathcal O$ and primitive, meaning $q\notin p\mathcal O$ for every $p$. The right ideal $q\mathcal O$ determines the pair up to conjugation by a unit of $\mathcal O$, since two generators of the same ideal differ on the right by a unit. The ideal is stable under left multiplication by $(1+x_0)/2$ and $y_0$. An integral lattice is determined by its localizations, so we need only upper bounds for the local possibilities.

* At $p\mid d$, the maximal order is a valuation ring with the square of its maximal ideal equal to $p\mathcal O_p$. There are at most two primitive right ideals of this form.
* At $p\nmid d$ identify $\mathcal O_p$ with $M_2(\mathbb Z_p)$. The right ideal consists of matrices with columns in $\Lambda=q\mathbb Z_p^2$. Primitivity fixes the scaling by requiring $\Lambda\subseteq\mathbb Z_p^2$ but $\Lambda\not\subseteq p\mathbb Z_p^2$. The lattice is stable under the full local quadratic order generated by $(1+x_0)/2$, also at 2, since $-u$ is fundamental.
* If the quadratic algebra is a field, the stable lattices are fractional ideals of its integer ring under a rank-one identification. Modulo central homothety this gives one choice in the unramified case, at most two for $p\mid u$.
* If the quadratic algebra is split, its integral idempotents split $\mathbb Z_p^2$ into two eigenlines with integral bases. In these coordinates $x_0=\operatorname{diag}(w,-w)$, $w^2=-u$ a unit, and $y_0=\left(\begin{smallmatrix}t&r\\s&-t\end{smallmatrix}\right)$ with $wt=b$ and $rs=(b^2-uv)/u$. Up to scaling, $\Lambda$ has basis $e_1,p^n e_2$. Stability under $y_0$ requires $-\nu_p(r)\le n\le\nu_p(s)$. There are at most $1+\nu_p(b^2-uv)$ choices.

The resulting product is bounded by $2^{\omega(du)}$ times the divisor count of $b^2-uv$, hence by $L^{o(1)}$. This argument at 2 uses the actual quadratic generator to keep the full ring action. Combining it with (5), the orbit index and the diagonal, the number of ordered pairs at quotient distance $\le b_0$ is

$$
\ll_{b_0} P+L^{o(1)} X^3/L. \tag{6}
$$

## 5. From pairs to the norm

Fix a small absolute hyperbolic radius $b_1>0$. By the submean inequality upstairs, $F(z)$ is at most an absolute constant times the integral of $F$ over the radius-$b_1$ disk about a lift of $z$. This follows by moving the lift to $\mathrm i$ and using an ordinary Euclidean disk inside the hyperbolic disk, where the factors of imaginary part are bounded.

Projection to the quotient costs bounded multiplicity, even near elliptic points. In fact after moving the center to $\mathrm i$, the elements moving $\mathrm i$ by at most $2b_1$ lie in a fixed compact subset of $\mathrm{PSL}_2(\mathbb R)$. For two elements of the conjugated group in a sufficiently small common neighborhood, their quotient has absolute trace strictly between 1 and 3. That trace must be 2, by integrality. An element of norm one in the division algebra with trace $\pm2$ is $\pm1$, since its difference from that scalar has square zero. A finite cover of the compact subset gives the claimed bound. In particular any fiber in the disk has bounded size.

Let $B_z$ be the quotient disk and $W=\sum_{z\in\mathcal P}1_{B_z}$. By Cauchy–Schwarz and (6) with $b_0=2b_1$,

$$
\sum_{z\in\mathcal P} F(z)\ll\int F W\,d\mu
\le\|f\|_2\left(\int W^2\,d\mu\right)^{1/2}
\ll\|f\|_2\big(P+L^{o(1)}X^3/L\big)^{1/2}.
$$

Indeed each intersection has area bounded by the fixed disk area and is empty unless the centers are close. Using $P\ge X^{3/2-\vartheta} L^{-o(1)}$ and $P\ge L$ eventually, we obtain

$$
P^{-1}\sum_{z\in\mathcal P} F(z)\le \|f\|_2 L^{-1/2+o(1)}X^\vartheta .
$$

Together with (4) this implies

$$
-\log\|f\|_2\le
\big((2/3+\eta)(1/2+\eta/10)+o(1)\big)\log L .
$$

First take the upper limit as $L\to\infty$ for fixed $\eta$, then let $\eta\downarrow0$. This gives (3). Combining (2) and (3) and replacing $\log L$ by $\log R+O(1)$ gives the exponent $5/3$ for the primes dividing $d$. There are at most four omitted primes including 2, and each costs at most $\log E$. This proves (1).

The small-level specialization and the use of complete Galois orbits are important for this proof. In particular, we have not replaced a geometric mean over an orbit by an average over a subset where the differential happens to be small.
