# Equal sharing of every fixed cyclotomic factor

Use the notation of [the main note](README.md), but suppose more generally that for some shift $l$ and **fixed** integer $q\ge2$,
$$
 X_l=g_l a^q,\qquad Y_l=g_l b^q,\qquad 1\le a<b,\quad\gcd(a,b)=1.
$$
This is equivalent to $Y_l/X_l$ being a rational $q$-th power. For $e\mid q$, let $\phi_e=\varphi(e)$ and define
$$
C_e=|b^{\phi_e}\Phi_e(a/b)|,\qquad
B_{h,e}=\gcd(g_h,C_e)\quad(h\in\{i,j\},\ h\ne l).
$$
Here $\Phi_e$ is the ordinary cyclotomic polynomial, so $\prod_{e\mid q}C_e=b^q-a^q$. For $q=2$ these are the two signs.

**Theorem.** Along a sequence with $\log Z=o(x)$, $x=\log M\to\infty$,
$$
\boxed{\log B_{h,e}=\left(\frac{\phi_e}{2q}+o(1)\right)x.} \tag{1}
$$
In particular, when $l=k$, each cyclotomic factor divides between the two shifts in equal logarithmic proportions, including the factor $b-a$. For a cube the two exponents in (1) are $1/6,1/3$ at each shift. For a fourth power they are $1/8,1/8,1/4$.

Assign each prime of $g_h$ to a divisor $e$ maximizing $\nu_p(C_e)$, breaking ties by smaller $e$. For fixed $0<\eta\le1$ let $L_{h,e}$ be the product of $p^r$ in this group with $|w-2r|<\eta r$ as in the main note. Then
$$
\log L_{h,e}=\left(\frac{\phi_e}{2q}+o(1)\right)x,\qquad
\sum_{p\mid L_{h,e}} w\log p=\left(\frac{\phi_e}{q}+o(1)\right)x . \tag{2}
$$
Thus every indicated shift requires at least $\tau(q)$ distinct rises in this window and a separate fall, where $\tau(q)$ counts the positive divisors of $q$. There is no uniformity assertion as $q$ varies.

## 1. Sizes and reduction

Put $z=a/b$. By §2 of the main note, $1-z\ge(1-z^q)/q=\Delta/(qY_l)\gg_q Z^{-1/2}$. The cyclotomic polynomials for $e>1$ are bounded above and away from zero on $[0,1]$. Thus
$$
\log C_e=\phi_e\log b+O_q(\log(2Z)).
$$
If $l=i$ or $j$, $b^q=Y_l/g_l=M^{1/2+o(1)}$ and $\prod C_e=d g_h$ at the other shift. Hence $C_e/d\le B_{h,e}\le C_e$, proving (1).

Suppose now $l=k$. Write $g=g_k$. We have $\log b=x/q+O_q(\log(2Z))$ and
$$
g\prod C_e=d g_i g_j,\qquad
C_e/d\le B_{i,e}B_{j,e}\le C_e . \tag{3}
$$
It suffices to prove $\limsup \log B_{h,e}/x\le\phi_e/(2q)$ separately at each shift.

## 2. A curve of degree $q$ in the ratio

Put $f_h=F_h/c_h$ for $h=i,j$, so $Y_h=f_hg_h^2$. For the chosen shift $h$, let $h'$ be the other one and $T=g_h/g_{h'}$. Since $m=t_jY_i-t_iY_j$, write $m=g_{h'}^2 A(T)$ with
$$
 A(T)=
 \begin{cases}
 t_j f_i T^2-t_i f_j & h=i,\\
 t_j f_i-t_i f_j T^2 & h=j .
 \end{cases}
$$
The equation $1-z^q=\Delta/m$ gives
$$
F(T,z)=A(T)(1-z^q)-dT=0. \tag{4}
$$
The coefficients have logarithmic height $O(\log(2Z))$. Here the height of a rational number is the log of the larger of the absolute reduced numerator and the positive denominator.

As a polynomial in a formal variable $V$ over $\mathbb Q(T)$, $F(T,V)$ is irreducible. Indeed $A(T)$ has two simple nonzero roots. At either root the reversed polynomial $(A(T)-dT)V^q-A(T)$ is Eisenstein at that root. Its constant term has valuation one and its leading coefficient is a unit since the root is nonzero. This proves irreducibility already over $\overline{\mathbb Q}(T)$. The rational value $T$ at our point has height $x/2+o(x)$ since $g_i,g_j$ are coprime of this logarithmic size.

## 3. Vanishing without excluding any residue characteristics

Fix an integer $s\ge1$ independent of $M$. Set
$$
D=\lfloor s\phi_e/q\rfloor,\qquad
U_0(V)=0,\qquad U_{j+1}(V)=(1-V^q)A(U_j(V))/d .
$$
Choose a nonzero polynomial $P(T,V)$ over the integers of degrees at most $D$ in $T$ and $q-1$ in $V$, with
$$
 P(U_s(V),V)\equiv0\pmod{\Phi_e(V)^s}.
$$
Indeed $q(D+1)>s\phi_e$, the number of linear constraints over $\mathbb Q$. Coefficients of $P$ may be taken of log size $O_{s,q}(\log(2Z))$. The iteration, polynomial substitution and reduction by a monic polynomial require only a fixed number of rational operations at fixed $q,s$. Clear denominators and use minors of a maximal rank submatrix with one extra column, or take a coordinate vector in rank zero.

At the point satisfying (4), $T-U_s(z)$ is $(1-z^q)^s$ times a polynomial in $T,z$ with rational coefficients of the same height bound. This follows by induction from $T=(1-z^q)A(T)/d$ and the difference of the two evaluations of $A$. Consequently
$$
 P(T,z)=\Phi_e(z)^s V_0(T,z)
$$
at the point, where $V_0$ is a polynomial over the rationals of bounded degrees and coefficient heights $O_{s,q}(\log(2Z))$. Subtract $P(U_s(z),z)$ and use $\Phi_e\mid 1-V^q$.

Set $G=B_{h,e}$. Both $g_{h'}$ and $b$ are coprime to $G$, the latter by $\gcd(a,b)=1$ and the monicity of $\Phi_e$. Clearing the coefficient denominators of $V_0$ by an integer $J>0$ with $\log J=O_{s,q}(\log(2Z))$ thus yields
$$
 G^s\mid J\,g_{h'}^D b^{q-1} P(T,z). \tag{5}
$$
The right hand side is an integer. The divisibility is checked at each prime of $G$ using the two unit denominators there. This includes primes dividing $q$ or $d$, even when their exponents in $G$ are large.

## 4. Nonvanishing and the limit

The resultant in $V$ of $P(T,V)$ and $F(T,V)$ is a nonzero polynomial in $T$, by irreducibility and $\deg_V P<q$. After clearing denominators it has integer coefficients of log size $O_{s,q}(\log(2Z))$ since its degrees are bounded at fixed $s,q$. Every nonzero rational root has at most that order of height by the rational root theorem, after removing any power of $T$. Our $T$ has height $x/2+o(x)$, so eventually $P(T,z)\ne0$.

Taking absolute values in (5) and bounding each homogenized monomial gives
$$
s\log G\le D\log\max(g_h,g_{h'})+(q-1)\log b+O_{s,q}(\log(2Z)).
$$
First take the upper limit as $M\to\infty$ for fixed $s$, then let $s\to\infty$. This gives the desired bound since $D/s\to\phi_e/q$. Equation (3) supplies the matching lower bound.

## 5. Multiplicity groups

For distinct $e,e'$ the gcd of $C_e,C_{e'}$ divides the fixed nonzero resultant of $\Phi_e,\Phi_{e'}$. Indeed any common prime is coprime to $b$, so a Bézout identity with that resultant applies at $a/b$ locally. Thus at each prime all valuations outside the assigned group together are bounded by the valuation of a fixed integer depending only on $q$ (the product of those absolute resultants). Also $\gcd(g_h,g_l)\le2$ and $g_h\mid g_l\prod C_e$. It follows that the log of the product of the full assigned powers in $g_h$ differs from $\log B_{h,e}$ by $O_q(1)$, including primes dividing $q$. The conversion in §5 of the main note now gives (2). The fall follows from $X_h/g_h=M^{1/2+o(1)}$.

For $p\nmid q$ dividing $C_e$, $a/b$ has order exactly $e$ modulo $p$ since the roots of $V^q-1$ are simple there. In particular $p\equiv1\bmod e$. The proof of (1) does not assume this at the exceptional primes.
