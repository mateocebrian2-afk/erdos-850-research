# Inverse lifts and a gap for every residue direction

27 December 2026 · Companion note for Erdős #850

The [aligned representation argument in PR 106](https://github.com/mateocebrian2-afk/erdos-850-research/blob/be18504b4c7d152728daa6a4ab72283313d0a702/gap-primitive/REPRESENTATIONS.md) classified two residue directions at Pell index one. Here we compute the exact denominators in the inverse map and give a separate size restriction that includes every direction. Both calculations allow imprimitive representations and even moduli. Neither calculation needs the index-one hypothesis.

## 1. Data of the original pair

Let $M>N\ge3$ be integers and let $X_h=N+h$, $Y_h=M+h$ have the same prime divisors for $h=-1,0,1$. Take consecutive shifts $i<j$. Put
$$
\Delta=M-N,\qquad R=\frac{\Delta^2}{Y_iY_j},\qquad
Z=\prod_{h=i,j}\frac{Y_h}{\gcd(X_h^2,Y_h)},\qquad W=ZR,\qquad Q=Z-W .
$$
Here $0<R<1$. Since $\gcd(X_h^2,Y_h)=\gcd(\Delta^2,Y_h)$ and $Y_i,Y_j$ are coprime, $W/Z$ is the reduced fraction for $R$. In particular $W,Z,Q$ are pairwise coprime positive integers. Write
$$
U=ZX_i^2/Y_i=d x_0^2,\qquad V=ZX_j^2/Y_j=e y_0^2,
\qquad Y_i=d_i z_i^2,\qquad Y_j=d_j z_j^2,
$$
where $d,e,d_i,d_j$ are squarefree and the roots are positive integers. Expansion gives $V-U=Q$. Also $U,V$ are coprime. For instance, at a prime of $Y_i$ the valuation of $V$ is that of $Z$, and when this is positive the valuation of $U$ is zero. The same argument applies at $Y_j$, and matching excludes any other common prime. Thus $Q$ is coprime to $de x_0 y_0$.

Let $\operatorname{sf}$ retain precisely the primes of odd exponent. Define
$$
D=d_i d_j=de,\qquad A=\operatorname{sf}(Z),\qquad B=\operatorname{sf}(W).
$$
Indeed $UV$ has square class $Y_iY_j$, as does $ZW$, so $AB=D$. For $h=i,j$ set $f_h=\gcd(d_h,A)$ and $c'_h=d_h/f_h$. Then
$$
A=f_i f_j,\qquad B=c'_i c'_j,\qquad d=c'_i f_j,\qquad e=c'_j f_i .
$$
The last two equalities follow from the square classes of $ZY_i$ and $ZY_j$.

In the rest of the note take any positive integer solution
$$
e v^2-d u^2=Q.
$$
Write
$$
L=\frac{\sqrt e\,v+\sqrt d\,u}{\sqrt e\,v-\sqrt d\,u},\qquad
\theta=(\sqrt{Y_j}+\sqrt{Y_i})^2,\qquad
h=\frac{1+\sqrt R}{1-\sqrt R}=\frac{(\sqrt Z+\sqrt W)^2}{Q}.
$$

## 2. Fixing the ratio and varying the upper pair

Define two rational lifts by
$$
Y_i^\pm=\frac{(\sqrt{Zd}\,u\ \pm\sqrt{We}\,v)^2}{Q^2},
\qquad
Y_j^\pm=\frac{(\sqrt{Ze}\,v\ \pm\sqrt{Wd}\,u)^2}{Q^2}.
$$
For either sign the difference $Y_j^\pm-Y_i^\pm$ is exactly one, since the cross terms cancel and $(Z-W)(ev^2-du^2)=Q^2$.

**Exact denominator.** Write $\operatorname{den}$ for the positive denominator in lowest terms, with $\operatorname{den}(0)=1$. Then
$$
\boxed{\operatorname{den}(Y_i^\pm)=\operatorname{den}(Y_j^\pm)
=\left(\frac{Q}{\gcd(Q,y_0u\mp x_0v)}\right)^2.} \tag{1}
$$

To see why the plus sign gives the relevant inverse, suppose an upper pair $\widetilde Y_i,\widetilde Y_j$ of difference one and a positive gap $\widetilde\Delta=\sqrt R\sqrt{\widetilde Y_i\widetilde Y_j}$ produce the representation at fixed $Z$, with both lower entries positive. Taking positive square roots gives
$$
\begin{pmatrix}\sqrt d\,u\\ \sqrt e\,v\end{pmatrix}
=
\begin{pmatrix}\sqrt Z&-\sqrt W\\-\sqrt W&\sqrt Z\end{pmatrix}
\begin{pmatrix}\sqrt{\widetilde Y_i}\\ \sqrt{\widetilde Y_j}\end{pmatrix}.
$$
The determinant is $Q$. Inverting gives exactly the positive roots in the plus lift. Conversely these roots solve the system and yield positive lower entries. The original representation $(x_0,y_0)$ therefore lifts with the plus sign to $Y_i,Y_j$.

Now set $a=\sqrt{Zd/d_i}$ and $b=\sqrt{We/d_i}$. Both are integers prime to $Q$ by §1. Explicitly, they are $f_j\sqrt{Z/A}$ and $c'_j\sqrt{W/B}$. We have
$$
a x_0+b y_0=Q z_i,\qquad
Y_i^\pm=d_i\frac{(a u\pm b v)^2}{Q^2}.
$$
Modulo $Q$, multiplication by the unit $y_0$ sends $a u\pm b v$ to $a(y_0u\mp x_0v)$. Since $a,d_i$ are also units modulo $Q$, cancellation gives (1) at every prime power. The second lift entry has the same denominator because it differs by one.

In particular, at fixed $R$ only the direction $y_0u\equiv x_0v\bmod Q$ can yield an integral upper pair with positive lower entries. If a positive integer divides both $u$ and $v$, its square divides $Q$. In the indicated direction the quotient
$$
\frac{ev+u\sqrt D}{ey_0+x_0\sqrt D}
=\frac{evy_0-dux_0+(uy_0-vx_0)\sqrt D}{Q}
$$
is in $\mathbb Z[\sqrt D]$ and has norm one. The scalar divisibility follows by multiplying by $y_0$ and using $ey_0^2-dx_0^2=Q$. The inverse is integral too, so multiplication by this unit preserves primitivity of the two coordinates. Thus an imprimitive solution cannot give this integral lift.

If $\theta$ is the least totally positive unit greater than one, [PR 106, §2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/be18504b4c7d152728daa6a4ab72283313d0a702/gap-primitive/REPRESENTATIONS.md) gives $L=\theta^{2a_0+1}/h$ with $a_0\ge0$ in this direction. The unit of the lifted upper pair is $hL=\theta^{2a_0+1}$, by summing the two positive inverse roots and squaring. Equality of prime supports at all positions is a further requirement.

## 3. Fixing the upper pair and varying the ratio

Keep the original $Y_i,Y_j$ fixed. The following transformation uses them even when neither lift in §2 is integral. Put
$$
\begin{aligned}
Z'&=(\sqrt{eY_j}\,v-\sqrt{dY_i}\,u)^2
    = A(c'_j z_j v-c'_i z_i u)^2,\\
W'&=(\sqrt{eY_i}\,v-\sqrt{dY_j}\,u)^2
    = B(f_i z_i v-f_j z_j u)^2 .
\end{aligned}
$$
The matrix on $(v,u)$ inside these integer squares has determinant $-Y_j+Y_i=-1$. We have $Z'-W'=Q$ by subtraction, hence $Z'-Z=W'-W$. Since $A$ divides the first difference and $B$ divides the second, their common value is divisible by $D=AB$. Therefore
$$
\boxed{Z'=Z+tD,\qquad W'=W+tD,\qquad t\in\mathbb Z.} \tag{2}
$$

The first unsquared expression defining $Z'$ is positive. Adding and subtracting the unsquared expressions gives
$$
Z'=\frac Q4\left(\frac{\theta}{L}+\frac L\theta+2\right),
\qquad W'=\frac Q4\left(\frac{\theta}{L}+\frac L\theta-2\right).
$$
In particular $t=0$ gives precisely $L=\theta/h$ and $L=\theta h$. These are the original representation and its reflection, with entries $Z(Y_l\mp\Delta)^2/Y_l$ for $l=i,j$. The reflected entries are integers in the same square classes, since they differ from the originals by $4Z\Delta$ and the ratios are rational squares. The value of $L>1$ determines the solution uniquely through $ev^2=Q(L+L^{-1}+2)/4$.

**Gap for all directions.** Suppose $W<D$. Then $W'\ge0$ forces $t\ge0$. Define
$$
h_1=\frac{(\sqrt{Z+D}+\sqrt{W+D})^2}{Q}.
$$
Every solution apart from the two just identified satisfies
$$
\boxed{L\le\theta/h_1\quad\text{or}\quad L\ge\theta h_1,\qquad
\frac{h_1}{h}\ge1+\frac DZ.} \tag{3}
$$
In fact $t\ge1$ implies $(\sqrt{Z'}+\sqrt{W'})^2/Q=\max(\theta/L,L/\theta)\ge h_1$. Each square root in the numerator defining $h_1$ grows from its counterpart for $h$ by a factor at least $\sqrt{1+D/Z}$, giving the last inequality. Thus the whole open interval $(\theta/h_1,\theta h_1)$ contains exactly the original and reflected values, independently of the factorization of $Q$.

There is also a uniqueness statement at fixed upper pair. Suppose a second positive gap with positive lower entries gives the same $Q,d,e$ in that order. Write $\widetilde Z,\widetilde W$ for its reduced data. Applying the transformation above to its representation gives $Z'=\widetilde Z$ and $W'=\widetilde W$ directly from the system in §2. Therefore, under $W<D$, a different gap forces $\widetilde Z\ge Z+D$. Indeed $t=0$ would fix the ratio and hence the positive gap itself.

## 4. Size at the proposed limits

Use $H=(\log\log M)^2/\log\log\log M$ and the limiting data in [PR 104, §4](https://github.com/mateocebrian2-afk/erdos-850-research/blob/cfbba7f8db796084f1637e2c33ee2bc49374d854/gap-product/README.md). With its proposed $5/3$ input and $\log Z/H\to8/55$, we have
$$
\frac{\log(D/Z)}H\longrightarrow\frac{131}{605}-\frac8{55}=\frac{43}{605}.
$$
For the earlier $8/3$ argument considered on its own at $11/112$, the corresponding difference is $59/392-11/112=41/784$. Thus $W<Z<D$ eventually in either calculation. Formula (3) separates every other value of $L$ from the closer of the two original levels by at least the factor $1+D/Z$. The size comparison inherits the respective inputs from PR 104. Formulas (1)–(3) are elementary.

A representation far outside this interval may still exist. The denominator test concerns the specified ratio and the uniqueness comparison fixes $Q,d,e$. These restrictions leave the original representation itself open.

## 5. Which doubled primes persist in a second lift?

For this section assume the original and the second configurations are actual matches with the same $R$. We may change the square classes and the remaining shift. Write the common field generator as $\varepsilon$ as in the [main note](README.md), so $\theta=\varepsilon^r$. Use $B_i,B_j$ for the products of primes at which the upper exponent equals twice the positive lower exponent, as in the [doubling calculation](DOUBLING.md).

For an odd prime dividing one of the two consecutive upper entries, exact doubling is equivalent to $p\nmid WZ$. Indeed
$$
\nu_p(R)=2\nu_p(\Delta)-\nu_p(Y_h).
$$
If the right side is zero, $\nu_p(Y_h)>\nu_p(\Delta)$ and $\nu_p(X_h)=\nu_p(\Delta)$. Conversely exact doubling gives the same two valuations.

Fix an odd $p\nmid WZ$. It is unramified in the field since $D=\operatorname{sf}(WZ)$. Let $\rho_p$ be the multiplicative order of $\varepsilon^2$ in the residue field at any prime $\mathfrak p$ above $p$. The order is independent of the choice by conjugation. Then at each matching index $r$,
$$
p\mid B_iB_j\ \Longleftrightarrow\ \rho_p\mid r .
$$
Indeed $4\theta Y_i=(\theta-1)^2$ and $4\theta Y_j=(\theta+1)^2$, so the two positions correspond to the residues $+1,-1$. Thus an odd prime outside $WZ$ belongs to both products at two indices $r,r'$ exactly when $\rho_p\mid\gcd(r,r')$.

In the divisible case let $h$ denote the selected position. Normalize $\nu_{\mathfrak p}(p)=1$. Then
$$
\nu_p(X_h)=\tfrac12\nu_p(Y_h)
=\nu_{\mathfrak p}(\varepsilon^{2\rho_p}-1)+\nu_p(r/\rho_p).
$$
Exactly one of $\theta\pm1$ has positive valuation. The formula follows by binomial lifting in the unramified local field, since the initial valuation is at least one, greater than $1/(p-1)$. In particular when $r'=ar$ every odd prime of the first product persists with lower exponent increased by $\nu_p(a)$ and upper exponent twice that new value. The sign becomes the $a$th power of the old sign. An even $a$ sends both signs to the smaller position.

This last conclusion applies to every further match at the same ratio if the first index is one. It gives a necessary condition on a second match even at primes outside the common numerator used in the main comparison.
