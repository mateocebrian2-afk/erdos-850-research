# Hand checks for the earlier public reviews

This is a clarification of the earlier submissions. The new results in this directory are separate. All independence assertions below concern formal functions before specialization. Common nonzero scaling factors can be divided out. Use an algebraically closed constant field $K$ of characteristic zero and independent indeterminates $n,m$.

## 1. One proof for 792 and 888

This addresses [a67x9t](https://erdosproblemaday.com/submission/a67x9t), [g3c2n6](https://erdosproblemaday.com/submission/g3c2n6) and [zji5z8](https://erdosproblemaday.com/submission/zji5z8). The two lists are in [PR 117, FORMS §1](../gap-nine/FORMS.md) and [PR 119, FIELDS §1](../gap-indices/FIELDS.md).

Set $\lambda=m-n$, $C=(m+t_i)(m+t_j)/\lambda^2$ with $|t_i-t_j|=1$. Then $m,\lambda$ are independent, and $C$ is nonconstant in $m$ over $K(\lambda)$, so $C,\lambda$ are independent. In
$$
m^2+(t_i+t_j)m+t_i t_j-C\lambda^2=0
$$
the discriminant $1+4C\lambda^2$ has a simple zero as a function of $C$ over $K(\lambda)$. Thus it is nonsquare, and $1,m$ form a basis of $K(n,m)$ over $K(C,\lambda)$.

Now take $R^2=nm$ for the 792 coordinates, or $R^2=(v+s)(v+t)/D$ with $s\ne t$, $v=n$ or $m$ and $D$ a nonzero constant for the 888. In the first case the divisor $n=0$ has order one in the radicand. In the second the divisor $v=-s$ does. So the next extension also has degree two.

Consequently $1,m,R,mR$ are independent over $K(C,\lambda)$. Any proposed relation splits into four zero polynomials in $C,\lambda$, and their individual coefficients vanish by independence of $C,\lambda$. For $m^bR^j$ with $(b,j)=(0,0),(1,0),(0,1),(1,1)$ the allowed numbers of powers of $\lambda$ are $7,6,6,5$. Thus the counts are $33(7+6+6+5)=792$ and $37(7+6+6+5)=888$.

## 2. The 156 coordinates

In [PR 120, NEIGHBORS §3](../gap-classes/NEIGHBORS.md), write $E=cJ^d-\sigma=X_h$ with fixed $c\ne0$, $d\ge2$ and $\delta=h'-h=\pm1$. The last coordinate in the base field is again $\lambda=m-n$. Since $E,\lambda$ are independent, so are $J,\lambda$. From
$$
C=(E+\lambda)(E+\lambda+\delta)/\lambda^2
$$
we see that $C$ is nonconstant in $\lambda$ over $K(J)$, hence $C,J$ are independent. The equation and its discriminant are
$$
(C-1)\lambda^2-(2E+\delta)\lambda-E(E+\delta)=0,\qquad
1+4CE(E+\delta).
$$
Again the discriminant has a simple zero in $C$ over $K(J)$, so $1,\lambda$ are independent over $K(C,J)$. Grouping a relation into the two powers of $\lambda$ finishes the proof. There are $13(7+5)=156$ coordinates.

In all three arguments a nonzero relation after evaluation therefore gives a nonzero formal function. Taking its field norm down to $K(n,m)$ and clearing denominators produces a nonzero polynomial. The common scaling can be removed at the evaluated points, and the original rational denominators are nonzero there. This is the step needed before the fixed-curve lemma.

## 3. From projective heights back to the individual gcds

For [PR 119, INPUTS §2](../gap-indices/INPUTS.md), use $g=g_k$, $u=b+a$ or $b-a$, $B_0=gu^2$ and $D_h=\gcd(Y_h,B_0)$. The **original** point at position $h$ has primitive coordinates $[Y_h/D_h:B_0/D_h]$. Its logarithmic height $H(h)$ satisfies the exact equality
$$
\exp H(h)=\max(Y_h,B_0)/D_h.
$$
Write $H_0=\max(H(i),H(j))$ and $H_1=\min(H(i),H(j))$. It follows at once that $D_h\ge(M-1)e^{-H_0}$ separately for each $h$, with no requirement that either original coordinate be the larger one. Only the bound on $H_0$ uses the subsequent root replacements.

For completeness let $d=(m-n)/(g_i g_j)$ and $W=d^2c_i c_j$. For $G_h=\gcd(g_h,u)$ we have $G_iG_j\ge u/d$ by $u\mid d g_i g_j$ and coprimality. Also $G_h^2$ divides both $B_0$ and $c_h Y_h$, hence $G_h^2\mid c_h D_h$. This yields $D_iD_j\ge u^2/W$. Multiplying the two exact height formulas gives
$$
e^{H_0+H_1}\le\max(M+1,B_0)^2gW/B_0\le5gMZ.
$$
For $B_0\ge M+1$ use $B_0\le4m$, $W<Z$. Otherwise use $B_0\ge(m-n)^2/(4m)=W Y_iY_j/(4m Z)$ and $4(M+1)^3/(M-1)^2<5M$ for the stated heights. Insert this in the recurrence bound $11H_0\le6(H_0+H_1)+15\log(96Z^2)$, then apply the individual gcd inequality above.

## 4. A short route for a second reading of the exact-doubling result

For [57zd4j](https://erdosproblemaday.com/submission/57zd4j) the claim at every height is [PR 121, README §1, (1)](../gap-doubling/README.md). Its proof needs the arithmetic inputs through §2 there, the opposite-sign assignment just clarified, and the exclusion of $m/2$ square for $k=1$ in [PR 115, ENTRIES §3](../gap-escape/ENTRIES.md). The contradiction is in PR 121 §3, inequalities (2) and (3). No asymptotic classification, superelliptic bound or Subspace Theorem enters that implication.
