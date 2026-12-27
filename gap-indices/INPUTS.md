# The four selected primes and the two real comparisons

This supplies the short derivation requested in [review a67x9t](https://erdosproblemaday.com/submission/a67x9t). It concerns the inputs to PR 117 and is independent of the Subspace Theorem and of the logarithm estimates.

Let $M>N\ge3$, $X_h=N+h$, $Y_h=M+h$, with identical prime supports at corresponding shifts $h=-1,0,1$. Take consecutive $i<j$ and remaining endpoint $k$. Set $g_h=\gcd(X_h,Y_h)$, $F_h=Y_h/\gcd(Y_h,X_h^2)$ and $Z=F_iF_j\le M^{1/100}$. Write $g=g_k$, $n=X_k=ga^2$, $m=Y_k=gb^2$, $\gcd(a,b)=1$. Assume exactly eight distinct primes change multiplicity.

## 1. Four disjoint powers

Put $\Delta=m-n$, $t_h=h-k$, $d=\Delta/(g_i g_j)$, $c_h=g_h/\gcd(g_h,Y_h/g_h)$ and $W=d^2c_ic_j$. The adjacent gcds are coprime divisors of $\Delta$, and their product has gcd at most two with $g$. Thus $d$ is integral and $g\mid2d$. At a prime with exponents $r,w$ in $X_h,Y_h$ the valuations of $F_h,c_h$ are $(w-2r)_+,(2\min(r,w)-w)_+$. Hence
$$
c_hY_h=F_h g_h^2,\quad W/Z=\Delta^2/(Y_iY_j)<1,\quad
g\le2\sqrt Z,\quad g_h\le\sqrt{2MZ}\ (h=i,j).
$$
Since $1/Z\le1-W/Z\le 2(N+1)/(M+1)$, all $X_h\ge M/(4Z)$. We have $Z\ge2$ and $M\ge2^{100}$.

Consider $A_1=X_i/g_i,A_2=X_j/g_j,A_3=n/g,A_4=m/g$. Only 2 can overlap, between a fall at the pair's endpoint $h$ and a rise at $k$. Two falls at even endpoints would force both lower entries divisible by four. In an overlap, modulo $B=2^{\min(\nu_2(X_h),\nu_2(m))}$ we have $m\equiv0$, $n\equiv-t_h$, $\Delta^2\equiv4$ and $Y_iY_j\equiv2$. Thus $B\mid4Z-2W$ and $B<4Z$. Remove the smaller power of 2 in the two overlapping $A_s$. Its value is $B/2$. Call the four results $A_s'$.

All remain greater than one. Indeed before removal the first two are at least $M^{0.485}/(4\sqrt2)$ and the last two at least $M^{0.985}/8$. By matching, the first two radicals divide $c_i,c_j$ respectively and the last two are coprime divisors of $g$. Therefore
$$
\operatorname{rad}(A_1'A_2')\operatorname{rad}(A_3'A_4')^2
\le c_i c_j g^2<4Z .
$$
Four distinct primes give $4Z>2^2 3^2\cdot5\cdot7$, so $M>2^{800}$, $g\ge6$ and $g c_h\ge30$. Reusing the size bounds and dividing by $4Z$ gives $A_1',A_2'>M^{0.46}$ and $A_3',A_4'>M^{0.96}$.

## 2. Why each support is a singleton

For either $u=b+a$ or $b-a$ put $B_0=gu^2$, $U=Y_i/B_0$, $V=Y_j/B_0$, $D_h=\gcd(Y_h,B_0)$. Since $t_jY_i-t_iY_j=m$ and the other sign is $\Delta/(gu)$, squaring $(1+\sqrt{WUV/Z})^2=4(t_jU-t_iV)$ after rearrangement gives
$$
(Z+WUV-4Z(t_jU-t_iV))^2=4WZUV .
$$
Fixing one projective coordinate of logarithmic height $H$ leaves a nonzero binary quadratic with coefficients at most $96Z^2 e^{2H}$ in absolute value. Indeed its two corners are squares of linear forms bounded by $9Ze^H$ and $5Ze^H$ in absolute value before squaring. For a finite nonzero coordinate the square cannot equal a nonzero multiple of the product of the other two homogeneous coordinates identically. At zero or infinity one corner survives. By primitive linear factorization the two root heights sum to at most $2H+K$, $K=\log(96Z^2)$. The two summands of the middle coefficient have nonnegative product since the corners do, so the coefficient maximum bounds the product of the primitive factor norms.

Start with heights $H_0\ge H_1$ and alternately replace the preceding coordinate by the other root, allowing repeated roots and infinity. Then $H_{s+1}\le2H_s-H_{s-1}+K$, giving $11H_0\le6(H_0+H_1)+15K$ by $H_6\ge0$. Since $u\mid d g_i g_j$,
$$
D_h\ge\gcd(g_h,u)^2/c_h,\quad D_iD_j\ge u^2/W,\quad
e^{H_0+H_1}\le \max(M+1,B_0)^2gW/B_0\le5gMZ .
$$
For the last step use $\Delta^2/(4m)\le B_0\le4m$, considering $B_0\le M+1$ and $B_0>M+1$ separately. Since $c_h<2Z/(15g)$, substitution gives
$$
\frac{D_h}{8c_h}\ge\frac{M-1}{8c_h e^{H_0}}>
2^{-75/8} M^{2/5+13/1100}>M^{2/5}.
$$
Indeed $(5g\cdot96^{5/2})^{6/11}16/(15g)\le(30\cdot96^{5/2})^{6/11}16/90<2^{37/4}$, and $M/(M-1)<2^{1/8}$.

Assign each rising prime $w>r$ at $i,j$ to the sign of larger valuation, deciding ties toward plus. Omit 2 if it also changes at $k$. For each sign at each shift,
$$
D_h\le8c_h\prod_{\text{retained for this sign}}\min(p^{2r},p^w).
$$
Nonrises contribute through $c_h$. At a rise, $B_0\mid\Delta^2$ and $\nu_p(\Delta)=r$. Each odd prime of $D_h$ divides $u$ since $\gcd(g,Y_h)\mid2$, and the signs have gcd at most two. If 2 rises at $h$ and changes at $k$ then $r=1$, since the endpoint divisible by four switches sides. If 2 rises and is assigned elsewhere, $\nu_2(u)\le1$ and either $\nu_2(g)\le1$ or $r=1$. These account for the factor eight.

The four resulting groups are disjoint, nonempty and disjoint from the four supports in §1. Exactly eight changes force **eight singletons**. Thus $A_s'$ are powers of four distinct primes $P_s$, and the other four have $p^r>M^{1/5}$ and $p^w>M^{2/5}$. Also $p^r<M^{0.306}$ by the other rise and $g_h\le\sqrt{2MZ}$.

## 3. Two nonzero small differences

Put $x=\log M$, $\theta=1-\sqrt{W/Z}>1/(2Z)$ and $V_s=ZX_h^2/Y_h$ for $(s,h)=(1,i),(2,j)$. Then
$$
\boxed{0<|V_1/V_2-1|<e^{-0.9x},\qquad 0<|n/(m\theta)-1|<e^{-0.9x}.}
$$
In fact $V_s=F_{h'}c_h A_s^2$ with $h'$ the other shift, so moving a removed power into the coefficient gives an integer coefficient at most $(4Z)^4$ times a power of $P_s$. Direct expansion gives $V_2-V_1=Z-W>0$. Thus the first absolute difference is at most $Y_j/X_j^2\le32Z^2/M$. For the second, $\sqrt{Y_iY_j}$ is irrational since its factors are consecutive integers greater than one, hence so is $\theta$. Also
$$
|n-\theta m|=\frac{\Delta}{\sqrt{Y_iY_j}}|m-\sqrt{Y_iY_j}|\le2,
$$
so the second difference is at most $8Z/M$. Both upper estimates suffice by $M>2^{800}$. Finally $h(\theta)\le\log 2+\tfrac12\log Z=L/2$ for the absolute logarithmic height and $L=\log(4Z)$.
