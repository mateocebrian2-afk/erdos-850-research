# A fourth-power obstruction at each of two divisible positions

24 December 2026 · Erdős #850 · Proposed result for review

For positive integers $x<y$ put $X_i=x+i$, $Y_i=y+i$ and $R_i=Y_i/X_i$ for $0\le i\le2$. Assume the prime sets of $X_i$ and $Y_i$ coincide for each $i$. Suppose **two distinct positions** $i,j$ have integer ratios. There is no divisibility assumption at the third position.

**Claim.** At each of the two positions, some prime has more than quadrupled its exponent. More precisely, with $R=R_j$ and
$$
 M=\frac{Y_j}{\gcd(Y_j,X_j^4)}=\frac{R}{\gcd(R,X_j^3)},
$$
we have
$$
 \boxed{M>1,\qquad R\le144^3 M^7.}
$$
In particular, $Y_j\nmid X_j^4$. Exchange $i,j$ for the other position. This complements [the higher-degree bounds](INTERPOLATION.md), which use a common denominator over three positions.

For a **prime-power ratio** $R=p^a$, write $v=\nu_p(X_j)\ge1$. Then
$$
 \boxed{3a\ge11v.}
$$
Thus even for arbitrary bases, two prime-power ratios must both have exponents at least 4. For example, $v=2$ forces $a\ge8$, and $v=3$ forces $a\ge11$. This is independent of the base cutoffs in [PR 39](TWO_PURE_RATIOS.md). It does not exclude arbitrary exponents.

The proof uses elementary arithmetic and two short finite checks. It uses no earlier height calculation, abc or logarithmic forms.

**Correction (25 December 2026).** The first version omitted $e$ in the definition of $n$ on the left of (2) and in one restatement of $mK$ in Section 6. Equations (3) and (5), both implementations of the signed search, and the reported counts already use the correct orientation. For example $X_j=252$, $Y_j=32256$, $i=j+2$ give $e=-1$, $Q=4$, $M=2$, $m=63$, $K=1$, $n=-31$ and $mK=32+31$.

[QUARTER_CHANGE.md](QUARTER_CHANGE.md) and [STRICT_CHANGE.md](STRICT_CHANGE.md) improve the prime-power bound to $4a>15v$ using only Sections 1–4 below.

## 1. Choosing a divisor of the lower entry

Let $F=R/M=\gcd(R,X_j^3)$. Every prime of $R$ divides $X_j$, so $F>1$. Set
$$
 Q=\prod_{p\mid F}p^{\lceil\nu_p(F)/3\rceil},\qquad
 d=Q^3/F,\qquad s=\prod_{\nu_p(F)=1}p .
$$
Then $Q\mid X_j$, $Q\mid F$, $d\mid Q^2$, $s^2\mid d$ and $R=M Q^3/d$. Also $sF/Q^2$ is integral: for $b\ge2$ we have $2\lceil b/3\rceil\le b$. The factor $s$ handles primes occurring only once.

Write $j-i=e h$ with $e=\pm1$, $h=1,2$, and $X_j=mQ$. Put $U=R_i$, $B=|U-R|$. The ratios strictly decrease with the offset. Thus
$$
 U=R+eB,\quad (mQ-eh)B=h(R-1),\quad
 X_i(U-1)=X_j(R-1). \tag{1}
$$
The last identity gives $Q\mid h(U-1)$ because $X_i=mQ-eh$. Since $Q\mid R$, there is an integer $K\ge0$ with $B=KQ/h+e$. This scaling also works for even $Q$ at gap two.

Expanding (1) gives $mKQ+eh(m-K)=h^2R/Q$. With the sign chosen so that $n>0$ means $K>m$, this reads
$$
 n=e(mK-h^2MQ/d)=\frac{h(K-m)}{Q}. \tag{2}
$$
Both $dn$ and $sn$ are integers. In general $n$ need not be integral.

## 2. Three exceptional identities

These arguments use support equality. Let $k$ be the remaining index and $u=k-j$.

**$K=0$.** We need $e=1$, $B=1$, so $X_j=hR$, $Y_j=hR^2$, $X_i=h(R-1)$ and $U=R+1$. Every prime of $R+1$ divides $h(R-1)$ and hence is 2. Thus $R$ is odd. The gcd of $hR+u$ and $hR^2+u$ divides $u(h+u)$, by multiplying the second by $h$ and reducing modulo the first. For $(h,u)=(1,1),(1,-2),(2,-1)$ this gives $2,2,-1$. The last case is impossible. In the second the lower entry is odd, so both entries would have to be 1. In the first, $R^2+1>2$ has valuation 1 at 2 and cannot be a power of 2.

**$n=0$.** Here $K=m$, $R=W^2$ with $W=mQ/h$ an integer (its square is integral). Then $X_i=h(W-e)$ and $U=W^2+eW+1$. This odd number has all primes dividing 3 by reduction modulo $W-e$. If $3\mid U$ then $eW\equiv1\pmod3$, giving $U\equiv3\pmod9$. Thus $U=3$, $W=2$, $e=-1$. For $h=1$ the two positions are $2,3$ going to $8,9$. The other position is either $1$ going to $7$ or $4$ going to $10$. For $h=2$ the middle goes from $5$ to $17$. All fail.

**A vanishing coefficient.** Now take $K>0$, $n\ne0$, $N=|n|$, $l=\min(m,K)$. The larger of $m,K$ is $l+NQ/h$. Substituting in (2) gives
$$
 Q(ldN-h^3 M)=hd(e n-l^2). \tag{3}
$$
If the coefficient on the left vanishes, $e n=l^2$, $d l^3=h^3 M$ and $R=W^3$ for the integer $W=lQ/h\ge2$.

* For $e=1$, $n>0$, $m=l$. Then $X_i=h(W-1)$ and $U=(W+1)(W^2+1)$. Every prime of $W^2+1$ must divide $h(W-1)$ and hence is 2. This fails for even $W$ by parity and for odd $W$ by reduction modulo 4.
* For $e=-1$, $n<0$, $K=l$. Then $B=W-1$, $X_i=h(W^2+W+1)$, $X_j=hW(W+1)$. Write $z=X_k=hW(W+1)+u$. Every odd prime of $z$ divides both $U-1$ and $R-1$, since it divides $y-x$ and neither $X_i$ nor $X_j$. It therefore divides $B$ and $2h+u$. The possibilities $(h,u)=(1,-1),(1,2),(2,1)$ give $2h+u=1,4,5$. In the first case $z>1$ is odd, impossible. In the other two, $z$ and $Y_k$ must both be powers of 2 or both powers of 5, respectively. Thus $z\mid Y_k=R(z-u)+u$. For $(1,2)$ this forces $z\mid 2(W^3-1)$, which reduces to $z\mid2(1-W)$ using $W^2+W+2\equiv0\pmod z$. For $(2,1)$ it forces $z\mid W^3-1$, hence $z\mid W-1$ using $2W^3\equiv W+1\pmod z$. Both are impossible by size.

## 3. Bounding the divisor

Assume $Q>18M$, since otherwise $Q\le144M^2$ already. By (3),
$$
 ldN\le8M+2dN/Q,\qquad ldN\le\frac{8M}{1-2/Q}<8M+1.
$$
The strict inequality follows from $Q>18M\ge16M+2$. As $dN$ is an integer, $ldN\le8M$. Also $N\ge1/s$ and $s^2\le d$, so $d l^2\le64 M^2$. The nonzero coefficient in (3) is an integer. Consequently
$$
 Q\le2(dN+d l^2)\le144 M^2,\qquad R=M Q^3/d\le144^3 M^7. \tag{4}
$$
This bound holds before any finite search.

## 4. Excluding $M=1$

By (4) it suffices to take $2\le Q\le144$, $d\mid Q^2$, $R=Q^3/d$. We allow redundant descriptions. By (1), $X_i$ divides $h(R-1)$. For every ordered pair $i,j$, each such divisor determines $x=X_i-i$ and $y=R(x+j)-j$. Keep $x\ge1$ and $Q\mid x+j$. These conditions imply support equality at $j$ because $R$ has the prime set of $Q$. At $i$ we already have divisibility by (1).

| Check | Parameter pairs | Integral placements | Supports at both | All three |
|---|---:|---:|---:|---:|
| [Divisors and gcd stripping](cubic_change.py) | 1939 | 8209 | 32 | 0 |
| [Multiples and trial division](audit_cubic_change.py) | 1939 | 8209 | 32 | 0 |

Counts include multiplicity. For the second check scan multiples $X_j$ of $Q$ up to $h(R-1)+j-i$, test divisibility directly, then compare prime sets by trial division. Run both with Python 3.8 or later, without external packages.

~~~sh
python3 cubic_change.py
python3 audit_cubic_change.py
~~~

This proves the proposed exclusion subject to checking the argument and the small computation.

## 5. A sharper estimate for a pure prime power

Now $R=p^a$ and $M>1$ give $a=3v+b$, $b\ge1$, $Q=p^v$, $M=p^b$, $d=1$. Suppose $Q>512M^{3/2}$. Then $n$ is integral, $lN\le8M$ and
$$
 t=h^3 M-lN,\qquad Qt=h(l^2-e n),\qquad
 QtN^2=h\big((h^3 M-t)^2-e n^3\big). \tag{5}
$$
Here $t\ne0$ by Section 2. If $t<0$ then $Q\le hN\le16M$, impossible. Thus $t\ge1$, $l^2\ge Q/2-N>Q/3$ and
$$
 N\le 8\sqrt3 M/\sqrt Q<14M/\sqrt Q,\qquad 0<t\le144M^2/Q.
$$
Since $M\mid Q$, (5) gives $M\mid h(t^2-e n^3)$. But
$$
 h(t^2+N^3)<2\left((144/512)^2 M+14^3 M^{3/4}/512^{3/2}\right)<M.
$$
Therefore $t^2=e n^3$ and
$$
 QtN^2=h^4 M(h^3 M-2t). \tag{6}
$$
Since $m=X_j/p^v$ is a unit at $p$ and $Q/h$ has positive $p$-adic valuation, (2) shows $K$ is also a unit. Thus $l,n,t$ are all units at $p$ by (2) and (5). For odd $p$, (6) gives $v=b$. For $p=2$, $h=2$ gives $v=b+5$, and $h=1$, $b\ge2$ gives $v=b+1$. When $p=2,h=1,b=1$, the last factor in (6) is nonpositive. In all cases $Q\le32M$ or there is a contradiction. This proves $Q\le512M^{3/2}$. Squaring and substituting $M=p^{a-3v}$ gives the preliminary estimate $p^{11v-3a}\le2^{18}$.

## 6. Removing the constant

**Stronger claim.** In fact $3a\ge11v$ for every prime $p$. Suppose instead
$$
 r=11v-3a=2v-3b>0,\qquad Q^2=p^r M^3.
$$
Section 5 gives $p^r\le2^{18}$. We first bound $M$.

Whenever $Q>32M$, all the estimates in (5) up through $N\le8\sqrt3 M/\sqrt Q$ and $0<t\le144M^2/Q$ still hold: $N\le8M$, negative $t$ is impossible, and $l^2\ge Q/2-N>Q/4$. This first gives $N\le16M/\sqrt Q<Q/6$ since $Q>32M\ge64$, hence $l^2>Q/3$ as needed. Define the integer
$$
 w=h(t^2-e n^3)/M,\qquad
 (Q/M)tN^2=h^7M-2h^4t+w. \tag{7}
$$
It is nonzero, since otherwise (6) and its valuation argument give $Q\le32M$.

If $4N^3<M$, then $t^2\ge M/h-N^3>M/4$. Also
$$
 tN^2= h((lN)^2-e n^3)/Q\le 2(64M^2+M/4)/Q<129\sqrt M.
$$
Hence $N^2<258$ and $N\le16$.

Suppose $M>2^{68}$. Then $Q>M^{3/2}>32M$ and $4N^3\le4\cdot14^3 M^{3/4}<M$. Thus $N\le16$, $t\le144\sqrt M$, $|w|\le41473$. Put $L=p^{\lceil b/2\rceil}$. Since $L$ divides both $M$ and $Q/M$, (7) gives
$$
 w\equiv 2h^4t\pmod L,\qquad w^2\equiv4h^8 e n^3\pmod L.
$$
The second congruence uses $h t^2=h e n^3+Mw$, so no division by 2 is needed. The absolute difference is at most $41473^2+4\cdot2^8\cdot16^3<2^{34}<L$. Therefore
$$
 w^2=4h^8 e n^3,\qquad
 (w-2h^4t)(w+2h^4t)=-4h^7 M w. \tag{8}
$$
For odd $p$, $w+2h^4t$ is a unit by the first congruence and the unit properties of Section 5. For $p=2$, $w+2h^4t\equiv4h^4t\pmod L$, so its valuation is $2+4\nu_2(h)$. In both cases (8) implies $M\mid w-2h^4t$. Now (7) forces $M\mid Q/M$ because $t,N$ are units. Thus $Q\ge M^2$, contradicting $Q\le512 M^{3/2}$.

**Last finite check.** Enumerate $M=p^b\le2^{68}$ and $1\le r\le18$ with $p^r\le2^{18}$, $v=(3b+r)/2$ integral and $Q=p^v\le144 M^2$. For both gaps, $Q\ge4$ and
$$
 N\le h^3M Q/(Q-h)\le16M
$$
by $NQ/h=|K-m|\le mK=h^2M Q+e n$. Above $32M$ use the sharper bounds just proved. For each positive $N$ with $NQ/h$ integral and each sign $c=e\,\mathrm{sgn}(n)$, solve
$$
 l(l+NQ/h)=h^2 M Q+cN.
$$
Both choices of $e$ are tested. The sign of $n$ determines which factor is $m$, and we require $p\nmid m$. Use $X_j=mQ$, $Y_j=X_j M Q^3$, then test integrality and support equality at $i$ and support equality at all possible third positions.

| Check | Parameters | Positive roots | Two supports | All three |
|---|---:|---:|---:|---:|
| [Discriminant](pure_change.py) | 49234 | 39 | 1 | 0 |
| [Integer iteration](audit_pure_change.py) | 49234 | 39 | 1 | 0 |

The second program scans $v\le111$ since $Q^2\le2^{222}$, then the possible $M$ in descending order. For $l(l+g)=A$, it starts at $\min(\lfloor A/g\rfloor,\lfloor\sqrt A\rfloor)$ and while above the positive root replaces $l$ by $\lfloor(l^2+A)/(2l+g)\rfloor$. For an integral root $z$ this never crosses below $z$, since before rounding the difference from $z$ is $(l-z)^2/(2l+g)$.

The only pair passing the two positions takes $(252,254)$ to $(32256,32258)$, with ratios 128 and 127. But $11\mid253$ and $11\nmid32257$. This completes the proposed refinement. Run both scripts from the same directory as the first two.

~~~sh
python3 pure_change.py
python3 audit_pure_change.py
~~~

The argument and all four implementations were developed with OpenAI ChatGPT (Codex, GPT-6). The programs in each pair share the mathematical reduction. Independent mathematical review is pending. No claim of priority or resolution of the general problem is made.
