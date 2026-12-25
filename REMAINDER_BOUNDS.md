# Remainders at every admissible depth and a strict bound of 84/19

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive starts $x<y$ write $X_i=x+i$, $Y_i=y+i$ for $0\le i\le2$. Assume matching prime supports at corresponding positions. At two distinct positions suppose
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\qquad w=\nu_q(X_i).
$$
Here $a,b>0$ and $p,q$ are primes. Then $v,w>0$ and $p\ne q$ since a common base would require two even endpoints with both upper entries divisible by four. Put $\Lambda=\max(a/v,b/w)$.

**Proposed theorem.** With both bases variable and no extra condition on the third ratio,
$$
 \boxed{\Lambda>84/19>35/8.}
$$
There is an effective height bound for every fixed $\Lambda\le\lambda<182/41$ with $\lambda\ge84/19$. This second assertion gives finiteness only.

We invoke [the previous bound](QUOTIENT_RECURRENCE.md) for $\Lambda\le109/25$ and [the shortfall comparison](VARIABLE_BASES.md) to assume $a/v,b/w\ge4$. Thus at least one of $d=a-4v$, $f=b-4w$ is positive. The new argument controls the sign and normalized size of every admissible remainder in the range $X\ge8R^{1/3}$ defined below. The first remainder bounds $X$ from above. A second integer obtained from the two opposite congruences then lies strictly between zero and one. For smaller $X$ the second integer suffices on its own.

## 1. Parameters and local identities

Take $22/5\le\lambda<182/41$ and suppose $\Lambda\le\lambda$. Set
$$
 \beta=1/\lambda,\quad \alpha=1-4\beta,\quad \gamma=3\alpha-\beta,\quad
 \theta=(2+4\alpha)/3,\quad
 \delta=(1-14\gamma)/3=(182\beta-41)/3>0,\quad \rho=R^{-\delta}.
$$
Suppose for contradiction that
$$
 \min(R,U)^\delta\ge2^m,\qquad
 m=50\text{ for two odd bases},\qquad m=64\text{ otherwise}. \tag{1}
$$
Thus $\rho\le2^{-m}$. The following comparisons are linear in $\beta$ and hold at both endpoints $41/182,5/22$.
$$
\begin{aligned}
 \beta-2\alpha&\ge3\delta/8,& \beta&\ge15\delta/8,&1-\theta&\ge7\delta/4,\\
 1/3-2\gamma&\ge2\delta,& 1-\theta-2\gamma&\ge\delta,&
 16\beta/3-1-2\gamma&\ge\delta,\\
 2\gamma+4(2+2\gamma)/3-3&=-\delta.
\end{aligned}
$$

Normalize by $s=\gcd(X_j,X_i)\in\{1,2\}$, taking $p$ odd if $s=2$. Write
$$
 X=X_j/s=lQ,\quad X-c=X_i/s,\quad c=(j-i)/s,\quad h=|c|,\quad
 Q=p^v,\quad W=q^{\nu_q(X-c)}.
$$
Coprimality and $(R-1)X=(U-1)(X-c)$ give $R=1+(X-c)H$, $U=1+XH$ with $H$ a positive integer. Put
$$
 E=R/Q^4=p^d,\qquad F=U/W^4=\kappa q^f,\qquad M=EF,
$$
where $\kappa=16$ if $s=q=2$ and $\kappa=1$ otherwise. We have
$$
 Q\ge R^\beta>2^{93},\quad W\ge U^\beta/2,\quad E\le R^\alpha,\quad F\le\kappa U^\alpha.
$$
Thus $E^2\mid Q$, $F^2\mid W$ by (1), since $U^{\beta-2\alpha}>512$ and we compare powers of the same prime. Each of $XH/R,R/(XH),U/R$ lies between $0.999$ and $1.001$ by $X\ge Q$. Consequently $M\le\mu R^{2\alpha}$ with $\mu=1.001$ for two odd bases and $\mu=17$ otherwise.

Recall the identities of [Sections 1–2 of the recurrence note](QUOTIENT_RECURRENCE.md). Put
$$
 J=c^2H-X-c,\quad u=J/Q^2,\quad B=c^2E,\quad T=BQ-ul,\quad V=(Bl-uT)T-cB^2,
$$
$$
 D=X^2-cJ=Q^3T,\qquad P=c^2XDR-JD^2-c^5R^2.
$$
Primes on symbols interchange $(X,c,Q,E,l)$ with $(X-c,-c,W,F,(X-c)/W)$. Thus $J'=J+3c$. We have
$$
 J=X^2H-(X+c)R,\quad QT=l^2-cu,\quad Q(Tl+cB)=l^3+cT.
$$
In particular $u,T$ are integers prime to $p$, and $u',T'$ are integers prime to $q$. Define
$$
 C=Fu^2-E(u')^2,\quad K=F^2V-E^2V',\quad L=(K+cC^2)/M.
$$
The first two are nonzero by reduction at a prime dividing $E$ or $F$. The local congruences give $L\in\mathbb Z$. Set $g=\gcd(M^2,QW/M)$ and
$$
 \mathcal B=\frac{M^2}{g}=\frac{M^3}{\gcd(M^3,QW)}
 =\max(1,E^3/Q)\max(1,F^3/W)\le b_* R^{2\gamma}. \tag{2}
$$
Here $b_*=1.001$ for two odd bases and $8201$ otherwise. The possible loss at $q=2$ is at most $2\cdot16^3=8192$. If $h=2$, both bases are odd.

## 2. Two bounds for the lower entry

Since $cH\equiv1\pmod Q$, we have $H\ge0.49Q$. The exception $cH=1$ would give $X=R$, contrary to its valuation. Direct substitution gives
$$
 C=\frac{Mc}{RU}(HJ^2-6RJ-9cR).
$$
If $H\le16X$, then $|J|\le66X$, so $|C|<2^{14}M/H<1$. Indeed the first constant follows from $2\cdot66^2/0.999+12\cdot66+36<2^{14}$, and $R^{\beta-2\alpha}$ exceeds $2^{14}\mu/0.49$ by (1). Thus $H>16X$, $0.93H<J\le h^2H$ and $HJ^2>6RJ+9hR$. The bracket above is positive and at most $HJ^2$. It follows that
$$
 1\le |C|\le1.01h^5 MR/X^3,\quad X^2<128 R^\theta,\quad H>1000X. \tag{3}
$$
For the last inequality use $X/H<256R^{\theta-1}\le256\rho^{7/4}$.

We also need
$$
 X>0.99Q^{4/3}. \tag{4}
$$
Indeed $0<u<1.001BQ/l$. If $l>32E$, then $hu/Q<0.251$. Since $QT=l^2-cu$ and $T$ is a nonzero integer, $T\ge1$ and $l>0.86\sqrt Q$, which suffices. Otherwise
$$
 |T|\le1024E^2/Q+8.008E<17E.
$$
If $Tl+cB\ne0$, then $l^3\ge Q-34E>0.99^3 Q$. If $Tl+cB=0$, then $l^3+cT=0$, giving $l^4=h^4E$. Since $p\nmid hl$, we get $E=1$ and $l=h$. For $h=2$ this contradicts oddness of $X$. For $h=1$ we have
$$
 U=Q^4+cQ^3+Q^2+cQ+1.
$$
This is odd and all its prime factors divide $s(Q-c)$ by support matching. Thus each divides 5 by reduction modulo $Q-c$. Now $cQ\equiv1\pmod5$ makes the displayed sum congruent to 5 modulo 25 by binomial expansion, impossible for $U>5$.

## 3. Uniform control of the iterated remainders

In this section assume $X\ge8R^{1/3}$. Put $G=PU^2-P'R^2$, so $K=M^2G/(RU)^2$. By [the polynomial estimate in Section 4](SYMMETRIC_GAP.md), applicable by (3) and $X>2^{50}$,
$$
 |K|/M^2<3h^9 R/X^4+8.4h^3 X^2/R. \tag{5}
$$
We have $c^5 K<0$. To see this, remove the term $-8c^3 X^5H^3$ from $G$. For the remaining monomials $aH^iX^jc^r$ the possible indices satisfy
$$
 (i=5,\ j\le1),\quad (i=4,\ j\le2),\quad (i=3,\ j\le4),\quad
 \text{or}\quad (i\le2,\ i+j\le8).
$$
The sum of $|a|2^r$ over the whole polynomial is 50,500, checked by [exact expansion](check_remainders.py). Dividing by the magnitude of the removed term bounds the relative error by
$$
 2^{13}\max(H^2/X^4,1/X,X/H)<1,
$$
since $H^2/X^4\le1.001^2/8^6$ and $X/H<256\rho^{7/4}$.

Define
$$
 S=\frac{C^2}{c^4M^2},\qquad k=-\frac{K}{c^5M^2}.
$$
By (3) and (5),
$$
 0<S\le(1.01\cdot8/8^3)^2<1/100,\qquad
 0<k<\frac{3\cdot16}{8^4R^{1/3}}+8.4\cdot128\rho^{7/4}<1/100.
$$

Start with $Z_0=L$, $A_0=-19c^3$, $B_0=-40c^5$. Use the recurrence
$$
 Z_{n+1}=(Z_n^2+(A_n^2/c)K)/M,\quad
 A_{n+1}=(A_n^2/c)A_0+2A_nB_n,\quad
 B_{n+1}=(A_n^2/c)B_0+B_n^2.
$$
Call $n$ admissible when $E^{n+1}\mid Q$ and $F^{n+1}\mid W$. For such $n$, [the induction in Section 2](QUOTIENT_RECURRENCE.md) gives an integer $Z_n$ with $Z_n-B_nM$ congruent to $A_nC$ modulo $Q/E^{n+1}$ and to $-A_nC$ modulo $W/F^{n+1}$. On squaring, we obtain
$$
 Y_n=Z_n^2-A_n^2 C^2-2B_n MZ_n,\qquad
 \gcd(M^2,QW/M^{n+1})\mid Y_n. \tag{6}
$$
Here $Y_n$ denotes a remainder, separate from the original entries $y+i$. This formula still applies at the last admissible depth.

**Claim.** At every admissible depth,
$$
 \boxed{0.64S<\frac{-Y_n}{A_n^2 c^4M^2}\le S+\frac5{14}k.} \tag{7}
$$
In particular all these remainders are strictly negative.

**Proof.** Set $t_n=B_n/(A_nc^2)$ and $z_n=Z_n/(A_nc^2M)$. The recurrence simplifies to
$$
 t_0=40/19,\quad z_0=(k-S)/19,\quad
 t_{n+1}=\frac{40-t_n^2}{19-2t_n},\quad
 z_{n+1}=\frac{k-z_n^2}{19-2t_n}.
$$
The interval $2\le t_n\le5/2$ is invariant. Indeed $40-t^2-2(19-2t)=2+t(4-t)>0$ there and $(5/2)(19-2t)-(40-t^2)=(t-5/2)^2+5/4>0$. Hence $19-2t_n\ge14$ and $A_{n+1}=A_n^2c^2(-19+2t_n)\ne0$.

Also $-S/14\le z_n\le k/14$ initially and inductively. The upper bound follows immediately. For the lower bound use $z_n^2\le(S+k)/19600$, whence $k-z_n^2\ge-S/19600$. Now
$$
 -Y_n/(A_n^2c^4M^2)=S+2t_nz_n-z_n^2.
$$
For $z_n\ge0$ this is at least $S$, and otherwise it is at least $(1-5/14-0.01/196)S>0.64S$. The upper bound follows from $2t_n\le5$. This proves (7).

The estimate is uniform after normalization. The factor $A_n^2$ grows and the divisor in (6) may shrink. We do not assume that each raw remainder is smaller than its divisor.

## 4. Using the first remainder

At depth zero, $Y_0=L^2+80c^5K-281c^6C^2$. By (6) and (7),
$$
 e g\le |Y_0|\le361h^6C^2+129h^5|K|,\qquad
 e=\begin{cases}4&h=2,\\1&h=1.\end{cases}
$$
For the extra factor when $h=2$, all of $Q,W,E,F,M$ are odd. Thus $u'-u\equiv3c\pmod4$ and $C$ is even. Both $T,T'$ are odd, so $V\equiv-u$ and $V'\equiv-u'$ modulo 4. Hence $K\equiv2\pmod4$, $L$ is even and $4\mid Y_0$. Since $g$ is odd this gives $4g\mid Y_0$.

By (2), (3), (5) and $X\ge8R^{1/3}$,
$$
 \frac{129h^5 |K|}{g}
 <129h^5 b_*\left(\frac{3h^9}{8^4}\rho^2+8.4h^3\cdot128\rho\right)<0.01.
$$
Consequently $0.99 e g<361 h^6 C^2$. Using (3) again yields the stronger bound
$$
 X^6<380 h^{16}(b_*/e)R^{2+2\gamma}<2^{23}R^{2+2\gamma}. \tag{8}
$$

## 5. An integer from the opposite positions

We now include both ranges of $X$. Since $X\equiv c$ and $J'\equiv0$ modulo $W$, we have $D\equiv4c^2$ and $R\equiv1$ modulo $W$. Likewise $D'\equiv4c^2$ and $U\equiv1$ modulo $Q$. Set
$$
 b_0=256h^8,\qquad
 a_1=D^4/R^3=T^4/E^3,\quad a_2=(D')^4/U^3=(T')^4/F^3.
$$
Both $a_i$ are positive. As $E$ is a unit modulo $W$ and $F$ a unit modulo $Q$, we obtain two integers
$$
 m_1=(b_0 E^3-T^4)/W,\qquad m_2=(b_0 F^3-(T')^4)/Q.
$$
Multiplying the two and using (2) gives the integer
$$
 I=b_0^2\mathcal B-\frac{QW}{\gcd(M^3,QW)}m_1m_2
   =\mathcal B\big[b_0(a_1+a_2)-a_1a_2\big]. \tag{9}
$$
It suffices to show $\mathcal B b_0(a_1+a_2)<1$. Indeed then each $a_i<b_0$ and (9) gives $0<I<1$.

By expansion $D=X^2+cX+c^2-c^3H$ and $D'=X^2-3cX+3c^2+c^3H$. Both absolute values are at most $1.001(X^2+h^3R/X)$.

* If $X\ge8R^{1/3}$, both are at most $1.02 X^2$, so $a_1+a_2\le2.2 X^8/R^3$. By (8) and $2\gamma+4(2+2\gamma)/3-3=-\delta$,
$$
 \mathcal B b_0(a_1+a_2)<256h^8 b_*\cdot2.2\cdot2^{31}\rho<0.276.
$$

* If $X<8R^{1/3}$, use $(r+t)^4\le8(r^4+t^4)$ for $r,t\ge0$ and (4). Then
$$
 a_1+a_2\le17(8^8R^{-1/3}+1.05h^{12}R^{1-16\beta/3}),
$$
$$
 \mathcal B b_0(a_1+a_2)\le256h^8 b_*\cdot17(8^8\rho^2+1.05h^{12}\rho)<0.001.
$$

Both contradict integrality, proving that (1) is impossible. The [rational checks](check_remainders.py) cover all three combinations of $h,b_*,m$. The exponent $\delta$ tends to zero at $182/41$, so the argument gives no cutoff at that endpoint.

## 6. Finite ranges and verification

In the original coordinates we may reorder the positions freely. We have
$$
 (U-R)X_i=(j-i)(R-1),\qquad (U-R)X_j=(j-i)(U-1).
$$
Thus the ratios differ and the larger is below three times the smaller. In particular $\min(R,U)<2^{64/\delta}$ gives $y+2<36\cdot2^{128/\delta}$ since $X_j\le2(U-1)$. This proves the claimed effective finiteness. For a strict exclusion we use two choices of $\lambda$.

| Range of $\Lambda$ | $\lambda$ | $\delta$ | Both ratios below, odd bases | Minimum first degree, odd bases |
| --- | ---: | ---: | ---: | ---: |
| $(109/25,22/5]$ | $22/5$ | $4/33$ | $2^{415}$ | 22 |
| $(22/5,84/19]$ | $84/19$ | $1/18$ | $2^{902}$ | 53 |

Indeed the smaller ratio is below $2^{413}$ or $2^{900}$ respectively for odd bases. If one base is 2, put it first and use $2^{1154}$ for both ratios throughout, since $64\cdot18=1152$.

For odd bases take a first ratio with normalized exponent above the lower endpoint. In the first range $9v/25<d\le2v/5$ forces $d\ge2$, $v\ge5$, $a\ge22$. In the second $2v/5<d\le8v/19$ admits no integer $v$ for $d=1,2,3,4$, hence $d\ge5$, $v\ge12$, $a\ge53$. The two odd prime limits are $p<2^{19}$ and $p<2^{18}$ respectively.

Given $Q_0\mid X_j$, every pair satisfies
$$
 |U-R|\le2(R-1)/\max(1,Q_0-2),\quad |U-R|\mid2(R-1),\quad |U-R|\mid2(U-1).
$$

**[GMP search](remainder_gap.cpp).** Use all first degrees from the indicated minima up to the ratio cutoffs, starting at 4 for base 2. Use $Q_0=p^{\lceil5a/22\rceil}$ in the first odd range and $Q_0=p^{\lceil19a/84\rceil}$ elsewhere. For positive second excess, $1\le f\le8w/19$ implies $w\ge3$ and $b\ge13$. Test every integer power of degree at least 13 in the allowed interval using exact roots. For zero second excess write $U=t^4$ with $t=q^w\mid X_i$. Then
$$
 |t-R^{1/4}|\le t|1-R/U|<2t/X_j\le6
$$
since $t\le X_i\le X_j+2$. Thus the search includes the seven or fewer integers on each side of the real fourth root within distance six, using the floor plus or minus six. Test divisibility of $2(R-1)$.

**[Python audit](audit_remainder.py).** Enumerate $(v,d)$ directly for odd bases with $Q_0=p^v$, and use the GMP valuation bound for base 2. Use the wider radius $4R/Q_0$ when $Q_0\ge4$ and $2R$ otherwise. For zero second excess the floor fourth root of the lower interval endpoint bounds $X_i$ from below, so we may narrow the radius using the first original identity. For positive excess tabulate all integer powers of degrees at least 22, 53 or 64 in the first odd, second odd or base 2 ranges respectively. Check the smaller degrees $4w+f$ with $1\le f\le8w/19$ by integer binary search. Test divisibility of $2(U-1)$.

| Program | First rows | Candidate tests | Exact divisions |
| --- | ---: | ---: | ---: |
| [GMP, combined](remainder_gap.log) | 202,264 | 2,591,973 | 0 |
| [Python, base 2](audit_remainder.log) | 1,150 | 870 | 0 |
| [Python, first odd range](audit_remainder.log) | 40,719 | 40,473 | 0 |
| [Python, second odd range](audit_remainder.log) | 13,906 | 13,516 | 0 |

Counts include repeated representations. The divisibility tests are equivalent. The enumerations differ and share the same analytic reduction. No pair survived. Together with the previous exclusion through $109/25$, this proves the proposed bound through $84/19$ inclusive.

## Reproduction and scope

Use GNU C++17 with GMP, Python 3 and SymPy. Keep assertions enabled. These commands reproduce the new checks. Earlier results have their own checks in the linked notes.

~~~sh
python3 check_remainders.py
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all remainder_gap.cpp -lgmpxx -lgmp -o /tmp/remainder_gap
/tmp/remainder_gap > /tmp/remainder_gap.log && diff -u remainder_gap.log /tmp/remainder_gap.log
python3 audit_remainder.py > /tmp/audit_remainder.log && diff -u audit_remainder.log /tmp/audit_remainder.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks. Independent mathematical review is pending. The general two-power case and Erdős #850 remain open in this work.
