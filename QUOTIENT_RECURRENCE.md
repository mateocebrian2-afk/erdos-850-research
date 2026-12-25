# Iterating the two-prime quotient and a strict bound of 109/25

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive starts $x<y$ put $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Assume matching prime supports at the three positions. At distinct positions suppose
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\quad w=\nu_q(X_i).
$$
Both valuations are positive. The primes are distinct since a shared prime would have to be 2 at even endpoints, with both upper entries divisible by 4. We impose no additional condition on the third ratio.

**Proposed results.** With both bases variable,
$$
 \boxed{\max(a/v,b/w)>109/25=4.36.}
$$
For each fixed $109/25\le\lambda<35/8$, there is also an explicit height bound when the maximum is at most $\lambda$. This last assertion is finiteness only. No abc inequality is used.

Section 2 gives a recurrence and proves its divisibility invariant by induction. Its first step already supplies the new exclusion. Each further division needs sufficient powers in two specified moduli. There is no claim of indefinite improvement. The proof uses [the earlier bound of 56/13](SIGNED_GAP.md) for the part below the new interval and [the shortfall comparison](VARIABLE_BASES.md) to exclude either normalized exponent below four.

## 1. Notation and local calculation

We need only $4\le a/v,b/w\le\lambda$, with at least one normalized exponent above $56/13$. Write $d=a-4v$, $f=b-4w$. Normalize as in [SYMMETRIC_GAP.md](SYMMETRIC_GAP.md) by $s=\gcd(X_j,X_i)\in\{1,2\}$, arranging that $p$ is odd if $s=2$. Put
$$
 X=X_j/s=lQ,\quad X-c=X_i/s,\quad c=(j-i)/s,\quad h=|c|,\quad
 Q=p^v,\quad W=q^{\nu_q(X-c)}.
$$
Since $X$ and $X-c$ are coprime there is a positive integer $H$ with
$$
 R=1+(X-c)H,\qquad U=1+XH.
$$
Set $E=R/Q^4=p^d$, $F=U/W^4=\kappa q^f$, $M=EF$, where $\kappa=16$ if $s=q=2$ and $\kappa=1$ otherwise. We will apply the local calculation with $E\mid Q$ and $F\mid W$. These conditions are checked for the large ranges in Section 3.

Define
$$
 J=c^2H-X-c,\quad u=J/Q^2,\quad B=c^2E,\quad T=BQ-ul,\quad V=(Bl-uT)T-cB^2.
$$
Primes on symbols interchange $(X,c,Q,E,l)$ with $(X-c,-c,W,F,(X-c)/W)$. Thus $J'=J+3c$. We use the exact identities
$$
 J=X^2H-(X+c)R,\quad QT=l^2-cu,\quad Q(Tl+cB)=l^3+cT.
$$
In particular $u,T$ are integers prime to $p$, since $cH\equiv1\pmod Q$ and $p\nmid l$. Use the corresponding facts at $q$ as well. Define
$$
 C=F u^2-E(u')^2,\qquad K=F^2 V-E^2V'.
$$
Both are nonzero by reduction at a prime dividing $E$ or $F$. For instance if $E>1$, $V\equiv-uT^2\not\equiv0\pmod p$. At least one of $E,F$ exceeds 1.

**Local expansion.** We retain the modulus $Q$ throughout. Since $T\equiv-ul$ and $l^2\equiv cu$,
$$
 V\equiv-cu^4-c^3 E u^2-c^5 E^2\pmod Q.
$$
To evaluate the other position, put
$$
 D=X^2-cJ,\qquad P(X,c)=c^2XD R-JD^2-c^5R^2.
$$
Then $D=Q^3T$ and $V/E^2=P(X,c)/R^2$. Modulo $Q$ we may substitute $X=0$, $H=1/c$. This gives $U\equiv1$, $J'\equiv3c$ and $P(X-c,-c)\equiv-51c^5$. Thus $(u')^2\equiv9c^2F$ and $V'\equiv-51c^5F^2$, using $W^4=U/F$ and coprimality. Substitution of $F u^2\equiv C+9c^2M$ yields
$$
 K+cC^2\equiv-19c^3MC-40c^5M^2\pmod Q. \tag{1}
$$
Interchanging the positions negates $C,K,c$. Since $E\mid Q$, $F\mid W$ and $\gcd(E,F)=1$, we recover the integer $L=(K+cC^2)/M$ and the stronger pair of congruences
$$
 L\equiv-19c^3 C-40c^5M\pmod{Q/E},\qquad
 L\equiv+19c^3 C-40c^5M\pmod{W/F}. \tag{2}
$$

## 2. A recurrence with an explicit depth condition

Initialize $Z_0=L$, $A_0=-19c^3$, $B_0=-40c^5$. Define
$$
 \boxed{Z_{j+1}=\frac{Z_j^2+(A_j^2/c)K}{M}},\qquad
 A_{j+1}=\frac{A_j^2}{c}A_0+2A_jB_j,\qquad
 B_{j+1}=\frac{A_j^2}{c}B_0+B_j^2. \tag{3}
$$
Here $j$ is an iteration index independent of the two position labels. The coefficients are integers since $c\mid A_j$ by induction.

**Claim.** For every $j\ge0$ with $E^{j+1}\mid Q$ and $F^{j+1}\mid W$, $Z_j$ is an integer satisfying
$$
 Z_j\equiv A_j C+B_jM\pmod{Q/E^{j+1}},\qquad
 Z_j\equiv-A_j C+B_jM\pmod{W/F^{j+1}}. \tag{4}
$$
In particular, one can reach any prescribed depth for which these two divisibilities hold.

**Proof.** The base is (2). In either modulus of (4), using the corresponding sign, the numerator in (3) satisfies
$$
 Z_j^2+(A_j^2/c)K
 \equiv M\left((A_j^2/c)L\ \pm 2A_j B_j C+B_j^2M\right)
$$
by $cC^2=ML-K$. If $E^{j+2}\mid Q$ and $F^{j+2}\mid W$, the left side is divisible by both $E$ and $F$, hence by $M$. Division costs a factor $E$ in the first modulus and $F$ in the second, since the opposite factor is a unit. Substitute (2) for $L$ in the reduced moduli to obtain precisely (4) at $j+1$. This proves the claim.

**Remainders at every step.** For $D_j=QW/M^{j+1}$, squaring (4) after subtracting $B_j M$ gives
$$
 (Z_j-B_j M)^2\equiv A_j^2 C^2\pmod{D_j}.
$$
Hence, once $Z_{j+1}$ exists by the claim, the integer
$$
 Y_j=M\left(Z_{j+1}-(A_j^2/c)L-2B_j Z_j\right)
$$
satisfies $Y_j\equiv-B_j^2M^2\pmod{D_j}$. In particular $\gcd(M^2,D_j)\mid Y_j$. This uses the coprimality of the two moduli in (4). For example $A_1=-5339c^8$, $B_1=-12840c^{10}$, so for $E^3\mid Q$ and $F^3\mid W$ the next integer is $Z_2=(Z_1^2+5339^2 c^{15}K)/M$.

**The first step and a smaller remainder.** If $E^2\mid Q,F^2\mid W$, then $Z_1=(L^2+361c^5 K)/M$. To keep the maximum precision, square (2) after moving $40c^5 M$ to the left. The two moduli are coprime. Thus
$$
 (L+40c^5 M)^2-361c^6 C^2\equiv0\pmod{QW/M}.
$$
With $ML=K+cC^2$, set
$$
 Y=M(Z_1-281c^5L)=L^2+80c^5K-281c^6 C^2.
$$
We conclude that
$$
 Y\equiv-1600c^{10}M^2\pmod{QW/M},\qquad
 \boxed{\gcd(M^2,QW/M)\mid Y.} \tag{5}
$$
This last gcd retains part of the divisibility even when $E^3\nmid Q$ or $F^3\nmid W$. Its size is what allows us to pass $13/3$.

## 3. Large ranges and the size of the divisor

We prove a uniform cutoff for $13/3\le\lambda<35/8$. Define
$$
 \alpha=1-4/\lambda,\quad \beta=1/\lambda=(1-\alpha)/4,\quad
 \gamma=3\alpha-\beta,\quad \theta=2(1+2\alpha)/3,\quad
 \delta=9\beta-2-2\gamma=(3-35\alpha)/4.
$$
Here $1/13\le\alpha<3/35$, $\gamma\ge0$ and $\delta>0$. Suppose
$$
 \min(R,U)^\delta\ge25{,}000{,}000,\qquad \epsilon=R^{-\delta}\le 1/25{,}000{,}000. \tag{6}
$$
We will obtain a contradiction. A few useful linear comparisons are
$$
 \beta\ge3\delta,\quad \beta-2\alpha\ge\delta,\quad
 1-\theta\ge3\delta,\quad 1-\theta-2\alpha\ge\delta,
 \quad 6\beta-1-2\gamma\ge5\delta,\quad 1-\theta-2\gamma\ge3\delta.
$$
All follow by evaluating both endpoints of the interval for $\alpha$. The [rational check](check_recurrence.py) includes the remaining comparisons used below.

We have $Q\ge R^\beta\ge\epsilon^{-3}$, $W\ge U^\beta/2$, $E\le R^\alpha$, $F\le\kappa U^\alpha$. Thus $E^2\mid Q$ and $F^2\mid W$, even with $\kappa=16$ since $U^{\beta-2\alpha}\ge25{,}000{,}000>512$. These inequalities imply divisibility because the quantities on each side are powers of the same prime. Since $X\ge Q$, the ratios $XH/R$, $R/(XH)$ and $U/R$ lie between $0.999$ and $1.001$. In particular $M<17R^{2\alpha}$.

Put $g=\gcd(M^2,QW/M)$. Factoring the gcd at the two primes gives
$$
 \frac{M^2}{g}=\max(1,E^3/Q)\max(1,F^3/W)
 \le 1.001\,b_h R^{2\gamma},\quad
 b_1=8192,\quad b_2=1. \tag{7}
$$
Indeed the first factor is at most $R^\gamma$. The second is at most $U^\gamma$ except for $s=q=2$, when the loss is at most $2\cdot16^3=8192$ and $h=1$.

## 4. Uniform estimates on the lower entry

We recheck the size estimates because the old inequality $E^3<Q$ is no longer available. Since $cH\equiv1\pmod Q$, $H\ge0.49Q$. The exception $cH=1$ would force $X=R$, contrary to its valuation. Use
$$
 C=\frac{Mc}{RU}(HJ^2-6RJ-9cR).
$$
If $H\le100X$, then $|J|\le402X$ and $|C|<2^{19}M/H<1$ by (6) and $\beta-2\alpha\ge\delta$. Thus $H>100X$, $0.98H<J\le h^2 H$ and $HJ^2>6RJ+9hR$. Consequently
$$
 1\le |C|\le1.01h^5 MR/X^3,\qquad X^2<128 R^\theta,\qquad H>1000X. \tag{8}
$$

### The small multiplier

We have $0<u<1.001 c^2 E Q/l$. If $l\le32E$, then $|T|\le l^2/Q+hu/Q<17E$. For $9E<l\le32E$, $|Tl+cB|>l/9$ and $Q(Tl+cB)=l^3+cT$ imply $Q<9l^2+34\le9216E^2+34<Q$. It remains to rule out $l\le9E$.

Let $Z=Tl+cB$. If $Z=0$, then $l^3+cT=0$, so $l^4=h^4E$, $E=1$ and $l=h$. For $h=2$ this contradicts oddness of $X$. For $h=1$, $R=Q^4$ and $U=Q^4+cQ^3+Q^2+cQ+1$ is odd. Every prime of $U$ divides $s(Q-c)$, so only 5 is possible. But $cQ\equiv1\pmod5$ makes this sum 5 modulo 25, impossible for $U>5$.

Suppose $Z\ne0$. Then $l^3\ge Q-34E$, whence $l>0.99Q^{1/3}$ and $E>10$. Substituting back gives
$$
 |T|<9E/Q^{1/3},\qquad |Z|\le730 E^3/Q.
$$
Indeed $|T|\le81E^2/Q+8.008E/l$ and $2\beta/3-\alpha\ge\delta$. Multiplying $QZ=l^3+cT$ by $T^3/E^3$ gives
$$
 \frac{QZT^3}{E^3}+c^9=(Z/E-c^3)^3+c^9+cT^4/E^3. \tag{9}
$$
The denominator on the left divides $D_0=\max(1,E^3/Q)$. Since $2\beta-5\alpha\ge\delta$ and $7\beta/3-5\alpha\ge2\delta$,
$$
 D_0 |Z|/E\le730\epsilon,\qquad D_0 E^2/Q^{4/3}\le\epsilon^2.
$$
Write $z=Z/E$, so $0<|z|<0.1$. The cubic difference $(z-c^3)^3+c^9$ has magnitude between $|z|$ and $3\cdot9^2|z|$, by the mean value theorem. The final term in (9) has magnitude at most $2\cdot9^4 E/Q^{4/3}<1/E\le|z|$. Thus the left side is nonzero, but after multiplication by $D_0$ its magnitude is bounded by
$$
 3\cdot9^2\cdot730\epsilon+2\cdot9^4\epsilon^2<1.
$$
This contradicts integrality.

### The remaining multiplier

Now $l>32E$ gives $hu/Q<0.251$. Since $T$ is a nonzero integer and $QT=l^2-cu$, it is positive and $l>0.86\sqrt Q$. Substitute this improved bound back into $hu/Q<8.008E/l$. Since $\beta/2-\alpha\ge\delta/2$, we have $E/\sqrt Q\le\sqrt\epsilon\le1/5000$, and so
$$
 X>0.99 Q^{3/2}\ge0.99R^{3\beta/2}. \tag{10}
$$

## 5. The remainder is nonzero and too small

Put $G=P(X,c)U^2-P(X-c,-c)R^2$. Then $K=M^2G/(RU)^2$. We use the [polynomial estimate from Section 4 of the symmetric comparison](SYMMETRIC_GAP.md), which requires only $H>1000X$, $X>2^{50}$ and the ratio bounds above. Together with (8) and (10) this gives
$$
 \frac{|K|}{M^2}<3h^9 R/X^4+8.4h^3 X^2/R
 <k_1 R^{1-6\beta}+k_2 R^{\theta-1},\quad
 k_1=3h^9/0.99^4,\quad k_2=8.4h^3\cdot128. \tag{11}
$$
In particular $|K|/M<17(k_1\epsilon^3+k_2\epsilon)<0.01$ since $6\beta-1-2\alpha\ge3\delta$.

We also need the sign of $K$. In the expansion of $G$ remove $-8c^3 X^5H^3$. For the remaining monomials $a_{ijk}H^iX^jc^k$, the restrictions below follow by expansion and are verified in [check_recurrence.py](check_recurrence.py).

| Power of $H$ | Restriction | Upper bound on $H^iX^j/(H^3X^5)$ |
| --- | --- | --- |
| 5 | $j\le1$ | $H^2/X^4$ |
| 4 | $j\le2$ | $H/X^3\le H^2/X^4$ |
| 3 | $j\le4$ | $1/X$ |
| $i\le2$ | $i+j\le8$ | $X/H$ |

The sum of $|a_{ijk}|2^k$ over the entire polynomial is 50,500. By (8) and (10),
$$
 H^2/X^4 <2 R^{2-9\beta}\le2\epsilon,\qquad
 1/X<2\epsilon^3,\qquad X/H<256\epsilon^3.
$$
The relative error is below $2^{13}\cdot 2\epsilon<1$. Thus $c^5K<0$. Furthermore
$$
 \frac{|L|}{|C|}\le\frac{|K|}{M}+\frac{h|C|}{M}
 <0.01+\frac{1.01h^6}{0.99^3}R^{1-9\beta/2}<1
$$
since $9\beta-2\ge\delta$. It follows that
$$
 Y=L^2+80c^5K-281c^6C^2<0.
$$
Its absolute size is bounded by $281h^6 C^2+80h^5|K|$. Dividing by $g$ and using (7), (8), (10) and (11) gives
$$
 0<\frac{|Y|}{g}
 <1.001\,b_h\left(
 281h^{16}\frac{1.01^2}{0.99^6}\epsilon+
 80h^5(k_1\epsilon^5+k_2\epsilon^3)\right)
 <\begin{cases}
 0.100&h=1,\\
 0.799&h=2.
 \end{cases}
$$
The first exponent is $2-9\beta+2\gamma=-\delta$. The other two use the comparisons in Section 3. This contradicts $g\mid Y$, proving that (6) is impossible.

**Effective finiteness.** For each fixed $109/25\le\lambda<35/8$, the result gives $\min(R,U)<25{,}000{,}000^{1/\delta}$ for the new range. The earlier exclusions handle all smaller normalized exponents through $56/13$. Since $\max(R,U)<3\min(R,U)$ and $X_j\le2R$ by the placement identities below, a convenient uniform bound is
$$
 y+2<36\cdot25{,}000{,}000^{2/\delta}.
$$
At $35/8$ the exponent $\delta$ becomes zero and the argument stops.

## 6. Excluding the finite ranges through 109/25

Write $\Lambda=\max(a/v,b/w)$. The height argument gives the following two ranges.

| Interval for $\Lambda$ | Upper threshold used | $\delta$ | Smaller ratio below | Both ratios below |
| --- | ---: | ---: | ---: | ---: |
| $(56/13,13/3]$ | $13/3$ | $1/13$ | $2^{320}$ | $2^{322}$ |
| $(13/3,109/25]$ | $109/25$ | $3/109$ | $2^{1090}$ | $2^{1092}$ |

Indeed $25{,}000{,}000^{13}<2^{320}$ and $25{,}000{,}000<2^{30}$. In original coordinates,
$$
 (U-R)X_i=(j-i)(R-1),\qquad (U-R)X_j=(j-i)(U-1).
$$
Hence $U\ne R$ and the larger ratio is below three times the smaller one. With $Q_0\mid X_j$, every match satisfies
$$
 |U-R|\le 2(R-1)/\max(1,Q_0-2),\quad
 |U-R|\mid 2(R-1),\quad |U-R|\mid 2(U-1).
$$

**First rows.** If one prime is 2 put it first and include $R=2^a$ for $4\le a<1092$ in both ranges together. For two odd primes we proceed as follows.

* In the first range, positive excess implies $v\ge3$. At $v=3$ the only positive excess is 1, giving degree 13. At $v\ge4$ positive excess gives degree at least 17. If both degrees are 13 with positive excess, the gap relative to the larger ratio is at least $1/p$ for the larger prime $p$, but at most $2/(p^3-2)<1/p$. If a positive excess has degree at least 17, put that side first. Otherwise take a degree 13 first and test a fourth power on the other side. The base limits are respectively $2^{19}$ and $2^{25}$, by $R<2^{322}$.
* In the second range take a side with $a/v>13/3$. Thus $v/3<d\le9v/25$. No $d\in\{1,2,3,4\}$ has an integer $v$ satisfying both inequalities. Hence $d\ge5$, $v\ge14$, $a\ge61$, and $R<2^{1092}$ gives $p<2^{18}$.

**Computations.** The [GMP program](quotient_gap.cpp) uses $Q_0=p^{\lceil 3a/13\rceil}$ in the first odd range and $Q_0=p^{\lceil25a/109\rceil}$ elsewhere. It permits extra degrees and tests the numerator $2(R-1)$. When $f=0$, write $U=y_0^4$ with $y_0=q^w\mid X_i$. Then $|y_0-R^{1/4}|\le y_0|1-R/U|<2y_0/X_j\le6$. For positive second excess the program checks all integer powers of degrees at least 13 in the allowed interval using exact roots.

The [Python audit](audit_quotient.py) enumerates $(v,d)$ for the odd ranges and uses $Q_0=p^v$. For base 2 it uses the same smallest valuation as GMP. It tests $2(U-1)$ instead. The wider radius is $4R/Q_0$ when $Q_0\ge4$ and $2R$ otherwise. For fourth powers at zero excess the integer fourth root of the lower interval endpoint bounds $X_i$ from below, allowing a narrower radius. The audit tabulates all integer powers of degree at least 17 or 61 according to the height cutoff. It checks smaller positive-excess degrees $4w+f$ with $1\le f\le9w/25$ by integer binary search.

| Program | First rows | Candidate tests | Exact divisions |
| --- | ---: | ---: | ---: |
| [GMP, combined](quotient_gap.log) | 2,036,150 | 26,428,333 | 0 |
| [Python, base 2](audit_quotient.log) | 1,088 | 824 | 0 |
| [Python, first odd range](audit_quotient.log) | 1,826,125 | 1,825,939 | 0 |
| [Python, second odd range](audit_quotient.log) | 27,169 | 26,628 | 0 |

Counts include repeated representations. The two divisibilities are equivalent. The programs use different enumerations with a shared analytic reduction. No pair survived. Together with the large-range contradiction and the earlier exclusions, this gives the proposed strict bound.

## Reproduction and limits

Use GNU C++17 with GMP, Python 3 and SymPy. Keep assertions enabled. These commands test the new step. The earlier notes give the checks for their respective results.

~~~sh
python3 check_recurrence.py
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all quotient_gap.cpp -lgmpxx -lgmp -o /tmp/quotient_gap
/tmp/quotient_gap > /tmp/quotient_gap.log && diff -u quotient_gap.log /tmp/quotient_gap.log
python3 audit_quotient.py > /tmp/audit_quotient.log && diff -u audit_quotient.log /tmp/audit_quotient.log
~~~

The recurrence certifies integrality through its stated depth. A later iterate still needs its own size and nonvanishing estimates before it can improve the exclusion. In particular this work leaves $109/25<\Lambda<35/8$ with effective finiteness only. The general problem remains open. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks. Independent mathematical review is pending.
