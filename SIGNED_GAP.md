# A quotient that extends the two-power bound beyond 64/15

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive integers $x<y$ put $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Assume matching prime supports at each of the three positions. At distinct positions let
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\qquad w=\nu_q(X_i).
$$
Both lower valuations are positive. The primes are distinct since a shared prime would force two even endpoints with both upper entries divisible by four. There is no extra condition on the third ratio.

**Proposed theorem.** With both bases variable,
$$
 \boxed{\max(a/v,b/w)>56/13.}
$$
This extends [the strict bound at 64/15](ENDPOINT_GAP.md) by $8/195$. The new step covers the half-open interval $(64/15,56/13]$, including the cases where either or both exponents in the earlier product are negative. Our argument uses the earlier proposed results, including the [shortfall comparison](VARIABLE_BASES.md), and no abc bound.

## 1. How to change the exponents

By the two results just cited, it suffices to consider
$$
 4\le a/v\le56/13,\qquad 4\le b/w\le56/13,\qquad
 \max(a/v,b/w)>64/15. \tag{1}
$$
Set $d=a-4v$ and $f=b-4w$. Then $0\le d\le4v/13$, $0\le f\le4w/13$. At least one excess is positive. Write
$$
 m=a-16d=64v-15a,\quad n=b-16f=64w-15b.
$$
The old product $p^m q^n C^4 K^6$ may have a denominator. The replacement is
$$
 L=\frac{K+cC^2}{M},\qquad
 N=p^{m+2d}q^{n+2f} L^2K^6.
$$
The point is that $L$ is an integer and the two new exponents
$$
 r=m+2d=56v-13a,\qquad t=n+2f=56w-13b
$$
are nonnegative under (1). We prove the divisibility and nonvanishing below. The endpoint $r=0$ or $t=0$ is allowed.

We treat the large ranges first. Assume $\min(R,U)\ge2^{560}$ for two odd bases or $\min(R,U)\ge2^{1024}$ when a base is 2. Section 6 handles the remaining cases.

## 2. Normalization and the new divisibility

Use the notation of [the symmetric comparison](SYMMETRIC_GAP.md). Put $s=\gcd(X_j,X_i)\in\{1,2\}$, arranging that $p$ is odd if $s=2$. Write
$$
 X=X_j/s=lQ,\quad X-c=X_i/s,\quad c=(j-i)/s,\quad h=|c|,\quad Q=p^v,\quad W=q^{\nu_q(X-c)}.
$$
The normalized entries are coprime. Thus $R=1+(X-c)H$ and $U=1+XH$ with an integer $H>0$. Put
$$
 E=R/Q^4=p^d,\quad F=U/W^4=\kappa q^f,\quad M=EF,
$$
where $\kappa=16$ if $s=q=2$ and $\kappa=1$ otherwise. We have $E^2\mid Q$ and $F^2\mid W$. For the exceptional normalization $W=2^{w-1}$, the inequalities $w\ge 1024\cdot13/56$ and $f\le4w/13$ give $2(f+4)\le w-1$.

Define
$$
 J=c^2H-X-c,\quad u=J/Q^2,\quad B=c^2E,\quad
 T=BQ-ul,\quad V=(Bl-uT)T-cB^2.
$$
Primes on symbols interchange $(X,c,Q,E,l)$ with $(X-c,-c,W,F,(X-c)/W)$. Thus $J'=J+3c$. We have
$$
 J=X^2 H-(X+c)R,\quad QT=l^2-cu,\quad Q(Tl+cB)=l^3+cT.
$$
In particular $u,T$ are integers prime to $p$, since $cH\equiv1\pmod Q$ and $p\nmid l$. The same holds for $u',T'$ at $q$. Put
$$
 C=F u^2-E(u')^2,\qquad K=F^2 V-E^2V'.
$$
These are nonzero by reduction at a prime dividing $E$ or $F$. For instance if $E>1$, then $V\equiv-uT^2\not\equiv0\pmod p$.

**Quotient lemma.** Since $E^2\mid Q$ we have $T\equiv-ul$ and $l^2\equiv cu$ modulo $E^2$. Therefore
$$
 V\equiv -cu^4-c^3 E u^2\pmod{E^2}.
$$
Substitution gives
$$
 K+cC^2\equiv -cEF u^2\big(c^2F+2(u')^2\big)\pmod{E^2}. \tag{2}
$$
In particular $E\mid K+cC^2$. Interchange the positions, which negates $K+cC^2$, to obtain divisibility by $F$. Since $E,F$ are coprime, $L$ is an integer. Dividing (2) first by $E$ and cancelling $F$ modulo $E$ gives
$$
 L\equiv-cu^2\big(c^2F+2(u')^2\big)\pmod E. \tag{3}
$$
If $E$ is even then $h=1$, $u,F$ are odd and $L$ is odd. The reversed congruence gives the same conclusion for even $F$.

## 3. Uniform size estimates in the enlarged range

The old size estimates require a change since $E$ may now exceed $Q^{4/15}$. We give the changes explicitly. We have
$$
 Q\ge R^{13/56}\ge2^{130},\quad E\le Q^{4/13},\quad
 E\le R^{1/14},\quad F\le\kappa U^{1/14}.
$$
Since $X\ge Q$, the ratios $XH/R$, $R/(XH)$ and $U/R$ are between $0.999$ and $1.001$. Thus $M<\mu R^{1/7}$, with $\mu=1.001$ for two odd bases and $\mu=17$ in general. Also $H\ge0.49Q$ since $cH\equiv1\pmod Q$ and $cH=1$ would give $X=R$, contrary to the valuation of $X$.

**Upper bound from $C$.** The exact expression is
$$
 C=\frac{Mc}{RU}(HJ^2-6RJ-9cR).
$$
If $H\le100X$, then $|J|\le402X$ and $|C|<2^{19}M/H<1$ since $13/56-1/7=5/56$. Thus $H>100X$, so $0.98H<J\le h^2H$ and $HJ^2>6RJ+9hR$. Consequently
$$
 1\le|C|\le1.01h^5 MR/X^3,\qquad X^2<128R^{16/21}. \tag{4}
$$
In particular $H>1000X$.

**Lower bound from $T$.** We have $0<u<1.001 BQ/l$. If $l\le32E$, then $|T|\le l^2/Q+hu/Q<17E$. For $9E<l\le32E$, the inequality $|Tl+cB|>l/9$ gives $Q<9l^2+34\le9216Q^{8/13}+34<Q$. For $l\le9E$,
$$
 |l^3+cT|\le763E^3\le763Q^{12/13}<Q
$$
since $763^{13}<2^{130}$. Hence $Tl+cB=l^3+cT=0$, so $l^4=h^4E$, $E=1$ and $l=h$. This is precisely the excluded small case of [SYMMETRIC_GAP.md, Section 3](SYMMETRIC_GAP.md). For $h=2$ it contradicts oddness of $X$. For $h=1$ the support condition on the other ratio would make $Q^4+cQ^3+Q^2+cQ+1$ a power of 5 with valuation one. Thus $l>32E$, $hu/Q<0.251$, $T>0$ and
$$
 X>0.8Q^{3/2}\ge0.8R^{39/112}. \tag{5}
$$

**Bounds from $K$.** The polynomial estimate in [SYMMETRIC_GAP.md, Section 4](SYMMETRIC_GAP.md) needs only $H>1000X$ and $X>2^{50}$ for the expansion bound, together with the ratios above. Hence
$$
 z\le |K|< M^2(3h^9R/X^4+8.4h^3 X^2/R),\qquad z=\begin{cases}2&h=2,\\1&h=1.\end{cases}
$$
For $h=2$, $H$ is even and $X,X-c$ are odd. Then $T,T'$ are odd, $V\equiv-u$ and $V'\equiv-u'$ modulo 4. Thus $K\equiv u'-u\equiv3c\equiv2\pmod4$ and $C$ is even.

The first contribution is less than $3\cdot2^9\cdot17^2(5/4)^4 R^{-3/28}<0.01$ by (5). Consequently $0.99z<8.4h^3 M^2 X^2/R$. Substituting the bound for $M$ gives
$$
 X^2>2^{-b_0}R^{5/7},\qquad b_0=6\text{ for odd bases},\qquad b_0=15\text{ for a base 2}. \tag{6}
$$
Here $h^3/z\le4$ and $h=1$ when a base is 2. If either $E$ or $F$ were 1, then $M<17R^{1/14}$ and the second contribution would be below $8.4\cdot8\cdot17^2\cdot128 R^{-2/21}<0.01$ by (4), impossible. Moreover
$$
 |K|/M<0.01+8.4\cdot8\cdot17\cdot128 R^{-2/21}<0.02. \tag{7}
$$

**Nonvanishing of $L$.** Both normalized factors exceed 1, so a base 2 makes one of them even. Then $L$ is odd by (3). For two odd bases with $h=2$, $K\equiv2\pmod4$ and $C$ is even, giving $L\equiv2\pmod4$. For two odd bases with $h=1$, $H$ is even. Modulo 2 we have $u\equiv X+1$, $u'\equiv X$, $T\equiv T'\equiv1$ and $V\equiv V'\equiv0$. Thus $K$ is even, $C$ is odd and $L$ is odd. In all cases $|L|\ge1$. By (7), $0.98<h C^2/M$. Together with (4) this yields the sharper estimate
$$
 X^6<2h^{11} M R^2. \tag{8}
$$

## 4. A new constant leading term

Use the polynomials of [ENDPOINT_GAP.md, Section 2](ENDPOINT_GAP.md), always keeping $H$ fixed. Set
$$
 D=X^2-cJ,\qquad P(X,c)=c^2XD R-JD^2-c^5 R^2,
$$
$$
 A=J^2U-(J')^2R,\quad G=P(X,c)U^2-P(X-c,-c)R^2,\quad S=G+cA^2.
$$
Since $D=Q^3T$ and $V/E^2=P(X,c)/R^2$, we obtain
$$
 C=\frac{MA}{RU},\qquad K=\frac{M^2G}{(RU)^2},\qquad L=\frac{MS}{(RU)^2}.
$$
The new exponents give $p^r q^t=RU\kappa^{14}/M^{14}$. With $N_0=2^{18}h^{40}\kappa^{14}$ we have the exact identity
$$
 \frac{N}{N_0}=
 \left(\frac{S}{c^{11}H^6}\right)^2
 \left(\frac{G}{-8c^3 X^5H^3}\right)^6
 \left(\frac{(XH)^2}{RU}\right)^{15}. \tag{9}
$$
This is where using $L^2$ in place of $C^4$ saves two powers of $M$.

### Error bounds

Put $\rho=R^{-1/7}$, $\sigma=2^8 R^{-5/21}$ and $Z=H^2/X^4$. Equations (4), (6) and (8) give
$$
 X/H,\ 1/X <\sigma<2^{-40}\rho,\quad
 Z<2^{1+3b_0}\rho,\quad
 X^5/H^3<2 X^8/R^3<2^{19}\rho. \tag{10}
$$
For the last inequality, $2(2h^{11}\mu)^{4/3}<2^{19}$ and $(2+1/7)4/3-3=-1/7$.

Write $A_*=A/(c^5H^3)$, $G_*=G/(-8c^3X^5H^3)$ and $S_*=S/(c^{11}H^6)$. We give the polynomial bounds in detail since the largest parity case needs the leading coefficient of $H^5$ separately. For a monomial $a_{ijk} H^iX^jc^k$ use weight $|a_{ijk}|2^k$. The [symbolic check](check_signed.py) verifies the sums and the powers below.

* In $A$ the weight sum is 242. After removing $c^5 H^3$ each term has $i\le2$, $i+j\le3$. Hence $|A_*-1|<2^8\sigma$.
* In $G$ the sum is 50,500. The $H^5$ coefficient is $c^{10}-2c^9X$, contributing at most $h^6(2+h/X)Z/8<17Z$ after normalization. The $H^4$ layer has $j\le2$, contributing less than $2^{13}Z\sigma$ since $H/X^3=Z X/H$. After removing $-8c^3 X^5H^3$, the $H^3$ terms have $j\le4$. The lower terms have $i+j\le8$. Together these contribute below $2^{13}\sigma$.

Thus
$$
 |G_*-1|<(17+2^{13}\sigma)Z+2^{13}\sigma<\epsilon,
 \quad
 \epsilon=\begin{cases}2^{24}\rho&\text{two odd bases},\\2^{60}\rho&\text{a base 2}.\end{cases}
$$
Since $S_*=A_*^2-8X^5 G_* /(c^8H^3)$, (10) yields
$$
 |S_*-1|<(1+2^8\sigma)^2-1+8\cdot2^{19}\rho(1+\epsilon)<\epsilon.
$$
The last base in (9) differs from 1 by less than $8/X<\epsilon$ since $|R-XH|\le3H$ and $U=1+XH$. Therefore $|N/N_0-1|\le(1+\epsilon)^{23}-1<32\epsilon$.

| Case | Upper bound on $\epsilon$ | Bound for $\lvert N-N_0\rvert$ | Common divisor |
| --- | ---: | ---: | ---: |
| Odd bases, $h=1$ | $2^{-56}$ | $<2^{-33}$ | 1 |
| Odd bases, $h=2$ | $2^{-56}$ | $<128$ | 256 |
| Base 2, $\kappa=1$ | $2^{-86}$ | $<2^{-63}$ | 1 |
| Base 2, $\kappa=16$ | $2^{-86}$ | $<1/128$ | 1 |

For $h=2$, both $L$ and $K$ are even, giving $2^8\mid L^2K^6$ and $2^8\mid N_0$. In each row the difference must vanish. We have proved
$$
 \boxed{p^r q^t L^2 K^6=2^{18}h^{40}\kappa^{14}.} \tag{11}
$$

## 5. Contradictions, including the endpoint

**Two odd bases.** Equation (11) forces $r=t=0$. Hence $a=56k$, $v=13k$, $b=56k'$ and $w=13k'$ for positive integers $k,k'$. For $z_0=\max(p^k,q^{k'})$, the gap relative to the larger ratio is at least $1-(1-1/z_0)^{56}\ge1/z_0$. The corresponding lower entry is divisible by $z_0^{13}$. The exact placement equation bounds the same gap by $2/(z_0^{13}-2)<1/z_0$.

**One base 2.** Then $K$ is odd because the even factor among $E,F$ has the corresponding $V$ or $V'$ odd. Also $L$ is odd by (3). Thus $|K|=|L|=1$ by (11). The exponent of the odd prime vanishes and the exponent of 2 in $p^r q^t$ is 18 or 74. In particular $r,t$ are even. Since $r=4v-13d$ and $t=4w-13f$, $d,f$ are even. Hence $M=\kappa p^d q^f$ is a square. From $ML=K+cC^2$ with $h=1$ we get $|M-C^2|=1$ since $M>1$. Two positive squares cannot differ by 1. This finishes the large ranges.

## 6. Exact checks below the cutoffs

Use original coordinates now. The two equalities
$$
 (U-R)X_i=(j-i)(R-1),\qquad (U-R)X_j=(j-i)(U-1)
$$
give $U\ne R$, $\max(R,U)<3\min(R,U)$, and
$$
 |U-R|\mid 2(R-1),\qquad |U-R|\mid 2(U-1).
$$
For any divisor $Q_0$ of $X_j$, $|U-R|\le2(R-1)/\max(1,Q_0-2)$.

* When a base is 2 put it first, regardless of the proof labeling. Both ratios are below $2^{1026}$.
* For two odd bases both ratios are below $2^{562}$. Put a side with $a/v>64/15$ first. Thus $4v/15<d\le4v/13$. The value $d=1$ would require $v\le3$ and $v\ge4$. Hence $d\ge2$, $v\ge7$, $a\ge30$ and $p<2^{19}$.

The second ratio is a fourth power when $f=0$. When $f>0$ we have $w\ge4$ and $b\ge17$.

**[C++ and GMP](signed_gap.cpp).** For the first side take all powers of 2 from degree 4 in range, or all odd prime powers from degree 30 in range. Use $Q_0=p^{\lceil13a/56\rceil}$, which divides $p^v$. For $U=y_0^4$ at zero excess, $y_0=q^w\mid X_i$ gives $|y_0-R^{1/4}|\le y_0|1-R/U|<2y_0/X_j\le6$. For positive excess scan every integer degree from 17 using exact roots at the top of the interval. Test the divisibility with numerator $2(R-1)$.

**[Python audit](audit_signed.py).** Enumerate $(v,d)$ directly and allow all odd integer first bases in range, including composites. Use $Q_0=p^v$ and a wider interval of radius $4R/Q_0$ for $Q_0\ge4$, or $2R$ otherwise, clipped to the height cutoff. With lower endpoint $u_0$ and zero second excess, $X_i\ge y_0\ge\lfloor u_0^{1/4}\rfloor$ further bounds the radius. Check fourth powers by integer square roots. For positive excess use integer binary search, with a sorted table of all integer powers of degrees at least 30 for odd pairs and direct root checks for degrees 17 through 29. Test the other numerator $2(U-1)$.

| Program and range | First rows | Candidate tests | Exact divisions |
| --- | ---: | ---: | ---: |
| [GMP, combined](signed_gap.log) | 137,355 | 1,758,297 | 0 |
| [Python, base 2](audit_signed.log) | 9,527 | 7,041 | 0 |
| [Python, both odd](audit_signed.log) | 225,707 | 224,401 | 0 |

Counts include repeated representations. The two divisibilities are equivalent. Both implementations rely on the same reduction and use different enumerations. No pair survived. Together with the large-range argument and the earlier exclusions this proves the proposed strict bound.

## Reproduction and limits

Use GNU C++17 with GMP, Python 3 and SymPy. Keep assertions enabled. These commands test the new step. The earlier notes give the reproduction instructions for their respective results.

~~~sh
python3 check_signed.py
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all signed_gap.cpp -lgmpxx -lgmp -o /tmp/signed_gap
/tmp/signed_gap > /tmp/signed_gap.log && diff -u signed_gap.log /tmp/signed_gap.log
python3 audit_signed.py > /tmp/audit_signed.log && diff -u audit_signed.log /tmp/audit_signed.log
~~~

This construction covers $m\ge-2d$ and $n\ge-2f$ under the stated assumptions. Below either of those limits the new product can again have a denominator. The general two-power case and Erdős #850 remain open. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks. Independent mathematical review is pending.
