# A strict bound beyond 64/15 for two prime-power ratios

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive integers $x<y$ write $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Assume the prime supports of $X_i,Y_i$ agree at each position. Suppose two ratios at distinct positions are
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\quad w=\nu_q(X_i).
$$
The primes are distinct. A shared prime would have to be 2 at even endpoints, with both upper entries divisible by 4, impossible at distance two. Both lower valuations are positive.

**Proposed theorem.** With neither base fixed, for any placement and with no extra condition on the third ratio,
$$
 \boxed{\max(a/v,b/w)>64/15.}
$$
This excludes the closed interval $[209/49,64/15]$ for the maximum. The proof uses the algebra in [SYMMETRIC_GAP.md, Sections 1–4](SYMMETRIC_GAP.md) and fresh bounded computations. It does not use that note's finite enumeration or its qualitative fixed-base argument. To include a ratio below four we use [VARIABLE_BASES.md, Section 4](VARIABLE_BASES.md), which gives $a<4v\Rightarrow b>6w$ and the symmetric implication. No abc input is used.

The key is to combine two integers before estimating the error. Their leading terms are proportional to $MR/X^3$ and $M^2X^2/R$. The fourth power of the first and sixth power of the second cancel $X$. A further integer factor cancels the remaining size dependence even at the endpoint.

## 1. Set-up and bounds used from the symmetric comparison

Assume
$$
 4\le a/v\le64/15,\qquad 4\le b/w\le64/15.
$$
Write
$$
 d=a-4v,\quad f=b-4w,\quad m=a-16d=64v-15a,\quad n=b-16f=64w-15b.
$$
These are nonnegative integers. If $d=f=0$ put the larger ratio first and set $t=R^{1/4}$. For $t\ge6$,
$$
 R-U\ge t^4-(t-1)^4>2(t^4-1)/(t-2)\ge |j-i|(R-1)/X_i=R-U.
$$
The strict inequality follows by expanding at $t=6$. The smaller cases are included in Section 5.

Suppose at least one of $d,f$ is positive. We first rule out the following large ranges.

| Bases | Lower bound on $\min(R,U)$ |
| --- | ---: |
| Both odd | $2^{320}$ |
| One equal to 2 | $2^{640}$ |

Let $s=\gcd(X_j,X_i)\in\{1,2\}$, choosing $p$ odd if $s=2$. With $X=X_j/s$, $c=(j-i)/s$, $h=|c|$ and $X_i/s=X-c$, we have
$$
 R=1+(X-c)H,\qquad U=1+XH
$$
for a positive integer $H$, by coprimality. Put
$$
 Q=p^v,\quad W=q^{\nu_q(X-c)},\quad E=R/Q^4=p^d,\quad F=U/W^4,\quad
 M=EF=\kappa p^d q^f.
$$
Here $\kappa=16$ if $s=q=2$ and $\kappa=1$ otherwise. If one prime is 2 then $h=1$. The case $h=2$ requires odd endpoints.

For clarity, the integers from Sections 2–4 of the earlier note are as follows. Let
$$
 J=c^2H-X-c,\quad u=J/Q^2,\quad l=X/Q,\quad B=h^2E,\quad
 T=BQ-ul,\quad V=(Bl-uT)T-cB^2.
$$
Primes on symbols interchange $(X,c,Q,E)$ with $(X-c,-c,W,F)$, so $J'=J+3c$. In particular $u,u'$ are nonzero since they are units at $p,q$ respectively. Define
$$
 C=F u^2-E(u')^2,\qquad K=F^2 V-E^2 V'.
$$
Both are nonzero by reduction at a prime dividing $E$ or $F$. When $h=2$, $4\mid C$ and $2\mid K$. Indeed $H$ is even, $u,u',V,V'$ are odd, and $C\equiv U-R=cH\pmod4$.

We record the exact estimates needed from [the earlier proof](SYMMETRIC_GAP.md). Its large-range hypotheses hold since $\min(R,U)\ge2^{240}$. The ratios $XH/R$, $R/(XH)$ and $U/R$ lie between $0.999$ and $1.001$, and
$$
 X^2<128 R^{3/4},\qquad
 0.99z<8.4h^3 M^2 X^2/R,\qquad
 z=\begin{cases}2&h=2,\\1&h=1.\end{cases} \tag{1}
$$
The second inequality follows just before (5) there by discarding a term smaller than $0.01$ from the upper bound on $|K|$. For two odd bases $M\le(RU)^{1/16}<1.001R^{1/8}$, and in general $M<17R^{1/8}$. Substituting these into (1) gives
$$
 2^{-L} R^{3/4}<X^2<128 R^{3/4},
 \qquad L=\begin{cases}6&\text{both odd},\\15&\text{one base 2}.\end{cases} \tag{2}
$$
For $L=6$ use $h^3/z\le4$, and for $L=15$ use $h=1$.

## 2. A product with a constant leading term

Define polynomials at fixed $H$ by
$$
 D=X^2-cJ,\qquad P(X,c)=c^2XD R-JD^2-c^5R^2,
$$
$$
 A=J^2U-(J')^2R,\qquad
 G=P(X,c)U^2-P(X-c,-c)R^2.
$$
The substitution in $P$ sends $R$ to $U$. Since $D=Q^3T$ and $V/E^2=P(X,c)/R^2$,
$$
 C=\frac{MA}{RU},\qquad K=\frac{M^2G}{(RU)^2}.
$$
The leading monomials used below are $c^5H^3$ in $A$ and $-8c^3X^5H^3$ in $G$. Set
$$
 N=p^m q^n C^4 K^6,\qquad N_0=2^{18}h^{38}\kappa^{16}.
$$
Both are positive integers. Since $p^m q^n=RU\kappa^{16}/M^{16}$, we have the exact identity
$$
 \frac{N}{N_0}=
 \left(\frac{A}{c^5H^3}\right)^4
 \left(\frac{G}{-8c^3X^5H^3}\right)^6
 \left(\frac{(XH)^2}{RU}\right)^{15}. \tag{3}
$$
In particular, no strictly positive lower bound on $m$ or $n$ is required.

## 3. Rounding (3) to equality

Let $\rho=R^{-1/4}$. From (2) and the bounds on $XH/R$,
$$
 X/H<2^8\rho,\qquad 1/X<2^8\rho,\qquad
 H^2/X^4<2^{1+3L}\rho.
$$
For the last inequality use $H<1.001R/X$ and cube the lower bound for $X^2$. Also
$$
 \left|\frac{(XH)^2}{RU}-1\right|<8/X,
$$
by $|R-XH|\le3H$, $|U-XH|=1$ and the bounds on the ratios in Section 1.

Here are the expansion checks for the other two factors. Give each monomial $a_{ijk}H^iX^jc^k$ weight $|a_{ijk}|2^k$. The [exact symbolic check](check_endpoint.py) verifies the identities, coefficient sums and all the index restrictions below.

| Polynomial | Terms | Sum of weights | Leading monomial removed for the estimates |
| --- | ---: | ---: | --- |
| $A$ | 8 | 242 | $c^5H^3$ |
| $G$ | 29 | 50,500 | $-8c^3X^5H^3$ |

In the remainder of $A$, $i\le2$ and $i+j\le3$. Thus $H^i X^j/H^3\le X/H$. In the remainder of $G$ the following bounds apply.

| Power of $H$ | Restriction | Upper bound on $H^i X^j/(H^3 X^5)$ |
| --- | --- | --- |
| $i=5$ | $j\le1$ | $H^2/X^4$ |
| $i=4$ | $j\le2$ | $H/X^3\le H^2/X^4$ |
| $i=3$ | $j\le4$ | $1/X$ |
| $i\le2$ | $i+j\le8$ | $X/H$ |

Hence the first base in (3) differs from 1 by less than $2^8 X/H$. The second differs from 1 by less than $2^{16}/8$ times the maximum of the three bounds $H^2/X^4,1/X,X/H$. All three bases in (3) therefore differ from 1 by less than $\epsilon$, with the following choices.

| Bases | $\rho$ at most | $\epsilon$ | Bound for $\lvert N-N_0\rvert$ | Common divisor of $N,N_0$ |
| --- | ---: | ---: | ---: | ---: |
| Odd, $h=1$ | $2^{-80}$ | $2^{-48}$ | $<2^{-25}$ | 1 |
| Odd, $h=2$ | $2^{-80}$ | $2^{-48}$ | $<2^{13}$ | $2^{14}$ |
| One base 2, $\kappa=1$ | $2^{-160}$ | $2^{-98}$ | $<2^{-75}$ | 1 |
| One base 2, $\kappa=16$ | $2^{-160}$ | $2^{-98}$ | $<2^{-11}$ | 1 |

Indeed $|N/N_0-1|\le(1+\epsilon)^{25}-1<32\epsilon$. For odd endpoints with $h=2$, $4\mid C$ and $2\mid K$ imply $2^{14}\mid C^4 K^6$, and $N_0=2^{56}$. In each row the difference is smaller than the spacing of the possible values. Thus
$$
 \boxed{p^m q^n C^4 K^6=2^{18}h^{38}\kappa^{16}.} \tag{4}
$$

## 4. Contradictions in both parity cases

**Both primes odd.** Equation (4) gives $m=n=0$. Hence $a=64k$, $v=15k$, $b=64k'$ and $w=15k'$ for positive integers $k,k'$. Set $t=\max(p^k,q^{k'})$. The relative gap measured against the larger ratio is at least $1-(1-1/t)^{64}\ge1/t$. Its lower entry is divisible by $t^{15}$, so the other lower entry is at least $t^{15}-2$. The placement equation bounds the same gap by $2/(t^{15}-2)<1/t$.

**One prime equal to 2.** Write $p^m q^n=2^r t^{r'}$ with $t$ the odd prime. Equation (4) forces $r'=0$. Since $h=1$, the exponent on the right is 18 or 82. Therefore $r$ is even and $r\le82$, by the even powers of $C,K$. The identities $m=4v-15d$ and $n=4w-15f$ give $d\equiv m$ and $f\equiv n$ modulo 4. Both $d,f$ are even, so $E,F$ are squares, including the possible extra factor 16.

The ratio with base 2 has exponent at least 640. Its excess is positive since that exponent equals $r$ plus 16 times the excess. Exactly one of $E,F$ is therefore even. If $E$ is even, $u$ is odd, and if $F$ is even, $u'$ is odd. Hence $C=F u^2-E(u')^2$ is odd. By (4) we must have $|C|=1$. But $C$ is a difference of two positive integer squares since $u,u'\ne0$. Such squares cannot differ by 1. This finishes the large ranges.

## 5. The remaining finite checks

We now use the original coordinates and may label either ratio first. For any proposed match
$$
 (U-R)X_i=(j-i)(R-1),\qquad (U-R)X_j=(j-i)(U-1).
$$
In particular $U\ne R$ and the larger ratio is less than three times the smaller one. With $Q_0$ any known divisor of $X_j$, we have
$$
 |U-R|\le 2(R-1)/\max(1,Q_0-2),\qquad
 |U-R|\mid 2(R-1),\qquad |U-R|\mid 2(U-1). \tag{5}
$$
This handles both distances 1 and 2. We need only the following first rows.

* If a base is 2 put it first. Both ratios are below $2^{642}$, so include $R=2^a$ for $4\le a<642$.
* For two odd bases both ratios are below $2^{322}$. If there is a positive excess, put one such side first. Then $d\ge1$ forces $v\ge4$ by $15d\le4v$, giving $a\ge17$ and $p<2^{19}$. Include all such powers in range.
* If both excesses vanish and both bases are odd, Section 1 leaves $R=3^4$ or $5^4$ with the larger ratio first.

The [C++ and GMP search](endpoint_gap.cpp) uses $Q_0=p^{\lceil15a/64\rceil}$, which divides $p^v$. For positive second excess it scans every degree $b\ge17$ in the interval in (5), using exact roots and walking down from the upper end. Composite bases are allowed. For zero second excess write $U=t^4$ with $t=q^w\mid X_i$. Then
$$
 |t-R^{1/4}|\le t|1-R/U|<2t/X_j\le6.
$$
It suffices to check 13 consecutive integers centered at $\lfloor R^{1/4}\rfloor$, omitting values below 2. The program tests the first divisibility in (5).

The [Python audit](audit_endpoint.py) enumerates $(v,d)$ directly, allowing composite odd first bases. It uses $Q_0=p^v$ and a wider interval of radius $4R/Q_0$ for $Q_0\ge4$, or $2R$ otherwise, clipped to the appropriate height cutoff. It checks all fourth powers in that interval by integer square roots. For degrees at least 17 the odd-pair calculation tabulates every integer power under $2^{322}$ with base at least 2. The base-2 calculation uses integer binary search for each degree. It tests the second divisibility in (5).

| Program and range | First rows | Candidate tests | Exact divisions |
| --- | ---: | ---: | ---: |
| [GMP, both ranges combined](endpoint_gap.log) | 98,254 | 1,267,864 | 0 |
| [Python, base 2](audit_endpoint.log) | 3,300 | 275,792 | 0 |
| [Python, both odd](audit_endpoint.log) | 279,671 | 11,302,862 | 0 |

Counts include repeated representations. The two divisibilities are equivalent, and the programs share the analytic reduction. Their enumeration and interval methods differ. Neither produces a single surviving candidate. Together with Section 4 this proves the proposed strict bound.

## Reproduction and scope

Use GNU C++17 with GMP, Python 3 and SymPy. Keep assertions enabled. The first command checks the earlier estimates reused in (1).

~~~sh
python3 check_symmetric.py
python3 check_endpoint.py
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all endpoint_gap.cpp -lgmpxx -lgmp -o /tmp/endpoint_gap
/tmp/endpoint_gap > /tmp/endpoint_gap.log && diff -u endpoint_gap.log /tmp/endpoint_gap.log
python3 audit_endpoint.py > /tmp/audit_endpoint.log && diff -u audit_endpoint.log /tmp/audit_endpoint.log
~~~

Above $64/15$ a negative $m$ or $n$ can remove the integrality used to round (3). The general two-power case and Erdős #850 remain open. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks. Independent mathematical review is pending.
