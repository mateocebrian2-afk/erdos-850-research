# A symmetric comparison for two prime-power ratios

25 December 2026 · Erdős #850 · Proposed computer-assisted proof for review

For positive integers $x<y$ put $X_i=x+i$, $Y_i=y+i$ for $0\le i\le2$. Assume matching prime supports at all three positions. At distinct positions suppose
$$
 R=Y_j/X_j=p^a,\quad U=Y_i/X_i=q^b,\quad
 v=\nu_p(X_j),\quad w=\nu_q(X_i).
$$
The exponents $a,b$ and both valuations are positive. Equal primes would require two even endpoints with both upper entries divisible by 4, impossible at distance two. The third ratio is unrestricted.

**Proposed result.** With both primes variable,
$$
 \boxed{\max(a/v,b/w)\ge209/49.}
$$
This includes all placements. Equality is left open. In addition, for every fixed $209/49\le\lambda<64/15$ we obtain effective finiteness when the maximum is at most $\lambda$. At $64/15$ itself, [the fixed-base result](FIXED_BASE.md) gives qualitative finiteness after the reduction below. No abc input is used.

The [shortfall comparison, Section 4](VARIABLE_BASES.md) gives $a<4v\Rightarrow b>6w$ and its symmetric version. Thus we work throughout with
$$
 4\le a/v\le64/15,\qquad 4\le b/w\le64/15. \tag{1}
$$
The new ingredient is to form the integer $V$ from [the earlier proof](HIGH_FIFTH.md) at **both** positions. Their scaled difference cancels the largest common terms. The proof below derives the required identities directly and uses fresh computations.

## 1. Product bound

Write
$$
 d=a-4v,\quad f=b-4w,\quad m=4v-15d=a-16d,\quad n=4w-15f=b-16f.
$$
All four are nonnegative by (1). We will show that if $\min(R,U)\ge2^{240}$ and at least one of $d,f$ is positive, then
$$
 p^m q^n<\begin{cases}
 2^{44} & p,q\text{ odd},\\
 2^{87} & \text{otherwise}.
 \end{cases} \tag{2}
$$

Normalize by $s=\gcd(X_j,X_i)\in\{1,2\}$. If $s=2$ choose $p$ odd, interchanging positions if necessary. Set
$$
 X=X_j/s=lQ,\quad A=X_i/s=X-c,\quad c=(j-i)/s,\quad h=|c|,\quad
 Q=p^v,\quad W=q^{\nu_q(A)}.
$$
Here $h=1$ or $2$, with both normalized entries odd if $h=2$. In particular $p\nmid hc l$ and $q\nmid h$. Put
$$
 E=R/Q^4=p^d,\qquad F=U/W^4,\qquad M=EF.
$$
Then $F=q^f$ except that $F=16q^f$ when $s=q=2$. By (1), $Q\ge R^{15/64}>2^{56}$, $W\ge U^{15/64}/2$, $E\le Q^{4/15}$ and $E\le R^{1/16}$. Since $X(R-1)=A(U-1)$ and $\gcd(X,A)=1$ there is an integer $H>0$ with
$$
 R=1+AH,\qquad U=1+XH.
$$
As $X\ge Q$, the ratios $U/R$, $XH/R$, $R/(XH)$ lie between $0.999$ and $1.001$. In particular $M<17R^{1/8}$. Also $cH\equiv1\pmod Q$, so $H\ge0.49Q$. Indeed $cH=1$ would give $X=R$, contrary to $\nu_p(X)=v$.

## 2. First comparison and an upper bound on the lower entry

Define
$$
 J=c^2H-X-c,\qquad J'=J+3c=c^2H-A+c.
$$
Both $J/Q^2=u$ and $J'/W^2=u'$ are integers, units at $p$ and $q$ respectively. In fact $J=X(cH-1)-cR=X^2 H-(X+c)R$, and $H$ is a unit at $p$. Interchange $X,A$ and replace $c$ by $-c$ for the other identity.

The integer
$$
 C=F u^2-E(u')^2=M\left(\frac{J^2}{R}-\frac{(J')^2}{U}\right)
 =\frac{Mc}{RU}(HJ^2-6RJ-9cR)
$$
is nonzero by reduction at a prime dividing $E$ or $F$. Put $g=4$ if $h=2$, and $g=1$ otherwise. Then $|C|\ge g$. Indeed when $h=2$, $H$ is even since $R,A$ are odd, and $u,u'$ are odd. Thus $C\equiv F-E\equiv U-R=cH\equiv0\pmod4$.

If $H\le100X$, then $|J|\le402X$ and
$$
 |C|<2^{19} M/H\le (2^{19}\cdot17/0.49)R^{-7/64}<1.
$$
Here one can bound the three coefficients after taking out $M/H$ by $2\cdot402^2/0.999$, $12\cdot402$ and $36$. Hence $H>100X$, so $0.98H<J\le h^2H$. Now $HJ^2>6RJ+9hR$ since $R<1.001 XH$. Consequently
$$
 g\le |C|\le\frac{M h^5 H^3}{RU},\qquad
 X^3<1.01h^5 MR/g. \tag{3}
$$

Here $1.001^3/0.999<1.01$. In particular $X^2<128 R^{3/4}$, so $H>0.999R/X>1000X$.

## 3. A lower bound on the same entry

Put $B=h^2E$ and $T=BQ-ul$. We have
$$
 QT=l^2-cu,\qquad Q(Tl+cB)=l^3+cT,\qquad p\nmid T.
$$
The first follows from $X^2-cJ=h^2R-XJ$ and the second from substituting $ul=BQ-T$. Also $0<u\le h^2 H/Q^2<1.001 BQ/l$.

Suppose $l\le32E$. Then $|T|\le l^2/Q+hu/Q<17E$. For $9E<l\le32E$, $|Tl+cB|>l/9$, giving $Q<9l^2+34\le9216Q^{8/15}+34<Q$. For $l\le9E$, $|l^3+cT|\le763E^3\le763Q^{4/5}<Q$. Hence $Tl+cB=l^3+cT=0$, so $l^4=h^4E$. Since $p\nmid lh$, this gives $E=1$ and $l=h$. If $h=2$ it contradicts oddness of $X$. Otherwise $R=Q^4$, $A=Q-c$ and
$$
 U=Q^4+cQ^3+Q^2+cQ+1.
$$
This odd integer has all its prime factors in $sA$ by support equality. Reducing modulo $A$ shows only 5 is possible. But $cQ\equiv1\pmod5$ makes the sum 5 modulo 25 by expansion at 1, impossible for $U>5$.

Thus $l>32E$ and $hu/Q<1.001hB/l<0.251$. Since $T$ is a nonzero integer and $QT=l^2-cu$, it must be positive. We obtain
$$
 X=lQ>0.8Q^{3/2}\ge0.8 R^{45/128}. \tag{4}
$$

## 4. Cancelling the common terms

Define the integer
$$
 V=(Bl-uT)T-cB^2.
$$
The corresponding integer $V'$ is defined by replacing $(X,c,Q,E,l,u)$ with $(A,-c,W,F,A/W,u')$. These definitions require no size bound on the second multiplier $A/W$. With $D=X^2-cJ=Q^3T$ we get the exact expression
$$
 \frac{V}{E^2}=\frac{P(X,c)}{R^2},\qquad
 P(X,c)=c^2XD R-JD^2-c^5R^2,
$$
where $H$ is held fixed and $R=1+(X-c)H$. The integer
$$
 K=F^2 V-E^2 V'=M^2\frac{G}{R^2U^2},\quad
 G=P(X,c)U^2-P(X-c,-c)R^2
$$
is nonzero. If $E>1$, then $V\equiv-uT^2\not\equiv0\pmod p$, and if $F>1$ the same argument applies at $q$. Put $z=2$ if $h=2$, and $z=1$ otherwise. We have $|K|\ge z$ because at odd endpoints with $h=2$, $B$ is even while $l,u,T,V$ are odd, and likewise on the other side.

The key cancellation occurs in the coefficient of $H^5$. Instead of a quadratic in $X$ it is $c^{10}-2c^9X$. More precisely
$$
 |G|<\tfrac52 h^9 X H^5+\tfrac{41}5 h^3 X^5 H^3.
$$
Here are details for checking the constants. The coefficients of $H^5,H^4$ are $c^{10}-2c^9 X$ and $6c^9-22c^8X+22c^7X^2$. Normalize those layers by $h^9 XH^5$ and the remaining layers by $h^3 X^5 H^3$. For each monomial $a H^i X^j c^k$ and corresponding normalizer $H^b X^t h^r$ use
$$
 \frac{|a|2^{\max(0,k-r)}}{1000^{b-i}2^{50(b+t-i-j)}}.
$$
Indeed $H>1000X$, $X>2^{50}$, $i\le b$ and $i+j\le b+t$. The [exact check](check_symmetric.py) expands all 29 terms and sums these rational upper bounds in each group. Using $H<1.001R/X$ and $U>0.999R$ yields
$$
 z\le |K|< M^2\left(3h^9 R/X^4+8.4h^3 X^2/R\right).
$$
By (4) the first contribution is below $3\cdot2^9\cdot17^2(5/4)^4 R^{-5/32}<0.01$. Inserting (3) in the other one gives
$$
 0.99z<8.4\cdot1.01^{2/3}h^{19/3}M^{8/3}g^{-2/3}R^{-1/3},
 \qquad R<\frac{640h^{19} M^8}{g^2 z^3}. \tag{5}
$$
Now $p^m q^n=RU/(p^dq^f)^{16}$. For odd primes $M=p^dq^f$. The coefficient in (5) is at most $640\cdot2^{12}$ because for $h=2$ we have $g=4,z=2$. This gives $p^m q^n<1.001(640\cdot2^{12})^2<2^{44}$. If one prime is 2 then $h=1$ and $M\le16p^dq^f$. We get $p^m q^n<1.001\cdot2^{22}16^{16}<2^{87}$. This proves (2).

## 5. Effective finiteness

When $d=f=0$ put the larger ratio first and let $t=R^{1/4}$. For $t\ge6$,
$$
 R-U\ge t^4-(t-1)^4>2(t^4-1)/(t-2)\ge |j-i|(R-1)/X_i=R-U.
$$
The strict inequality follows by expanding after $t=6+u$ with $u\ge0$. This leaves only $t\le5$.

For $4\le a/v\le\lambda$ and $4\le b/w\le\lambda$ with $\lambda<64/15$, put $\eta=64/\lambda-15>0$. We have $m\ge\eta a$ and $n\ge\eta b$. In the large range with positive excess, (2) gives $(RU)^\eta<2^{87}$. In the initial range $\min(R,U)<2^{240}$ we have $\max(R,U)<2^{242}$ since $|U-R|=|j-i|(R-1)/X_i$ and its reverse hold. Also $X_j=|j-i|(U-1)/|U-R|\le2R$, hence $y+2<4R^2$. Altogether
$$
 \log_2(y+2)<2+2\max(242,87/\eta).
$$
The shortfall comparison extends this to all matches with maximum at most $\lambda$. At $64/15$ the parameter $\eta$ vanishes.

**Finiteness at the endpoint.** We can still use (2). If $m=n=0$, then $a=64k,v=15k$ and $b=64k',w=15k'$ for positive integers $k,k'$. With $t=\max(p^k,q^{k'})$, the relative gap measured against the larger ratio is at least $1/t$ but at most $2/(t^{15}-2)$, impossible. Otherwise, outside the initial range, (2) forces at least one base below $2^{87}$. There are finitely many choices of that base and its position. For each, [FIXED_BASE.md, Section 3](FIXED_BASE.md) rules out an infinite family with $v/a,w/b\ge15/64$. This last step relies on the earlier qualitative result, including its Subspace Theorem input. It supplies no explicit height cutoff at equality.

## 6. Exclusion strictly below 209/49

Suppose now that both normalized exponents are **strictly** below $209/49$. Then
$$
 49d<13v,\quad m>v/49,\quad d<13m,\quad d\equiv m\pmod4,\quad a=16d+m,
$$
and similarly on the other side. In particular $m,n\ge1$ and positive excess gives exponent at least 17.

We can always choose a first row with prime $p\le65536$ satisfying at least one of the following conditions.

* $d>0$ and $R<2^{242}$.
* $p^m<2^{47}$ for odd $p$, or $2^m<2^{87}$ for $p=2$.

Indeed with both excesses zero the tiny cases of Section 5 satisfy the second condition. In the initial range choose a positive excess if present. Then $p^{17}\le R<2^{242}$. In the large range with base 2 put it first in the computation, regardless of the proof labeling. For two odd primes with $m+n\ge3$, at least one base is at most $65536$, since two larger bases would give a product above $2^{48}$ in (2). The code uses the looser limit $2^{47}$ for each odd first power $p^m$.

The remaining possibility is $m=n=1$, so $d,f\in\{1,5,9\}$ and the degrees are 17, 81 or 145. For a common degree $a$ and larger base $p$, the relative gap is at least $1/p$, yet at most $2/(p^4-2)<1/p$ since $v\ge4$. For different degrees label them $a<b$. Then $b/a\ge145/81$. If $q>65536$, we get $(pq)^{81}>q^{226}/3^{81/a}>2^{44\cdot81}$ from $p^a>q^b/3$, violating (2). Thus a first row exists in every case.

## 7. Exact finite checks

For each first row every candidate must satisfy
$$
 |U-R|\le 2(R-1)/\max(1,p^v-2),\qquad
 (U-R)X_i=(j-i)(R-1),\qquad (U-R)X_j=(j-i)(U-1).
$$
The programs use original coordinates throughout. Both require $U\ne R$. Both allow extra representations of powers.

* [C++ and GMP](symmetric_gap.cpp) enumerates $(v,d)$ directly. For zero second excess let $t=q^w$. Since $t\mid X_i$, $|t-R^{1/4}|\le t|1-R/U|<2t/X_j\le6$. For positive second excess the code tabulates primes through 4096 under the initial cutoff or $q^n<2^{87}$. For larger bases the initial range requires $17\le b\le20$. The product range gives $1\le n\le7$, $b\equiv n\pmod{16}$ and $b<209n$. Integer roots at the top of each interval suffice, walking down to the lower endpoint.
* [Python audit](audit_symmetric.py) enumerates $(m,d)$, relaxes bit limits and uses the wider margin $4R/p^v$ for $p^v\ge4$ and $2R$ otherwise. For fourth powers at zero excess the root is below $2^{61}$ since either $U<2^{242}$ or $U=q^n<2^{87}$. For positive excess the table covers primes through 65536. Larger bases force $1\le n\le5$, so the audit generates their possible degrees directly. Floating point only initializes a root bound. Integer powers certify the bound and the final Newton root.

| Program | First rows | Candidate tests | Exact divisions by the gap |
| --- | ---: | ---: | ---: |
| [GMP log](symmetric_gap.log) | 132,706 | 1,714,827 | 0 |
| [Python log](audit_symmetric.log) | 145,698 | 57,666 | 0 |

The two numerators tested are $2(R-1)$ and $2(U-1)$ respectively. Either must be divisible by $|U-R|$ in a match, including adjacent positions. The counts measure work with repetitions. Both programs use the same analytic reduction. No pair survived, proving the proposed lower bound. Equality at $209/49$ is outside this enumeration.

Reproduce with GNU C++17, GMP, Python 3 and SymPy. Keep assertions enabled.

~~~sh
python3 check_symmetric.py
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all symmetric_gap.cpp -lgmpxx -lgmp -o /tmp/symmetric_gap
/tmp/symmetric_gap > /tmp/symmetric_gap.log && diff -u symmetric_gap.log /tmp/symmetric_gap.log
python3 audit_symmetric.py > /tmp/audit_symmetric.log && diff -u audit_symmetric.log /tmp/audit_symmetric.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks. Independent mathematical review is pending. The general two-power case remains open.
