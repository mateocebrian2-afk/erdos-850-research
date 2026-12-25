# A strict 21/5 bound for two prime-power ratios

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive starts $x<y$ write $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Suppose the corresponding prime sets agree at each position. Suppose two ratios at different positions are $R=Y_j/X_j=p^a$ and $U=Y_i/X_i=q^b$. Write $v=\nu_p(X_j)$ and $w=\nu_q(X_i)$. Both valuations are positive by support equality. If $p=q$, the shared prime must divide $j-i$, hence must be 2 at even endpoints. Both upper entries would then be divisible by 4, impossible at distance 2.

**Proposed exclusion.** If $a\ge4v$ and $b\ge4w$, then
$$
 \boxed{\max(a/v,b/w)>21/5.}
$$
Neither base is fixed. This covers all placements with an unrestricted third ratio. Together with [PR 49, Section 4](https://github.com/mateocebrian2-afk/erdos-850-research/blob/311e5e74ee8503891bd25fd926ab1c216b92393a/VARIABLE_BASES.md), which gives $a<4v\Rightarrow b>6w$ and its symmetric version, this implies the boxed inequality for all matches with two pure ratios. In particular at least one of the corresponding **upper** valuations exceeds $26/5$ times the lower one.

**A separate finiteness result.** For any fixed $21/5<\lambda<249/59$, the simultaneous conditions
$$
 4\le a/v\le\lambda,\qquad 4\le b/w\le\lambda
$$
give an explicit upper bound on $y$ in Section 6. The same finiteness conclusion for $\max(a/v,b/w)\le\lambda$ follows on adding PR 49. We have not excluded all pairs in this extra range. Neither result uses an abc inequality.

The earlier [25/6 proof](https://github.com/mateocebrian2-afk/erdos-850-research/blob/1da5c6f3a7a73faf19d151523018bb337537562e/HIGH_POWERS.md) used $E^6\mid Q$. At $21/5$ we have only $E^5\mid Q$. The new step is to remove the leading term in the polynomial for $Q$ and compare the nonzero remainder with the smaller of two powers of the same prime. We use the earlier algebra, not the earlier enumeration.

## 1. Parameters for both results

Take $59/13<r\le5$ and assume
$$
 4\le a/v\le4+1/r,\qquad 4\le b/w\le4+1/r.
$$
Set $s=\gcd(X_j,X_i)\in\{1,2\}$. If $s=2$ label the positions so $p$ is odd. Otherwise either labeling is allowed. Put
$$
 X=X_j/s=mQ,\quad A=X_i/s=X-eh,\quad j-i=seh,\qquad
 e=\pm1,\quad h\in\{1,2\}.
$$
Here $Q=p^v$, $E=p^{a-4v}$, $R=EQ^4$, $Q\ge E^r$, $p\nmid mh$. Since $X,A$ are coprime, there is a positive integer $H$ with
$$
 R=1+AH,\qquad U=1+XH=R+ehH.
$$
For $Q\le2^{32}$ we will use $E\le Q^{1/r}$ directly. Suppose now $Q>2^{32}$. Thus $0.99R<U<1.01R$. Let
$$
 W=q^{\nu_q(A)},\qquad F=U/W^4,\qquad \tau=s^4.
$$
Then $F\le\tau U^{1/(4r+1)}$ since $W\ge q^w/s$ and $b\le(4+1/r)w$. Also $W>1$ since $W=1$ would imply $q=2,w=1,b=4$. If $h=2$ then $\tau=1$.

Reducing $R$ modulo $Q$ gives $hH=KQ+e$ with $K>0$ (zero would give $X=R$). Expansion gives
$$
 n=(hK-m)/Q=e(mK-hEQ^2),\quad p\nmid n,\qquad
 J=h^2H-X-eh=nQ^2.
$$
Interchanging the normalized entries gives $J+3eh=n'W^2$ with $q\nmid n'$. Put $N=|n|$. The integer
$$
 I=N^2U-E(J+3eh)^2=ehHN^2-6ehEJ-9h^2E
$$
is divisible by $W^4$ and nonzero. Otherwise $N^2 F=E(n')^2$ would force $E=F=1$ by the valuations at $p,q$, then $3h=N|Q^2\pm W^2|$, impossible for distinct prime powers with $Q>2^{32}$.

Put $B=h^2E$, $\gamma=eh\,\mathrm{sgn}(n)$ and $L=\min(m,hK)$. The identities
$$
 L(L+NQ)=BQ^2+\gamma N,\quad L\le h\sqrt E\,Q,\quad
 hH\le(NQ+L)Q/h+1
$$
follow from the product and difference of $m,hK$. Consequently
$$
 \frac{0.99}{\tau} E^{4r/(4r+1)}Q^{(8r-2)/(4r+1)}
 <\frac{|I|}{Q^2}\le
 N^3/h+\sqrt E\,N^2+N^2/Q^2+7hEN. \tag{1}
$$
For the left side use $|I|\ge U/F$. If $N\le10h\sqrt E$, the right side is at most $1200h^2 E^{3/2}$. This is impossible since $E\le Q^{2/9}$, $(8r-2)/(4r+1)\ge34/19$, and $0.99Q^{34/19-1/3}>1200h^2\tau$. Thus the right side is below $1.2N^3/h$, giving
$$
 N>0.9(h/\tau)^{1/3} E^{4r/(3(4r+1))}Q^{(8r-2)/(3(4r+1))}. \tag{2}
$$

## 2. Bounding the two remainders

Set $T=BQ-NL$. As in Section 3 of the earlier proof,
$$
 QT=L^2-\gamma N,\quad p\nmid T,\quad Q(TL+\gamma B)=L^3+\gamma T,
 \qquad N\le BQ/(1-h/Q).
$$
Here $p\nmid L$ since $hK\equiv m\pmod p$. If $L\le32E$, then $|T|<17E$ since $|T|\le L^2/Q+hN/Q$.
For $9E<L\le32E$, we have $|TL+\gamma B|>L/9$ and hence $Q<9L^2+34\le9216Q^{4/9}+34<Q$. For $L\le9E$, $|L^3+\gamma T|\le763 Q^{2/3}<Q$. The latter case forces $TL+\gamma B=L^3+\gamma T=0$, so $L^4=h^4E$, $E=1$ and $L=h$. The **small $L$ argument of [HIGH_POWERS.md, Section 3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/1da5c6f3a7a73faf19d151523018bb337537562e/HIGH_POWERS.md)** excludes precisely this configuration. Its last two cases use support equality at the second and third positions respectively, independent of the exponent interval.

Now $L>32E$. A negative $T$ would imply $hN\ge Q$, then $L\le BQ/N+h/Q<32E$. Thus $T>0$, $NL<BQ$, $hN/Q<1/4$ and
$$
 \tfrac34 TQ<L^2<\tfrac54 TQ.
$$
Using (2) to bound $L<BQ/N$ gives
$$
 \frac34 T<\frac{L^2}{Q}
 <1.25 h^{10/3}\tau^{2/3} E^{(16r+6)/(3(4r+1))} Q^{-(4r-7)/(3(4r+1))}. \tag{3}
$$
The numerical coefficient including $h,\tau$ is below 13. In particular $T<16E^{2-r/3}$ by using $T<L^2/Q+1/4$ and $Q\ge E^r$. Since $T\ge1$, (3) also gives
$$
 Q<2^{22}E^8,\qquad
 Q<2^{20}E^{86/13}\ \text{if } r=5. \tag{4}
$$
Indeed $(16r+6)/(4r-7)<8$ and $(52/3)^{57/11}<2^{22}$. For $r=5$ use $(52/3)^{63/13}<2^{20}$. For $Q\le2^{32}$ the enumeration uses the initial range directly.

Let $Z=BL-NT$ and $V=ZT-\gamma B^2$. Directly,
$$
 ZL=T^2+\gamma BN,\qquad VN=BT^2-Z^2.
$$
If $V=0$, then $T^4=h^8 E^3$, whence $E=1$ since $p\nmid T$. This contradicts (4) for $Q>2^{32}$. For $E\ge2^{16}$ we have
$$
 0<|V|<2^{10} E^3/(\sqrt Q\, T^{3/2}). \tag{5}
$$
To see this, $N=(BQ-T)/L>0.8 B\sqrt{Q/T}$ and $T^2/L<1$ by $T<16\sqrt E$, $Q\ge E^{9/2}$. Thus
$$
 |Z|<1+4hB^2/(3T)<1.5 hB^2/T.
$$
Substituting in $|V|\le(BT^2+Z^2)/N$ gives (5) since $1.25 T^4+(2.25/0.8)h^2B^3<1024 E^3$.

## 3. Deleting the leading term

Substitute $Z=(V+\gamma B^2)/T$, $N=(BT^2-Z^2)/V$, $L=(Z+NT)/B$ into $Q=(T+NL)/B$. As in the previous note,
$$
 QV^2T^3=h^{16}E^6+P,
$$
where
$$
 P=3B^4V\gamma^3-2B^3\gamma^2T^4+S,\qquad
 S=3B^2V^2\gamma^2-3BV\gamma T^4+V^3\gamma+T^8. \tag{6}
$$
Since $Q,E$ are powers of the same prime, $\min(Q,E^6)$ divides $P$.

**Nonvanishing for $E\ge2^{16}$.** If $P=0$, then $Q=E^6$ since $p\nmid hTV$. Indeed $V\equiv-NT^2\pmod p$. We obtain $V^2T^3=h^{16}$. For $h=1$ we have $T=|V|=1$. For $h=2$, both are powers of 2 and $3\nu_2(T)+2\nu_2(V)=16$, whence $T\le16$, $|V|\le256$. In either case the leading term of $P$ dominates. Indeed, divide the sum of absolute values of the other terms by $3h^{11} E^4|V|$. This gives
$$
 \frac{2T^4}{3h^3 E|V|}+\frac{|V|}{h^5 E^2}
 +\frac{T^4}{h^8 E^3}+\frac{|V|^2}{3h^{10} E^4}
 +\frac{T^8}{3h^{11} E^4|V|}<1.
$$
The first fraction is at most $1/12$ (use $T=1$ for $h=1$), and each of the others is less than $1/16$ by $E\ge2^{16}$. This contradicts $P=0$.

**Specialize to $r=5$.** We have $T<16 E^{1/3}$ and $|V|<1024\sqrt E$. Bounding the six terms of $P$ in order gives
$$
 |P|\le 3\cdot2^{21} E^{9/2}+2^{25} E^{13/3}
 +2^{28} E^3+2^{31} E^{17/6}+2^{31} E^{3/2}+2^{32} E^{8/3}
 <2^{24}E^{9/2}
$$
for $E\ge2^{16}$, by dividing by $E^{9/2}$ and evaluating at $2^{16}$. This is at most $E^6$. Consequently $Q<E^6$ and
$$
 E^5\le Q\le |P|<2^{24} E^{9/2},\qquad E<2^{48},\qquad Q<2^{240}. \tag{7}
$$
For $E<2^{16}$ the same final size cutoffs follow from (4) or $Q\le2^{32}$. In all cases $R<2^{1008}$, and $U<3R$ since $|U-R|=|j-i|(R-1)/X_i$. Therefore **both ratios are below $2^{1010}$**, including when one base is 2.

## 4. A finite first list at 21/5

If a base is 2, put it first **for the computation**, using the height just proved with an allowable labeling. Every $R=2^a$ with $4\le a\le1010$ is included, with $Q=2^{\lceil5a/21\rceil}$ now a divisor of the actual lower entry. The identities used in the search are in the original coordinates.

Otherwise both primes are odd, and either labeling was available in Sections 1–3. Write $d=a-4v$ and $f=b-4w$.

* If $d=f=0$, let $z=\max(p^v,q^w)$ and put the larger ratio first. For $z\ge6$,
$$
 z^4-(z-1)^4>2(z^4-1)/(z-2).
$$
This follows by expansion at $z=6$. It contradicts $|U-R|=|j-i|(R-1)/X_i$ since $X_i\ge z-2$. It suffices to include $R=3^4,5^4$.
* If $d>0$ and $p>65536$, then $Q\ge E^5>2^{32}$. By (7), $v>5d$ would imply $p\sqrt E<2^{24}$, impossible. Thus $v=5d$, $R=(p^d)^{21}$. The same holds for $q$ if $f>0$ and $q>65536$. If both have this form, put $z=\max(p^d,q^f)$. The larger ratio has lower entry at least $z^5$. The relative gap is at least $1/z$ by $1-(1-1/z)^{21}\ge1/z$, but is less than $2/(z^5-2)$.
* If just one excess is zero, apply (4) on the zero side. Its lower prime power is at most $2^{32}$ because $E=1$ there. The other ratio is below $3\cdot2^{128}$ and has exponent at least 21, so its base is below 128.

Thus whenever positive excess occurs for an odd pair, we can put a positive-excess base $p\le65536$ first. Enumerate $E=p^d<2^{48}$ with $d\ge1$, and $Q=p^v$ starting at $E^5$ and below $2^{240}$. Include all $Q\le2^{32}$. Above that threshold require $Q^{13}<2^{260}E^{86}$ for $E<2^{16}$, or $Q^2<2^{48} E^9$ otherwise.

## 5. Two checks without a scan over starts

Every first row gives $Q\mid X_j$, $R$ known. The candidate $U$ is a fourth power or has exponent at least 21, since $b>4w$ implies $w\ge5$. Both checks allow composite bases for $U$.

**[C++ and GMP](fifth_gap.cpp).** For each row and each degree 4 or at least 21, take an exact integer root at the upper end of
$$
 |U-R|\le 2(R-1)/\max(1,Q-2).
$$
Walk down while the power is in the interval. Use $(U-R)X_i=(j-i)(R-1)$ for all six ordered pairs, require positive starts and $Q\mid X_j$, and test support equality for any survivors.

**[Python audit](audit_fifth.py).** The first list uses larger upper bounds, replacing the two cutoffs for $Q>2^{32}$ by $2^{21} E^7$ and $2^{25}E^4\lfloor2\sqrt E\rfloor$. For $U=t^4$ with $t=q^w$ use $t\mid X_i$ and
$$
 |t-R^{1/4}|\le t |1-R/U| < 2t/X_j\le6.
$$
This covers the zero-excess case at the second position. For positive excess, all degrees from 21 are included. Bases up to 256 are tabulated, and larger bases are tested by integer intervals. Floating point only initializes a root estimate which is corrected and certified by consecutive integer powers. The audit uses $(U-R)X_j=(j-i)(U-1)$ instead. No pair even gives an integral $2(U-1)/|U-R|$.

| Check | First rows | Candidate tests | Result |
| --- | ---: | ---: | --- |
| [GMP log](fifth_gap.log) | 38,850 | 19,221,195 degree tests, 17,869,418 nearby powers | 0 placements |
| [Python log](audit_fifth.log) | 43,898 | 569,507 second-ratio tests | 0 exact double divisions |

The checks share the mathematical reduction. The counts before exact division differ because both programs include extra candidates and the C++ count includes repeated representations. Reproduce with GNU C++17, GMP and Python 3.8 or later on a 64-bit Linux system.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all fifth_gap.cpp -lgmpxx -lgmp -o /tmp/fifth_gap
/tmp/fifth_gap > /tmp/fifth_gap.log && diff -u fifth_gap.log /tmp/fifth_gap.log
python3 audit_fifth.py > /tmp/audit_fifth.log && diff -u audit_fifth.log /tmp/audit_fifth.log
~~~

## 6. Effective finiteness beyond 21/5

Now $59/13<r<5$, $\lambda=4+1/r$. We show
$$
 \log_2 E < M_r=\max\{512,480/(13r-59)\},\qquad
 \log_2(y+2)<178+66 M_r. \tag{8}
$$
This argument does not use either finite enumeration. Assume $E\ge2^{M_r}$, so $Q>2^{32}$. By (5), $|V|<2^{10}E^{3/4}$, and $T<16E^{2-r/3}<16E^{1/2}$. The four terms of $S$ in (6) are bounded by
$$
 2^{28}E^{7/2},\quad 2^{31}E^{15/4},\quad 2^{31}E^{9/4},\quad
 2^{32} E^{4-4/39},
$$
respectively. The last uses $16-8r/3<4-4/39$. Thus $|S|<E^4/2$ and $0<|P|<2^{26}E^5<E^6$. Consequently $Q<E^6$ and $k=P/Q$ is a nonzero integer.

**First integer comparison.** The integer
$$
 kQ/E^4-3h^8\gamma^3V=-2h^8 T^4/E+S/E^4
$$
does not vanish. Otherwise $Q/E^4$, a power of $p$ larger than 3, divides $3h^8\gamma^3 V$, impossible since $p\nmid hV$. Hence $2h^8 T^4/E>1/2$, giving $T>2^{-3}E^{1/4}$. By (5), $|V|<2^{15}E^{3/8}$. Now the first term of $P$ has magnitude below $2^{28}E^{35/8}<Q/4$. Since $|S|<Q/4$ and $|P|\ge Q$, the second term gives
$$
 Q<2^{10} E^3 T^4. \tag{9}
$$

**Second integer comparison.** Since $Q^2/E^9$ is a power of $p$ larger than 2 and $p\nmid hT$, the following integer is also nonzero.
$$
 D_*=kV^2Q^2/E^9+2h^{24}T.
$$
Indeed $Q^2/E^9\ge E^{2r-9}>2$. Inserting $P$ from (6) and using $V^2QT^3=h^{16}E^6+P$ gives the cancellation
$$
 D_*=(3B^4V\gamma^3+S)V^2 Q/E^9-2h^8TP/E^6.
$$
The second term is bounded by $2^{39}E^{-1/2}<1/2$. For the first term, $|V|\ge1$ and $|S|<E^4/2$ give the first bound below, followed by (5) and (9).
$$
 \frac{2^{14}|V|^3 Q}{E^5}
 <\frac{2^{44}E^4}{\sqrt Q\, T^{9/2}}
 <2^{56}E^{(59-13r)/8}\le2^{-4}.
$$
The last comparison uses $Q\ge E^r$ and $T>2^{-5/2}E^{(r-3)/4}$. This contradicts $|D_*|\ge1$ and proves the first part of (8).

For $Q>2^{32}$, (4) gives $R<2^{88} E^{33}$. For $Q\le2^{32}$ use $R=EQ^4\le 2^{128}E$ directly. Both cases give $\log_2 R<88+33M_r$. Since $X_j\le 2R$ by the exact placement equation, $y+2<4R^2$, proving (8). For example $\lambda=4.22$ gives $r=50/11$ and $M_r=5280$. The resulting bound is far too large to treat as an exclusion. At $\lambda=249/59$ the last negative exponent becomes zero and the argument stops.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran both enumerations. Independent review is pending. The case of two arbitrary powers above these bounds remains open.
