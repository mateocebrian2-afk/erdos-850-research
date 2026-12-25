# Two prime powers cannot both lie between four and 25/6 times the lower valuations

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive starts $x<y$ put $X_i=x+i$, $Y_i=y+i$ for $0\le i\le2$. Assume the corresponding prime sets agree at each position. Suppose two distinct positions have
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,
 \qquad v=\nu_p(X_j),\quad w=\nu_q(X_i).
$$
Both valuations are positive. The primes are distinct since only 2 can divide both lower entries, and at even endpoints the two valuations at 2 cannot both increase.

**Proposed theorem.** If $a\ge4v$ and $b\ge4w$, then
$$
 \boxed{\max\{a/v,b/w\}>25/6.}
$$
This includes equality at either end of the excluded interval. Neither prime is fixed. The positions can be adjacent or the endpoints, with no divisibility assumption at the third position. The argument below uses elementary identities and finite integer checks. It does not use any abc inequality, a bound on the smaller start, or the earlier computations.

**Combination with the previous work.** [PR 49](https://github.com/mateocebrian2-afk/erdos-850-research/blob/311e5e74ee8503891bd25fd926ab1c216b92393a/VARIABLE_BASES.md) gives $a<4v\Rightarrow b>6w$ and its symmetric counterpart without abc. Together the two proposals give the boxed conclusion for **all** matches with two pure ratios. In the upper entries at least one of the corresponding valuations would exceed $31/6$ times its lower value. Existence above the new bound is open.

## 1. Normalization and the finite initial range

Assume throughout the proof that
$$
 4v\le a\le25v/6,\qquad 4w\le b\le25w/6. \tag{1}
$$
Let $s=\gcd(X_j,X_i)\in\{1,2\}$. If $s=2$, label the positions so $p$ is odd. Write
$$
 X=X_j/s=mQ,\quad A=X_i/s=X-eh,\quad j-i=seh,
 \quad e=\pm1,\quad h\in\{1,2\}.
$$
Here $Q=p^v$, $p\nmid m$, $p\nmid h$ and $\gcd(X,A)=1$. Set
$$
 E=p^{a-4v},\quad R=EQ^4,\quad E^6\mid Q.
$$
The identity $X(R-1)=A(U-1)$ and coprimality give a positive integer $H$ with
$$
 R=1+AH,\quad U=1+XH=R+ehH,\qquad y-x=sXAH. \tag{2}
$$

For $Q\le2^{20}$, [high_small.py](high_small.py) uses the original positions. At zero excess it allows $R=Q^4$ for every integer $Q$ in range, even if not a prime power. At positive excess we have $v\ge6$ and $p\le10$. We include $p=2,\ldots,10$ and every possible $v,a-4v$ satisfying (1). From
$$
 (U-R)X_i=(j-i)(R-1)
$$
we have $0<|U-R|\le2(R-1)/\max(1,Q-2)$. The second ratio is a fourth power or has exponent at least 25 by (1). All such integer powers through $3\cdot16\cdot(2^{20})^4$ suffice since $E\le Q^{1/6}<16$. The exact division gives no positive integral placement for any of the six ordered position pairs. See Section 6 for counts and the second check.

## 2. A comparison in both directions

Henceforth $Q>2^{20}$. Then $0.99R<U<1.01R$ by (2). Put
$$
 W=q^{\nu_q(A)},\qquad F=U/W^4,\qquad
 \tau=\begin{cases}16&s=2,\\1&s=1.\end{cases}
$$
We have $q^w\le 2W$, with equality of $q^w$ and $W$ when $s=1$. Thus $F\le\tau q^{b-4w}\le\tau U^{1/25}$ by (1), since $b-4w\le b/25$. Also $W>1$ since $W=1$ would force $q=2,w=1,b=4$. Note that $h=2$ forces $\tau=1$.

Reducing $R=1+(mQ-eh)H$ modulo $Q$ gives $hH=KQ+e$. Here $K\ge0$, with zero impossible since then $h=H=e=1$ and $X=R$, contrary to $p\nmid m$. Expansion gives
$$
 n=\frac{hK-m}{Q}=e(mK-hEQ^2)\in\mathbb Z,\qquad p\nmid n,
$$
where $hK\equiv m\pmod p$. Set $N=|n|$, $J=h^2H-X-eh=nQ^2$. Interchanging the normalized entries and reversing $e$ gives
$$
 J+3eh=n'W^2,\qquad q\nmid n'. \tag{3}
$$
In particular $q\nmid h$, since $h=2$ means odd endpoints. All the divisions here use the valuations **after** removing $s$.

Consider the integer
$$
 I=N^2 U-E(J+3eh)^2=ehHN^2-6ehEJ-9h^2E. \tag{4}
$$
It is divisible by $W^4$ and is nonzero. Otherwise $N^2 F=E(n')^2$ would give $E=1$ at $p$ and $F=1$ at $q$. Then $|n|=|n'|$, so (3) would give $3h=N|Q^2\pm W^2|$, impossible since $Q>2^{20}$ and $Q,W$ are powers of different primes. Hence
$$
 |I|\ge U/F\ge U^{24/25}/\tau >0.99 E^{24/25}Q^{96/25}/\tau. \tag{5}
$$

Write $L=\min(m,hK)$, $B=h^2E$ and $\gamma=eh\,\mathrm{sgn}(n)$. Then
$$
 L(L+NQ)=BQ^2+\gamma N,\quad L\le h\sqrt E\,Q,\quad
 hH\le (NQ+L)Q/h+1.
$$
Indeed $m(hK)=h^2EQ^2+ehn$ and $|hK-m|=NQ$. The bound on $L$ uses $LNQ\ge hN$. By (4),
$$
 |I|/Q^2\le N^3/h+\sqrt E\,N^2+N^2/Q^2+7hEN. \tag{6}
$$
If $N\le10h\sqrt E$, the last sum is at most $1200h^2 E^{3/2}$. This contradicts (5) since $E\le Q^{1/6}$ and $0.99Q^{7/4}>1200h^2\tau$. For $N>10h\sqrt E$, (6) is less than $1.2N^3/h$. We conclude that
$$
 N>0.9(h/\tau)^{1/3}E^{8/25} Q^{46/75},
 \qquad N>1000,\qquad N>E^4/3. \tag{7}
$$
The last two inequalities use $Q>2^{20}$ and $Q\ge E^6$, respectively.

## 3. Bounding the signed remainder

Put $T=BQ-NL$. The quadratic equation gives
$$
 QT=L^2-\gamma N,\qquad p\nmid T,
 \qquad Q(TL+\gamma B)=L^3+\gamma T. \tag{8}
$$
Here $p\nmid L$ since $hK\equiv m\pmod p$, and $T\equiv-NL\pmod p$. Bounding $LNQ$ by $BQ^2+hN$ gives
$$
 N\le BQ/(1-h/Q),\qquad L\le BQ/N+h/Q<1.001BQ/N.
$$

**Small $L$.** Suppose $L\le32E$. Then $|T|\le L^2/Q+hN/Q<17E$ since $E^6\le Q$, $Q>2^{20}$. For $9E<L\le32E$, we have $|TL+\gamma B|\ge L-8E>L/9$. Equation (8) would give $Q<9L^2+34\le9216Q^{1/3}+34<Q$. For $L\le9E$ we have
$$
 |L^3+\gamma T|\le729E^3+34E\le763\sqrt Q<Q.
$$
Both sides of the last equation in (8) must vanish. It follows that $L^4=h^4E$, so $E=1$ and $L=h$. For $h=2$, $m$ is odd, and $K=1$ gives $A=2(Q-e)(Q^2+1)$ even, impossible at odd endpoints. For $h=1$ we have two cases.

* If $m=1$, then $A=Q-e$ and $U=Q^4+eQ^3+Q^2+eQ+1$ is odd. Every prime of $U$ divides $sA$ and hence divides 5, by reduction modulo $Q-e$. For $eQ\equiv1\pmod5$ the geometric sum is 5 modulo 25 by expansion at 1. This contradicts $U>5$.
* If $K=1$, then $H=Q+e$, $A=(Q-e)(Q^2+1)$ and $X\equiv-3e\pmod H$. Write $u=k-j$ at the third position, $z=X_k=sX+u$. Every odd prime of $z$ divides $y-x$ and neither selected lower entry, hence divides $H$ and $u-3se$. The pairs $(s,u)$ are $(1,e),(1,-2e),(2,-e)$, giving absolute values $2,5,7$. In the first case $z,Y_k$ are powers of 2. In the last they are powers of 7 since both entries are odd. In the second case both are odd when $Q$ is odd, and both have valuation one at 2 when $Q$ is even since then $4\mid Q$. Their only possible odd prime is 5. Thus $z\mid Y_k$ in all cases by support equality and $Y_k>z$. Consequently $z\mid u(R-1)=uAH$, and multiplication by $s$ gives $z\mid u(se+u)H$. This is impossible as $z>4H$ and $0<|u(se+u)|\le2$.

**Large $L$.** Now $L>32E$. Negative $T$ would imply $hN\ge Q$, hence $L\le hB+h/Q<32E$. Therefore $T>0$ and $NL=BQ-T<BQ$ gives $hN/Q<hB/L<1/4$. Equations (7) and (8) imply
$$
 \frac{L^2}{Q}<1.25 h^{10/3}\tau^{2/3}E^{34/25}Q^{-17/75},
 \qquad \frac34 TQ<L^2,\qquad
 T<1.25\max(2^{10/3},16^{2/3})+1/4<13.
$$
Here $E^6\le Q$ and $h=2$ forces $\tau=1$. The checks allow the slightly larger range $1\le T\le13$.

## 4. A second bounded integer

Define
$$
 Z=BL-NT,\qquad V=ZT-\gamma B^2.
$$
By (8),
$$
 ZL=T^2+\gamma BN,\qquad VN=BT^2-Z^2. \tag{9}
$$
In particular $V\ne0$. Indeed zero would imply $Z^2=BT^2$ and $T^4=h^2 B^3=h^8 E^3$. Since $p\nmid T$, we would have $E=1$, $T=h^2$ and $Z=\gamma h^2$. Thus $L=N+\gamma$ and $N(N+\gamma)=h^2(Q-1)$. For $h=2$ we have $Q,m$ odd and $N$ odd by its definition, making this impossible modulo 2. For $h=1$, (7) gives $N>1.7\sqrt Q$ since $Q>2^{20}$ and $\tau\le16$. This contradicts $N(N+\gamma)=Q-1$.

By $NL<BQ$, $L^2>3TQ/4$ and $L>880$, we have
$$
 |Z|\le T^2/L+hBN/L <1+4hB^2/(3T).
$$
Also $BT^2/N\le676E/N<6$ by $E^4<3N$ and $N>1000$. Squaring the estimate for $Z$ gives $Z^2<2+4h^2 B^4/T^2$, hence
$$
 0<|V|<7+12h^{10}/T^2. \tag{10}
$$

## 5. Turning the remaining variables into a finite calculation

For each choice of $h,\gamma,T,V$ the identities recover all other quantities from $E$:
$$
 B=h^2E,\quad Z=(V+\gamma B^2)/T,\quad N=(BT^2-Z^2)/V,
 \quad L=(Z+NT)/B,\quad Q=(T+NL)/B.
$$
Substituting gives the polynomial identity
$$
\begin{aligned}
 QV^2T^3={}& B^6\gamma^4+3B^4V\gamma^3-2B^3\gamma^2T^4
 +3B^2V^2\gamma^2\\
 &-3BV\gamma T^4+V^3\gamma+T^8. \tag{11}
\end{aligned}
$$
The [direct enumeration](high_large.py) uses $E^6\mid Q$. Thus $E\mid V^3\gamma+T^8$. If this constant is zero, divide (11) by $E$ to obtain $E\mid 3h^2V\gamma T^4$. Both divisor lists use a nonzero integer of absolute value below $2{,}000{,}000^2$ by (10), as also checked in the program. Trial division through two million therefore suffices. For each divisor, reconstruct the quantities in order, requiring integrality, (7)'s two simple lower bounds on $N$, $L>0$, $Q>2^{20}$ and $E^6\mid Q$. No row passes. This completes the proposed proof of the theorem.

**Different cutoff for the audit.** Independently, $E<100000$. Indeed suppose $E\ge100000$. In (11) the leading term is $h^{16}E^6$. The term $3B^4V\gamma^3$ is nonzero and has absolute value at most $3\cdot4^4\cdot12295\cdot8 E^4<0.008 E^6$. The sum of the absolute values of all later terms divided by the absolute value of this term is at most
$$
 \frac{2\cdot13^4}{3E}+\frac{12295}{E^2}
 +\frac{13^4}{E^3}+\frac{12295^2+13^8}{3E^4}<1/4.
$$
Thus the difference from the leading term is nonzero and smaller than $E^6$, contrary to $E^6\mid Q$. The [C++ audit](audit_high.cpp) tries 1 and every prime power below 100000. It evaluates (11) directly before any reconstruction of $N,L$. No integral $Q$ passes the size and divisibility conditions. All polynomial terms and partial sums have absolute value below $10^{36}$, within signed 128-bit arithmetic. The run also enabled the undefined behavior sanitizer.

## 6. Reproduction and limits

The programs share the proof. They use different enumerations and deliberately admit different supersets. The small audit uses only prime powers $Q$ and tests exact fourth-root intervals together with a separate list of powers of exponent at least 25. The main small script includes composite bases, deduplicates all powers and tests positive placements. The counts need not agree before the final test.

| Range | Check | Candidates | Survivors |
|---|---|---:|---:|
| $Q\le2^{20}$ | [Python](high_small.log) | 1,048,625 first ratios, 154 nearby pairs | 0 positive placements |
| $Q\le2^{20}$ | [C++](audit_high.log) | 82,307 prime-power rows, 65 nearby pairs with repetitions | 0 divisible placements |
| $Q>2^{20}$ | [Python](high_large.log) | 77,984 signed tuples, 1,423,586 divisors, 3,749 passing $N$ | 0 admissible $Q$ |
| $Q>2^{20}$ | [C++](audit_high.log) | 9,701 excess values, 360,726 constant-term passes | 0 admissible $Q$ |

Use Python 3.8 or later with the standard library and GNU C++17 with signed 128-bit integers. Run from the repository root.

~~~sh
for src in high_small high_large
do
  python3 "$src.py" > "/tmp/$src.log" || exit 1
  diff -u "$src.log" "/tmp/$src.log" || exit 1
done
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit_high.cpp -o /tmp/audit_high
/tmp/audit_high > /tmp/audit_high.log && diff -u audit_high.log /tmp/audit_high.log
~~~

The calculation places no upper limit on the primes in the theorem. It leaves open cases in which at least one exponent exceeds $25/6$ times its lower valuation. The proposed argument and implementations were developed with OpenAI ChatGPT (Codex, GPT-6) and await independent mathematical review.
