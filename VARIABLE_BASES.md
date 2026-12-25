# A comparison of the two endpoints with both primes variable

25 December 2026 · Erdős #850 · Computer-assisted results proposed for review

Write $X_i=x+i$, $Y_i=y+i$ for positive integers $x<y$ with matching prime sets at each of the three positions. At two different positions suppose
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\quad w=\nu_q(X_i)
$$
with distinct primes $p,q$. Neither base is fixed. The third ratio need not be integral.

**Proposed results without an abc input.** If $a<4v$, then
$$
 \boxed{b>6w}.
$$
More precisely, for $0<\eta\le2$, the simultaneous conditions
$$
 a<4v,\qquad b\le(8-\eta)w
$$
imply $\log_2(p^v)<(64/\eta)^2$ and $\log_2(y+2)<2+8(64/\eta)^2$. In particular such pairs form a finite set even with **both primes varying**. All statements apply with the roles interchanged. We also obtain a pair of consecutive integers $C-1,C$ from the upper triple satisfying
$$
 \boxed{C>\operatorname{rad}((C-1)C)^4}.
$$
Here $\operatorname{rad}$ is the product of the distinct prime divisors. These results depend on the earlier [odd descent](ODD_DESCENT.md) and [two-power reduction](TWO_POWER_DEFICIT.md) and the short computation below. They do not use the fixed-base argument.

**External implications.** With the explicit abc inequality already used in the project we obtain a smaller uniform height cutoff for all shortfalls, without the hypothesis on $b/w$. Under a separate constant-free bound even for consecutive integers, no shortfall is possible. Section 6 separates these inputs. The case $a\ge4v$, $b\ge4w$ is not excluded.

## 1. What the middle entry forces

Suppose $a<4v$. The cited reductions give odd endpoints, $p\ge11$, $v\ge11$, $10a>39v$ and $10b>39w$. Set
$$
 e=(j-i)/2\in\{-1,1\},\quad B=x+1,\quad Q=p^v,\quad
 D=p^{4v-a},\quad M=Q/D.
$$
Thus $X_j=B+e=mQ$, $X_i=B-e$, $R=Q^4/D$, $M>D^9$ and $D^2\mid M$. Also $D\equiv1\pmod8$ by the odd-endpoint congruence, so $D\ge17$ and $Q>2^{38}$. Since the two lower endpoints are coprime, $H=(y-x)/(B^2-1)$ is a positive integer. We have
$$
 R=1+(B-e)H,\qquad U=1+(B+e)H=R+2eH.
$$
In particular $U>R/2$. As in Section 1 of [the descent](ODD_DESCENT.md), $2H=KQ+e$ with $K$ odd, $n=(2K-m)/Q$ is an odd integer and $N=|n|\ge1$. The key identity is
$$
 F=4H-B,\qquad F-3e=nQ^2. \tag{1}
$$
In fact $4H-B=2KQ+2e-mQ+e$. Applying the same identity at the opposite endpoint, with $W=q^w$, gives
$$
 F+3e=n'W^2,\qquad n'\in\mathbb Z. \tag{2}
$$
For clarity, $2H=K'W-e$ follows from $U=1+(B+e)H\equiv0\pmod W$. Writing $B-e=m'W$ and expanding $2U$ modulo $W^2$ gives $W\mid2K'-m'$ since $b\ge2w$. This proves (2) without a shortfall at $q$.

Put $G=\gcd(B,H)$. As $y+1=B+H(B^2-1)$, we have $G=\gcd(B,y+1)$. By support equality every prime of $y+1$ divides $G$. Reducing (1) modulo $G$ gives $nQ^2\equiv-3e$, while $Q^4=DR\equiv D$. Therefore
$$
 G\mid DN^2-9,\qquad
 \operatorname{rad}(y+1)\le\operatorname{rad}(DN^2-9)\le (DN^2-9)/4. \tag{3}
$$
Indeed $DN^2-9$ is positive and divisible by 8. This is the step that uses the middle support.

## 2. Controlling the auxiliary integer N

Write $L=\min(m,2K)$, $c=e\,\mathrm{sgn}(n)$. The descent equation is
$$
 L(L+NQ)=4MQ+2cN.
$$
Hence $L\le4Q/(DN)+2/Q<NQ/4$. In particular
$$
 m,2K\le5NQ/4,\qquad 2H\le NQ^2,\qquad
 H=\frac{R-1}{mQ-2e}>\frac{Q^2}{2DN}. \tag{4}
$$
For the last inequality use $mQ-2e<3NQ^2/2$ and $R-1>3R/4$.

We recall the recurrence from Sections 2–3 of [the descent](ODD_DESCENT.md). Start with $L_0=L$, $T_{-1}=4M$, $T_0=4M-NL$ and use
$$
 L_{r+1}=L_r-(D/4)NT_r,\qquad T_{r+1}=T_r-NL_{r+1}.
$$
Let $k$ be the first index with $|T_{k+1}|\ge |T_k|$. The earlier argument proves its existence and the nonvanishing integrality of $4^rL_r,4^rT_r$. **Section 3 below verifies $k\ge4$.** For $0\le r<k$ the recurrence gives $|T_{r-1}|>(1+DN^2/4)|T_r|$. Since $T_{k-1}=T_k+NL_k$ and $|T_k|<|T_{k-1}|$,
$$
 2|T_{k-1}|>N|L_k|\ge N4^{-k}.
$$
It follows that
$$
 M>\frac N8\left(\frac{DN^2}{16}\right)^k,\qquad
 \boxed{N^9<2^{19}Q/D^5}. \tag{5}
$$
Here $DN^2/16>1$ and $M=Q/D$. In particular
$$
 2DN^3Q^2<2^{22/3}Q^{7/3}D^{-2/3}
 <(Q^4/(2D))^{2/3}<U^{2/3}, \tag{6}
$$
using $Q>2^{24}$. Also $12D^2N^3<Q^2$, since $12D^2N^3<12\cdot2^{19/3}Q^{1/3}D^{1/3}$ and $D<Q$, $Q>2^{38}$.

## 3. Checking the four short minima

This finite check is independent of the sizes of $p,q$. At a minimum negate both coordinates if needed to make $T=T_k>0$. As in the previous proof, choose $P$ to be $L_k$ or $(D/4)NT-L_k$ so $P\ge DNT/8$, and put $Z=P-(D/4)NT$. Use the coordinates after any simultaneous negation. Set
$$
 u=4^k T,\qquad z=4^{k+1}Z,\qquad R_k=64\cdot16^k.
$$
Equation (5) in [the previous note](ODD_DESCENT.md) yields
$$
 u\ge1,\quad 1\le |uz|\le R_k/D,\qquad
 N=\frac{4Du^2-z^2}{Duz-cR_k/2}. \tag{7}
$$
The denominator is nonzero since $D>1$ is odd. For each $0\le k\le3$, allow **every** $D\equiv1\pmod8$ from 17 through $R_k$. Try both signs of $z,c$ and retain positive odd integral $N$.

* [Direct check](middle_minimum.py). For each $L_k=-Z$ or $L_k=Z+(D/4)NT$, invert the recurrence $k$ times using $T_{r-1}=T_r+NL_r$, then $L_{r-1}=L_r+(D/4)NT_{r-1}$. Recover $M=|T_0+NL_0|/4$. There is no positive integral $M$ divisible by $D^2$.
* [Modular audit](audit_middle_minimum.py). Enumerate factor pairs of $|uz|$ first. For $(j_0,z_0)=(k,-z)$ or $(k+1,z)$ we have $z_0=4^{k+1}L_{j_0}$. The first-order expansion from Section 4 of the earlier note gives
$$
 16u+\left(4(k+1)N-DN^3\sum_{i=1}^{j_0}i^2\right)z_0\equiv0\pmod{D^2}.
$$
Indeed $L_j\equiv L_0(1+DN^2j(j+1)/8)$ and $T_k\equiv-N\sum_{j=0}^kL_j$ modulo $D^2$ since $D^2\mid M$. The same expansion holds under simultaneous negation. Only the divisibility is used, so it remains valid at $k=0$ and small $D$. One row passes this congruence, with $k=j_0=3$, $D=17$, $u=13$, $z=593$, $N=17903$. The reflection requires $4\mid z$ when $j_0=k$, eliminating this row.

| $k$ | Rows of (7) | Positive odd $N$ | Positive integral $M$ | $D^2\mid M$ | Modular survivors after reflection test |
|---:|---:|---:|---:|---:|---:|
| 0 | 48 | 1 | 1 | 0 | 0 |
| 1 | 5,348 | 32 | 31 | 0 | 0 |
| 2 | 219,516 | 149 | 117 | 0 | 0 |
| 3 | 6,659,948 | 430 | 281 | 0 | 0 |

The two programs share (7) and the mathematical reduction. The $M$ column counts orientations after testing both choices of $L_k$. Reproduce with Python 3.8 or later and the standard library, comparing with the [direct log](middle_minimum.log) and [audit log](audit_middle_minimum.log).

~~~sh
python3 middle_minimum.py > /tmp/middle_minimum.log && diff -u middle_minimum.log /tmp/middle_minimum.log
python3 audit_middle_minimum.py > /tmp/audit_middle_minimum.log && diff -u audit_middle_minimum.log /tmp/audit_middle_minimum.log
~~~

## 4. Comparing the two integer squares

Set $J=F-3e=nQ^2$. We have $J^2=DN^2R$ and $(J+6e)^2=(n')^2q^{4w}$. Consider the integer
$$
 I=DN^2 U-(J+6e)^2=2eHDN^2-12eJ-36.
$$
It is nonzero. Otherwise $HJ^2=6FR$, by multiplying the equation by $R$ and using $J^2=DN^2R$. Since $R\equiv1\pmod H$, this forces $H\mid6F$ and $H\mid6B$. Hence $H\le6G<6DN^2$, contradicting (4) and $12D^2N^3<Q^2$.

Now (2), (4) and (6) imply
$$
 q^{\min(b,4w)}\le |I|\le 2HDN^2+12NQ^2+36
 <2DN^3Q^2<U^{2/3}=q^{2b/3}.
$$
The strict upper bound uses $12NQ^2+36<DN^3Q^2$. Thus $4w<2b/3$, proving **$b>6w$**. In particular two simultaneous shortfalls are impossible.

**A bound approaching eight.** Write $l=\log_2 Q$. The square-root estimate in the earlier note gives $\log_2 D<3+2\sqrt l$. Its equations (4) and (6) give, respectively,
$$
 \log_2 N<2+l/(2k),\qquad \log_2 N\le14+8k.
$$
Use the first for $k\ge\sqrt l/4$ and the second otherwise. Then $\log_2 N\le14+2\sqrt l$. Since $q^{4w}<2DN^3Q^2$ and $U>Q^4/(2D)$, we obtain
$$
 (8w-b)\log_2 q < 96+18\sqrt l. \tag{8}
$$
If $b\le(8-\eta)w$ with $0<\eta\le2$, the left side is at least $(\eta/8)\log_2 U>(3.8\eta/8)l$ by $a>3.9v$ and $l>38$. For $\sqrt l\ge64/\eta\ge32$, this would be at least $30.4\sqrt l$ while the right side is at most $21\sqrt l$. This proves the claimed bound for $Q$. Finally $X_j=(R-1)/H+2e\le R+1$, so $y+2\le R(R+1)+2<4Q^8$. This gives the height cutoff and proves finiteness in the indicated range with no abc input.

## 5. A consecutive pair of quality greater than four

Let $C=\max(Y_j,y+1)$ and $r=\operatorname{rad}((C-1)C)$. The entries are consecutive and $Y_j=mQ^5/D$. By (3),
$$
 r\le pm\operatorname{rad}(y+1)<pmDN^2/4.
$$
Using (4) and then (5),
$$
 \frac{C}{r^4}>
 \frac{4^4 Q^5}{p^4 m^3 D^5 N^{8}}
 \ge \frac{4^4(4/5)^3 Q^2}{p^4 D^5 N^{11}}
 >2^{-17}\frac{Q^{7/9}D^{10/9}}{p^4}
 \ge 2^{-17}p^{17/3}>1.
$$
Here $4^4(4/5)^3>2^7$, $7-19\cdot11/9>-17$, $v\ge11$, $D\ge p$ and $11^{17}>2^{51}$. Thus any shortfall requires a triple $1+(C-1)=C$ of quality $\log C/\log r>4$.

## 6. Two different external implications

**Effective finiteness for all shortfalls.** Use the [explicit abc input already described in this repository](EFFECTIVE_FINITENESS.md), now at $n=0$, so $C\le T r^2$ with $T=2^{2^{2^{90}}}$. Since $r^2<\sqrt C$, this yields
$$
 y+1\le C<T^2=2^{2^{2^{90}+1}}.
$$
The same bound covers $b<4w$ by interchanging positions. This improves the inner constant 102 of the earlier general cutoff to 90 **for this family**. It is still far beyond enumeration. The external input is the [Alpöge–Anonymous–Claude rational statement checked by Sutherland](https://math.mit.edu/~drew/alpoge-anon-claude/projects/11-abc-roth-subspace-class-groups/). See also [Rubinstein's description, Section V.4](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/). This note does not formally verify the new application.

**Conditional exclusion.** Even the inequality $C\le\operatorname{rad}((C-1)C)^4$ for consecutive integers $C-1,C$ with $C\ge2$ suffices to exclude every shortfall. In particular, assuming the stronger cubic bound stated in [Quanxi Ju, version 2, 18 December 2026](https://hexagonmath.org/2612.03879v2), both $a\ge4v$ and $b\ge4w$ follow without fixing either prime. The paper's deduction relies on an external spectral inequality. That interface has not been independently verified here. The effective statement with a large constant does not establish this constant-free conclusion.

Neither conclusion excludes two simultaneous powers above their respective thresholds. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran both short checks. Independent mathematical review is pending.
