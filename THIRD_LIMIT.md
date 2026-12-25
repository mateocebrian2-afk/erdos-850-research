# A three-position inequality and the obstruction at eight

25 December 2026 · Erdős #850 · Proposed mathematical argument for review

This note is independent of the numerical certificates. It works even without matching prime supports at the third position, except where explicitly stated. It uses no abc estimate.

## 1. Statement

As in [the companion note](THIRD_SUPPORT.md), take $X_i=x+i$, $Y_i=y+i$ with positive starts $x<y$ and positions $0,1,2$. Assume that two ratios $R=Y_j/X_j=p^a$, $U=Y_i/X_i=q^b$ have distinct prime bases and positive exponents, with $v=\nu_p(X_j)>0$, $w=\nu_q(X_i)>0$ and $|U-R|\ge2$. For the remaining position $k$ put $A=X_k$, $G=\gcd(A,Y_k)$. Use the orientation and integers $z,h,z_0,K$ of [§1 there](THIRD_SUPPORT.md). In particular $G/2\le K\le G$, $K\mid h$, $K\mid z-z_0$, $\gcd(K,pq)=1$. These facts only use the two ratios and their lower valuations.

Set

$$
 P=R+U-2=zh,\quad t=\frac{\log|z|}{\log P},\quad
 \alpha=\min(1,v/a),\quad \beta=\min(1,w/b),\quad
 g=\frac{\log G}{\log P}.
$$

**Proposed theorem.** Fix rational numbers $\lambda\ge1$ and $\eta>0$. For $\Lambda=\max(a/v,b/w)\le\lambda$, outside an effectively bounded range of $P$,

$$
 \boxed{\alpha+\beta+g^2\le t(1-t)+\eta.} \tag{1}
$$

The bound depends only on $\lambda,\eta$. It is not evaluated here. The proof first rules out an unbounded family on any single fixed algebraic curve. This permits use of one auxiliary polynomial in the dimension argument, even if all candidates share factors.

## 2. A fixed curve cannot contain arbitrarily large points

We have $P/4<R,U\le P$ and $\min(|z|,|h|)\ge(P/4)^{1/\lambda}/2$ by the elementary size estimate in [SEVEN.md, §3](SEVEN.md), valid also for real $\lambda\ge1$. Thus for large $P$ we may restrict $t$ to $[1/(2\lambda),1-1/(2\lambda)]$.

Fix a nonzero polynomial over $\mathbb Q$ and take a nonconstant irreducible factor $f(Z,H)$. Omit factors proportional to $1+(Z-1)H/2$ or $1+(Z+1)H/2$, which evaluate to positive ratios. Fix temporarily a real $\tau$ in the indicated compact interval. Write $c=\tau(1-\tau)$ and $d=d_\tau(f)$ for the maximum weight $\tau i+(1-\tau)j$ of a term $Z^iH^j$. Use the two substitutions

$$
 (Z,H)=\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right)
$$

with simultaneous signs. Measure local order by the smallest weight $i+\lambda j$ of a nonzero term $T^iS^j$ in each formal expansion. The degree and the local orders are additive on products by multiplication of their extremal parts.

**Strict restriction bound.** At least one of the two orders, say $r$, satisfies $r<d/c$. Here is the argument of [ORDER_LIMIT.md, §2](ORDER_LIMIT.md). Set $I=\lfloor d/\tau\rfloor$ and $J=\lfloor d/(1-\tau)\rfloor$. Restrict $f$ to $H=-2/(Z-1)$ and $H=-2/(Z+1)$ and clear denominators with the respective powers $(Z\mp1)^J$. Each polynomial is nonzero and of degree at most $I+J\le d/c$. Its multiplicity at $-1$ or $1$, respectively, is at least the corresponding order by setting $S=0$. Equality for both orders would force $I=d/\tau$, $J=d/(1-\tau)$ and the two restrictions before clearing to be

$$
 a_0\frac{(Z+1)^{I+J}}{(Z-1)^J},\qquad
 a_0\frac{(Z-1)^{I+J}}{(Z+1)^J}.
$$

The leading coefficient $a_0\ne0$ comes from $Z^I$ in $f(Z,0)$. The next Laurent coefficient at infinity is also common to both restrictions since no $Z^I H^j$ with $j>0$ is allowed. But the displayed forms give opposite coefficients $\pm a_0(I+2J)$. This proves strictness.

**Counting modulo the curve.** Let $V_D$ be the space of polynomials of degree $d_\tau\le D$. Its image modulo $(f)$ has dimension

$$
 \dim V_D-\dim V_{D-d}=\frac{dD}{c}+O(1).
$$

Indeed translate the smaller monomial triangle by an exponent $(i,j)$ of $f$ of weight $d$. The remaining monomials have first exponent below $i$ or second below $j$. Their count is $iD/(1-\tau)+jD/\tau+O(1)$. This argument works for irrational $\tau$ as well.

At the chosen sign let $\widehat f$ be the local expansion and let $J_N$ consist of series of order at least $N$. The dimension of $\mathbb Q[[T,S]]/(J_N,\widehat f)$ is

$$
 \#\{i+\lambda j<N\}-\#\{i+\lambda j<N-r\}
 =\frac{rN}{\lambda}+O(1)
$$

where the indices are nonnegative integers. Multiplication by $\widehat f$ raises order by exactly $r$, so the second count is the dimension of its image in the truncated ring. The same translation argument gives the last equality. It also covers $r=0$.

Choose rational $\delta>0$ with $(1+\delta)r<d/c$ and set $N=\lceil\lambda(1+\delta)D\rceil$. For large integer $D$ the first dimension exceeds the second. Substitution induces a linear map from the image of $V_D$ modulo $f$ to this local quotient. A nonzero kernel class gives a polynomial $B$ of degree at most $D$, not divisible by $f$, whose expansion satisfies

$$
 \widehat B-Q(T,S)\widehat f\in J_N
$$

for a rational polynomial $Q$, since only finitely many terms matter. Clear rational coefficients and powers of $1-T$ to obtain a polynomial of local order at least $N$. We may take $B$ integral by scaling.

At a point with $f(z,h)=0$, use $(T,S)=(X_j/(j-i),R)$ for the plus sign or $(-X_i/(j-i),U)$ for the minus sign. At the corresponding prime, $1-T$ is a unit for large $P$ since even at base 2 the lower valuation is at least $(\log_2 P-2)/\lambda$ at that base. For the plus sign each term has valuation at least $aN/\lambda-O(1)$, since $\nu_p(T)\ge v-\nu_p(j-i)$ and $v\ge a/\lambda$. The loss from the position difference occurs only at 2 and is bounded by the fixed degree in $T$. Clearing rational coefficients costs at most a fixed integer factor. Thus if $B(z,h)\ne0$ then

$$
 |B(z,h)|\gg R^{N/\lambda}\gg P^{N/\lambda}
$$

or the same bound using $U$. On the other hand $|B(z,h)|\ll P^{d_t(B)}$. Since $d_\tau(B)\le D<N/\lambda$, the contradiction holds throughout a neighborhood of $\tau$ for large $P$. Hence $B$ and $f$ both vanish. Coprimality gives only finitely many common points, effectively bounded by elimination in both variables.

Finitely many such neighborhoods cover the compact interval. To see effectivity without choosing irrational parameters, enumerate integral $B$, signs, rational $Q$, integers $N$ and closed rational intervals on which $d_t(B)<N/\lambda$ holds at both ends. Test nondivisibility and the truncated identity exactly. The argument guarantees a finite cover by intervals with strict margins. The coefficient sums, clearing factors and elimination polynomials give computable bounds. This proves the fixed-curve assertion.

## 3. Adding a third order

Suppose (1) fails. On the compact parameter box use lower rational approximations $u_1\le\alpha,u_2\le\beta$, both positive, and $s\le g$, $s\ge0$. For large $P$, $g\le1$ since $G\le A\le P$. At a fixed parameter value choose the approximations sufficiently close that

$$
 M=u_1+u_2+s^2>c=t(1-t),\qquad \sqrt{cM}<D<M.
$$

Choose $D$ rational. In the space of polynomials of $d_t$-degree at most $DN$, impose the following linear conditions for large integers $N$.

- In the plus expansion set to zero coefficients of weight $u_1 i+j<u_1 N$.
- In the minus expansion do likewise for $u_2 i+j<u_2 N$.
- In $F(z_0+T,H)$ set to zero coefficients of total degree below $sN$.

Counting monomials by rows gives $D^2N^2/(2c)+O(N)$ unknowns and at most $MN^2/2+O(N)$ conditions. A nonzero integer solution exists after clearing denominators. If its value is nonzero then the local bounds give

$$
 |F(z,h)|\gg R^{u_1 N} U^{u_2 N} K^{sN}
 \gg P^{MN}.
$$

Indeed $v/a\ge u_1$, $w/b\ge u_2$, the third order gives $K^{\lceil sN\rceil}$, and the loss at 2 is a fixed constant for the chosen polynomial. This contradicts the upper estimate $O(P^{DN})$. Vanishing is excluded for large $P$ by §2.

For uniformity take the compact set where $\alpha+\beta+g^2\ge t(1-t)+\eta$, with $\alpha,\beta\in[1/\lambda,1]$ and $0\le g\le1$. Lower approximations can be taken strictly smaller except at $g=0$, where $s=0$ works throughout. Each constructed polynomial still gives $d_{t'}(F)<MN$ on a neighborhood. A finite cover suffices. Effectively one can enumerate rational boxes with such polynomial witnesses and check coverage by subdivision, discarding boxes on which the strict reverse of the compact-set inequality holds. The fixed positive slack guarantees termination. This proves (1).

## 4. Consequences and limits of the method

For $0\le\sigma\le1$ rational and $G\ge A^\sigma$ we have $g\ge\sigma t-O(1/\log P)$. Therefore

$$
 \frac2\lambda\le t-(1+\sigma^2)t^2+\eta+O(1/\log P)
 \le\frac{1}{4(1+\sigma^2)}+\eta+O(1/\log P).
$$

Thus every fixed $\lambda<8(1+\sigma^2)$ gives effective finiteness in this family. For an integral third ratio this reaches every fixed cutoff below **16**. Under support matching, if $A$ is cube-free then $G\ge\operatorname{rad}(A)\ge\sqrt A$, giving every fixed cutoff below **10**. These are sufficient thresholds from the count. Optimality for three points and exclusion of the finite exceptions are separate questions.

At $\lambda=8$ any unbounded sequence would satisfy

$$
 \alpha,\beta\longrightarrow 1/8,\qquad t\longrightarrow 1/2,\qquad
 g\longrightarrow0.
$$

In particular under support matching the third radical would be $A^{o(1)}$, the reduced denominator $A^{1-o(1)}$, and the largest multiplicity of a prime in $A$ would tend to infinity. Indeed a bounded multiplicity $m$ would imply $\operatorname{rad}(A)\ge A^{1/m}$. The count alone gives no uniform improvement when $g$ tends to zero.

## 5. A necessary radical inequality slightly beyond eight

Assume full support matching and $\Lambda\le801/100$. Outside an effectively bounded range there must be coprime positive integers $a_0+b_0=c_0$ with $a_0\in\{1,2\}$, obtained from two upper entries, satisfying

$$
 c_0>\operatorname{rad}(a_0b_0c_0)^{7/2}.
$$

To see this take $\eta=10^{-6}$ in (1). Then

$$
 g^2+(t-1/2)^2\le 1/4-200/801+10^{-6}<0.018^2,
 \quad 100/801\le\alpha,\beta\le1/4+10^{-6}-100/801.
$$

We cannot have $a=8v$ and $b=8w$ simultaneously. If the smaller and larger eighth roots are $m<n$, then the gap is at least $8m^7$ but at most $2(m^8-1)/n$ by the placement identity at the larger ratio. Select the unequal side, denoted by $j$ for the next estimate. Since $\alpha=v/a$ on that side,

$$
 1/a\le |8\alpha-1|<0.0013,\qquad
 \operatorname{rad}(Y_j)=\operatorname{rad}(X_j)\le X_j/p^{v-1}\ll P^{t-\alpha+1/a}.
$$

Divide $Y_j,Y_k$ by their gcd (at most two) and take $b_0,c_0$ in increasing order with $a_0=c_0-b_0$. These numbers are pairwise coprime. Since $\operatorname{rad}(Y_k)\le G$,

$$
 c_0\gg P^{1+t}\ge P^{1.482}\ \text{up to a fixed factor},\qquad
 \operatorname{rad}(a_0b_0c_0)\le2\operatorname{rad}(Y_j)\operatorname{rad}(Y_k)
 \ll P^{t+g-\alpha+1/a}\le P^{0.4125}\ \text{up to a fixed factor}.
$$

Now $1.482>(7/2)\,0.4125$. For $\lambda=8$ the same argument gives lower limit at least 4 for $\log c_0/\log\operatorname{rad}(a_0b_0c_0)$ along a hypothetical unbounded sequence. No external radical inequality is assumed or proved here to rule out those triples.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed proof. Independent review is pending, particularly of the quotient argument in §2. The companion computer checks concern only the explicit theorem in [THIRD_SUPPORT.md](THIRD_SUPPORT.md).
