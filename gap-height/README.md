# Erdős #850 | A lower bound from the common difference, with all primes allowed to vary

27 December 2026 · Proposed partial result for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the argument and ran the finite checks. Independent mathematical review is pending.

## 1. Statement

Let $M>N\ge3$ be integers. For $h\in\{-1,0,1\}$ write $X_h=N+h$ and $Y_h=M+h$. Suppose $X_h$ and $Y_h$ have the same prime divisors at each position. Define

$$
g_h=\gcd(X_h,Y_h),\qquad \Delta=M-N,\qquad
T=\frac{2\Delta}{g_{-1}g_0g_1},\qquad
F_h=\frac{Y_h}{\gcd(X_h^2,Y_h)}.
$$

Here $T$ is a positive integer since the three gcds divide $\Delta$, with overlap limited to a factor 2 between the endpoints. Choose **any** two positions $i<j$, let $k$ be the remaining position and write $Z=F_iF_j$. All logarithms are natural. Put

$$
x=\log M,\qquad y=\log x,\qquad H=\frac{y^2}{\log y}
$$

for $M$ sufficiently large. Write $\operatorname{rad}(w)$ for the product of the distinct primes of $w$.

**Proposed theorem.** As $M$ tends to infinity through matches,

$$
\boxed{\log\left(\frac{Z^2\operatorname{rad}(Z)}{T^2}\right)
\ \ge\ \left(\frac{33}{112}-o(1)\right)H.} \tag{1}
$$

In particular, for every $\epsilon>0$ and all sufficiently large matches,

$$
\boxed{F_iF_j\ge\exp\left[\left(\frac{11}{112}-\epsilon\right)
\frac{(\log\log M)^2}{\log\log\log M}\right].} \tag{2}
$$

At least two of the three $F_h$ therefore satisfy the same bound with $11/224$ in place of $11/112$, by taking the two smallest and adjusting $\epsilon$. Also (2) holds for the product of all three $F_h$ after deleting the contribution of any one prime, even one chosen separately at each match. Indeed a prime contributes to at most one $F_h$. Only 2 can occur twice, and at least one of the two even upper endpoints has valuation one.

This strengthens the conclusion about every fixed power of $\log M$ in [the earlier pair argument](../cross-position/PAIR.md). The bound remains smaller than every fixed positive power of $M$. There are no assumptions on the prime sets, the multiplicity changes, or the squarefree parts. We give no numerical threshold for (1) or (2) and no resolution of the existence question.

### Method and attribution

Our analytic inputs are Theorems 2.1 and 2.5 in [Hector Pasten, *The largest prime factor of n² + 1 and improvements on subexponential ABC*, pp. 3–4](https://arxiv.org/pdf/2312.03566#page=3). These are unconditional results. We do not assume the abc conjecture. The strategy of separating large prime exponents and using a bound on their product is Pasten's, in particular §4 of that paper. His Theorem 1.4(i) already gives a bound of the order $\log Z\gg H$ once applied to the primitive triple in §2 below. We make the coefficient explicit in the asymptotic inequality by counting exponents at every threshold and using the third position through the common difference. Section 6 separates the contribution of the real argument from that of the local argument.

## 2. A primitive triple and the cost of the third position

Put $d=j-i$, $n=X_k$, $m=Y_k$, $g=g_k$ and $R=\Delta^2/(Y_iY_j)\in(0,1)$. Write $a_h=X_h/g_h$, $b_h=Y_h/g_h$ and $c_h=g_h/\gcd(g_h,b_h)$. By valuations,

$$
c_hY_h=F_hg_h^2,\qquad c_h a_h^2=F_h X_h^2/Y_h,\qquad
\operatorname{rad}(a_h)\mid c_h .
$$

Indeed $F_h=b_h/\gcd(b_h,g_h)$, and each prime of $a_h$ divides $g_h$ by matching but is absent from $b_h$. Then

$$
T^2 g^2 c_i c_j=4ZR<4Z. \tag{3}
$$

For $h=i,j$ define the integers $A_h=ZX_h^2/Y_h$. Thus $A_i=F_jc_i a_i^2$ and $A_j=F_i c_j a_j^2$. Expanding $X_h^2/Y_h=Y_h-2\Delta+\Delta^2/Y_h$ yields

$$
1\le A_j-A_i=dZ(1-R)<8ZN/M.
$$

Here $1-R<2(N+1)/(M+1)$. In particular $N>M/(8Z)$, $dZR$ is integral and $A_j-A_i\le2Z$. Write

$$
G=\gcd(A_i,A_j),\qquad U=A_i/G,\quad V=A_j/G,\quad D=V-U.
$$

Then $U+D=V$ is a triple of pairwise coprime positive integers. Its radical $\rho$ satisfies

$$
\rho=\operatorname{rad}(UDV)
\le \operatorname{rad}(Z)c_i c_j\,(2Z)
\le \frac{8 Z^2\operatorname{rad}(Z)}{T^2 g^2}. \tag{4}
$$

For the proof of (1) it is enough to work on any sequence with $L=\log(16Z)=O(H)$. Indeed $T^2<4Z$ gives $Z^2\operatorname{rad}(Z)/T^2>Z/4$, so a sequence violating (1) by a fixed positive margin must have this property. From here on we work on such a sequence. Since $G\le2Z$, $N>M/(8Z)$ and $g<2\sqrt Z$, we have

$$
\log U,\ \log V,\ \log n,\ \log m=x+O(L),\qquad
\log\rho=O(H),\qquad
\log\operatorname{rad}(nm)=\log\operatorname{rad}(g)=O(H). \tag{5}
$$

The first estimate applies separately to all four entries. In particular $x=e^y$ dominates every fixed power of $H$.

## 3. Counting prime exponents at every threshold

Write $\nu_p$ for the exponent of $p$ and $h(\cdot)$ for absolute logarithmic height. For an integer $w\ge1$ put

$$
r_w(u)=\#\{p:\nu_p(w)>\exp(uy)\},\qquad f_w(u)=\frac{\log y}{y}\,r_w(u)\qquad(0<u<1).
$$

We give the precise form of the counting argument. Let $q$ be a positive rational supported on primes with total $\sum\log p=O(H)$, with $h(q)=O(x)$. Let $\beta\ne0$ have degree at most two and $h(\beta)=O(H)$, possibly varying. Assume $\xi=q/\beta$ has positive height and $\xi\ne1$. Count the primes with $|\nu_p(q)|>\exp(uy)$ and denote their number by $r$. For fixed $u\in(0,1)$, either of the following hypotheses gives

$$
\liminf \frac{r\log y}{y}\ge b-u\qquad(0<u<b\le1). \tag{6}
$$

* At a real embedding, $-\log|1-\xi|\ge\exp((b-o(1))y)$.
* At a finite place of $\mathbb Q(\beta)$ above a prime $p$, with completion $\mathbb Q_p$ and $\log p=O(y)$, we have $\nu_p(1-\xi)\ge p\exp((b-o(1))y)$. The prime and the embedding can vary.

**Proof.** Generate a multiplicative group using the $r$ large-exponent primes and the single element

$$
\xi_0=\beta^{-1}\prod_{|\nu_l(q)|\le \exp(uy)}l^{\nu_l(q)} .
$$

Its height is $O(H\exp(uy))$. A torsion factor can be omitted from the generators modulo torsion. At least one nontorsion generator remains. We apply [Theorem 2.1 of Pasten, quoting Evertse–Győry](https://arxiv.org/pdf/2312.03566#page=3). For $m_0$ generators modulo torsion it bounds $-\log|1-\xi|_v$ by the product of their heights times

$$
K^{m_0}\log\max(e,h(\xi))
$$

at a real place, and by the same height product times

$$
K^{m_0}\frac{p}{\log p}\log\max(e,p\,h(\xi))
$$

in the specified local case, with $K$ absolute here since the degrees are bounded by two. At that place the left side is $\nu_p(1-\xi)\log p$. The factor $p$ therefore cancels against the local hypothesis. Since $h(\xi)=O(x)$, the remaining logarithmic factors cost at most $O(y+1)$ up to constants. By the arithmetic-geometric mean inequality applied to the $r$ prime heights we obtain, after taking logs,

$$
(b-u-o(1))y\ \le\ O(\log y)+r\log(C H/r)
$$

for some fixed $C>0$, with the last term interpreted as zero at $r=0$. If $r\le c y/\log y$ for fixed $0<c<b-u$, monotonicity of $v\log(CH/v)$ up to $CH/e$ bounds that last term by

$$
\frac{c y}{\log y}\log(Cy/c)=(c+o(1))y.
$$

This contradiction proves (6).

### The two real approximations

Apply (6) first to $q=U/V$, $\beta=1$. We have $1-U/V=D/V$ with $\log D=O(H)$. Thus $-\log(1-U/V)=x+O(H)$, and coprimality gives

$$
\liminf (f_U(u)+f_V(u))\ge 1-u. \tag{7}
$$

Next take $q=n/m$ and $\beta=1-\sqrt R$. Since $dZR$ is integral, $h(\beta)=O(L)$ and $\beta\ge1/(4Z)$. It is irrational since $Y_iY_j$ is a product of consecutive positive integers or $M^2-1$, neither a square. We have

$$
0<|n/m-\beta|=\frac{\Delta |m-\sqrt{Y_iY_j}|}{m\sqrt{Y_iY_j}}<4/M.
$$

The rational $n/m$ has height $\log(m/g)=x+O(L)$, hence $\xi$ has positive height eventually. Since $|\nu_p(n/m)|\le\nu_p(nm)$, (6) now yields

$$
\liminf f_{nm}(u)\ge 1-u. \tag{8}
$$

## 4. A prime from the third position

Measure the largest valuation relative to its prime by

$$
s_M=\max\left(0,\ \max_{p\mid nm}\frac{\log\nu_p(nm)-\log p}{y}\right).
$$

Since $\nu_p(nm)\le 2\log(M+1)/\log2$, pass to a subsequence on which $s_M\to s\in[0,1]$. First we get an expense in the radical. For every $v\in(s,1)$,

$$
\log g\ge\sum_{p\mid nm}\log p
\ \ge\ y\int_v^1 r_{nm}(u)\,du
$$

eventually, because $s_M\le v$ and $\log p\ge\log\nu_p(nm)-s_M y$. The first inequality uses matching. Divide by $H$, apply Fatou's lemma to (8), and let $v$ decrease to $s$. This gives

$$
\liminf \frac{\log g}{H}\ge\frac{(1-s)^2}{2}. \tag{9}
$$

The case $s=1$ is immediate. The second effect, on the two other positions, is

$$
\liminf f_U(u)\ge s-u,\qquad
\liminf f_V(u)\ge s-u\qquad(0<u<s). \tag{10}
$$

To prove this assume $s>0$. Choose a maximizing prime $p$, and let $w$ be whichever of $n,m$ has larger $p$-adic valuation. Then

$$
\nu_p(w)\ge \tfrac12 p\exp(s_M y),\qquad \log p=O(y).
$$

The main point is to keep the local norm equal to $p$, even though a quadratic target will be used. We give the details next.

## 5. Transferring the valuation through the common difference

Take either $h=i$ or $h=j$. Denote the other member of the pair by $h'$. Put $a=h-k$, $b=h'-k$, $J=1-R$ and $z=2n-Jm$. The common difference gives both

$$
n^2-2nm+Jm^2-R(a+b)m-Rab=0,\qquad
A_h/Z=z+a+Rb. \tag{11}
$$

The first is $(m-n)^2=R(m+a)(m+b)$. The second follows from the expansion of $X_h^2/Y_h$ in §2. Use the polynomials

$$
P_n(z)=z^2+R(a+b)z-RJab,\qquad
P_m(z)=z^2-4Rab.
$$

On (11), direct expansion gives

$$
P_n(z)=n\big((4-J)n-2Jm+2R(a+b)\big),\qquad
P_m(z)=m\big(4(2-J)n+(J^2-4J)m+4R(a+b)\big). \tag{12}
$$

Thus with $w$ chosen in §4,

$$
Q_w(X)=(dZ)^2 P_w(X/Z-a-Rb)
$$

has integral coefficients of size $O(Z^2)$, leading coefficient $d^2$, and $w\mid Q_w(A_h)$. Indeed $(dZ)^2$ clears the right sides of (12) as well.

The discriminants of $P_n,P_m$ are respectively $R[R(a-b)^2+4ab]$ and $16Rab$. These are nonzero since $0<R<1$ and the shifts are either $-1,1$ or of the same sign. The constants after substitution, before scaling, are $Ja^2$ and $(a-Rb)^2$. A zero is possible only when $R=1/2$. This case cannot persist for large $M$. If an odd prime divided $m$, it would divide $n$ by matching and hence divide $\Delta$, but it would be coprime to both $Y_i,Y_j$. This contradicts $2\Delta^2=Y_iY_j$. Therefore $n,m$ would both be powers of 2. Their ratio would have to be strictly between $1/4$ and $1/2$ for large $M$ by the second real approximation in §3, which is impossible for powers of 2.

We now have a quadratic with nonzero constant and nonzero integer discriminant of size $\exp(O(L))$. Its roots have height $O(L)$. Since $\log A_h=x+O(L)$, $Q_w(A_h)\ne0$ eventually. Extend $\nu_p$, normalized by $\nu_p(p)=1$, to an algebraic closure of $\mathbb Q_p$. Factoring the quadratic, some root $\lambda_h$ satisfies

$$
\nu_p(A_h-\lambda_h)\ge(\nu_p(w)-\nu_p(d^2))/2.
$$

If the root were outside $\mathbb Q_p$, both conjugate roots would be equally close to $A_h$, because the extended valuation is invariant under local conjugation. Their difference would then have at least the displayed valuation. The discriminant, $d^4$ times the squared difference, would have valuation at least $\nu_p(w)$, impossible since its logarithmic size is $O(L)$ and $\nu_p(w)\gg p\exp(s_M y)$. This proves that the root lies in $\mathbb Q_p$, including at $p=2$. In particular the induced place of $\mathbb Q(\lambda_h)$ has completion $\mathbb Q_p$.

Since $\lambda_h\ne0$ and $|\nu_p(\lambda_h)|\log p=O(L)$ by its height,

$$
\nu_p(1-A_h/\lambda_h)\ \ge\ p\exp((s-o(1))y).
$$

Apply (6) to $q=A_h/G$ with $\beta=\lambda_h/G$. This target has height $O(L)$ and degree at most two, and the quotient has positive height since $\log q=x+O(L)$. The prime support bound follows from (4). Taking $h=i,j$ in turn proves both inequalities in (10).

## 6. The coefficient

For every $u\in(0,1)$, (7) and (10) imply

$$
\liminf(f_U(u)+f_V(u))\ \ge\ \max(1-u,2(s-u)).
$$

Each prime of exponent $e$ contributes $\min(1,(\log e)/y)$ to the integral of the unscaled count on $(0,1)$. Thus, using coprimality and Fatou's lemma again,

$$
\begin{aligned}
\liminf \frac{1}{H}\sum_{p\mid UDV}\log\nu_p(UDV)
&\ge\liminf\int_0^1(f_U(u)+f_V(u))\,du\\
&\ge\int_0^1\max(1-u,2(s-u))\,du\\
&=\frac12+\frac12(2s-1)_+^2=:I(s).
\end{aligned}
$$

Here $v_+=\max(v,0)$. By [Pasten, Theorem 2.5](https://arxiv.org/pdf/2312.03566#page=4), also stated in [*Shimura curves and the abc conjecture*, §16.4](https://arxiv.org/pdf/1705.09251#page=69), applied to $U+D=V$, for each fixed $\delta>0$ the product of those exponents is at most $C_\delta \rho^{8/3+\delta}$. Letting the height tend to infinity first and then $\delta$ decrease to zero gives

$$
\liminf \frac{\log\rho}{H}\ge \frac38 I(s).
$$

Combining (4) and (9),

$$
\liminf\frac{\log(Z^2\operatorname{rad}(Z)/T^2)}{H}
\ge \frac3{16}\big(1+(2s-1)_+^2\big)+(1-s)^2. \tag{13}
$$

For $s\le1/2$ the right side is at least $7/16$. For $s\ge1/2$ it equals

$$
\frac{33}{112}+\frac74\left(s-\frac{11}{14}\right)^2.
$$

This proves (1) by subsequences. Since $Z^2\operatorname{rad}(Z)/T^2\le Z^3$, (2) follows. Using only (7) and ignoring the third-position term in (4) would give $1/16$ in (2). The increase to $11/112$ uses the common-difference equations in (11).

### Necessary behavior at the limiting coefficient

If $\log Z/H\to 11/112$, then necessarily

$$
s_M\to 11/14,\qquad \frac{\log g}{H}\to\frac{9}{392},\qquad
\log T+\log(Z/\operatorname{rad}(Z))=o(H).
$$

Indeed (13) has a unique minimizer, (9) must then be tight by (4), and the losses in passing from (1) to (2) must be negligible. By (10), for every fixed $0<u<11/14$ each of $i,j$ has at least

$$
(11/14-u-o(1))\,\frac{y}{\log y}
$$

distinct primes with a multiplicity decrease greater than $\exp(uy)$. To see this, apply (10) at any fixed $u'$ strictly between $u$ and $11/14$. In $A_h=F_{h'} c_h a_h^2$, the coefficient $F_{h'}c_h$ has log height $O(L)$, so an exponent above $\exp(u'y)$ in $A_h/G$ forces an exponent above $\exp(uy)$ in $a_h$. Let $u'$ decrease to $u$. This describes a necessary pattern only. We have no example attaining it.

[Exact checks](check.py) · [Output](check.log). Run `python3 check.py` here with Python 3 and SymPy (tested with 1.14.0). These checks cover algebra and finite instances. The asymptotic argument is analytic.
