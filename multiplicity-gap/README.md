# Erdős #850 | Simultaneous restrictions on increases and decreases

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and ran the checks. The original submission received [PARTIAL from Erdős Problem a Day](https://erdosproblemaday.com/submission/vzc4xr). This revision gives a direct divisibility proof for the crossed case at 2 in §3. The revision awaits review.

## 1. Four groups of changes

Suppose $M>N\ge3$, $X_h=N+h$, $Y_h=M+h$ and $X_h,Y_h$ have the same prime divisors at $h=-1,0,1$. Fix $i<j$ and let $k$ be the remaining position. Use

$$
g_h=\gcd(X_h,Y_h),\quad a_h=X_h/g_h,\quad b_h=Y_h/g_h,\quad
Q_h=\gcd(X_h^2,Y_h),\quad F_h=Y_h/Q_h,\quad Z=F_iF_j.
$$

Put $n=X_k$, $m=Y_k$, $g=g_k$, $\Delta=M-N$, $d=j-i$. Write $[w]_S$ for the part of $w$ supported on a fixed finite set $S$ of primes and $w^{(S)}=w/[w]_S$. The four integers of interest are

$$
(W_1,W_2,W_3,W_4)=(a_k,b_k,a_i^2,a_j^2).
$$

They record decreases and increases at $k$ and decreases at $i,j$, respectively. The squares put all four on the same scale.

**A. Simultaneous escape from fixed prime sets.** Along any sequence of matches with $M\to\infty$ and $Z=M^{o(1)}$, for every fixed $S$,

$$
W_\ell=M^{1+o(1)},\qquad
\boxed{\prod_{\ell=1}^4 W_\ell^{(S)}\ge M^{3-o(1)}}. \tag{1}
$$

In fact at least three groups each have $W_\ell^{(S)}\ge M^{1/2-o(1)}$. In each of these three groups the largest absolute multiplicity change outside $S$ tends to infinity. The three primes witnessing this can be taken distinct. The choice of groups may depend on the match.

There is also a power bound. If $0<\delta\le1$ is fixed, then for every $\epsilon>0$ and all sufficiently large matches,

$$
\boxed{\prod_{\ell=1}^4 W_\ell^{(S)}\le M^{3-\delta}
\quad\Longrightarrow\quad Z\ge M^{\,3\delta^2/(32+30\delta)-\epsilon}.} \tag{1a}
$$

For instance the exponent before subtracting $\epsilon$ is $3/62$ when the product is at most $M^2$. The proof sharpens [PR #98, Theorem B](../power-gap/README.md) at the prime 2.

**B. When the squarefree part of $Y_iY_j$ stays bounded, all four groups escape.** For each fixed squarefree $D$ and $S$, the condition $Y_iY_j=D T^2$ implies, for every $\epsilon>0$ and all sufficiently large matches,

$$
\boxed{\left[\prod_{h=-1}^1 X_hY_h\right]_S
 \le M^\epsilon\, Z N/M,\qquad
 (a_k b_k)^{(S)}\ge M^{2-\epsilon}/Z^2.} \tag{2}
$$

In particular $Z=M^{o(1)}$ now forces each $W_\ell^{(S)}=M^{1+o(1)}$. The bound on $D$ concerns the primes of **odd** exponent in $Y_iY_j$. All primes of even exponent and all primes in the changes are allowed to vary.

**C. An effective obstruction to a common scale of multiplicities.** No restriction on $D$ or any set of primes is needed. Take either of the following two lists of signed integers, indexed by primes,

$$
d_p=\nu_p(n/m)\qquad\text{or}\qquad d_p=\nu_p(a_i/a_j).
$$

The first combines both directions at $k$. The second compares the decreases at $i$ and $j$. For **each** list and every integer $1\le e\le 2\max_p |d_p|$,

$$
\boxed{e\le 2\,000\,000\left(\log(16Z)+
\sum_p\operatorname{dist}(d_p,e\mathbb Z)\log p\right).} \tag{3}
$$

Here and below logarithms are natural unless a base is given. As a consequence, if $\log Z=o(\sqrt{\log M})$, then in each list there are two changes whose absolute sizes and whose difference in absolute size all tend to infinity. Section 5 gives an effective separation. An arbitrary number of moving primes is allowed.

These are necessary conditions. They do not prove a positive power bound for unrestricted $Z$ or settle the existence question. Parts A and B use the Subspace Theorem and give no effective height threshold. Part C is independent of them.

## 2. Identities

We include the relevant facts of [PR #96, B1](../cross-position/PAIR.md). Write $c_h=g_h/\gcd(g_h,b_h)$. By valuations

$$
c_hY_h=F_hg_h^2,\qquad c_h a_h^2=F_hX_h^2/Y_h,\qquad
\operatorname{rad}(a_h)\mid c_h,\qquad\operatorname{rad}(a_h b_h)\mid g_h.
$$

Indeed $F_h=b_h/\gcd(b_h,g_h)$, and a prime of $a_h$ divides $g_h$ by matching but is absent from $b_h$. All three gcds divide $\Delta$, with overlap limited to one factor 2 between the endpoints. Hence $t=2\Delta/(g_i g_j g)$ is an integer and

$$
t^2g^2c_i c_j=4Z R<4Z,\qquad R=\frac{\Delta^2}{Y_iY_j}.
$$

The positive integers $A=F_jc_i a_i^2$, $B=F_i c_j a_j^2$ satisfy

$$
1\le B-A=d Z(1-R)< 8ZN/M.
$$

This follows by subtracting the identities $X_h^2/Y_h=Y_h-2\Delta+\Delta^2/Y_h$ and using $1-R<2(N+1)/(M+1)$. In particular $dZR$ is integral, $N>M/(8Z)$, $g^2<4Z$ and $c_i c_j<4Z$. Also $Q_h\mid g_h^2$.

If $Z=M^{o(1)}$, then $N=M^{1+o(1)}$, $g=M^{o(1)}$, and $g_h=M^{1/2+o(1)}$ for $h=i,j$ by $g_h^2=c_hY_h/F_h$. Thus all four $W_\ell$ are $M^{1+o(1)}$, whereas the radical of their product is at most $g c_i c_j\le4Z$.

## 3. Part A. Counting both even endpoints

We strengthen the quantity $H_S$ in [PR #98, §5](../power-gap/README.md) to

$$
H'_S=[nm X_i^2 X_j^2]_S.
$$

The distinction matters when the lower and upper entries divisible by 4 lie at opposite endpoints. We claim that along convergent subsequences with $z=\lim\log_M Z$, $\eta'=\lim\log_M H'_S$,

$$
z\ \ge\ 2-\tau+\frac{\tau^2-4}{4\tau}\left(1+\frac{\tau\eta'}{2(\tau-1)}\right),\qquad \tau>2. \tag{4}
$$

Here is the argument, with the change to the local elimination spelled out. We use §2 of the linked proof, including its fixed-curve lemma and application of the [p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). Choose integers $r\ge1$ and $L\ge2r$. In polynomials of total degree at most $L$ in two variables, impose at each $h=i,j$ the vanishing of the coefficients of $X_h^xY_h^y$ for $x+2y<2r$. These are translated coordinates in the two variables $N,M$. The remaining space has dimension

$$
b\ge (L+1)(L+2)/2-2r(r+1).
$$

Evaluate an integral basis of the rational space and scale by $2^{2r}/(Q_i Q_j)^r$. This gives an integral vector by §3 of the linked proof. For fixed $r,L$ the product of the absolute values of the basis forms over infinity and $S$ is eventually at least $M^{-\epsilon}$ for every $\epsilon>0$, even after independent rational basis changes at each place from finite lists. Only finitely many monomial orders occur.

At each place order the columns by decreasing absolute value of the evaluated monomials, and use elimination to obtain distinct leading columns. Each form is bounded by a constant times its leading monomial in that absolute value, including the common scalar. A nonnegative integer label of capacity $c$ (at most $c$ leading columns per value) has sum at least $b(b-c)/(2c)$, by filling the smallest values first. Put

$$
A_0=\frac{b(b-L-1)}{2(L+1)},\qquad A_1=\frac{b(b-L+r-1)}{2(L-r+1)},\qquad A_*=\min(A_0,A_1/2).
$$

At infinity the label $L-x-y$ gives total leading degree at most $Lb-A_0$. At an odd prime dividing $nm$, the exponents in $n,m$ each have capacity $L+1$, and both $Q_i,Q_j$ are units. This gives a gain of $A_0\nu_p(nm)$ in valuation. At an odd prime dividing $X_h$ for $h=i$ or $j$, let $\mu=\nu_p(X_h)$, $\sigma=\nu_p(Y_h)$ and $e_0=\min(2\mu,\sigma)$. Each leading column there contributes at least

$$
x\mu+y\sigma-r e_0\ \ge\ x(\mu-e_0/2)+(x+2y-2r)e_0/2
$$

after normalization, up to fixed coefficient costs. Each of $x$ and $x+2y-2r$ has capacity $L-r+1$ by the count in §5 of the linked proof. This gives $A_1\mu$. The odd cases are disjoint by matching.

At 2, the same arguments work up to bounded losses unless for some $h=i,j$ both $\nu_2(X_h)>1$ and $\nu_2(m)>1$. Indeed if $n$ or $m$ is a multiple of 4 and both $X_i,X_j$ have valuation at most one, use the $k$ expansion. Both $Q_i,Q_j$ have valuation at most two. If $X_h$ is a multiple of 4 and $m$ is not, use the $h$ expansion, since the other $Q$ has valuation at most two and $\nu_2(nm)\le2$. If every term counted in $H'_S$ has bounded valuation, integrality suffices.

**The crossed case.** Suppose $X_h$ and $m$ are both multiples of 4. Matching and the distinct shifts force $h,k$ to be opposite endpoints. Then $\nu_2(n)=\nu_2(Y_h)=1$ and the middle entries are odd. In particular $\nu_2(Q_iQ_j)=1$ and $\nu_2(nm X_i^2X_j^2)=1+\nu_2(m)+2\nu_2(X_h)$.

Expand in $X_h,m$ and use the same elimination, ordering by increasing monomial valuation. Consider a row with leading monomial $X_h^x m^y$. Write $C_x(t)$ for the coefficient of $X_h^x$ in this row, using $t$ as the formal variable for $m$. This nonzero polynomial has degree at most $L-x$. Two divisibilities hold in $\mathbb Q[t]$.

* In the original expansion in $X_h,Y_h$, the weight condition forces the exponent of $Y_h$ to be at least $a_x=\max(0,r-\lfloor x/2\rfloor)$. Since $Y_h=m+h-k$, every row after elimination still satisfies $(t+h-k)^{a_x}\mid C_x(t)$.
* For fixed $x$, each column $X_h^x m^\ell$ with $\ell<y$ comes strictly before the leading column since $\nu_2(m)>0$. Its coefficient vanishes, giving $t^y\mid C_x(t)$.

The two factors are coprime over $\mathbb Q$ because $h\ne k$. Hence $y+a_x\le L-x$. Since $x+a_x\ge r$, there are at most $L-r+1$ possible leading columns for fixed $x$, even after translation. For fixed $y$ the total degree bound alone gives at most $L+1$ choices of $x$. Applying both counts to the same leading columns gives a valuation gain of at least

$$
A_1\nu_2(X_h)+A_0\nu_2(m)-O_{r,L}(1)
\ \ge\ A_*\nu_2(nm X_i^2X_j^2)-O_{r,L}(1).
$$

Combining all places gives

$$
(Q_iQ_j)^{rb}(H'_S)^{A_*}\ll M^\epsilon(M+1)^{Lb-A_0}.
$$

Take the height limit first, then let $r\to\infty$ with $L/r\to\tau>2$. The lower limits of $A_0/(rb)$ and $A_* /(rb)$ are at least $(\tau^2-4)/(4\tau)$ and $(\tau^2-4)/(8(\tau-1))$, respectively. This gives (4).

If $z=0$, the right derivative of the bound at $\tau=2$ is $(\eta'-1)/2$, hence $\eta'\le1$. Since $\prod_\ell[W_\ell]_S\le H'_S$, this proves (1). The second largest of the four $[W_\ell]_S$ is at most $M^{1/2+o(1)}$, so the three smallest yield the claimed individual lower bounds outside $S$. We can enlarge $S$ by 2. A prime then appears in at most one group, by coprimality within $k$ and disjointness between positions. If the largest absolute change in any one of these three groups were bounded by $C$ on a subsequence, its outside part would be at most $(4Z)^{2C}=M^{o(1)}$, a contradiction. This proves the assertion with three distinct primes.

For (1a) observe that

$$
\prod_{\ell=1}^4 W_\ell
=\frac{nm (X_i X_j)^2}{g^2 g_i^2 g_j^2}
\ge \frac{nm (X_i X_j)^2}{4\Delta^2}
\gg N^5/M.
$$

Since $N>M/(8Z)$, the hypothesis of (1a) gives $\eta'\ge 1+\delta-5z$ on every convergent subsequence. Take $\tau=2+\delta/2$ in (4). The right side is $C(\eta'-\Phi)$ with

$$
C=\frac{\tau^2-4}{8(\tau-1)}\ge\frac{3\delta}{16},\qquad
\Phi=1+\frac{(\tau-2)(5\tau-2)}{\tau(\tau+2)}\le1+\delta/2.
$$

Here $\tau\le5/2$ and $\tau(\tau+2)-(5\tau-2)=(\tau-1)(\tau-2)$. Thus $z\ge C(\delta/2-5z)$, giving $z\ge3\delta^2/(32+30\delta)$. Taking subsequences of any infinite family of exceptions proves (1a).

## 4. Part B. A fixed squarefree part

Fix $D$ with $Y_iY_j=D T^2$. Necessarily $D>1$, since two consecutive positive integers here have nonsquare product, and so do the endpoints $M^2-1$. In lowest terms put

$$
\frac pq=\frac{DT}{Y_i}=\sqrt{\frac{D Y_j}{Y_i}},\qquad
\frac uv=\frac{\Delta}{DT}.
$$

Now $R=D u^2/v^2$, so $v^2\mid dDZ$ by integrality of $dZR$ and coprimality. Also $0<u<v/\sqrt D$. Since $q^2\mid Y_i$,

$$
\ell=p^2-Dq^2=\frac{Dd q^2}{Y_i}\in[1,Dd]\cap\mathbb Z.
$$

For the three offsets put $P_h=Dd q^2+(h-i)(p^2-Dq^2)$ as a binary quadratic form in $p,q$. Then

$$
P_h=\ell Y_h,\qquad vP_h-uDd\,p q=\ell v X_h.
$$

Choose a fixed integer $f\ge3$. Use the primitive integer vector of $2(f+1)$ values

$$
a\,p^j q^{f-j}\qquad (a=u,v,\quad 0\le j\le f).
$$

Its norm is polynomially bounded in $M$ for fixed $D,f$, since $q^2\le Y_i$, $p^2\le D Y_j$, $v^2\le dDZ$ and $Z\le (M+1)^2$. At infinity take all products of one of $u,v-\sqrt D\,u$ with one of $(p-\sqrt D\,q)^j q^{f-j}$. These give independent algebraic linear forms. Their product in absolute value is

$$
\big(u(v-\sqrt D\,u)\big)^{f+1}
\big(q|p-\sqrt D\,q|\big)^{f(f+1)}
\ll_{D,f} (ZN/M)^{f+1},
$$

since $q|p-\sqrt D\,q|\le\ell/\sqrt D$, and $u(v-\sqrt D\,u)\le v^2(1-R)\ll_D ZN/M$.

For each prime $\pi\in S$ separately choose $h$ maximizing $\nu_\pi(X_h)$ and $l$ maximizing $\nu_\pi(Y_l)$. Use both

$$
vP_h-uDd\,p q,\qquad vP_l
$$

multiplied by every monomial of degree $f-2$ in the two numerator and denominator variables $p,q$. These $2(f-1)$ forms are independent as polynomial expressions. In a linear relation the coefficient of $u$ first kills the entire first block, and then the second block vanishes. Complete to a basis using coordinate forms. Since at most a factor 2 per triple is missed by selecting maxima, the finite product is

$$
\ll_f \left[\prod_h X_hY_h\right]_S^{-(f-1)}.
$$

Apply the Subspace Theorem as in §3. Here the exceptional planes still have to be checked, since the vector is in new variables. A nonzero rational relation gives $cP(x)+Q(x)=0$ for fixed polynomials not both zero, with $x=p/q$, $c=u/v$. On this curve

$$
Y_i=\frac{dD}{x^2-D},\qquad \Delta=c x Y_i.
$$

Its image therefore lies in a fixed algebraic curve or a finite set. Indeed on each irreducible component meeting the domain of the map the two rational functions have transcendence degree at most one together. The fixed-curve lemma of [PR #98, §2](../power-gap/README.md) excludes infinitely many matches there. We obtain, for any $\delta>0$,

$$
\left[\prod_h X_hY_h\right]_S^{f-1}\ll_{D,S,f,\delta}
 M^\delta (ZN/M)^{f+1}.
$$

Taking $f$ sufficiently large and then $M$ sufficiently large proves the first inequality of (2), since $1/8<ZN/M\le(M+1)^2$. Finally

$$
(a_k b_k)^{(S)}
=\frac{nm}{g^2[a_k b_k]_S}
\ge \frac{nm}{4Z[\prod_h X_hY_h]_S}.
$$

Use $nm\gg NM$ and the first inequality with a smaller $\epsilon$ to absorb the constant. This proves (2). Finitely many choices of $D$ are allowed by taking a maximum over the exceptional thresholds.

## 5. Part C. Obstruction to a common scale, for moving primes

Let $x=\log(M+1)$ and $L=\log(16Z)$. We first prove the following statement for either $r_0=n/m$ or $r_0=a_i/a_j$. Write $h$ for absolute logarithmic height, so $h(P/Q)=\log\max(P,Q)$ for coprime positive integers. If

$$
r_0=T V^e,\qquad T,V\in\mathbb Q_{>0},\quad V\ne1,\quad e\ge1\text{ integral},
$$

then

$$
e\le 2\,000\,000\,(L+h(T)). \tag{5}
$$

The rational factor $T$ is arbitrary. To see the relevance to the two lists, for each prime round $d_p/e$ to a nearest integer $m_p$, rounding half-integers away from zero. Set $V=\prod p^{m_p}$ and $T=\prod p^{d_p-em_p}$. If $e\le2\max|d_p|$ then $V\ne1$. Also $h(T)\le\sum_p\operatorname{dist}(d_p,e\mathbb Z)\log p$, proving (3) from (5).

### 5.1. Two approximations

The quadratic target for $n/m$ is $\beta=1-\sqrt R$, and the target for $a_i/a_j$ is $\beta=\sqrt{F_i c_j/(F_j c_i)}$. Each is positive of degree at most two and $h(\beta)\le L$. For the first, $dZR$ is integral, both conjugates are positive and $\beta$ satisfies $dZ(X-1)^2-dZR=0$, so $2h(\beta)\le\log(2dZ)$. For the second, the numerator and denominator of $\beta^2$ are at most $4Z^2$ before reduction.

In the first case $\beta=(1-R)/(1+\sqrt R)\ge 1/(4Z)$ and

$$
|n/m-\beta|=\frac{\Delta |m-\sqrt{Y_iY_j}|}{m\sqrt{Y_iY_j}}
\le\frac{2\Delta}{(M-1)^2}<\frac4M.
$$

The ratio $n/m$ cannot equal the irrational $\beta$. In the second case $(r_0/\beta)^2=A/B<1$ and

$$
1-A/B<1-(X_i/X_j)^2<4/N<32Z/M.
$$

Thus in either case, if $x\ge16L$, the nonzero real form $\Lambda=e\log V-\log(\beta/T)=\log(r_0/\beta)$ satisfies

$$
0<|\Lambda|\le64 Z/M,\qquad -\log|\Lambda|\ge x/2. \tag{6}
$$

### 5.2. The two-logarithm bound

We use [Laurent–Mignotte–Nesterenko, as stated by Heuberger, Pethő and Tichy, Theorem 2.3](https://me.aau.at/~cheuberg/publications/pdf/quartic.pdf#page=6). For multiplicatively independent positive algebraic $\gamma_1,\gamma_2$ in a field of degree $D_0=[\mathbb Q(\gamma_1,\gamma_2):\mathbb Q]$, take

$$
H_j\ge\max(h(\gamma_j),|\log\gamma_j|/D_0,1/D_0),\qquad
b'\ge\frac{e}{D_0 H_2}+\frac{1}{D_0 H_1}.
$$

The theorem gives for $\Lambda=e\log\gamma_1-\log\gamma_2$

$$
-\log|\Lambda|\le24.34 D_0^4 H_1 H_2
\max\{\log b'+0.14,21/D_0,1/2\}^2.
$$

Always $e\log2\le e h(V)\le x+h(T)$. This proves (5) immediately when $h(T)\ge x$ or $x<16L$. Otherwise $e<3x$. Suppose for a contradiction that $y=e/(L+h(T))>2\,000\,000$. Use $\gamma_1=V$, $\gamma_2=\beta/T$ and

$$
H_1=4x/e,\qquad H_2=L+h(T),\qquad b'=y+1.
$$

These parameters suffice by $h(V)\le2x/e$ and the elementary height inequalities $h(\beta/T)\le h(\beta)+h(T)$ and $|\log\gamma|\le D_0 h(\gamma)$ for positive $\gamma$ in this field.

If the two numbers are independent, (6) and $D_0\le2$ imply

$$
y\le 3116\max\{\log(y+1)+0.14,21\}^2 .
$$

This fails at $2\,000\,000$ and thereafter. The ratio of the right side to $y$ decreases on this interval, by differentiation on the two branches.

In the first approximation no nonzero power of $\beta/T$ is rational, since its two positive conjugates are distinct. Thus dependence is possible only in the second approximation, where $(\beta/T)^2$ is rational. In that case $V$ and $(\beta/T)^2$ are integer powers of a common rational number $q>1$, by taking a primitive generator of their line of prime-exponent vectors. This includes $(\beta/T)^2=1$. Now $2\Lambda$ is a nonzero integer multiple of $\log q$. Hence

$$
|\Lambda|\ge \tfrac12\log q\ge \tfrac12\exp(-h(q))\ge \tfrac12\exp(-2x/e)
$$

since $h(q)\le h(V)$ and $\log(P/Q)\ge 1/P$ for integers $P>Q\ge1$. This contradicts (6) for the assumed $e>2\,000\,000L$. This proves (5).

### 5.3. Two separated magnitudes in each list

Put $D_*=\max_p |d_p|$ and $E_*=\max_p\min(|d_p|,D_*-|d_p|)$ separately for each list. The total $\sum_{d_p\ne0}\log p$ is at most $L$ by §2. For $x\ge16L$ we also have $h(r_0)\ge x/4$. In the first case $m/g\ge (M-1)/(2\sqrt Z)$. In the second $\gcd(a_i,a_j)\le2$ and

$$
a_i/2\ge\frac{N-1}{4\sqrt{Z(M+1)}}\ge \frac{\sqrt{M+1}}{60 Z^{3/2}}.
$$

Thus $D_*L\ge x/4$. Applying (3) with $e=D_*$ gives the explicit bounds

$$
D_*\ge\frac{x}{4L},\qquad
\boxed{E_*+1\ge\frac{x}{8\,000\,000\,L^2}.} \tag{7}
$$

If $L=o(\sqrt x)$, a prime attaining $E_*$ has magnitude tending to infinity and differing from the maximum by a quantity tending to infinity. Within the second list each nonzero magnitude comes from just one decrease, since an odd prime cannot occur at two positions and one of two even lower endpoints has valuation one. The two primes in each list may vary freely. There is no assertion that one prime must occur in each direction.

For another application, if in either list every $d_p$ is within $C$ of a multiple of one positive integer $e$, and the nearest multipliers have absolute value at most $K$, then $D_*\le Ke+C$. If $e>2D_*$ we have $D_*\le C$. Otherwise (3) gives $e\le2\,000\,000(1+C)L$. For fixed $C,K$ this yields $\log M\ll_{C,K}(\log(16Z))^2$, even with arbitrarily many prime bases.

[Consistency checks](check.py) · [Output](check.log). Run `python3 check.py` in this directory. The checks test finite instances of the algebra and constants. They do not prove the asymptotic statements.
