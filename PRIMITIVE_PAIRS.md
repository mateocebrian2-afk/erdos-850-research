# Primitive valuation pairs in the three-term Erdős–Woods problem

26 December 2026 · Erdős #850 · Proposed partial theorem for review

The main application is [Theorem C](#7-four-independent-ratios-modulo-cubes-and-squares). The four adjacent ratios of a hypothetical matching pair are independent both modulo squares and modulo cubes. In particular neither the product nor the quotient of the two triple products can be a rational cube. The argument for cubes uses a result about arbitrary pairs of short intervals, proved first.

## 1. Statements

Put $n\ge 2^{27}$, $m>n$, $d\in\{1,2\}$, all integers, and
$$
a=\frac{n+d}{n},\qquad b=\frac{m+d}{m}.
$$

**Theorem A.** For every odd prime $k$, the two classes of $a,b$ are independent in $\mathbb Q_{>0}^{\times}/(\mathbb Q_{>0}^{\times})^k$. This statement requires no support hypothesis. In other words, $a^u b^v$ is a rational $k$-th power only if $k$ divides both integers $u,v$.

**Theorem B.** Suppose also that $n,m$ have the same prime support, and likewise $n+d,m+d$. Then
$$
\boxed{\displaystyle\sum_p\mathbb Z\big(\nu_p(a),\nu_p(b)\big)=\mathbb Z^2.}
$$
In particular, the gcd of all the two-by-two minors of those rows is one. The assertion concerns the whole set of minors. It does not assert that a particular minor has absolute value one. Moreover at least one of the two positions has two primes with different ratios of upper to lower valuations.

In a matching triple $N+i,M+i$ for $i=-1,0,1$, take any pair of positions, and also take $n=N^2-1,m=M^2-1,d=1$. The last choice works because the two endpoint products have equal supports, and so do the two central squares. Section 7 gives consequences for all three positions. Applying the results to all possible matches relies on the earlier [smaller-start exclusion through 140 million](middle_reconstruct_100_140M.log), which we did not rerun.

The [previous result on changes](THUE_RANK.md) excludes two individual upper/lower ratios that are both $k$-th powers. Here arbitrary combinations of the two step ratios are controlled, including their product. We do not claim a solution of #850 or priority over other literature.

## 2. Two logarithms and the initial reduction

We use the rational case of the Laurent–Mignotte–Nesterenko estimate as stated in [C. Heuberger, A. Pethő and R. F. Tichy, *Complete solution of parametrized Thue equations*, Theorem 2.3, p. 6](https://me.aau.at/~cheuberg/publications/pdf/quartic.pdf#page=6). For multiplicatively independent positive rationals $\gamma_1,\gamma_2$, let $h_i$ be at least one and at least the logarithm of the larger reduced numerator or denominator of $\gamma_i$. For positive integers $b_1,b_2$ and $b'\ge b_1/h_2+b_2/h_1$, it gives
$$
\log|b_2\log\gamma_2-b_1\log\gamma_1|
\ge -24.34 h_1h_2\max(21,\log b'+0.14)^2. \tag{1}
$$
All logs are natural.

Neither $a$ nor $b$ is a proper rational power. Their reduced numerators and denominators differ by at most two, whereas consecutive positive integer powers of the same degree at least two differ by at least three. In particular the gcd of the signed prime valuations of $a$ is one.

Suppose Theorem A fails. Neither coefficient of a nonzero relation can vanish modulo $k$. Multiply the relation by a suitable unit modulo $k$, and invert if needed. This gives
$$
a^j b^\sigma=(A/B)^k,\qquad
1\le j\le(k-1)/2,\quad \sigma\in\{1,-1\},\quad (A,B)=1,\quad A,B>0.
$$
Since $1<b<a$, we have $1<A/B<a$, hence $B>n/d\ge n/2$. Also
$$
B^k\le (n+d)^j m,
$$
because even in the negative case $n^j(m+d)\le(n+d)^j m$. The numbers $a,A/B$ are multiplicatively independent. A rational power of $a$ that is rational has integer exponent, by the valuation gcd, and $1<A/B<a$ rules this out.

Write $L=\log(n+d)$. Apply (1) with $\gamma_1=a,\gamma_2=A/B$, $h_1=L,h_2=\log A$, $b_1=j,b_2=k$ and $b'=2k/L$. This last choice works since $\log A>\log(n/2)>L/2$. On the other hand
$$
|k\log(A/B)-j\log a|=\log b<2/m\le2(n+d)^j/B^k.
$$
Using $\log A/\log B<1.01$ and $(\log 2+jL)/\log B<1.1j$, we get
$$
k<1.1j+25L\max(21,\log(2k/L)+0.14)^2.
$$
Consequently $z=k/L<56\max(21,\log(2z)+0.14)^2$. For $z\ge25000$ the right side divided by $z$ is decreasing and already less than one at 25000. Thus
$$
k<25000L<n/250. \tag{2}
$$
The last comparison follows at $2^{27}$ and persists by monotonicity of $n/\log(n+2)$.

## 3. Rational approximations from below

Put $\alpha=j/k$, $x=d/n$ and $f(x)=(1+x)^\alpha$. For $s\ge1$ define the Padé polynomials
$$
P_s(X)=\sum_{h=0}^s \binom{s+\alpha}{h}\binom{2s-h}{s}X^h,
\qquad
Q_s(X)=\sum_{h=0}^s \binom{s-\alpha}{h}\binom{2s-h}{s}X^h.
$$
Write $P=P_s,Q=Q_s$ temporarily. Their coefficients are positive. We give details of both the sign and the order of the approximation because the distinction between the signs of $\sigma$ matters.

For the polynomial with $s+\beta$ in the first binomial the coefficient ratio gives
$$
X(1+X)y''+[-2s+(1-2s-\beta)X]y'+s(s+\beta)y=0.
$$
Substitution shows that $fQ$ solves the same equation as $P$ with $\beta=\alpha$. They have the same constant coefficient. The coefficient of the next unknown $[X^{h+1}]y$ in the recurrence is $(h+1)(h-2s)$, so they agree through degree $2s$. It follows that
$$
(1+X)(P'Q-PQ')-\alpha P Q=-\alpha c_s X^{2s},
\quad c_s=\binom{s+\alpha}{s}\binom{s-\alpha}{s}
=\prod_{i=1}^s(1-\alpha^2/i^2)\in(0,1).
$$
Indeed the lower coefficients vanish by the order of contact and the leading coefficient is as displayed. Integrating the derivative of $P/(fQ)$ gives
$$
0<f(x)Q(x)-P(x)
=f(x)Q(x)\int_0^x\frac{\alpha c_s u^{2s}}{(1+u)f(u)Q(u)^2}\,du
\le \frac{2\alpha Q(x)x^{2s+1}}{(2s+1)Q(0)^2}. \tag{3}
$$
In particular the error has order exactly $2s+1$ at zero. Thus $P_{s+1}Q_s-P_sQ_{s+1}$ is a nonzero constant times $X^{2s+1}$ by its degree and order. The two successive fractions are distinct at $x$.

Set $D_s=k^{s+\lfloor s/(k-1)\rfloor}\le(2k)^s$. This clears all coefficients. For a prime other than $k$, among $h$ consecutive factors in the numerator progression of step $k$ there are at least $\lfloor h/p^e\rfloor$ multiples of each $p^e$, cancelling that part of $h!$. At $k$ the denominator exponent is at most $h+\nu_k(h!)\le s+\lfloor s/(k-1)\rfloor$. Use $k^{1/(k-1)}\le2$ for the size bound.

Hence $p_s=D_s n^sP_s(x),q_s=D_s n^s Q_s(x)$ are positive integers. Since $Q_s(x)\le \binom{2s}{s}(1+x)^s$ and $\binom{2s}{s}\ge4^s/(2s+1)$, (3) gives
$$
q_s\le (9kn)^s,\qquad
0<q_s f(x)-p_s\le\frac{2\alpha d}{n}
 \left(\frac{k d^2(1+x)}{2n}\right)^s
\le\frac1n\left(\frac{6k}{n}\right)^s. \tag{4}
$$
Here $2\alpha d\le2$, $d\le2$ and $1+x<9/8$. The upper bound on $Q_s$ follows term by term from $\binom{s-\alpha}{h}\le \binom{s}{h}$.

## 4. Four possible coincidences with a Padé fraction

We show that $A/B\ne p_s/q_s$ for
$$
(k,j,s)=(3,1,1),(3,1,2),(3,1,3),(5,2,1). \tag{5}
$$
Only $\sigma=-1$ needs work since the Padé fraction lies below $f$. Write the fraction as $P/Q$ with integral forms obtained by scaling both $n^sP_s(d/n)$ and $n^sQ_s(d/n)$ by the same factor $c$ in the table. Set
$$
U=(n+d)^j Q^k,\qquad V=n^j P^k.
$$
Equality would give $U/V=(m+d)/m$ and hence $0<U-V\le d\gcd(U,V)$.

| $k$ | $j$ | $s$ | $c$ | $l$ | $h$ | $w$ | $e$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
|3|1|1|$3/2$|1|1|2|1|
|3|1|2|9|5|4|756|2|
|3|1|3|$81/20$|2|7|162|3|
|5|2|1|5|3|4|14000|4|

The table encodes the following polynomial checks, with $d$ kept as a variable. The absolute values of $Q(0,d),P(-d,d)$ are $l d^s$. Also $\gcd(P,Q)\le h d^{2s-1}$. For $s=1$ use $P-Q$, and for $s>1$ use the determinant with the preceding scaled pair, whose absolute value is $h d^{2s-1}$. Finally $U-V$ has nonnegative coefficients and leading term in $n$ equal to $w d^{2s+1} n^e$. Thus
$$
w d^{2s+1} n^e\le U-V\le
d^{j+1}(l d^s)^{2k}(h d^{2s-1})^k.
$$
The upper bound follows by taking the four gcds between factors of $U$ and $V$ and using $\gcd(u^j,v^k)\le\gcd(u,v)^k$. Each row contradicts this inequality already at $n=2^{27}$ for each $d$. For example, in the first row $P=3n+2d,Q=3n+d$ and $U-V=d^3(2n+d)$. The [exact checker](check_primitive_pairs.py) expands all four rows.

## 5. Determinant estimates for all orders

Choose the smallest integer $r\ge1$ with
$$
\frac Bn(6k/n)^r<\frac12.
$$
This exists by (2). Minimality and $B>n/2$ give
$$
B\ge B_r:=\frac n2\left(\frac{n}{6k}\right)^{r-1}.
$$
Use $s=r$ if $A/B\ne p_r/q_r$ and $s=r+1$ otherwise. Section 3 guarantees a nonzero determinant. Also $|A/B-f|=f|b^{\sigma/k}-1|\le fd/(km)<1/m$ by the derivative bound on $[1,b]$. By (4),
$$
1\le|Aq_s-Bp_s|<\frac12+\frac{B}{m}(9kn)^s,
\qquad B_r^{k-1}<2(n+d)^j(9kn)^s. \tag{6}
$$

**The smallest cubic case.** If $k=3,r=1$ then $j=1$ and (5) permits $s=1$. Here we use the smaller integral pair $p=3n+2d,q=3n+d$. We have $B<n^2/36$ and $m\ge B^3/(n+d)>n^2/9$. Concavity gives
$$
1/B\le A/B-1\le (ab-1)/3
=\frac{d}{3n}(1+(n+d)/m),
\qquad B>3n/(1.001d).
$$
By (3) with $P_1,Q_1$ scaled by $3n/2$,
$$
0<q f-p\le \frac{(1+d/n)d^3}{6n^2}<\frac{1.35}{n^2}.
$$
But $q\le3(n+d)$, so
$$
1\le |Aq-Bp|<
\frac{1.35}{36}+\frac{d(1+d/n)(n+d)^2}{B^2}
<\frac{1.35}{36}+\frac{8(1.001)^5}{9}<1.
$$

**All remaining cases.** We compare $B_r^{k-1}$ with $2(2n)^j(9kn)^s$, an upper bound for the right side of (6). When increasing both $r$ and the index used for the upper bound on $s$ by one, the ratio of these two expressions is multiplied by
$$
R_k=\frac{(n/(6k))^{k-1}}{9kn}.
$$
It is increasing in $k$ at fixed $n$ in (2), since the logarithmic derivative is $\log(n/(6k))-1$. In particular $R_3=n/(18^2\cdot27)>1$ and $R_5=n^3/(30^4\cdot45)>n^2$.

* For $k=3,r=2,3$ use $s=r$ by (5). At $r=2$ the ratio is $n/(16\cdot18^2\cdot27^2)>1$. For $r\ge4$ use $s\le r+1$. At $r=4$ the ratio using $r+1$ is $n^2/(16\cdot18^6\cdot27^5)>1$.
* For $k=5,j=1$ use $s\le r+1$. The ratio at $r=1$ is at least $n/129600>1$. For $k=5,j=2,r=1$ we have $s=1$ by (5), giving $n/5760>1$. For $j=2,r\ge2$ start with this last comparison and allow one extra factor $45n$ in the denominator, absorbed by $R_5$.
* For $k\ge7$ use $s\le r+1$ and $j\le(k-1)/2$. At $r=1$ the ratio is at least
$$
\frac{(n/8)^{(k-1)/2}}{2(9kn)^2}.
$$
It exceeds one at $k=7,n=2^{27}$ and increases with either variable.

This contradicts (6) in every case and proves Theorem A.

## 6. Matching supports, the lattice and the two positions

For $k=2$ the remaining relation would say $ab$ is a square. Thus $n(n+d)$ and $m(m+d)$ have the same squarefree part. For $d=1$ multiply each by four to obtain $(2n+1)^2-1$ and $(2m+1)^2-1$. For $d=2$ use $(n+1)^2-1$ and $(m+1)^2-1$ directly. The supports match in each construction, contradicting [the Størmer lemma in Section 1 of PAIRWISE_SUPPORT_RANK](PAIRWISE_SUPPORT_RANK.md).

Thus the valuation rows generate the whole plane modulo every prime. By Smith normal form their integer span is $\mathbb Z^2$. Equivalently, for any coprime integers $u,v$, the positive rational $a^u b^v$ is not a proper rational power.

We prove the remaining assertion of Theorem B separately. If all upper/lower valuation ratios are constant within each position then
$$
n=H^r,\quad m=H^s,\qquad n+d=J^u,\quad m+d=J^v
$$
with $H,J\ge2$ integers and positive integral exponents. Indeed split off the primitive integer ray of the valuation pairs at each position. The bases are multiplicatively independent since $a$ and $b$ are. Put $T=\log(m+d)$. Then
$$
0<(su-rv)\log H\log J
=\log m\log a-\log n\log b<2T/n,
$$
using $m>n$, $a>b>1$. In particular $T>n(\log2)^2/2>n/5$.

Apply (1) to $v\log J-s\log H=\log b$ with heights $\max(1,\log H),\max(1,\log J)$, both at most $L$, and $b'=3T$ since $s+v\le2T/\log 2$. From $\log b<4e^{-T}$ we obtain
$$
T-\log4<25 L^2\max(21,\log(4T))^2.
$$
The left side divided by the squared maximum increases for $T\ge n/5$. At $T=n/5$ the right side is at most $37(\log n)^4$, since $L<1.01\log n$ and the maximum is at most $1.2\log n$. But $n/5-2>37(\log n)^4$ at $2^{27}$ and thereafter by monotonicity of $(n/5-2)/(\log n)^4$. This proves Theorem B.

## 7. Four independent ratios modulo cubes and squares

**Theorem C.** Suppose $M>N$, $N-1\ge 2^{27}$ and $N+i,M+i$ have the same prime support for $i=-1,0,1$. Write
$$
u_Z=\frac{Z}{Z-1},\qquad v_Z=\frac{Z+1}{Z}\qquad (Z=N,M).
$$
For each of $k=2,3$ the four classes of $u_N,v_N,u_M,v_M$ are independent modulo rational $k$-th powers. Equivalently, if
$$
u_N^a v_N^b u_M^c v_M^d
$$
is a rational $k$-th power, then $k$ divides all four integer exponents.

**Cube classes.** The four lines in a two-dimensional coefficient space over $\mathbb F_3$ have representatives $(1,0),(0,1),(1,1),(1,-1)$. Their corresponding ratios $u_Z,v_Z,u_Zv_Z,u_Z/v_Z$ are exactly $1+2/t$ for
$$
t=2(Z-1),\quad 2Z,\quad Z-1,\quad 2(Z^2-1),
$$
respectively. None is a cube. Within one triple the four starts are distinct. Between the two triples, a repeated start would require
$$
M\in\{N+1,2N-1,2N+1,2N^2-1,N^2,N^2-1\}.
$$
All but $N^2$ are coprime to $N$, violating central matching. If $M=N^2$, every prime of $N+1$ divides $N^2+1$ and hence divides 2. Thus $N$ is odd, and $N^2+1$ would have to be a power of two despite being greater than two and congruent to two modulo four.

In any putative nonzero relation, a nonzero coefficient pair on just one side is impossible since none of the four representatives is a cube. Two nonzero coefficient pairs would give a relation between two distinct starts with step two. This is exactly where the absence of a support assumption in Theorem A is needed. It gives the contradiction.

**Square classes.** The three nonzero coefficient pairs over $\mathbb F_2$ correspond to the three unordered pairs of positions. Their classes are those of the products of the chosen two entries. None is square, as each product is one less than a square after multiplication by 4 for adjacent positions or by 1 for the two endpoints. Coincident choices of positions across triples are excluded by Theorem B. We prove that two different choices cannot give the same square class either.

First every entry has an odd prime. Otherwise two corresponding entries are $2^a,2^b$ with $b>a\ge27$. Choose a neighbor at distance one in the triples. For a lower neighbor use a primitive divisor of $2^b-1$, and for an upper neighbor use a primitive divisor of $2^{2b}-1$. The latter prime has order $2b$ for the base 2 and hence divides $2^b+1$. The [Bang–Zsigmondy theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html) applies at these exponents. The primitive divisor cannot occur in the corresponding neighbor of $2^a$.

Suppose two different pairs have common squarefree part $D>1$. For a chosen pair of entries $A<B$, write $e=B-A\in\{1,2\}$. Then
$$
X=(A+B)/e,\qquad Y=(2/e)\sqrt{AB/D}
$$
are positive integers with $X^2-DY^2=1$. The odd primes of $X^2-1$ are exactly those of $AB$. Let the two positive solutions correspond to indices $h,l$ in powers of the least unit $\varepsilon>1$ of norm one in $\mathbb Z[\sqrt D]$. This elementary Pell parametrization follows by dividing any such positive unit by the power leaving it in $[1,\varepsilon)$. Put
$$
X_j=(\varepsilon^j+\varepsilon^{-j})/2,\qquad
g=\gcd(h,l),\qquad x=X_g\ge2.
$$
The odd prime divisors of $x^2-1$ are precisely the odd primes common to $X_h^2-1$ and $X_l^2-1$. Indeed, reducing a square root of $D$ in $\mathbb F_{p^2}$ gives $X_j^2=1$ exactly when $\varepsilon^j=\pm1$ in this field, by the displayed formula. Bézout's identity gives the assertion, including when $p\mid D$.

There is one shared position in the two pairs. Its odd support is exactly this intersection, since an odd prime cannot occur at two positions and supports match. Interchange the two solutions if necessary so that $r=h/g$ is odd. Write $T_j$ for the Chebyshev polynomial with $T_j((w+w^{-1})/2)=(w^j+w^{-j})/2$. Then $X_h=T_r(x)$. Choose $\delta=\pm1$ so $X_h-\delta$ represents the shared entry up to a power of two. Since $T_r(\pm1)=\pm1$ for odd $r$, every odd prime of $x^2-1$ must divide $x-\delta$. Hence $x+\delta$ is a power of two, allowing 1. In particular $r\ne1$, since the nonshared entry also has an odd prime.

Set $z=\delta x$. Every odd prime of $T_r(z)-1$ divides $z-1$. For an odd prime $\ell\mid r$ use
$$
T_\ell(z)-1=(z-1)W_\ell(z)^2,\qquad
W_\ell(z)=1+2\sum_{j=1}^{(\ell-1)/2}T_j(z).
$$
The identity follows by summing a geometric progression in $w$. Also $T_\ell(z)-1$ divides $T_r(z)-1$ by composition. The integer $W_\ell(z)$ is odd, so each of its prime divisors divides $z-1$ and therefore $W_\ell(1)=\ell$. For $|z|\ge2$ its absolute value exceeds $\ell$ when $\ell\ge5$. Indeed the same formula for odd indices has $W_1=1,W_3=2z+1$ and $W_{j+2}=2zW_j-W_{j-2}$, giving the bound by induction.

For $\ell\ge5$ we now have $\ell\mid z-1$ but
$$
W_\ell'(1)=2\sum_{j=1}^{(\ell-1)/2}j^2=\ell(\ell^2-1)/12
$$
is divisible by $\ell$. Here $T_j'(1)=j^2$ follows by differentiating the Chebyshev recurrence. Thus $W_\ell(z)\equiv\ell\pmod{\ell^2}$, a contradiction.

It follows that $r$ is a positive power of three. Then $|2z+1|=3^s$ for some $s\ge1$ and $|z+1|$ is a power of two. Consequently one of $3^s\pm1$ is a power of two. The plus case forces $s=1$ by reduction modulo 8. In the minus case odd $s$ forces $s=1$ by the same reduction, and even $s$ gives $s=2$ by factoring into two powers of two differing by two. Thus $x\le5$. If $9\mid r$, put $z'=T_3(z)$, so $z'-1=(z-1)(2z+1)^2$ is divisible by 9. Every prime of $2z'+1$ again divides $z-1$ by composition and must be 3. Yet $2z'+1\equiv3\pmod9$ and $|2z'+1|>3$. This leaves $r=3$, giving $X_h\le T_3(5)=485$, impossible at our starting height. This proves Theorem C.

## 8. Consequences and limits

Write $F(Z)=Z(Z^2-1)$ and $X_i=N+i,Y_i=M+i$.

* Since $F(Z)=Z^3 v_Z/u_Z$, the classes of $F(N),F(M)$ are independent modulo cubes. In particular neither $F(N)F(M)$ nor $F(M)/F(N)$ is a rational cube.
* At least two positions must each contain two primes with different upper/lower valuation ratios, by applying the last part of Theorem B to each pair of positions.
* For each $k=2,3$ at some position $i$ there are two primes $p,q$ with
$$
\nu_p(X_i)\nu_q(Y_i)-\nu_q(X_i)\nu_p(Y_i)\not\equiv0\pmod k.
$$
Indeed, if the local valuation rows spanned at most a line at every position, the four-column matrix of Theorem C would have rank at most three. Each position contributes the image of its two-column local rows by a fixed linear map, and the total row for any prime is the sum of those contributions. This includes 2 at two positions. The position and primes may depend on $k$.
* For every prime $k$ the four classes have rank at least three. In rank two each of the pairs $(u_N,u_M),(v_N,v_M),(u_Nv_N,u_Mv_M)$ would be a basis by Theorem B. Every odd prime valuation vanishes on one of these bases because it occurs in at most one position. Then only the prime 2 remains, allowing rank at most one.

These are restrictions on a possible collision. They leave the case in which the required ranks and lattice conditions all hold. We have no proof that matching supports force a relation violating any of them.

## 9. Verification

Run [check_primitive_pairs.py](check_primitive_pairs.py) with Python 3 and SymPy. The [log](check_primitive_pairs.log) records the exact polynomial expansions in Section 4, rational checks of numerical margins and finite consistency tests of the identities. The general identities, monotonicity arguments and external inputs are justified in the text. Sampling the identities does not prove them in all degrees.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
