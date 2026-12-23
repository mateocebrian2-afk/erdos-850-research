# Compatible local roots and an effective bound for the loss equation

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Computer-assisted partial result for review

**Scope.** Suppose $x<y$ are positive starts with equal prime supports at corresponding offsets $0,1,2$. Both endpoints divide their partners. The multiplier $K=(y-x)/\operatorname{lcm}(x,x+2)$ is odd with exactly two distinct prime divisors, and $x+1\nmid y+1$. Put $m=x+1,n=y+1$.

**Proposed results.**

* At two suitable distinct primes, the opposite endpoint signs are locally compatible to every finite precision. This limits what the two congruences alone can prove.
* An auxiliary polynomial of Runge type bounds the height for **every fixed tuple of reduced exponents**. In particular $\log m\ll W^4\log(2W)$ with an effective formula below.
* Comparing that upper bound with lifted residues excludes all $W<260$ without a height cutoff in the hypotheses. This eliminates the two smallest previously eligible values, 130 and 170. The proof does not use any of the earlier finite interval exclusions.

The variable $W$ is unbounded in the method. The results leave this family and the general problem open.

## 1. Inputs and the two signs

Use only the analytic reductions of [PR 25, Sections 1–2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/744d2f1ebfd91bbb24961d2ba3b279599e08affb/TWO_ODD_POWERS.md), [PR 26, Sections 1–3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/428e24a909fda38e36fcd4a9d078d4add4000092/LOSS_ORDERS.md) and [PR 27, Sections 1–2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/696434ef82394eaaf12964ff2743121c72995433/LOSS_LIFT.md). We follow PR 27, using $a,b$ for the **reduced** exponents. The two bases $A\ge7,B\ge3$ are powers of distinct odd primes. We have
$$
K=A^aB^b,\quad Z=A^T,\quad Q=B^R,\quad m=KQ,\quad n=KZ,\quad
2Z=m^2+2Q-1.
$$
Write $h=\gcd(T,R)$, $i=T/h$, $j=R/h$. Here $h$ is even, $i,j,a,b$ are odd, $\gcd(T,a)=\gcd(R,b)=1$ and $T>6a$. Define
$$
\beta=bi,\qquad W=hij+aj+3bi.
$$
For each $\epsilon=\pm1$ set
$$
C_\epsilon=\frac{n-\epsilon}{m-\epsilon}=1+K(m+\epsilon)/2,\qquad D_\epsilon=\gcd(C_\epsilon,m-\epsilon).
$$
The quotients are coprime and $v_2(C_1 C_{-1})=1$. At odd primes $D_\epsilon$ divides $K+\epsilon$ by the quotient formula, and its 2-part divides $K+\epsilon$ as well. Hence
$$
\frac{C_\epsilon}{D_\epsilon}
\ge\frac{1+K(m-1)/2}{K+1}>\frac m3
$$
since $K\ge21$ and $m>A^{T/2}\ge7^4$. For each odd prime $\ell\mid C_\epsilon$ let
$$
e=v_\ell(C_\epsilon),\quad d_0=v_\ell(m-\epsilon)\ge1,\quad
s=v_\ell(W),\quad g=v_\ell(\beta),\quad k=e-d_0-s.
$$
Matching supports give $d_0\ge1$. Following PR 27 separately for each sign gives
$$
\prod_{\ell\mid C_\epsilon,\ k>0}\ell^k
=\frac{C_\epsilon/D_\epsilon}{\gcd(C_\epsilon/D_\epsilon,W)}
>\frac{m}{3W}. \tag{1}
$$
Call a prime admissible if
$$
\ell\mid W,\quad \ell\nmid ij,\quad 2^{1+v_2(h)}\mid\ell-1,\qquad
s-g>v_\ell(h). \tag{2}
$$
By the local assertion of PR 27 every prime in the left side of (1) is admissible and has $d_0=s-g$. In particular, if $m>3W$, at least one such prime is required on each side.

## 2. Why the two congruences can coexist

Fix a tuple and an admissible $\ell$. For either sign put $z=-\epsilon K-1$. The local equation derived in PR 27 is
$$
F(z)=(1+z)^{W-\beta}-(1-z)^\beta=0. \tag{3}
$$
Let $d_0=s-g$. The polynomial $F(\ell^{d_0}u)/\ell^{s+d_0}$ has integral coefficients and reduces modulo $\ell$ to
$$
(W/\ell^s)u+(\beta/\ell^g)u^2.
$$
Indeed, after multiplying by $(1+z)^\beta$ use $(1+z)^W-(1-z^2)^\beta$ and the binomial valuation bound of PR 27. The unique nonzero root is simple, giving $z$ of valuation $d_0$ in the $\ell$-adic integers. Set
$$
K_0=-\epsilon(1+z),\qquad Z_0=-1/(1+z),\qquad Q_0=-(1-z)/(1+z)^2.
$$
Then $K_0 Z_0=\epsilon$, $K_0 Q_0=\epsilon(1-z)/(1+z)$ and $2Z_0=(K_0 Q_0)^2+2Q_0-1$. Equation (3) gives $K_0^{hij}=Z_0^{aj}Q_0^{bi}$.

**The two base equations can be solved simultaneously.** In the residue field choose $A_0^h=-1$, possible by (2) and cyclicity. Choose $B_0^b=-\epsilon A_0^{-a}$ in the group of roots of unity of order dividing $2h$. This is possible since $\gcd(b,2h)=1$. Taking $h$-th powers gives $B_0^h=-1$. Thus $A_0^T=B_0^R=-1$ and $A_0^aB_0^b=-\epsilon$.

Lift $A_0,B_0$ first to roots of unity of order dividing $\ell-1$ with these residues. Their $T$-th and $R$-th powers are still $-1$. To obtain $A^T=Z_0$ and $B^R=Q_0$, adjust by factors congruent to 1 modulo $\ell$. Indeed the targets $-Z_0,-Q_0$ are 1 modulo $\ell^{d_0}$, and $d_0>v_\ell(T)=v_\ell(R)=v_\ell(h)$. For an exponent $E$ with $c=v_\ell(E)$ the $E$-th powers of $1+\ell\mathbb Z_\ell$ fill $1+\ell^{1+c}\mathbb Z_\ell$. This follows digit by digit since changing the input by $t\ell^j$, $j\ge1$, changes the output by $E x^{E-1}t\ell^j$ modulo $\ell^{c+j+1}$. Finally $(A^aB^b)/K_0$ is 1 modulo $\ell$ and its $hij$-th power is 1. The odd-prime lifting formula forces the ratio to equal 1.

Apply this construction to distinct admissible primes with opposite signs. At every finite precision the two pairs of residue classes combine by the Chinese remainder theorem. The integers chosen can change with the precision. This proves local compatibility, with no assertion of an integer solution or of the matching of all supports.

**Example.** For $(h,i,j,a,b)=(18,1,1,1,37)$ we have $W=130$. The [finite check](paired_local.py) gives primes $A=175970633,\ B=211709513$. They satisfy the center equation modulo $64\cdot5^3\cdot13^3=17576000$, with $5^3\mid C_1$ and $13^3\mid C_{-1}$ when the quotients are evaluated by the formulas $1+K(m+\epsilon)/2$. The integer equation fails. See the [output](paired_local.log).

## 3. An effective upper bound from the integer equation

Set
$$
X=A^2,\quad Y=B^2,\quad t=T/2,\quad r=R/2,\quad
v=b+R,\quad d=t-a.
$$
The equation is
$$
\mathcal F(X,Y)=2X^t-X^a Y^v-2Y^r+1=0. \tag{4}
$$
We will use only $t>3a$, $v>2r\ge2$ and $X,Y$ positive integers. The following construction is a direct Runge argument. It does not need a numerical version of Runge's theorem.

Write $b_2(n)=\lceil\log_2 n\rceil$. Define the following integers.
$$
\begin{aligned}
L&=v\lceil t/a\rceil,\quad
N=\sum_{j=0}^{t-1}(L+1-\lceil jv/d\rceil),\quad D=d(L+1),\\
k_*&=\left\lfloor Ld/(tv-rd)\right\rfloor,\\
E&=6+2k_* b_2(d)+6k_*+b_2(k_*+1)+b_2(N),\\
P&=1+\left\lfloor DE/(N-D)\right\rfloor,\\
H_1&=d\left(P+6(k_*+1)+5+b_2(N)+b_2(k_*+2)\right),\\
H_2&=2+2t b_2(2t)+3L+t(P+b_2(N)),\qquad H=\max(H_1,H_2).
\end{aligned}
$$
**Claim.** Every positive integral solution of (4) has $Y\le2^H$.

### 3.1. Irreducibility

Give $X,Y$ weights $v,d$. The highest weight form of (4) is $X^a(2X^d-Y^v)$. The binomial is irreducible over $\mathbb Q$ by Eisenstein at 2 in $\mathbb Z[X][Y]$. If (4) factored, a nonconstant factor would have highest weight form a constant times $X^j$, $j>0$. Its leading coefficient in $X$ is constant. For $Y\to+\infty$, all its roots satisfy $X=o(Y^{v/d})$, by substituting $X=Y^{v/d}z$, dividing by $Y^{vj/d}$ and taking the limit polynomial, a constant times $z^j$. But $X^a(2X^d-Y^v)=2Y^r-1$ then gives $|X|^a=O(Y^{r-v})$. All roots tend to zero. The constant term of that factor would be a polynomial in $Y$ tending to zero, hence identically zero, contradicting $\mathcal F(0,Y)=1-2Y^r$. This proves irreducibility, also over $\mathbb Q(Y)$ by primitivity.

### 3.2. Expansion on the positive branch

Put $\xi=(Y^v/2)^{1/d}$, $\lambda=tv/d-r$, and $u=(2Y^r-1)/(Y^v\xi^a)$. Then $X=\xi(1+w)^{1/d}$ with $w(1+w)^{a/d}=u$ and $w>0$. For $0\le j<t$ the expansion is
$$
X^j=\xi^j\sum_{k\ge0} c_{jk}u^k,\qquad
c_{j0}=1,\qquad
c_{jk}=\frac{j}{dk}\binom{(j-ak)/d-1}{k-1}\quad(k\ge1).
$$
For instance, take the coefficient of $u^k$ by formal residues and integrate by parts, giving $1/k$ times the residue of $(j/d)(1+w)^{j/d-1}u^{-k}\,dw$. Substitution gives the formula.

We have $|c_{jk}|\le 2^{3k+1}$ and $d^{2k}c_{jk}$ integral. For the size, $j/d<3/2$, $a/d<1/2$, and the absolute binomial is bounded by $\binom{3k}{k-1}$ by comparison of the factors. For denominators, the expression is an integer numerator divided by $d^k k!$. At primes dividing $d$, $v_p(k!)\le k$ suffices. At primes outside $d$, use
$$
\frac{j}{dk}\binom{(j-ak)/d-1}{k-1}
=\binom{(j-ak)/d}{k}+\frac ad\binom{(j-ak)/d-1}{k-1}.
$$
Each binomial with upper argument in $\mathbb Z_p$ belongs to $\mathbb Z_p$ by approximation by nonnegative integers. The series converges for sufficiently large positive $Y$, in particular $Y>2^H$, since $0<u<3Y^{-\lambda}$. It represents the positive branch there by the local inverse at zero and uniqueness of the positive root.

### 3.3. Auxiliary polynomial

Use the $N$ monomials $X^jY^l$ with $0\le j<t$, $l\ge0$ and $l+jv/d\le L$. There are more monomials than $D$. Indeed
$$
N-D=a(L+1)-\sum_{j=0}^{t-1}\lceil jv/d\rceil\ge tv/36.
$$
The sum before rounding is $vt(t-1)/(2d)<3tv/4$. The rounding cost over $0\le j<d$ is at most $d/2$ by pairing complementary residues, and the remaining cost is at most $a$. Thus the total cost is at most $2t/3$, and $v\ge3$ gives the bound.

Expand each monomial by Section 3.2. At index $k$ write $j-ak=qd+\rho$ with $0\le\rho<d$. The contribution becomes
$$
c_{jk}2^{-q}\xi^\rho Y^{l-vk+vq}(2Y^r-1)^k.
$$
After expanding the last power, each term $\xi^\rho Y^s$ has weight $\rho v/d+s\le L-k\lambda$, allowing **negative** $s$. For each $\rho$ there are at most $L+1$ integers $s$ with weight between 0 and $L$. Cancel all those coefficients separately. This imposes at most $D$ rational linear equations and only $k\le k_*$ contribute.

Here $q\le1$ and $-q\le1+k/2$, so the sum of absolute coefficients at a given $k$ for one input monomial is bounded by $4\cdot2^{6k}$ using $3^k$ for the last power. Clear denominators by $2d^{2k_*}$. Each matrix entry has absolute value at most
$$
C=8d^{2k_*}(k_*+1)2^{6k_*}.
$$
Map all vectors with coordinates $0,\ldots,2^P-1$ through this integer matrix. Each output coordinate has at most $2NC2^P+1\le 2^{E+P}$ possibilities. Since $NP>D(E+P)$, subtract two inputs with equal outputs. The resulting nonzero integer polynomial $G$ has $X$-degree below $t$, $Y$-degree at most $L$, and all coefficients of absolute value below $2^P$.

### 3.4. Bounding the evaluation and the resultant

Suppose $Y>2^H$. The uncancelled terms through $k_*$ have weight at most $-1/d$. For $k>k_*$ the weight is at most $-1/d-(k-k_*-1)\lambda$ since weights are multiples of $1/d$. Use $|\xi^\rho Y^s|\le Y^{\rho v/d+s}$ and $2^6Y^{-\lambda}<1/2$. The tail is a geometric majorant, giving
$$
|G(X,Y)|\le 4N2^P Y^{-1/d}
\left((k_*+1)2^{6k_*}+2\cdot2^{6(k_*+1)}\right)<1
$$
by $H_1$. Thus $G(X,Y)=0$.

By Section 3.1 the resultant $\operatorname{Res}_X(\mathcal F,G)$ is a nonzero integer polynomial in $Y$. Its coefficient 1-norm is bounded by
$$
(2t)^{2t}\,6^L(N2^P)^t
$$
by the Sylvester determinant, using at most $L$ rows from $\mathcal F$ and $t$ from $G$. A root has absolute value at most one plus this norm, contradicting $Y>2^{H_2}$. The claim follows.

For the growth estimate, $t,v=O(W)$, $L=O(vt/a)$, $k_*=O(t/a)$, and $D/(N-D)=O(t/a)$. Therefore $H=O(W^3\log(2W))$. From (4), $X^d<Y^v$ since $2Y^r-1<X^aY^v$, and $m^2=X^aY^v<Y^{vt/d}$. This gives the asserted $\log m\ll W^4\log(2W)$. The explicit formula for $H$ is used in the computation.

As a finite control, [the series check](paired_series.py) constructs the coefficients scaled by $d^{2k}$ through $k_*$ for all tuples in Section 4, including $j=t$ for the defining equation. It tests divisibility, the size bounds and the convolution identities by integer arithmetic. See the [92,746 coefficients checked](paired_series.log). The general proof above is independent of these controls.

## 4. Excluding $W<260$

The odd primes in (1) must have opposite endpoint assignments and are distinct. Here $m>7^4>3W$. Each such prime is 1 modulo 4 and $W$ is even. The only possibilities below 260 are $130=2\cdot5\cdot13$ and $170=2\cdot5\cdot17$. Both odd primes must satisfy (2). In these squarefree cases this requires $h\equiv2\bmod4$ and $\gcd(hijb,W/2)=1$. Exactly one prime occurs in (1) for each sign. In particular at 5,
$$
s=d_0=1,\quad g=0,\qquad 5^k>m/(3W).
$$

**Recovering $B$ up to sign.** If $m>3W\cdot5^N$, (3) holds modulo $5^{N+2}$, so $z/5$ is fixed modulo $5^N$ by the simple nonzero root of $F(5u)/25$. In the notation of Section 2,
$$
B^R(1+z)^2+1-z\equiv0\pmod{5^N}.
$$
Since $R\equiv2\bmod4$ and $5\nmid R$, there are exactly two simple roots modulo 5, namely $\pm2$. These lift uniquely and remain opposite. If $b_N$ is the representative in $[0,5^N)$ of the root starting at 2, put $l_N=\min(b_N,5^N-b_N)$. Necessarily $B\ge l_N$ and $m>B^v$.

**Starting the induction.** For every retained tuple the [integer audit](audit_paired_bounds.py) checks
$$
\max(7^{T/2},7^a3^v)>3W\cdot5^{32},\qquad l_{32}^v>3W\cdot5^{64}.
$$
Since $m>A^{T/2}$ and $m=A^aB^v$, this starts the induction without a prior search. The audit tries all five possible next digits at every stage up to 32.

**Ending the induction.** Set $N_*=\lceil H/4\rceil+16$. Starting at 64 and doubling with the last step capped at $N_*$, both C++ programs verify at each precision
$$
l_N\ge5^{N-16}.
$$
This suffices since $v\ge3$, $N\ge64$ and $3W<5^4$, so $m>5^{v(N-16)}>3W\cdot5^{2N}$. At the last step $Y=B^2\ge5^{2(N_*-16)}>2^H$, contradicting Section 3.

**Checks.** The [tuple generator](paired_bounds.py) lists $h,i,j,a$ and solves for $b$. The audit lists $T,R$ first, both strictly below 260, and tests $a,b$ directly. Its count of monomials uses the sum of floors over a full period. The [first lift](paired_lift.cpp) uses (3), the equation for $B$ above and modular inverses. The [second lift](audit_paired_lift.cpp) uses the variable $y=(\epsilon m-1)/2=-z/(1+z)$ at the relevant precision. It solves
$$
(1+y)^{W-2\beta}(1+2y)^\beta=1,\qquad B^R=-(1+y)(1+2y).
$$
It starts with $y/5=(W/5)/\beta\bmod5$. With $y=5u$ and $J=W-2\beta$, the derivative of the first polynomial after dividing its difference from 1 by 25 is congruent at the old precision to
$$
\frac{W/5+2(J+\beta)u}{(1+y)(1+2y)}.
$$
For the second polynomial the reciprocal derivative at the old root is $-B/(R(1+y)(1+2y))$. Reciprocals are updated by $x\mapsto x(2-cx)$ for a unit $c$. Newton steps at unit derivatives double precision, including when a previously computed parameter is replaced by its next lift.

| Check | Result |
|---|---:|
| Tuples for $W=130$ | 28 |
| Tuples for $W=170$ | 49 |
| Largest $H$ | 44,608,933 |
| Largest precision $N_*$ in base 5 | 11,152,250 |
| Precision inequalities per C++ implementation | 833 |
| Unresolved tuples | 0 |

The [input](paired_bounds.log) records $W,h,i,j,a,b,H$. Both [first](paired_lift.log) and [second](audit_paired_lift.log) outputs append $N_*$, the number of tested precisions from 64 on, and $b_{N_*}\bmod 1000000007$. Each program checks the lower bound on the full integer at every indicated step. The small final residue is only a comparison between implementations. See the [audit log](audit_paired_bounds.log).

## 5. Reproduction and limits

Use Python 3.9 or later and C++17 with GMP and its C++ headers on a 64-bit Linux system. Keep assertions enabled.

~~~sh
python3 paired_local.py > /tmp/paired_local.log
diff -u paired_local.log /tmp/paired_local.log
python3 paired_bounds.py > /tmp/paired_bounds.log
diff -u paired_bounds.log /tmp/paired_bounds.log
python3 paired_series.py > /tmp/paired_series.log
diff -u paired_series.log /tmp/paired_series.log
g++ -std=c++17 -O3 -Wall -Wextra paired_lift.cpp -o /tmp/paired_lift -lgmpxx -lgmp
g++ -std=c++17 -O3 -Wall -Wextra audit_paired_lift.cpp -o /tmp/audit_paired_lift -lgmpxx -lgmp
/tmp/paired_lift < /tmp/paired_bounds.log > /tmp/paired_lift.log
/tmp/audit_paired_lift < /tmp/paired_bounds.log > /tmp/audit_paired_lift.log
diff -u paired_lift.log /tmp/paired_lift.log
diff -u audit_paired_lift.log /tmp/audit_paired_lift.log
python3 audit_paired_bounds.py > /tmp/audit_paired_bounds.log
diff -u audit_paired_bounds.log /tmp/audit_paired_bounds.log
~~~

The two implementations share the analytic reductions. The main points for independent review are the normalized lifting, the auxiliary polynomial dimension and coefficient estimates, and the precision induction. For $W=260$ the factor 5 is again forced, but the general argument must eventually handle several possible primes on a single side. The estimate in Section 3 bounds the height for each fixed $W$, without providing a uniform upper bound for $W$ itself.
