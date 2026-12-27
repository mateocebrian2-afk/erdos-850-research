# The common gap and the cost of a small rise

26 December 2026 · Erdős #850 · Proposed partial results for review

Write $M>N\ge 11$, $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume the corresponding entries have equal prime supports. Define
$$
g_i=\gcd(X_i,Y_i),\quad a_i=X_i/g_i,\quad b_i=Y_i/g_i,\quad
t=\frac{2(M-N)}{g_-g_0g_+}.
$$
The symbols $-$ and $+$ denote $-1$ and $1$. The positive integer $t$ is defined even for nonintegral ratios. Indeed all three gcds divide the same difference, the middle gcd is coprime to both others and the endpoint gcds have common divisor at most two.

## 1. A bound for each of the three positions

Put
$$
D_i=\frac{X_i}{\gcd(X_i,Y_i^2)},\qquad
F_i=\frac{Y_i}{\gcd(Y_i,X_i^2)}.
$$
Thus $D_i$ measures the part of a fall beyond a factor of two, and $F_i$ measures the corresponding excess in a rise. For any permutation $i,j,k$ of the positions, writing $x=X_i$, $y=Y_i$ and $D=D_jD_k$, we obtain
$$
\boxed{F_i^8D^5>\frac{1}{16^5}\min(x^2t^8,x^4).} \tag{1}
$$
In the entire range $y\le x^2$ the stronger bound is
$$
\boxed{F_i^8 D^5>\frac{x^2t^8}{16^5}}\qquad(x\ge 10). \tag{2}
$$
In particular, if $Y_i\mid X_i^2$, then
$$
\boxed{D_jD_k>\max\left(t^2,\frac{X_i^{2/5}t^{8/5}}{16}\right).} \tag{3}
$$
At least one of the *other* two positions then has a prime whose lower exponent exceeds twice its upper exponent. Conversely, if $D_j=D_k=1$, (1) forces
$$
F_i>\frac{\min(x^{1/4}t,\sqrt{x})}{16^{5/8}}.
$$
Two further consequences hold for $x\ge10^8$.

* If $Y_i\mid X_i^2$, at one of the two other positions a lower multiplicity exceeds $17/7$ times its upper partner, regardless of how steep the falls are at $i$.
* If **no fall exceeds $5/2$ anywhere**, then **all three positions must have a rise beyond two** (taking $N-1\ge10^8$). Quantitatively,
$
 F_i>\min\left(\frac{x^{2/5}}{1000},
 \frac{999}{2000}(7/10)^{5/8}t\,x^{1/20}\right).
$

These are statements for individual matches, separate from the [counting argument](GAP_COUNT.md).

### Proof

Suppress the subscript $i$ and reduce $x^2/y=H/F$. Then
$$
Q=\frac{xF}{b_i}=\frac{x}{\gcd(g_i,b_i)},\qquad
H=a_iQ,\qquad Q^2\ge H.
$$
Indeed $F=b_i/\gcd(g_i,b_i)$ since $a_i,b_i$ are coprime, and $a_i\mid Q$. For $P=g_jg_k$ the equality of the three differences gives
$$
tP=2(b_i-a_i)=\frac{2(xF-H)}{Q}. \tag{4}
$$
Also $D_l\ge X_l/g_l^2$ at either remaining position, by comparing prime exponents. Consequently
$$
D\ge \frac{X_jX_k}{P^2}\ge\frac{(x-1)(x-2)}{P^2}. \tag{5}
$$

There is a second bound for $P$. For either offset $d=j-i,k-i$, reduce $Fx^2=Hy$ modulo $g_{i+d}$ to get
$$
g_{i+d}\mid d(H+dF).
$$
Neither integer on the right vanishes. For $d=-1$ a zero requires $y=x^2$. If the other neighbor is at $+1$, the common primes at that neighbor could only be 2, which is impossible since $x^2+1$ is odd for even $x$ and is 2 modulo 4 for odd $x$. If the other neighbor is at $-2$, matching at $-2$ makes $x-2$ a power of two, while matching at $-1$ forces $x+1$ to be a power of two. Two powers of two differing by three must be 1 and 4. For $d=-2$ a zero requires $2y=x^2$, and the entries $x-1,y-1$ are coprime, also impossible. It follows that
$$
P\le2(H+2F)^2. \tag{6}
$$

If $y\le x^2$, then $F\le H$. By (4) and (6),
$$
P\le 18H^2,\qquad P<\frac{2xF}{t\sqrt H},\qquad
P^5<288(xF/t)^4.
$$
Using $(x-1)(x-2)\ge 0.72 x^2$ for $x\ge10$ and $288^2< (16\cdot0.72)^5$ in (5) proves (2). If $y>x^2$, then $H<F$ and $P\le18F^2$. Therefore $D\ge 0.72x^2/(324F^4)$, so $F^8D^5\ge (0.72/324)^2 x^4$ since $D\ge1$. This proves (1).

Finally, if $F=1$ then $H\ge2$ by the exclusion of $y=x^2$ above (the same $+1$ argument works at the left endpoint). Hence $Q\ge2$. Equations (4) and (5) give
$$
D\ge \frac{t^2Q^2}{4}\frac{(x-1)(x-2)}{(x-H)^2}>t^2.
$$
Together with (2) this proves (3). No finite search for small matches is used in this section.

### How the three positions interact

Suppose at both positions $j,k$ every lower valuation is at most $K$ times its upper partner, where $K>1$. Then $X_l\le g_l^K$ at each, so for $x\ge10^8$ we have
$
P\ge ((x-1)(x-2))^{1/K}>\tfrac{999}{1000}x^{2/K}.
$
If $F\le x^{1/K}/1000$, (6) gives $H>(7/10)x^{1/K}$ because $\sqrt{999/2000}-2/1000>7/10$. Thus (4) gives
$
 F>\frac{999}{2000}t\,Q\,x^{2/K-1}. \tag{7}
$

For the first consequence take $F=1$ and $K=17/7$, so the smallness condition on $F$ holds. Here $Q^2\ge2H$. Indeed $Q/a_i=g_i/\gcd(g_i,b_i)$ is at least two if $a_i>1$, since every prime of $a_i$ divides $g_i$ and is coprime to $b_i$. If $a_i=1$ then $Q=H\ge2$. Hence
$
1>\frac{999}{2000}\sqrt{7/5}\,t\,x^{1/34}>1,
$
a contradiction.

For the second take $K=5/2$ and assume the same bound on falls at $i$. At primes where the lower exponent $r$ exceeds the upper $s$, the exponent of $Q$ is $r$, and that of $a_i$ is $r-s\le 3r/5$. Else $a_i$ has zero exponent. Therefore $H=a_iQ\le Q^{8/5}$. In the range of (7), substitution gives the second term in the minimum. Outside that range the first term suffices. Both terms exceed one for $x\ge10^8$. Consequently each $F_i$ has a prime divisor, necessarily different at the three positions since a rise beyond two at both even endpoints is impossible.

## 2. A restriction on three integral ratios

Now suppose $X_i\mid Y_i$ for all $i$. Write $R_i=Y_i/X_i$. Here $t=2(M-N)/(N^3-N)$, and
$$
R_-=1+tN(N+1)/2,\quad R_+=1+tN(N-1)/2,\quad
R_0=1+t(N^2-1)/2. \tag{8}
$$

**Claim.** For $N-1\ge 2^{27}$ one must have
$$
\boxed{\omega(t+1)\ge 3.} \tag{9}
$$
More generally, $t+1$ cannot equal $U^c V^d$ with $R_-=U^a$, $R_+=V^b$, $U,V>1$ integers and $a,b,c,d$ positive integers. This uses [Theorem B of PRIMITIVE_PAIRS.md](PRIMITIVE_PAIRS.md), a previous proposed result. To cover smaller starts one can invoke the earlier [exclusion through 140 million](middle_reconstruct_100_140M.log), which we did not repeat.

Every odd prime of $R_-$ divides $N-1$ and hence $t+1$ by (8). Likewise for $R_+$ at $N+1$. If either ratio is even, $t$ is odd by (8), so 2 also divides $t+1$. The two supports are disjoint. Only 2 could be shared, and the two triangular numbers in (8) differ by $N$, which must be odd if an endpoint is even. Each ratio is greater than one. Thus if $t+1$ had at most two prime divisors, the displayed factorization would hold with $U,V$ the two distinct primes.

For any such factorization, $\gcd(a,b)=1$. Indeed the quotient
$$
\frac{(M+1)/(M-1)}{(N+1)/(N-1)}=\frac{R_+}{R_-}
$$
cannot be a proper rational power, by Theorem B with $n=N-1$, $m=M-1$, gap 2. A common prime divisor of $a,b$ would make it one. Now $t\ge3$ and $U^a,V^b\equiv1\bmod t$. In the unit group modulo $t$, the element $U^c=V^{-d}$ has order dividing both $a$ and $b$. Thus $U^c,V^d\equiv1\bmod t$, impossible because both are strictly between 1 and $t$.

## 3. The central ratio when the multiplier or its reciprocal is integral

Here require only that $R=M/N$ be integral. Write $(M-N)/(N^3-N)=A/B$ in lowest terms with $A,B>0$. Then
$$
B(R-1)=A(N^2-1),\qquad B\mid N^2-1,\qquad
BR=AN^2+B-A.
$$
All primes of $R$ divide $N$, hence divide $B-A$. If $A=B$ then $M=N^3$, impossible by the observation below. Thus $|B-A|>1$.

**Claim.** If $\min(A,B)=1$, the integers $R$ and $|B-A|$ are multiplicatively independent. In particular $|B-A|$ has at least two distinct prime divisors. When $B=1$ at least one of its prime exponents is positive and even.

We use two elementary observations.

* $M=N^h$ for $h=3,5$ is impossible. The factors $(N^h-1)/(N-1)$ and $(N^h+1)/(N+1)$ are greater than one. By matching, each can have only the prime $h$, since the factors reduce to $h$ modulo $N-1$ and $N+1$ respectively. This forces the same odd prime to divide both endpoints.
* For $q\ge2$, all positive integral solutions of $X^2-(q^2+1)Z^2=-1$ satisfy $X+Z\sqrt{q^2+1}=(q+\sqrt{q^2+1})^m$ for odd positive $m$. Indeed the displayed base is the smallest positive unit above one in $\mathbb Z[\sqrt{q^2+1}]$. Any such unit has positive integral coefficients, and its coefficient of 1 is at least $q$ by the norm equation. Divide by the appropriate power of the base to obtain a unit in the half-open interval from 1 to that base. It must equal 1.

Suppose $R=w^s$, $|B-A|=w^e$ for some integer $w\ge2$ and $s,e\ge1$. This is precisely the dependence case by unique factorization.

### 3.1. The case $B=1$

Since $R=1+A(N^2-1)>A-1$, we have $s>e$. More generally, even without dependence, some prime of $R$ has valuation in $R$ strictly larger than its valuation in $A-1$. From $R+(A-1)=AN^2$ the latter valuation is then exactly twice its valuation in $N$, proving the even-exponent claim.

In the dependence case
$$
N^2=w^e\frac{w^{s-e}+1}{w^e+1}.
$$
The denominator divides $w^{s-e}+1$ by coprimality. Reduction of $s-e$ modulo $e$ using $w^e\equiv-1\bmod(w^e+1)$ shows that $s-e=el$ for odd positive $l$. The quotient is coprime to $w$, hence $w^e=q^2$ is a square and $N=qZ$. Thus $X=q^l$ satisfies $X^2-(q^2+1)Z^2=-1$.

By the unit description above,
$$
\frac Xq=\sum_{j=0}^{(m-1)/2}\binom m{2j+1}q^{2j}(q^2+1)^{(m-1)/2-j}.
$$
For every $p\mid q$ the valuation of this sum is exactly $\nu_p(m)$. The first term has that valuation and for $j\ge1$ the other terms have valuation at least $\nu_p(m)-\nu_p(2j+1)+2j>\nu_p(m)$. As $X/q=q^{l-1}$, this forces $X/q\mid m$. For $m>1$ already the first term is larger than $m$. Thus $m=l=1$, giving $N=q$ and $M=N^5$, excluded above.

### 3.2. The case $A=1$

Now $B=w^e+1$ and
$$
N^2=(w^e+1)w^s-w^e.
$$
Every prime of $B$ divides $N^2-1$, hence divides $M-N$ by endpoint matching. It is coprime to $N$ and therefore divides $R-1=w^s-1$.

By [Zsigmondy's theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html), $w^{2e}-1$ has a prime of order $2e$ for the base $w$ unless $e=1$ and $w+1$ is a power of two, or $(w,e)=(2,3)$. This prime divides $B$, so $2e\mid s$ outside the exceptions.

The case $s=e$ gives $M=N^2$, excluded in Section 1. For $s<e$ the only possible exception is $(2,3)$, where $s=1,2$ give $N^2=10,28$. For $s>e$ the factorization
$$
N^2=w^e\big((w^e+1)w^{s-e}-1\big)
$$
has coprime factors. Thus $w^e=q^2$ is a square. Neither exception survives, since 8 is not a square and $q^2+1$ cannot be a power of two for $q\ge2$. Consequently $w^{s-e}=Z^2$ with $Z$ divisible by every prime of $w$. Setting $X=N/q$ gives $X^2-(q^2+1)Z^2=-1$. But the coefficient of $\sqrt{q^2+1}$ in every odd power of the base unit is 1 modulo each prime of $q$, by binomial expansion. This contradiction proves the claim.

## 4. Scope and checks

The [checks](check_common_gap.py) exercise the local identities, estimates and the Pell calculation. [Output](check_common_gap.log). They do not prove the external inputs. The bounds still allow arbitrary large changes in both directions. Sections 2 and 3 need their own divisibility assumptions. In particular Section 3 does not cover every odd $t$ in Section 2. No general solution is claimed.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
