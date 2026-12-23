# Lifting the two endpoint conditions in the loss case

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Proposed partial results for independent review

Let $x<y$ be positive integers with matching prime supports term by term at offsets $0,1,2$. Assume both endpoints divide their partners, $K=(y-x)/\operatorname{lcm}(x,x+2)$ is odd with exactly two distinct prime factors, and $x+1\nmid y+1$. Call this the loss case. Put $m=x+1,n=y+1$.

**Results in this family.**

* A prime power contributing sufficiently much to an endpoint quotient determines a unique lifted residue for each of the two reduced powers. The prime is a divisor of a known integer $W$ in the exponents.
* If $N(X)$ counts **pairs** in this family with $m\le X$ and any $n$, then as $X\to\infty$,
$$
N(X)\ll (\log X)^4\log\log\log X.
$$
This part has no numerical hypothesis and does not use a computer search.
* Using the finite results of [PR 26](https://github.com/mateocebrian2-afk/erdos-850-research/blob/428e24a909fda38e36fcd4a9d078d4add4000092/LOSS_ORDERS.md), two exact searches now give $m>10^{300}$. In particular $n>5\cdot10^{607}$ if we also use the $K>10^8$ test of [PR 25](https://github.com/mateocebrian2-afk/erdos-850-research/blob/744d2f1ebfd91bbb24961d2ba3b279599e08affb/TWO_ODD_POWERS.md).

## 1. Analytic inputs and notation

Use Sections 1–3 of PR 26 and the analytic reductions in PR 25. Here $a,b$ denote **reduced** exponents (the $a',b'$ there). For powers $A,B$ of two distinct odd primes, $A\ge7,B\ge3$, we have
$$
K=A^aB^b,\quad Z=A^T,\quad Q=B^R,\quad m=KQ,\quad n=KZ,\quad
2Z=m^2+2Q-1.
$$
Write $h=\gcd(T,R)$, $i=T/h,j=R/h$. Here $h$ is even, $i,j,a,b$ are odd, $\gcd(T,a)=\gcd(R,b)=1$ and $T>6a$. Define
$$
v=b+R,\qquad M=\max(T/2,v),\qquad \alpha=aj,\quad \beta=bi,\quad
W=hij+\alpha+3\beta.
$$
In particular $K^{hij}=Z^\alpha Q^\beta$. Call an odd prime eligible if
$$
\ell\mid W,\qquad \ell\nmid ij,\qquad 2^{1+v_2(h)}\mid\ell-1.
$$
By PR 26 there are at least two eligible primes. Write $f$ for their number. We have
$$
130\le W=\frac{TR+aR+3bT}{h}<\frac{3Tv}{h}\le3M^2.
$$
Thus $M\ge7$ and $f\le M/3$. For $7\le M\le11$ use $5\cdot13\cdot17>3M^2$. For $M\ge12$ use $5^{M/3}>3M^2$, which holds at 12 and remains true by taking consecutive ratios.

For $\epsilon=\pm1$ put
$$
C_\epsilon=\frac{n-\epsilon}{m-\epsilon}=1+K(m+\epsilon)/2,\quad
P=C_1 C_{-1},\quad D=\gcd(P,m^2-1).
$$
The quotients are coprime and $v_2(P)=1$. By PR 26,
$$
D=\gcd(P,K^2-1)=\gcd(A^h+1,B^h+1).
$$

## 2. Extracting a large prime power

For each odd $\ell\mid C_\epsilon$ put
$$
e=v_\ell(C_\epsilon),\quad d=v_\ell(m-\epsilon)\ge1,\quad
s=v_\ell(W),\quad g=v_\ell(\beta),\quad k=e-d-s.
$$
The lower bound on $d$ uses matching supports. Only terms with $k>0$ will be used. Together they satisfy
$$
\prod_{k>0}\ell^k=\frac{P/D}{\gcd(P/D,W)}>\frac{m^2}{9W}. \tag{1}
$$
Indeed $D\mid K^2-1$, each quotient exceeds $K(m-1)/2$, and the 2 in $P$ cancels. An odd prime cannot divide both lower endpoints.

**Local assertion.** If $k>0$, then
$$
d=s-g>v_\ell(h),\qquad \ell\text{ is eligible}.
$$
Given the exponent tuple, this prime, and any $1\le k_0\le k$, the residues of $Z,Q$ and of $A^h,B^h$ modulo $\ell^{d+k_0}$ are uniquely determined. No choice of endpoint sign is needed.

**Proof.** Write $z=-\epsilon K-1$. The formula for $C_\epsilon$ and $e>d$ give
$$
1+z\equiv (1+(\epsilon m-1)/2)^{-1}\pmod{\ell^e},\qquad v_\ell(z)=d.
$$
Since $n\equiv\epsilon$ at this precision,
$$
Z\equiv-\frac1{1+z},\qquad Q\equiv-\frac{1-z}{(1+z)^2}\pmod{\ell^e}.
$$
Using $K^{hij}=Z^\alpha Q^\beta$ and multiplying by a unit, we obtain
$$
F(z)=(1+z)^{W-\beta}-(1-z)^\beta\equiv0\pmod{\ell^e}.
$$
Multiplying by $(1+z)^\beta$ gives $(1+z)^W-(1-z^2)^\beta$. The valuations of the two powers minus 1 are $s+d$ and $g+2d$, respectively, by the odd-prime lifting formula. Since $e>s+d$, they must coincide. This proves $d=s-g$, hence $s\ge d$ and $e>2d$.

The proof of PR 26, Section 3, now applies at this prime. In detail, $A^h,B^h\equiv-1\bmod\ell^d$ by the gcd identity. The order of $A$ modulo $\ell$ gives the required divisor of $\ell-1$, so $\ell\ne3$. From the displayed formulas $v_\ell(Z+1)=v_\ell(Q+1)=d$ (the numerator for $Q+1$ is $z(3+z)$). Thus $\ell\nmid ij$ by lifting, and $v_\ell(A^h+1)=v_\ell(B^h+1)=d$. Removing the $\ell$-part of the exponent $h$ by the same formula gives $d>v_\ell(h)$.

To prove uniqueness, put $z=\ell^d u$. The normalized polynomial satisfies
$$
\frac{F(\ell^d u)}{\ell^{s+d}}
\equiv \frac{W}{\ell^s}u+\frac{\beta}{\ell^g}u^2 \pmod\ell. \tag{2}
$$
For integrality and the reduction, first use the product with $(1+z)^\beta$. In a binomial expansion with exponent $N$ and variable divisible by $\ell^a$ for $a\ge1$, the coefficient of degree $r\ge2$ after scaling has valuation at least $v_\ell(N)-v_\ell(r)+ar>v_\ell(N)+a$. Use this for $a=d,2d$ respectively, then divide by the unit series with constant term 1. This gives (2) coefficient by coefficient.

There is just one nonzero root modulo $\ell$, with derivative $-W/\ell^s$ modulo $\ell$. Each further digit is unique by the linear expansion at this unit derivative. Hence $u$ is fixed modulo $\ell^{k_0}$, yielding $z,Z,Q$ modulo $\ell^{d+k_0}$. The powers $A^h,B^h$ are $-1$ modulo $\ell$, and taking the $i$-th and $j$-th powers is injective on that residue class since $\ell\nmid ij$. This proves the assertion.

## 3. Counting pairs at arbitrary heights

Fix the exponent tuple and consider $Y\le m<Y^2$ for large $Y$. Let $u_*$ be $A$ if $T/2\ge v$, and $B$ otherwise. We have $u_*^M<m$ because $Z<m^2$ and $B^v<m$. Once $u_*$ is known, the other base is unique if it exists. With $A$ fixed, $A^{2a}B^{2v}+2B^R-1$ increases strictly with $B$. With $B$ fixed, $A^{2a}(2A^{T-2a}-B^{2v})$ increases strictly once positive, and must equal $2B^R-1>0$.

Uniformly $M=O(\log Y)$ by $A\ge7,B\ge3$. At least one prime in (1) has $\ell^k>Y^{4/M}$. Otherwise the product is at most $Y^{4f/M}\le Y^{4/3}$, contradicting (1) for large $Y$ since $W=O((\log Y)^2)$.

Fix such a prime and use the smallest $k_0$ with $\ell^{k_0}>Y^{4/M}$. For all pairs using this prime the preceding section gives the same value of $u_*^h$ modulo $\ell^{d+k_0}$. Two facts bound the number $r$ of distinct selected bases.

1. They are powers of **different primes**. Indeed if $p^u,p^{u'}$ both occurred for $u'>u$, we would have $p^{h(u'-u)}\equiv1\bmod\ell^{d+k_0}$. But $v_\ell(p^{2hu}-1)=d$, so
$$
d+k_0\le v_\ell(p^{2hu(u'-u)}-1)=d+v_\ell(u'-u).
$$
This is impossible since $u'-u<p^{u'}<Y^{2/M}<\ell^{k_0}$.
2. All $r(r+1)/2$ unordered products of two bases, allowing repeats, are distinct by unique factorization. Each product is below $Y^{4/M}<\ell^{k_0}$ and their $h$-th powers are congruent modulo $\ell^{d+k_0}$. No two products can agree modulo $\ell$. If they did, the valuation of their difference of $h$-th powers would be the valuation of their difference plus $v_\ell(h)<d$, forcing their difference to vanish modulo $\ell^{k_0}$.

Thus $r(r+1)/2\le h$ by the polynomial root bound over the field modulo $\ell$. A fixed tuple contributes at most $f\sqrt{2h}$ pairs in this interval.

For completeness let $L$ be a sufficiently large constant times $\log Y$, bounding $T,R,a,b$. For fixed $h$ there are at most $(L/h)^2$ choices for $i,j$ and $L^2$ choices for $a,b$. Each tuple has $O(1)$ eligible primes above $L$ since $W\le3L^2$. For any prime $\ell\le L$ and fixed $h,i,j,b$, eligibility requires $\ell\nmid j$ and specifies one class of $a$ modulo $\ell$ by $W\equiv0$. Thus at most $2L/\ell$ choices of $a$ contribute. Summing over tuples gives the interval bound
$$
\ll L^4 \sum_{h\ge1}h^{-3/2}\left(1+\sum_{\ell\le L,\ \ell\ {\rm prime}}\ell^{-1}\right)
\ll L^4(1+\log\log L).
$$
For the last estimate, take $s_0=1+1/\log L$. The prime sum is at most $\exp(1)\log\zeta(s_0)$ by the Euler product and $\zeta(s_0)\le1+\log L$ by integration.

Now cover $m\le X$ by intervals with $Y=X^{1/2}, X^{1/4}, X^{1/8},\ldots$ down to bounded $Y$, adjusting the first upper endpoint or replacing $X$ by $X+1$. The fourth powers of the logs sum geometrically. Bounded $m$ gives bounded $K,Q$ and determines $n$ once $K$ is fixed. This proves the claimed bound on pairs.

## 4. A finite exclusion through $10^{300}$

For this section only, use the computational conclusions $m>10^{100}$ and $A^h,B^h>10^{12}$ of PR 26. Assume $m\le H=10^{300}$. As $m$ is odd, $m<H$. The enumeration uses
$$
7^T<H^2,\quad 7^a3^v<H,\quad i<50,\quad j<25,\quad T>6a.
$$
The bounds on $i,j$ follow from $Z<H^2,Q<H$. In particular $T<710,v<630,M<630,W<1\,200\,000$. Retain the parity and gcd conditions of Section 1 and require at least two eligible primes. Both programs check $f\le4$ on every retained tuple.

Equation (1) now has right side greater than $10^{192}$. At least one eligible prime satisfies $\ell^k>10^{44}$, since four powers each at most $10^{44}$ could contribute at most $10^{176}$. For $M<100$ try each eligible prime in turn. Put $k_0$ equal to the least positive integer with $\ell^{k_0}>10^{44}$. Then
$$
u_*<H^{1/M}\le10^{300/7}<\ell^{k_0}.
$$
Hence a residue for the selected base modulo $\ell^{k_0}$ already gives the entire integer.

**First implementation.** [The program](loss_lift.py) uses (2) digit by digit. With $E=T$ or $R$ as appropriate, it recovers the target $u_*^E$ modulo $\ell^{k_0+d}$. Put $c=v_\ell(h)=v_\ell(E)$. For each residue $x$ with $x^h=-1$ modulo $\ell$, check the target modulo $\ell^{c+1}$. A digit change $x\mapsto x+t\ell^j$ for $j\ge1$ changes $x^E$ by $t\ell^j E x^{E-1}$ modulo $\ell^{j+c+1}$, by the binomial valuation bound of Section 2. Thus each subsequent digit is determined uniquely through modulus $\ell^{k_0+d-c}$, which exceeds the base. Here the local digit index $j$ is unrelated to $R/h$.

**Alternative implementation.** [The audit](audit_loss_lift.py) enumerates $T,R$ first and takes their gcd. It uses $y_0=(\epsilon m-1)/2$ in place of $z$. The relation $z\equiv-y_0/(1+y_0)$ gives
$$
(1+y_0)^{W-2\beta}(1+2y_0)^\beta\equiv1,\quad
Z\equiv-(1+y_0),\quad Q\equiv-(1+y_0)(1+2y_0)\pmod{\ell^e}.
$$
After scaling $y_0=\ell^d u$, the normalized polynomial has linear and quadratic coefficients $W/\ell^s$ and $-\beta/\ell^g$ modulo $\ell$, by the same change of variables in (2). The audit uses Newton steps at the simple unit root. To recover the base, each initial nonzero residue $x$ is lifted to a root of unity by raising it to $\ell^{k_0+d-1}$ modulo $\ell^{k_0+d}$. This preserves the residue and gives $(\ell-1)$-st power 1 by Euler's theorem, hence $E$-th power $-1$ for the selected roots. For the remaining factor congruent to 1 modulo $\ell$, solve $u^E=D_0$ with $D_0$ the negative of the target. An approximation with $D_0/u^E=1+\delta$ and $\ell^{c+j}\mid\delta$ is multiplied by $1+\delta/E$, doubling $j$ up to the precision limit. Division cancels $\ell^c$ before inverting the unit. This follows by the same binomial estimate.

For $M\ge100$, $u_*<1000$ so both programs directly test every odd base above or equal to its minimum. Require at least two eligible primes dividing $u_*^h+1$. Recover the other base by monotone search in one program and by the integer-root identities in PR 26, Section 4, in the other. In both tests include odd integers which are not prime powers.

| Quantity | Both implementations |
|---|---:|
| Tuples with 2, 3, 4 eligible primes | 587,979 · 22,326 · 8 |
| Total tuples | 610,313 |
| Tuples with $M<100$ | 4,893 |
| Lifted residues of the selected base | 22,266 |
| In the required range with correct parity | 0 |
| Other base checks for $M\ge100$ | 74,671 |
| Equalities | 0 |

Together with PR 26 this gives $m>10^{300}$. The further bound on $n$ follows from $n=KZ>K m^2/2$. The [list comparison](compare_loss_lift.py) checks both coordinates, including the unused one, on all 4,893 tuples. It matches 19,704 lists with 44,532 total entries. There are 634 lists with $\ell\mid h$ and 872 with $\ell^2\mid W$.

## 5. Reproduction and limits

Use Python 3.9 or later with SymPy and assertions enabled.

~~~sh
python3 loss_lift.py > /tmp/loss_lift.log
python3 audit_loss_lift.py > /tmp/audit_loss_lift.log
python3 compare_loss_lift.py > /tmp/compare_loss_lift.log
diff -u loss_lift.log /tmp/loss_lift.log
diff -u audit_loss_lift.log /tmp/audit_loss_lift.log
diff -u compare_loss_lift.log /tmp/compare_loss_lift.log
~~~

[First log](loss_lift.log) · [audit](audit_loss_lift.log) · [residue comparison](compare_loss_lift.log).

The programs share the mathematics. Their agreement does not replace independent review of the analytic inputs and the lifting argument. The count still grows with $X$. It permits isolated pairs at arbitrarily large heights. A remaining difficulty is to rule out the simultaneous realization of the required lifted residues by the two integer prime powers without imposing a height cutoff. This note does not settle the loss case or Erdős #850.
