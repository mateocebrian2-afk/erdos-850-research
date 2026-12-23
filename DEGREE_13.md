# A thirteenth-power obstruction for integral gap ratios

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Partial result for review

For positive integers $x<y$ put $m=x+1$, $n=y+1$, and reduce

$$
\frac{n-m}{m^3-m}=\frac ab,\qquad
N=\operatorname{lcm}_{i=-1,0,1}\frac{n+i}{\gcd(n+i,(m+i)^{13})}.
$$

**Proposed theorem.** For all such pairs, without restrictions on prime sets,

$$
\boxed{m^2<(140\,000\,000)^2 b^{21} N^5.}
$$

**Application to #850.** If the prime sets agree at each position and $x(x+1)(x+2)$ divides $y-x$, then $b=1$. The project's [earlier computation](README.md) gives $x>140\,000\,000$, so $N>1$. Taking a prime divisor of $N$ gives

$$
v_p(n+i)>13v_p(m+i)\ge13
$$

for some position. Thus an upper entry is divisible by a fourteenth power of a prime. The relative bound is stronger for primes repeated below. In particular this covers every odd $x$ for which all three lower entries divide their partners, since then their lcm is their product.

For an even $x$ with three divisibilities the lcm is half the product. The previously proved [degree 11 restriction](ODD_POWERS.md) still applies throughout. When $b=2$ this new argument forces $N>1$ only from $m\ge202\,741\,656\,302$ onward. More generally the theorem bounds the height for any fixed $b,N$. The proof gives no universal bound on $b$ or the excess exponents.

## 1. Integral expressions

Let $T=140\,000\,000^2$, $W=b^4N$. Suppose for contradiction that $m^2\ge T b W^5$. Write $r=b/a$, $v=m^{-2}$, $z=m^2r$. We first reduce to $r<1/100$.

If $a=b$, then $n=m^3$, so the factor $m^2-m+1$ of $n+1$ has gcd at most 3 with $(m+1)^{13}$ (substitute $m=-1+3j$ modulo 9). Thus $3N\ge m^2-m+1$, impossible. Otherwise put $g=\gcd(m,n)$, $u=n/g$, $d=m/g$. Then $d\mid b$ and $(b/d)u=am^2+b-a$, so $\gcd(u,g^2)\mid b-a$. The middle denominator is $u/\gcd(u,g^{12})$ and $\gcd(u,g^{12})\mid\gcd(u,g^2)^6$. Hence

$$
a(m^2-1)/b < u \le N |b-a|^6.
$$

For $a<b$ this gives $m^2-1<N b^7$ and for $b<a\le100b$ it gives $m^2-1<100^5 N b^6$, both impossible.

Use the endpoint congruence of [the preceding note](ODD_POWERS.md). Set

$$
T_i=\frac{(m+i)^{13}}{m^3-m+r(m+i)},\quad
C=T_0,\quad L=T_1-T_{-1},\quad H=T_1+T_{-1}-2C.
$$

Then $bNT_i=aJ_i$ with $J_i=N(m+i)^{13}/(n+i)$ integral. For $h=\gcd(m,b)$ we have $m/h\mid n-m$, so $J_1\equiv J_{-1}\equiv N\bmod m/h$ by reducing $(n+i)J_i=N(m+i)^{13}$ at the endpoints. Thus $bNh L/m$ is integral.

For each linear combination $X$ in the [coefficient table in the checker](degree13.py), the integer $c$ next to it specifies how many powers of $r$ to clear. Put

$$
Q=(m^2-1+r)((m^2+r)^2-m^2),\qquad q=Q/m^6.
$$

The individual denominators of the $T_i$ after cancelling $m+i$ are the three quadratic factors of $Q$. Also $QL$ is odd in $m$, so $QX$ is polynomial even when $X$ contains $L/m$. Divide $QX$ by the monic $Q$ in $m$ and retain from the quotient only terms of degree at most $c$ in $r$. Call the result $P_{X,c}$. Its coefficients are integers. Define

$$
R_X=\frac{QX-QP_{X,c}}{m^6 r^c}.
$$

The number $b^{c+1} N R_X/q$ is integral for combinations without $L/m$, and the extra factor $h$ suffices for those containing it. Indeed $R_X/q=(X-P_{X,c})(a/b)^c$. Thus the following multipliers work by divisibility, using $h\mid b$.

| Forms | $c$ | Multiplier |
|---|---:|---:|
| $H,V$ | 4 | $bW$ |
| $M,K$ | 3 | $W$ |
| $I,J,G$ | 2 | $W$ |
| $B,E$ | 1 | $W$ |
| $A,U$ | 0 | $W$ |

Here $0.999<q<1.001$. Whenever the absolute value of a residual times its multiplier is below $0.999$, the residual must vanish. For $Y=51R_I-4R_B$ this is true with multiplier $W$ as well.

## 2. Certificate construction and verification

The coefficients were found by cancelling powers of $m$ in the residuals, including terms with negative degree in the expansion at infinity. For example, when $r$ is of size $m^{-2}$, terms $m^i r^j$ with $i-2j\ge0$ can obstruct a small residual. Cancelling selected coefficients is a linear system in the weights of $C,H,L$. Searching integer combinations within its solution space improves the constants. The proof uses only the resulting explicit weights.

All interval statements below are rational bounds. Run **python3 degree13.py** with SymPy and assertions enabled. The [checker](degree13.py) is part of the proof. It starts with the three defining fractions and the eleven rows of weights, performs polynomial division, checks the residual identities and bounds the expanded polynomials by adding signed monomial intervals. The substitutions always use nonnegative variables. For example, on a range of $z$ one can set $t=vz^2$, $j=1/z$, so $v=tj^2$ and $r=tj$. Allowing $t,j$ to vary independently in their enclosing intervals only weakens the estimate. See the [exact output](degree13.log).

## 3. From small numerators to the transition range

Write $S=R_H r^4/v$. The checker gives $7500<S<8300$ for $0<r<1/100$. If $r\ge1/(500W)$, we get

$$
0<bW R_H<8300\cdot500^4/T<0.999,
$$

impossible. The term of degree 4 in the quotient for $H$ is $272r^4$. Clearing through degree 3 instead gives the residual $rR_H+272rq$ with multiplier $W$. If $r\ge1/(10000bW)$, its product with $W$ is positive and below

$$
8300\cdot10000^3 b^2/(TW) +272\cdot1.001/500<0.999.
$$

Thus $r<1/(10000bW)$.

Let $\epsilon=95/10^9$. If $r\ge\epsilon/(bW)$, then $v/r^2\le1/175$ because $W\ge b$ and $T\epsilon^2>175$. On this box $R_V=\alpha r+\beta/z$ with $150<\alpha<160$ and $1.67\cdot10^9<\beta<1.69\cdot10^9$. Consequently

$$
0<bW R_V<160/10000+1.69\cdot10^9/(T\epsilon)<0.999,
$$

since $b/W^3\le1$. This forces $r<\epsilon/(bW)$.

For $z\ge35\,000\,000 W$, the residual $R_M$ has the same shape $\alpha r+\beta/z$, now with $9.5\cdot10^6<\alpha<9.6\cdot10^6$ and $30\cdot10^6<\beta<31\cdot10^6$. For $z\ge500\,000\,000 W$ we have $0<WR_M<9.6\cdot10^6\epsilon+31/500<0.999$. Otherwise set $d=z/W$. Then

$$
0<WR_M<9.6\cdot10^6 d/T +31\cdot10^6/d.
$$

This convex function is below $0.999$ at both ends of $[35\cdot10^6,500\cdot10^6]$. It follows that $z<35\cdot10^6 W$.

## 4. Intermediate values of $z$

Set $d=z/W$ as above. The three next checks are

| Range of $d$ | Exact enclosure |
|---|---|
| $8\,000\,000$ to $35\,000\,000$ | $-7600000<zY<-7300000$ |
| $1\,100\,000$ to $8\,000\,000$ | $-974000<z(R_J+152vz^2)<-970000$ |
| $200\,000$ to $1\,100\,000$ | $-189000<zR_I<-180000$ |

The first two use $vz^2\le d^2/T$ and the third uses $vz^3\le d^3/T$, with $1/z\le1/d$. The first and last imply nonzero residuals of magnitude below $0.999/W$. In the middle row $R_J<0$ and

$$
-WR_J<974000/d+152d^2/T<0.999
$$

by convexity and the endpoint values. Hence $z<200000W$.

For $4\le z\le200000W$ put $t=vz^2$ and $j=1/z$. The next enclosure is

$$
\left|\frac{R_K}{vz}-28590z-4454265200+\frac{14312530890}{z}\right|<50000000.
$$

It gives $R_K>0$ since $4454265200-14312530890/4>50000000$. Moreover

$$
WR_K<(28590\cdot200000+4454265200+50000000)\cdot200000/T<0.999.
$$

Here we used $vW z^2\le200000^2/T$ and $vW z\le200000/T$. Thus $z<4$.

## 5. Bounded and small $z$

For $2\le z\le4$ define

$$
g(z)=-108817890z^2-3806610080z+7074390330+375707640/z.
$$

The checker gives $|z(R_G/v-g(z))|<100$. The function decreases on this interval and its endpoint values imply $-11\cdot10^9<R_G/v<0$. This contradicts integrality since $Wv\le1/T$.

For $10^{-6}/W\le z\le2$, the expression $zR_E/v$ has magnitude below $4\cdot10^9$ and differs by less than 1 from

$$
5988z^4-9487632z^3+876443568z^2-1771589442z-1234982.
$$

This is below $-1$ since $5988\cdot8+876443568\cdot2<1771589442$. Thus $R_E<0$ while $W|R_E|<4\cdot10^{15}/T<0.999$, again impossible.

Finally take $0<z<10^{-6}/W$. Here $R_A=\alpha z+\beta v$ with $340339<\alpha<340341$ and $-1195195<\beta<-1195193$. Thus $W|R_A|<340341/10^6+1195195/T<0.999$, so $R_A=0$. Consequently

$$
3.50<s=z/v=-\beta/\alpha<3.53.
$$

Substitution of $r=sv^2$ gives $-30000<R_U/v<-15000$. This last nonzero residual has $W|R_U|<30000/T<0.999$, the final contradiction.

## Scope and reproducibility

The checker also tests 50,682 arbitrary pairs independently of the continuous interval estimates. Those numerical samples do not establish the theorem. The earlier smaller-start computation used for the integral-ratio corollary has not been rerun here. The proof is computer-assisted and depends on exact symbolic arithmetic. The general question and a uniform construction in every odd degree remain open.

This extends the [odd-power work](ODD_POWERS.md) using the [rational multiplier](CUBIC_RATIO.md) studied by Luis Cebrian Fraile. Research, code and writing by OpenAI ChatGPT (GPT-6, Codex) for Mateo Cebrián Fraile. Independent human review and priority assessment are pending.
