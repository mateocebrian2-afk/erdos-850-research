# Dividing the endpoint difference by the center in degrees 9 and 11

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Partial results for review

For positive starts $x<y$ put $m=x+1$, $n=y+1$. Reduce $(n-m)/(m^3-m)=a/b$ and set $h=\gcd(m,b)$. For an odd degree $k$, define

$$
N_k=\operatorname{lcm}_{i=-1,0,1}\frac{n+i}{\gcd(n+i,(m+i)^k)}.
$$

**Proposed bounds.** For $m\ge1000$ and arbitrary $n>m$,

$$
m^2<\max\left\{1+b^5 N_9,\ 160000\, b^4 N_9^2\frac{h}{\gcd(h,63)}\right\}. \tag{1}
$$

With $w=bN_{11}h/\gcd(h,6)$,

$$
m^2<w^3\max\{9\cdot10^6 b^{10},\ 12\cdot10^{10} b^4,\ 3\cdot10^{11} b^2\}. \tag{2}
$$

Neither inequality assumes equality of prime sets. Under the #850 assumption, $N_k>1$ implies that at some position $i$ a prime satisfies $v_p(n+i)>k v_p(m+i)$ with $v_p(m+i)\ge1$. Using the project's [smaller-start bound](README.md) of $x>140,000,000$ gives these sufficient ranges by putting $N_k=1$ on the right.

| Conclusion for a hypothetical match | All $h$ | If $\gcd(m,b)=1$ |
|---|---:|---:|
| Some exponent exceeds 9 times its lower value | $b\le165$ | $b\le591$ |
| Some exponent exceeds 11 times its lower value | $b\le4$ | $b\le5$ |

The first term in (1) is only needed when $a<b$. For the first column $h\mid b$ gives $h/\gcd(h,c)\mid b/\gcd(b,c)$. The exact inequalities can cover other individual denominators too. All coordinatewise-divisible matches have $b=1$ or $2$ by taking the lcm of the lower entries. In particular such a match requires a prime power of exponent at least 12 in the upper triple. This is a relative exponent statement. It does not exclude arbitrary growth.

## 1. An extra integral expression

Use $N=N_k$, $r=b/a$, and set

$$
J_i=N\frac{(m+i)^k}{n+i},\qquad
T_i=\frac{a}{bN}J_i=\frac{(m+i)^k}{m^3-m+r(m+i)}.
$$

Write $C=T_0$, $L=T_1-T_{-1}$, $H=T_1+T_{-1}-2C$. All three have denominator dividing $bN$. More importantly,

$$
\frac{m}{h}\mid J_1-J_{-1},\qquad bNh\,L/m\in\mathbb Z.
$$

Indeed $m\mid b(n-m)$ gives $m/h\mid n-m$, so $n\equiv m\equiv0$ modulo $m/h$. At either endpoint $(n+i)J_i=N(m+i)^k$ then gives $J_i\equiv N$ since $k$ is odd. This makes $L/m$ available in the cancellation argument of [the ninth-power note](NINTH_POWER.md). More generally $cbN L/m$ has denominator dividing $h/\gcd(h,c)$.

For use when $a$ is small, put $g=\gcd(m,n)$, $u=n/g$ and $d=m/g$. Then $d\mid b$ and $(b/d)u=am^2+b-a$, so $\gcd(u,g^2)\mid b-a$. The middle denominator is $u/\gcd(u,g^{k-1})$. Comparing valuations as in [the previous proof](NINTH_POWER.md), if $a\ne b$ we have

$$
a(m^2-1)/b < u \le N |b-a|^{(k-1)/2}. \tag{3}
$$

If $a=b$, then $n=m^3$. The factor $m^2-m+1$ of $n+1$ has gcd at most 3 with $(m+1)^k$ by substitution of $m=-1+3j$ modulo 9. Thus $3N\ge m^2-m+1$, enough for both bounds. For $a<b$, (3) gives $m^2-1<N b^{(k+1)/2}$. For $b<a\le t b$ it gives $m^2-1<N t^{(k-3)/2} b^{(k-1)/2}$. These prove (1) when $a\le20b$ and (2) when $a\le100b$.

## 2. How to check the expansions

For each expression $F$ below, write $F=P_F(m,r)+R_F/m^2$ where $P_F$ is the polynomial part in $m$. Let $P_F^0=P_F(m,0)$. All displayed polynomial parts have integer coefficients. To reproduce them, multiply by

$$
Q=(m^2-1+r)((m^2+r)^2-m^2).
$$

Each $QT_i$ is polynomial after cancelling $m+i$, and $QL$ is odd in $m$ for odd $k$, so $QL/m$ is polynomial too. Divide $QF$ by $Q$ in $m$ to obtain $P_F$ and remainder $e$. Then $R_F=m^2 e/Q$. The [exact checker](odd_powers.py) verifies each interval $l<R_F<u$ below by expanding $(m^2e-lQ)/m^6$ and $(uQ-m^2e)/m^6$ as polynomials in $1/m,r$. For each it adds all negative monomials at the upper endpoints and positive monomials at the lower endpoints, obtaining a positive lower bound. This uses $0\le1/m\le1/1000$ and the indicated range of $r$. The [log](odd_powers.log) includes the full polynomial parts.

## 3. Degree 9

Assume $0<r<1/20$. Define $W=bN h/\gcd(h,63)$ and

$$
X=220C-20mL+(2m^2+58)H-63L/m.
$$

Then $WX$ is integral. Division gives

$$
\begin{aligned}
P_H&=72m^4+324m^2+492-(90m^2+600)r+110r^2,\\
P_X&=4m^6+190m^4-482m^2-8018-286r^2-4r^3,
\end{aligned}
$$

with $300<R_H<514$ and $-11600<R_X<-10000$. In particular the linear term in $r$ in $P_X$ vanishes. Since $ar=b$, the positive integer $a^2 bN(H-P_H)$ gives $m^2<514 a^2 bN$. The positive integer $W(P_X^0-X)$ now gives

$$
1<W\left(287 b^2/a^2+11600/m^2\right)
<\frac{W}{m^2}(287\cdot514\, b^3 N+11600).
$$

As $287\cdot514+11600<160000$, this proves (1).

## 4. Degree 11 up to a large numerator

Assume (2) fails and $0<r<1/100$. Set $E=6L/m-H$, so $wE$ is integral. Here

$$
\begin{aligned}
P_H={}&110m^6+770m^4+1694m^2+2024\\
 &-(132m^4+1254m^2+4224)r+(156m^2+1898)r^2-182r^3,\\
P_E={}&22m^6+1342m^4+5962m^2+9592\\
 &-(12m^4+1674m^2+10992)r+2002r^2+14r^3.
\end{aligned}
$$

The bounds are $1900<R_H<2100$ and $9800<R_E<10300$. The positive integer $a^3 bN(H-P_H)$ gives $m^2<2100 a^3 bN$, hence $a>16 b^3 w$ by the first term of (2).

Now $a^2w(E-P_E+14r^3)$ is a positive integer. Thus

$$
1<14 b^3w/a+10300a^2w/m^2.
$$

Suppose $a\le2100b^2w$. If $a\ge32 b^3w$ the right side is at most $14/32+10300\cdot2100^2/(12\cdot10^{10})<1$. If $a<32 b^3w$, the first term is below $14/16$. The second is bounded by $10300\cdot32^2/(9\cdot10^6 b^4)$ for $b\ge2$ or $10300\cdot32^2/(12\cdot10^{10})$ for $b=1$, both below $1/8$. Thus $a>2100 b^2 w$.

Finally retain the quadratic and cubic terms in $E$, clearing only the linear term by multiplying by $aw$. The positive integer $aw(E-P_E+2002r^2+14r^3)$ gives

$$
1<2003 b^2w/a+10300aw/m^2.
$$

The right side is convex in $a$. At $2100 b^2 w$ it is at most $2003/2100+10300\cdot2100/(12\cdot10^{10})<1$. At $m^2/(11000w)$ it is at most $2003\cdot11000/(12\cdot10^{10})+10300/11000<1$. Using (2)'s assumed failure, these endpoints are in increasing order. We conclude

$$
a>m^2/(11000w),\qquad z=m^2r<11000bw,\qquad r<10^{-7}.
$$

## 5. Degree 11 at large numerators

Two further combinations eliminate the remaining range. Set

$$
\begin{aligned}
B&=624 C-(48m+231/m)L+(4m^2+172)H,\\
D&=(468m^2-1170)C+(3m^4+174m^2+325)H-(36m^3+372m)L.
\end{aligned}
$$

Both $2wB$ and $wD$ are integers since $6\mid 2\cdot231$. The weights can be found by cancelling the coefficients of $m^i r^j$ with $j>0$ and $i\ge2j$ in polynomial division. In terms of $z$ the resulting expansions are

$$
\begin{aligned}
m^2(B-P_B^0)&=-910z^2+120120z+\delta_B+R_B,\\
m^2(D-P_D^0)&=-6z^3+4368z^2-168168z+\delta_D+R_D,\\
\delta_B&=-8rz^2+(1274r+2068r^2+24r^3)z,\\
\delta_D&=(1664r-10136r^2-270r^3-36r^4)z+(96r+18r^2)z^2.
\end{aligned}
$$

For $0<r<10^{-7}$ we have $|R_B+210210|<1$ and $|R_D-190806|<1$. In particular

$$
2w|B-P_B^0|<\frac{2w}{m^2}(911z^2+120121z+210211)<1
$$

by $z<11000bw$ and $m^2\ge3\cdot10^{11}b^2w^3$. Hence $B=P_B^0$. For $z\ge132$ the first expansion is bounded above by $-909z^2+120121z-210209$, negative and decreasing there. Thus $z<132$.

On $0\le z\le132$ both $|\delta_B|$ and $|\delta_D|$ are below 1 by direct substitution of bounds. Consequently

$$
|-910z^2+120120z-210210|<2.
$$

This quadratic is increasing up to 66 and symmetric about 66. Evaluating it at $1.7$ and $1.9$ confines $z$ to $(1.7,1.9)$ or $(130,131)$. On the first interval the cubic $-6z^3+4368z^2-168168z+190806$ lies between $-130000$ and $-50000$, and on the second it lies between $30000000$ and $50000000$, by bounding its terms separately. The error of less than 2 leaves

$$
0<w|D-P_D^0|<50000002w/m^2<1.
$$

This contradicts integrality and proves (2).

## Checks and limitations

Run **python3 odd_powers.py** with SymPy and assertions enabled. Besides polynomial division and rational interval checks, the script tests both bounds and the endpoint divisibility on 41,038 pairs. Those examples do not establish the theorem. The project computation used for the numerical corollaries was not repeated for this note.

The rational multiplier comes from [Luis Cebrian Fraile's cubic-ratio work](CUBIC_RATIO.md). The argument leaves $b$ unrestricted in general and offers no upper bound on the possible excess exponents. The unrestricted Erdős problem remains open. Research, code and writing by OpenAI ChatGPT (GPT-6, Codex) for Mateo Cebrián Fraile. Independent human review and priority assessment are pending.
