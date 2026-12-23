# A ninth-power bound from three shifted fractions

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Partial result for review

For **any** positive integers $x<y$ put $m=x+1$, $n=y+1$, and reduce

$$
\frac{a}{b}=\frac{n-m}{m^3-m}.
$$

Let $N$ be the least common denominator of $(m+i)^9/(n+i)$ for $i=-1,0,1$. Equivalently,

$$
N=\operatorname{lcm}_{i=-1,0,1}\frac{n+i}{\gcd(n+i,(m+i)^9)}.
$$

**Claim.** Without assumptions on the prime sets,

$$
\boxed{m^2<7\,500\,000\,b^7 N^3.}
$$

For #850 the [existing project computation](README.md) gives $x>140\,000\,000$. Using that computation, **if $b\le22$ then some $p,i$ satisfy $v_p(n+i)>9v_p(m+i)\ge9$**, with no upper bound on the partner. Indeed $7\,500\,000\cdot22^7<140\,000\,000^2$, hence $N>1$, and a prime of $N$ must occur on both sides by the support condition. This covers all coordinatewise-divisible matches since then $n-m$ is a multiple of $(m^3-m)/\gcd(m-1,2)$, giving $b=1$ or $2$. It also covers some nondivisible patterns. For $b=1,2$ the respective lower bounds on $N$ are 1,378 and 274. The analytic claim itself uses no search and gives a threshold for every $b$.

The proof uses the [rational multiplier](RATIONAL_SLOPE.md) and the [central valuation comparison](CUBIC_RATIO.md) of Luis Cebrian Fraile. Its main step is to choose a linear combination of three ratios whose polynomial part in $m$ has no dependence on $b/a$ in positive degrees. This makes integrality effective even for very large $a$. The exponent 9 is a result of this choice, with no optimality claim.

## 1. Small numerators

Suppose to the contrary $m^2\ge7\,500\,000\,b^7 N^3$. In particular $m>1000$. If $a=b$ then $n=m^3$, and $m^2-m+1$ divides $n+1$. Its gcd with $(m+1)^9$ is at most 3, since its only possible common prime is 3 and substitution of $m=-1+3k$ gives 3 modulo 9. Thus $3N\ge m^2-m+1$, impossible.

Write $g=\gcd(m,n)$, $u=n/g$, $d=m/g$. Then $d\mid b$ since $b(n-m)=a(m^3-m)$ and $\gcd(d,u)=1$. We have

$$
(b/d)u=am^2+b-a,\qquad \gcd(u,g^2)\mid b-a.
$$

The middle denominator is $u/\gcd(u,g^8)$ and $\gcd(u,g^8)\mid\gcd(u,g^2)^4$ by valuations. Therefore

$$
a(m^2-1)/b < n/m \le u \le N|b-a|^4.
$$

For $a\le b$ this implies $m^2-1<N b^5$, and for $b<a\le100b$ it gives $m^2-1<10^6 N b^4$. Both contradict our assumption.

## 2. A second difference

Put $r=b/a<1/100$ and

$$
T_i=\frac{a}{b}\frac{(m+i)^9}{n+i}
=\frac{(m+i)^9}{m^3-m+r(m+i)},\qquad
Q=(m^2-1+r)((m^2+r)^2-m^2).
$$

Each $bNT_i$ is integral. Write $H=T_1+T_{-1}-2T_0$ and $h=72m^4+324m^2+492$. Direct expansion gives

$$
H-h=-(90m^2+600)r+110r^2+R/Q,
$$

where

$$
\begin{aligned}
R={}&m^4(510-1530r+990r^2-132r^3)\\
 &+m^2(-510+2040r-3006r^2+1716r^3-240r^4)\\
 &-2r+494r^2-1092r^3+710r^4-110r^5.
\end{aligned}
$$

Bounding each monomial separately with $0<r<1/100$ and $0<1/m<1/1000$ gives $0.999<Q/m^6<1.001$ and $490<R/m^4<512$. In particular $0<R/Q<520/m^2$.

Since $ar=b$, both $a^2 bN R/Q$ and $a bN(110r^2+R/Q)$ are positive integers. The first implies

$$
m^2<520a^2 bN,
$$

so $a>120 b^3 N$ since $520\cdot120^2<7\,500\,000$. The second implies, writing $s=a/(b^3N)$,

$$
1<\frac{110b^3 N}{a}+\frac{520abN}{m^2}
\le\frac{110}{s}+\frac{520s}{7\,500\,000}.
$$

This convex function is below 1 at both 120 and 5,000. Hence **$a>5000 b^3 N$**.

## 3. Cancellation for large numerators

Set $L=T_1-T_{-1}$ and

$$
A=110T_0-10mL+(m^2+22)H,\qquad p=2m^6+158m^4+3350m^2+6344.
$$

The weights can be found by taking $uT_0+vmL+(wm^2+j)H$ and cancelling the coefficients of $rm^4,r^2m^2,rm^2$ after division in $m$. Expanding $U=Q(A-p)$ gives

$$
\begin{aligned}
U={}&-m^6r(4620+220r+2r^2)\\
 &+m^4(6720-6930r-7876r^2-158r^3)\\
 &+m^2(-6720+18378r-14608r^2-3350r^3)\\
 &-44r+6388r^2-6344r^3.
\end{aligned}
$$

Here $r<1/(5000 b^2 N)$. Put $z=m^2r$. Bounding monomials as before gives

$$
6718<U/m^4+(4620+220r+2r^2)z<6721.
$$

Consequently the integer $bN(A-p)$ satisfies

$$
|bN(A-p)|<\frac{bN}{0.999}\left(4621r+\frac{6721}{m^2}\right)
<\frac{4621/5000+6721/7\,500\,000}{0.999}<1.
$$

Thus $U=0$, forcing $1.45<z<1.46$. To rule out exact cancellation use the second difference again. Define

$$
W=Q\big(154(H-h)+20160-3m^2(A-p)\big).
$$

The coefficient of $m^6$ independent of $r$ and the coefficient of $m^8r$ both cancel. Explicitly,

$$
\begin{aligned}
W/m^4={}&(660+6r)z^2+(-43890-1012r+474r^2)z\\
 &+58380-59334r-73216r^2-1038r^3\\
 &+(-58380+161412r-127468r^2-30864r^3)/m^2\\
 &+(-308r+55916r^2-55608r^3)/m^4.
\end{aligned}
$$

Substitution of the same bounds on $r,1/m$ and the interval for $z$ term by term gives $-5000<W/m^4<-3000$. Therefore $bN W/Q$ is a **nonzero integer** of absolute value below $5000 bN/(0.999m^2)<1$. This contradiction proves the claim.

## Reproduction and limits

Run `python3 ninth_power.py` with SymPy and assertions enabled. The [checker](ninth_power.py) independently expands the three identities from the defining fractions, bounds the coefficients using rational intervals and checks 41,674 numerical controls. See the [log](ninth_power.log). The numerical controls include arbitrary pairs without matching prime sets. They do not prove the theorem.

The inequality allows both $N$ and $b$ to grow. Even for $b=1$ there is no contradiction when some upper exponents are very large. The general problem remains open. Research, code and writing by OpenAI ChatGPT (GPT-6, Codex) for Mateo Cebrián Fraile. Independent human review and priority assessment are pending.
