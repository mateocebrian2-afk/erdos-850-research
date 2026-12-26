# A descent from the central quotient for two endpoint rises

26 December 2026 · Erdős #850 · Proposed partial result for review

Write $N=x+1$, $M=y+1$, and $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume matching prime supports at each position, $M>N\ge2^{27}$, and
$$
X_i\mid Y_i^3\quad(i=-1,0,1),\qquad M\mid N^3.
$$
Thus no prime multiplicity falls by a factor above three, and rises beyond three are allowed only at the two endpoints. We do not need to assume that such rises actually occur. The application to all potential matches uses the earlier [smaller-start exclusion](README.md) through 140 million ([last interval](middle_reconstruct_100_140M.log)), which was not repeated here.

## 1. Height, separation and the reduced denominator

Let $t=\log_N M$, $q=M^3/N^5$, and write $M/N=a/b$ in lowest terms. Then
$$
\boxed{(3/2)^{4/9}N^{11/9}<M<(20/7)^{8/15}N^{29/15}.}
$$
In particular $11/9<t<1.964$. In addition,
$$
\boxed{q<61/100\qquad\text{or}\qquad q>41/25.}
$$
For even $N$ we obtain $q<39/100$ or $q>13/5$. These gaps are in the normalized ratio $q$. Their widths in $t$ decrease as $N$ grows.

The center cannot have an integral ratio. More precisely,
$$
b>\begin{cases}
\sqrt{M/(2N)} & q<61/100,\\
N^2/(\sqrt{2}\,M) & q>41/25 .
\end{cases}
$$
The first bound implies $b\ge7$ and the second $b\ge2$ in the stated range. In particular at least one central multiplicity must decrease, while another must increase since $a>b$. The two changes are at distinct primes.

These conclusions improve the range $7/6<t<7/3+1/81$ for the two endpoints in [SAME_DIRECTION.md](SAME_DIRECTION.md). The adjacent case is separate. Neither surviving range is claimed empty.

## 2. Two initial integers

Set $A=N^2$ and $c=N^3/M$. We have $1<c<A$. Indeed if $c=1$, the factors $N^2-N+1$ and $N^2+N+1$ of $M+1$ and $M-1$ can only have prime factors from $N+1$ and $N-1$, respectively. Both factors exceed one and each reduces to 3 modulo its corresponding lower entry. This would require 3 to divide both $N+1$ and $N-1$.

Since $A/c=a/b$, put $A=ag$, $c=bg$ with $g=\gcd(A,c)$. From $N\mid M^3$ we obtain $b^3\mid a^3N^2$, hence $b^3\mid g$. Write $g=b^3h$ with $h$ a positive integer. In particular
$$
c^3\le g^4,\qquad h=g^4/c^3=N^3/(M b^4).
$$

For $i=\pm1$ we have $N+i\mid(M+i)^3$. Reducing $c(M+i)=N^3+ci$ and $b(M+i)=aN+bi$ modulo $N+i$ gives $i(c-1)$ and $i(b-a)$ respectively. Taking the least common multiple of the endpoint moduli proves that both
$$
k=\frac{2(c-1)^3}{A-1},\qquad e=\frac{2(a-b)^3}{A-1}
$$
are positive integers. The factor 2 covers the possible common prime of the endpoints.

We use two established facts.

* By the [Catalan–Mihăilescu theorem](https://mathworld.wolfram.com/CatalansConjecture.html), $A-1$ is not a cube for $N\ge2^{27}$. Thus $k,e\ne2$.
* The integral points on $Y^2=X^3+4$ are $(0,\pm2)$, as recorded for [LMFDB 108.a2](https://www.lmfdb.org/EllipticCurve/Q/108/a/2). If $e=1$, then $(X,Y)=(2(a-b),2N)$ is an integral point with positive $X$. Hence $e\ge3$.

The lower height bound follows immediately. Since $b/a=c/A>1/A$ and $b^4\le c$,
$$
3\le e<2a^3/A\le 2M^{9/4}/N^{11/4}.
$$
Without using the integral-point classification, the same step with $e\ge1$ gives $M>2^{-4/9}N^{11/9}$.

## 3. Successive integer quotients

Since $c^3\le g^4$ and $c>1$ we have $g>1$. Reducing $k(ag-1)=2(bg-1)^3$ modulo $g$ gives $k\equiv2\pmod g$. Thus $k\ne1$, and the previous section excludes $k=2$. Define the positive integer
$$
L=(k-2)/g.
$$
Substitution and division by $g$ yield
$$
ka=2b^3g^2-6b^2g+6b+L.
$$
In particular $2a\equiv6b+L\pmod g$. A second integer, this time signed, is
$$
d=\frac{2a-6b-L}{g}=\frac{2(a^2-3ab+3b^2-b^3g)}{A-1}.
$$
Two useful identities follow by expansion:
$$
e=2b^3+ad,\qquad E k=(L+2b)^3,\quad E=4b^3-dL.
$$
In particular $E$ is a positive integer. Also $d\ne0$. Indeed $d=0$ would imply $a^2-3ab+3b^2=b^3g$, hence $b\mid a^2$ and $b=1$. Then $e=2$, already excluded. If $N$ is even the second expression for $d$ makes $d$ even.

## 4. A lower bound for the first quotient

We prove $L>(7/10)\sqrt g$. Since $1<c<A$,
$$
g<k<2c^3/A\le2g^4/A,\qquad g^3>A/2\ge2^{53}.
$$
Consequently $g^{1/6}>15/2$ and $g^{1/3}>56$.

First suppose $L\le\sqrt g/2$. Using $b\le g^{1/3}$,
$$
1\le E=\frac{(L+2b)^3}{2+Lg}
<\frac{L^2}{g}+\frac{6L}{g^{2/3}}+\frac{12}{g^{1/3}}+\frac8L
<\frac{259}{300}+\frac8L .
$$
Thus $1\le L<60$ and $1\le E\le8$. Since $(L+2b)^3\ge 2+Lg$, we have
$$
2b>(56-L^{2/3})L^{1/3}>40L^{1/3}.
$$
Using $g=b^3h$ in the identity for $E$ gives
$$
hLE=(2+L/b)^3-2E/b^3.
$$
The right hand side is above 8 since $12Lb^2>2E$. It is below 22 since $L/b<16/20$. Hence $9\le hLE\le21$. Also $b<15L$ since $(2+1/15)^3<9$.

This leaves a small integer check. Loop over $1\le L\le59$, $1\le E\le8$, $1\le h\le21$ with $9\le hLE\le21$, and $21\le b<15L$. None of these 5,064 tuples satisfies $E(2+Lb^3h)=(L+2b)^3$. The [exact verifier](check_center_descent.py) checks this entire superset. Thus $L>\sqrt g/2$.

Now $g^{3/2}/2<k<2g^4/A$ implies $g^{1/6}>(A/4)^{1/15}\ge 2^{52/15}>11$ and $L>665$. If $L\le(7/10)\sqrt g$, the same estimate gives
$$
E<49/100+4.2/11+12/121+8/665<1,
$$
a contradiction. We conclude that
$$
(7/10)c^{9/8}\le(7/10)g^{3/2}<k<2c^3/A.
$$
Solving for $c=N^3/M$ proves the upper bound in section 1.

## 5. A gap at the critical height

Put $z=\sqrt q$ and $J=(1-N/M)^3/(1-1/A)$. Then $0<J<1$ since $N/M=c/A>1/A$. Using $z\sqrt h=a/b^3$ and $e=2b^3+ad$ we obtain the exact identity
$$
\boxed{\frac{d\sqrt h}{2}=Jz-\frac1z.}
$$
In particular the sign of $d$ is the sign of $(M-N)^3-N^3(N^2-1)$. The absolute value on the left is at least $1/2$, and at least 1 for even $N$.

If $q\ge39/100$, then $(M/N)^3=qN^2>40000^3$, hence $J>9999/10000$. On any interval $u\le q\le v$ in this range,
$$
\frac{9999}{10000}\sqrt u-\frac1{\sqrt u}
<Jz-\frac1z<\sqrt v-\frac1{\sqrt v}.
$$
At $(u,v)=(61/100,41/25)$ the displayed bounds lie strictly between $-1/2$ and $1/2$. For $(39/100,13/5)$ they lie strictly between $-1$ and $1$. This proves both exclusions.

On the low side $d<0$ and $\sqrt h/2<1/z$, so $h<4/q$. On the high side $d>0$ and $\sqrt h/2<z$, so $h<4q$. Substituting $h=N^3/(M b^4)$ gives the two lower bounds for $b$. On the low side this gives $b>(3/2)^{2/9}N^{1/9}/\sqrt2>6$, and on the high side $b>N^{1/15}/(\sqrt2(20/7)^{8/15})>1$.

## 6. Reproduction and limits

Run with Python 3 and SymPy, assertions enabled.

~~~sh
python3 check_center_descent.py > /tmp/check_center_descent.out
diff -u check_center_descent.log /tmp/check_center_descent.out
~~~

[Verifier](check_center_descent.py) · [Expected output](check_center_descent.log)

The script checks nine algebraic identities, the finite exclusion and the rational comparisons used for the constants. It does not reprove the cited external results or the earlier smaller-start exclusion. The argument still allows large denominators in either surviving height range. No solution of the general problem is claimed.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
