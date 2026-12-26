# A sublinear bound for the central parameter h

26 December 2026 · Erdős #850 · Computer-assisted partial result for review

Use the hypotheses and notation of [CENTER_DESCENT.md](CENTER_DESCENT.md) and [ENDPOINT_SUPPORT.md](ENDPOINT_SUPPORT.md). In detail, $N=x+1$, $M=y+1$, $M>N\ge2^{27}$, the prime supports of $N+i$ and $M+i$ agree for each $i=-1,0,1$, and
$$
N+i\mid (M+i)^3\quad(i=-1,0,1),\qquad M\mid N^3.
$$
This is the case in which no multiplicity falls by a factor above three and rises beyond three are confined to the endpoints. Write $M/N=a/b$ in lowest terms, $c=N^3/M$, $h=c/b^4$, $e=2(a-b)^3/(N^2-1)$, $d=(e-2b^3)/a$, $D=d^2h$, $q=M^3/N^5$. As established in the previous notes, $h$ is a positive integer and $d$ is a nonzero signed integer. The application to all possible starts in this case inherits the earlier [smaller-start exclusion](README.md) through 140 million. That computation was not repeated here.

## 1. Proposed bounds

We obtain simultaneously
$$
\boxed{h<\min\{2^9 b^{3/2},\,2^{16}b^{6/5},\,2^{24}b,\,2^{42}b^{3/4},\,2^{56}b^{2/3}\}.}
$$
In particular, $b^4=c/h$ gives $h<2^{48}c^{1/7}$. This provides a growth estimate for $|d|$ without first assuming a bound on $h$:
$$
\boxed{|d|>2^{-24}\max\left\{\left(\frac{N^{16}}{M^{10}}\right)^{1/7},
\left(\frac{M^{11}}{N^{19}}\right)^{1/7}\right\}.}
$$
Indeed, the preceding notes give $\sqrt D=2|J\sqrt q-1/\sqrt q|$ with $J=(1-N/M)^3/(1-N^{-2})$, $M>N^{11/9}$ and $q<1/25001$ or $q>25001$. Thus $3/4<J<1$ and $\sqrt D>\max(\sqrt q,1/\sqrt q)$. Divide by $\sqrt h$ and substitute $c=N^3/M$.

For any fixed $K\ge1$, the hypothesis $|d|\le K$ therefore requires
$$
\frac{N^{8/5}}{(2^{24}K)^{7/10}}< M < (2^{24}K)^{7/11}N^{19/11}.
$$
Along any hypothetical unbounded family, $|d|$ grows at least as a positive power of $N$ when $t=\log_N M$ stays a fixed positive distance below $8/5$ or above $19/11$. The factor $2^{-24}$ matters at finite heights. This is not a uniform exclusion of those heights. Growth of $|d|$ in the middle range remains open.

## 2. A factorization and three simultaneous divisibilities

Put $g=b^3h$, $L=2a-6b-dg$ and
$$
F=2e=4b^3+2ad,\qquad G=4b^3-dL,\qquad T=2b^2+d.
$$
The descent gives $F,G>0$, $L>(7/10)\sqrt g$ and $N^2=ag$. Substituting $d(N^2-1)=2(a^2-3ab+3b^2-b^3g)$ gives
$$
F+G=(D+8)b^3+6db,\qquad FG=2T^3.
$$
Let $f=\min(F,G)$ and let $f'$ be the other factor. Define
$$
Q(X,Y,Z)=Y^2-6ZXY+12Z^2X^2+2Z^3.
$$
Then
$$
\begin{aligned}
Q(b,f,d)&=b^3((D+8)f-16b^3-24db),\\
2T^3&=ff',\\
f&\equiv4b^3\pmod{|d|}.
\end{aligned}
$$
We will make use of all three relations in each polynomial certificate.

Let $R$ be the product of the distinct odd primes of $(M-1)^3/(N-1)$ and $(M+1)^3/(N+1)$. The previous [support argument](ENDPOINT_SUPPORT.md), sections 1–2, gives $R>100000$, $R\mid D-4$ and $R\mid e$. For $p\mid R$ we have $a\equiv b\not\equiv0\pmod p$, since the corresponding entries are divisible by $p$. As $e=2b^3+ad$, this gives $d\equiv-2b^2\pmod p$. Therefore $p\mid T$ and the sum identity gives $p\mid G$ as well. In particular
$$
R\mid T,\qquad R\mid f,\qquad R\mid f',\qquad \gcd(R,b)=1.
$$

**Size of the smaller factor.** If $d>0$, $G>0$ gives $d<4b^3/L<6b^{3/2}$. If $d<0$, $e>0$ gives $d>-2b^3/a>-b^2/32$ since $a/b>N^{2/9}\ge64$. Now $100000<T<2b^2+6b^{3/2}$ forces $b>200$. Consequently $T<(243/100)b^2$ and $F+G>(D+7)b^3$. First $f' >Db^3/2$ gives $f<64b^3/D<b^3$, since $D>100004$. Subtracting $f$ shows $f'>Db^3$, so
$$
\boxed{fD<32b^3.}
$$

## 3. Certificate criterion

Use weights $1,3,2$ for $X,Y,Z$. Each witness is a weighted homogeneous integer polynomial of degree $W$,
$$
P(X,Y,Z)=\sum_{i,j} c_{ij} X^iY^j Z^k,\qquad k=(W-i-3j)/2\in\mathbb Z_{\ge0}.
$$
The certificate has three nonnegative integer orders $n,m,\ell$.

1. Expand in powers of the monic quadratic $Q$, with remainders of $Y$-degree at most one. For each $r<n$ the remainder multiplying $Q^r$ must be divisible by $X^{3(n-r)}$. Then $b^{3n}\mid P(b,f,d)$.
2. For $j<m$ the coefficient of $Y^j$ must be divisible in $\mathbb Z[X,Z]$ by $(2X^2+Z)^{3(m-j)}$. Using $2T^3=ff'$ gives $f^m\mid 2^mP(b,f,d)$.
3. Substitute $Y=4X^3+ZW'$. Require the result to be divisible by $Z^\ell$. Then $|d|^\ell\mid P(b,f,d)$.

In the first two checks one may set $Z=1$ because division preserves weighted homogeneity. For the second, the divisor at $Z=1$ is a primitive integer polynomial. Its quotient in $X$ has the required parity and degree, and restoring the powers of $Z$ gives an integral quotient. The first check uses only monic division.

**Combining the orders.** The integers $b,f,|d|$ are pairwise coprime away from 2. In fact for an odd $p\mid b$, reduction of the formula for $d(N^2-1)$ gives $d\equiv-2a^2\not\equiv0\pmod p$, so $T$ is a unit. Also a common odd divisor of $f,d$ would divide $4b^3$.

If $b$ is even then $\nu_2(d)=1$ by the same formula, $\nu_2(T)=1$ and $\nu_2(f)\le4$. We may ignore the contributions from $f,d$ at a cost of at most $4m+\ell$ powers of 2. For odd $b$ and $\nu_2(f)\le4$ just ignore $f$ at 2. For odd $b$ and $\nu_2(f)>4$, necessarily $\nu_2(d)\le1$. Indeed if $4\mid d$, $L=2a-6b-dg$ is even and both $F,G$ are 4 modulo 8. Here the second check loses at most $m$ and ignoring $d$ loses at most $\ell$. Thus whenever $P(b,f,d)\ne0$,
$$
|P(b,f,d)|\ge 2^{-4m-\ell} b^{3n} f^m |d|^\ell.
$$

**Guaranteeing a nonzero value.** Define $w(P)=\sum_{i} c_{i,m}(-2)^k$, where the sum runs over the terms with $Y$-degree exactly $m$. If $P(b,f,d)=0$, divide the evaluation by $f^m$ and reduce at each $p\mid R$. Terms with $j>m$ vanish since $p\mid f$. For $j<m$ the second check supplies the factor $(f'/2)^{m-j}$, which also vanishes modulo $p$. The terms with $j=m$ give $b^{W-3m} w(P)$, using $d\equiv-2b^2$. Therefore $R\mid w(P)$. Every witness used has $w(P)\ne0$. For each region we check that the odd part of the gcd of these integers is at most 100,000. Since $R>100000$ is odd, at least one of the designated polynomials is nonzero.

## 4. Covering the possible sizes

For each row the certificate proves $f|d|^2>b^\lambda/2^H$. Since $fD=f|d|^2 h<32b^3$, this gives the stated bounds on $h$.

| $\lambda$ | $H$ | Triangles | Result for $h$ |
| ---: | ---: | ---: | ---: |
| $3/2$ | 4 | 22 | $h<2^9 b^{3/2}$ |
| $9/5$ | 11 | 34 | $h<2^{16}b^{6/5}$ |
| $2$ | 19 | 49 | $h<2^{24}b$ |
| $9/4$ | 37 | 202 | $h<2^{42}b^{3/4}$ |
| $7/3$ | 51 | 409 | $h<2^{56}b^{2/3}$ |

Suppose instead $f|d|^2\le b^\lambda/2^H$. Set $x=\log_b f$, $y=\log_b |d|$. Both are nonnegative, and
$$
\delta=\lambda-x-2y\ge H/\log_2 b>0.
$$
This places $(x,y)$ in the triangle with vertices $(0,0),(\lambda,0),(0,\lambda/2)$. The certificate recursively subdivides a triangle at the three edge midpoints. At each leaf it supplies witnesses satisfying the gcd test in section 3. For each polynomial take
$$
C=4m+\ell+\operatorname{bitlength}\left(\sum_{i,j}|c_{ij}|\right).
$$
At all three vertices the exact test for every nonzero term is
$$
H\big[(3n-i)+(m-j)x+(\ell-k)y\big]>C(\lambda-x-2y).
$$
Linearity gives the inequality throughout the leaf. At the putative point the bracket is strictly greater than $C/\log_2 b$. Summing the absolute values of the terms therefore gives
$$
|P(b,f,d)|<2^{-4m-\ell} b^{3n} f^m |d|^\ell.
$$
This is impossible for the nonzero witness guaranteed by the gcd test. The five rows follow.

## 5. Reproduction

Run from the repository with assertions enabled. The primary check uses only Python 3 standard library integers and fractions. The audit also needs SymPy.

~~~sh
python3 check_central_h.py > /tmp/check_central_h.out
diff -u check_central_h.log /tmp/check_central_h.out
python3 audit_central_h.py > /tmp/audit_central_h.out
diff -u audit_central_h.log /tmp/audit_central_h.out
~~~

[Primary script](check_central_h.py) · [Output](check_central_h.log) · [Audit](audit_central_h.py) · [Audit output](audit_central_h.log)

[Region trees](central_h_regions.json) · [Coefficients 0](central_h_0.json) · [Coefficients 1](central_h_1.json) · [Coefficients 2](central_h_2.json)

The three coefficient files contain 92 records and 21,888 nonzero terms. Each record gives the index, $n,m,\ell$ and a list of triples $[i,j,c_{ij}]$. Recover $W$ as the maximum of $i+3j$ in that record. Each region entry gives $\lambda,H$ and a tree. A split lists the three corner triangles followed by the middle triangle, in the order implemented in the verifier. A leaf lists the polynomial indices. There are 716 leaves across the five trees.

The search used integer nullspaces. Verification requires only the selected coefficients and regions. The primary check uses repeated polynomial division and integer-scaled vertices. The audit instead uses a recurrence for powers of $Y$, expansion in $X^2$ at $-1/2$ for the second order, and rational vertices. Both rely on the same certificate data and mathematical argument. The earlier support computation is a separate dependency.

The bounds leave open the middle range for bounded $|d|$, the adjacent-position case and the general problem. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
