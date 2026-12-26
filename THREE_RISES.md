# Large multiplicity increases at all three positions

26 December 2026 · Erdős #850 · Computer-assisted argument for review

## 1. Statement

Let $M>N$ and assume $N-1\ge2^{27}$. Write $X_j=N+j$, $Y_j=M+j$ for $j=-1,0,1$. Assume matching prime supports term by term. At each position put $r=\nu_p(X_j)$ and $s=\nu_p(Y_j)$ for the primes present. We propose the following result.

**If every $2r\le5s$, there must be three distinct primes, one at each position, satisfying the indicated strict inequalities.**

| Position | Required increase at some prime |
| --- | --- |
| Left endpoint | $4s>11r$ |
| Center | $s>3r$ |
| Right endpoint | $4s>11r$ |

No upper bound on the other two rises is imposed while treating one position. In particular the center must contain an upper prime power of exponent at least four. The primes are distinct because only 2 could be shared at two positions, and one of two even upper endpoints has valuation one. The application to smaller starts uses the earlier [exclusion through 140 million](middle_reconstruct_100_140M.log), which we did not repeat.

The proof gives a quantitative alternative even when falls exceed $5/2$. For a chosen position $i$ let $L=3$ if $i=0$ and $L=11/4$ otherwise. Define
$$
 D=\prod_{j,p}p^{(2r-5s)_+}
   =\prod_j\frac{X_j^2}{\gcd(X_j^2,Y_j^5)},\qquad
 E_i=\prod_{p\mid X_i}p^{(s-Lr)_+}.
$$
Here $r,s$ inside $E_i$ refer to the chosen position. Let $\sigma=2$ if $i$ is an endpoint, both endpoints are even, and the endpoint divisible by 4 changes sides from the lower to the upper triple. Otherwise put $\sigma=1$. Then
$$
\boxed{D^{1/5}\sigma^{3/5} E_i>X_i^{1/10000}.} \tag{1}
$$
Since $\sigma\le D$ by Section 2, this implies $D^{4/5} E_i>X_i^{1/10000}$ in every case. In the notation of [RISE_PRODUCT.md](RISE_PRODUCT.md), $D=D_{5/2}^2$. Inequality (1) is a separate calculation for each $i$. It still allows all three required rises and does not resolve #850.

## 2. The prime 2

We use the following part of [RECIPROCITY.md](RECIPROCITY.md), including the short proof here. If the endpoints are even, either one endpoint has $r=s=1$ at 2 or the endpoint with lower valuation greater than one changes sides. In the latter case the old high endpoint has $r\ge3,s=1$, so $2\mid D$.

To check the last assertion, name the two centers $U\equiv3$ and $V\equiv1\bmod4$, in whichever order makes these congruences hold, and put $W=UV$. For an endpoint $2^a H$ at offset $e=\pm1$ with $H$ odd, the endpoint is $e$ modulo every prime of $W$, while $W$ is 1 modulo each prime of $H$. Jacobi reciprocity for $W\equiv3\bmod4$ gives
$$
 (2/W)^a(-1/H)=(e/W)
$$
in Jacobi symbol notation. Applying it to $U-1$ and $V+1$, both of valuation one, gives
$$
 (2/W)=-(-1/((U-1)/2))=(-1/((V+1)/2)).
$$
Of $(U,V)\bmod8=(3,1),(3,5),(7,1),(7,5)$ only $(7,1)$ satisfies both tests. Thus both high endpoints are divisible by 8. This proves the claimed contribution to $D$.

## 3. Local divisibility of a polynomial value

Suppose $D^{1/5}\sigma^{3/5}E_i\le x^{1/10000}$, with $x=X_i$, $y=Y_i$ and $T=\log_x y$. Since $E_i\ge y/x^L$,
$$
 1<T\le L+1/10000.
$$
For the center and right endpoint evaluate the certificate polynomial $P(Z,W)$ at $(x,y)$, and for the left endpoint at $(-x,-y)$. The chosen Taylor point is $(0,0)$. The two others are $(z,z)$ for $z\in\{1,-1\}$ at the center and $z\in\{1,2\}$ at either endpoint. At the point corresponding to position $j$, the two arguments after translation are $\pm X_j,\pm Y_j$ with the same sign.

A record has positive integers $n,m$ and a polynomial with integer coefficients. At every Taylor point each nonzero term of bidegree $(c,d)$ in the expansion must have $5c+2d\ge n$. At the origin we also require $c+Ld\ge m$. Solve
$$
5u+2v=n,\qquad u+Lv=m
$$
and require $u,v\ge0$. At the chosen position the valuation of the polynomial value is at least
$$
ur+vs-\tfrac u2(2r-5s)_+-v(s-Lr)_+.
$$
Indeed $cr+ds\ge ur+vs$ between $s/r=2/5$ and $s/r=L$ by the two endpoint tests and linearity. Below this range the displayed lower bound is $ns/2$ and above it the bound is $mr$, both valid directly. At the other two positions the lower bound is
$$
 \min(nr/5,ns/2)=nr/5-\tfrac n{10}(2r-5s)_+.
$$

Put
$$
 A=u+2n/5,\quad C=v,\quad
 H=\begin{cases}n/5&i=0,\\ \max(n/5,u+v)&i=\pm1.\end{cases}
$$
Odd primes need no overlap adjustment. If 2 occurs at both endpoints we can discard the smaller of the two corrected local contributions. When one endpoint has $r=s=1$ this costs at most $H$. When the high endpoint changes sides and the center is chosen, a generic endpoint has $r=1$, also costing at most $H$. In the remaining case the generic endpoint has either $r=1$ or $s=1$, costing at most $n/2$. The extra loss above $H$ is at most $3n/10$ and is covered by $\sigma^{3n/10}$.

The original deductions for falls use powers of $D$ at most $n/10$, since $u/2\le n/10$. The deduction for a rise uses $E_i^v$ with $v\le n/2$. Combining everything, a nonzero polynomial value has absolute value at least
$$
2^{-H}x^u y^v\left(\prod_{j\ne i}X_j\right)^{n/5}(D^{1/5}\sigma^{3/5} E_i)^{-n/2}
\ge 2^{-H-(A+C)/1000}\, x^{A+TC-n/20000}. \tag{2}
$$
For the last inequality use $X_j\ge x-2$ and $2(2^{27}-2)^{1000}>(2^{27})^{1000}$.

## 4. Size and nonvanishing

For each term $p_{cd}Z^cW^d$ put $\delta_{cd}=c-A+T(d-C)+n/20000$. At each end of the certified interval we check
$$
 \delta_{cd}<0,\qquad
 \sum_{c,d}|p_{cd}|\,2^{27\delta_{cd}+H+(A+C)/1000}<1.
$$
The first test persists by linearity and the second by convexity. Since $x\ge2^{27}$ the triangle inequality gives an upper bound strictly below (2). Thus every polynomial in that record must vanish at the evaluation point.

A row contains either $Z-W$ alone or two polynomials. The single polynomial cannot vanish. For a pair we remove common factors known to be nonzero. These are needed only at the center and come from
$$
 Z,\ Z-1,\ Z+1,\ Z^4-2ZW+W^2,\ Z^3-W.
$$
The fourth equals $Z^2(Z^2-1)+(Z-W)^2$. For the last, $M=N^3$ is impossible. The factors $N^2+N+1$ and $N^2-N+1$ of $M-1$ and $M+1$ could have only prime divisor 3 by reduction at the corresponding lower endpoint. This would require 3 at both endpoints.

For the remaining pair the resultant in $W$ is nonzero and has no integer root with $|Z|\ge3$. Hence no such simultaneous zero exists. This proves (1).

## 5. Certificates and reproduction

[Center](rise_center.json) · [Endpoints](rise_endpoint.json) · [Primary verifier](check_rises.py) · [Log](check_rises.log) · [Second verifier](audit_rises.py) · [Audit log](audit_rises.log)

Each row contains two integer interval endpoints in units of $1/10000$, followed by two records, the second null for a single polynomial. Each record gives $n,m$ and the triples $[c,d,p_{cd}]$. The search used integer nullspaces of translated coefficient conditions and weighted lattice reduction. Verification needs only the supplied data.

The primary verifier checks the 11 central and 30 endpoint intervals by exact polynomial translations, rational upper bounds on powers of two and univariate resultant interpolation. Here are details of the interpolation bounds. Suppose the degrees in $W$ are $J,T'$. Every nonzero term of the Sylvester determinant uses $T'$ coefficients of the first polynomial and $J$ of the second, and the sum of their $W$-indices is $JT'$. The last assertion also follows from the scaling of the resultant under $W\mapsto hW$.

For slope $\lambda$, let $b_P,b_Q$ be the maxima of $c+\lambda d$ on the two supports. Then the degree in $Z$ is at most
$$
\lfloor T'b_P+Jb_Q-\lambda JT'\rfloor.
$$
After translation at $(z,z)$ the same argument with minima and a ceiling gives a lower bound for the multiplicity at $Z=z$. Translation in the eliminated variable does not change the resultant. The program uses the left interval endpoint for the upper bound and $2/5$ for the lower bounds at the three Taylor points. It removes the corresponding powers of $Z-z$ and interpolates the quotient from one more point than its remaining degree bound, preserving both degrees in $W$. After removing any remaining roots at the Taylor points it tests residues or determines integer roots exactly.

The second program expands with binomial coefficients, uses a finer dyadic bound and uses negative interpolation points, the midpoint slope for the degree bound and an incremental Newton interpolant. Both programs use FLINT and share the certificate data and the resultant weight argument. Neither checks the earlier exclusion below the stated threshold.

Run with Python 3 and python-flint (tested with 0.9.0), assertions enabled.

~~~sh
python3 check_rises.py > /tmp/check_rises.out
diff -u check_rises.log /tmp/check_rises.out
python3 audit_rises.py > /tmp/audit_rises.out
diff -u audit_rises.log /tmp/audit_rises.out
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
