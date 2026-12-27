# Prime support of the two endpoint quotients

26 December 2026 · Erdős #850 · Proposed computer-assisted partial result

Let $N=x+1$, $M=y+1$, $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume matching prime supports at each position, $M>N\ge2^{27}$, $X_i\mid Y_i^3$ for all three positions and $M\mid N^3$. Thus rises in multiplicity beyond a factor of three are allowed only at the two endpoints, and no fall exceeds that factor. The application to all potential matches uses the earlier [smaller-start exclusion](README.md) through 140 million ([last interval](middle_reconstruct_100_140M.log)), which was not repeated here.

## 1. Result

Use the notation of [CENTER_DESCENT.md](CENTER_DESCENT.md). Write $M/N=a/b$ in lowest terms, $h=N^3/(M b^4)$, $e=2(a-b)^3/(N^2-1)$ and $d=(e-2b^3)/a$. These are integers with $h>0$ and $d\ne0$. Put
$$
D=d^2h,\quad q=M^3/N^5,\quad
U=\frac{(M-1)^3}{N-1},\quad V=\frac{(M+1)^3}{N+1}.
$$
Let $R$ be the product of the **distinct odd primes** of $UV$. We obtain
$$
\boxed{R\mid D-4,\qquad D\ne4,\qquad R>100000.}
$$
In particular $D>100004$. As $J=(1-N/M)^3/(1-N^{-2})$ lies strictly between 0 and 1, the central identity gives
$$
D=4(J\sqrt q-1/\sqrt q)^2<4\max(q,1/q).
$$
Hence every such match must have
$$
\boxed{q<1/25001\quad\text{or}\quad q>25001.}
$$
In particular the entire interval $[0.00004,25000]$ is excluded, improving the previous $[0.61,1.64]$.

Moreover along any sequence of such matches with $N$ tending to infinity, $R$, $D$ and $\max(q,1/q)$ must grow faster than every fixed power of $\log N$. This also forces $|d|$ to grow faster than every fixed power of $\log N$ **if** $h$ is bounded by a fixed power of $\log N$. In general we obtain $|d|>\sqrt{100004/h}$ and the asymptotic bound in section 3. Growth of $|d|$ alone remains open when $h$ can grow freely.

## 2. Why the support divides a single integer

We have the exact identity
$$
D-4=4(N^5/M^3-1)+h e(e-4b^3)/a^2
$$
by $ad=e-2b^3$ and $h b^6/a^2=N^5/M^3$.

Let an odd prime $p$ divide one of the endpoint quotients, at position $i$. Write $r=\nu_p(N+i)$, $s=\nu_p(M+i)$. Matching and positive quotient valuation give $0<r<3s$. Both centers and $a,b,h$ are units at $p$. Since $b(M-N)=N(a-b)$, we have $\nu_p(a-b)\ge\min(r,s)$. Thus
$$
\nu_p(e)\ge 3\min(r,s)-r>0.
$$
Also $N\equiv M\equiv-i\pmod p$, so $N^5/M^3\equiv1\pmod p$. This proves $p\mid D-4$.

**Excluding $D=4$.** Both endpoints have a rise beyond three under our assumptions. Indeed, if one endpoint lacked such a rise, all changes beyond three would be confined to the other endpoint. This contradicts the concentrated-position conclusion of [EXTREME_POSITIONS.md](EXTREME_POSITIONS.md), section 1, which requires a fall beyond five there.

At an odd prime giving such a rise, $s>3r$ and $\nu_p(e)=2r$. If $p\ne5$, then $\nu_p(N^5-M^3)=r$ by expanding both powers at $-i$ and using $p\nmid5$. The two terms in the identity for $D-4$ have different valuations, so $D\ne4$. Consequently if $D=4$, the only possible odd prime for either rise is 5. It cannot divide both endpoints, so one rise has to occur at 2.

This forces odd centers. Since $d^2h=4$ and $N^2=ab^3h$ is odd, $h=1$ and the coprime odd integers $a,b$ are both squares. Thus $8\mid a-b$. At a rise at 2 we have $s>3r$, so $r=\nu_2(a-b)\ge3$. The other lower endpoint has valuation one. Therefore $\nu_2(e)=1+3r-(r+1)=2r$. The first term in the identity for $D-4$ has valuation $r+2$, using the odd derivative of the fifth power. The second has valuation $\nu_2(e)+\nu_2(e-4b^3)=2r+2>r+2$. Again $D\ne4$. (An earlier version gave $2r-1$ and $2r+1$ here; the conclusion is unchanged.)

## 3. Separation and growth

By [CENTER_DESCENT.md](CENTER_DESCENT.md), $N^{11/9}<M<N^{1.964}$. In particular $M-N>2(N+1)$. The function $(x+M-N)^3/x$ is strictly decreasing between $N-1$ and $N+1$. Consequently
$$
N^2<V<U<N^5,\qquad
0<U/V-1<\frac{2}{N-1}<\frac3N.
$$
For the upper bound use $U<M^3/(N-1)$ and $N^{0.108}>2$. No odd prime divides both quotients. The smaller of their valuations at 2 is at most two, since if $M$ is odd one upper endpoint has valuation one and its lower partner is even. Hence $\gcd(U,V)\in\{1,2,4\}$.

Set $X=\log_2 N$. Unless a base is explicitly indicated, logs are natural. Expand $U/V$ as $\prod_{j=1}^r p_j^{z_j}$ with distinct primes and nonzero integer exponents. We have $r\ge1$, $\prod p_j\le2R$ and $\sum |z_j|<10X$. Following the spacing method of [CUBIC_SPACING.md](CUBIC_SPACING.md), apply Matveev's real-field estimate as stated in [INTEGERS 13 (2013), A33, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3). Here the field has degree one, the positive rational bases have heights $\log p_j>0.16$, the product differs from one, and $B=10X$ suffices. We obtain
$$
\log(N/3)<1.4\cdot30^{r+3}r^{4.5}(1+\log(10X))\prod_{j=1}^r\log p_j. \tag{1}
$$

For the asymptotic statement put $W=\log(2R)$. Bounded $R$ would bound $X$ by (1). As $R$ grows, $(r+1)!\le2R$ gives $r\le(1+o(1))W/\log W$. By arithmetic-geometric mean the product in (1) is at most $(W/r)^r$. Since $u\log(W/u)$ increases up to $W/\mathrm e$, taking logs in (1) yields, with $s=\log\log N$,
$$
s\le(1+o(1))W\frac{\log\log W}{\log W}.
$$
Here the factor $1+\log(10X)$ contributes only $O(\log s)$ after taking logs, and the factors in $r$ contribute $O(r+\log r)$. Inverting the eventually increasing right side gives
$$
\log D\ge\log R\ge(1-o(1))\frac{s\log s}{\log\log s}.
$$
For example, substituting $(1-\epsilon)s\log s/\log\log s$ for $W$ gives at most $(1-\epsilon+o(1))s$ for any fixed $0<\epsilon<1$. This proves the claimed growth without the finite computation below.

## 4. Finite exclusion through 100,000

Suppose $R\le100000$. We can enlarge its prime set to a maximal set of odd primes with product at most 100,000 and include 2, permitting zero exponents. There are 28,478 such sets. Their size including 2 is at most six since $3\cdot5\cdot7\cdot11\cdot13\cdot17>100000$. Every $\log p<12$. Equation (1) gives $X<2^{100}$, since at $X=2^{100}$ the left side exceeds $X/2$ and the right side is below $2\cdot30^9\cdot6^5\cdot12^6\cdot80<X/2$. The ratio $X/(1+\log(10X))$ increases thereafter.

### 4.1. Reducing the upper bound

Suppose $X<B$. For a chosen integer $k$ put $w_j=\lfloor\log_2 p_j\rfloor$ and let $l_j$ be the nearest integer to $2^k\log p_j$. Use the lattice with rows $(w_j\mathbf e_j,l_j)$, where $\mathbf e_j$ are the coordinate vectors. The exponent vector gives a nonzero lattice vector of squared norm at most
$$
50B^2+(5B+3\cdot2^k/N)^2. \tag{2}
$$
Indeed the positive and negative exponents separately have weighted absolute sums below $5B$ because $U,V<N^5$. Rounding adds at most $5B$ to the absolute last coordinate, and $\log(U/V)<3/N$.

The verifier uses LLL for convenience and checks the unimodular basis change exactly. For the new Gram matrix $G$ let $\Delta_i$ be its leading principal minors, $\Delta_0=1$. The floor of the smallest $\Delta_i/\Delta_{i-1}$ gives a lower bound $C$ for the squared norm of any nonzero vector, by considering its last nonzero coefficient in the orthogonalized basis. If $C>75B^2$, put
$$
u=\lfloor\sqrt{C-50B^2}\rfloor-5B.
$$
For $u>0$, (2) gives $N\le3\cdot2^k/u$, whence $X<k+3-\operatorname{bitlength}(u)$. The code retains the best bound over several scales and discards a set when $X<27$ follows.

### 4.2. Enumerating all remaining vectors

The remaining intervals are split into blocks $L\le X<B$. In (2) replace $N$ by $2^L$ to obtain an integer squared radius. We enumerate the full ellipsoid in reduced coordinates using exact arithmetic. For clarity, after fraction-free symmetric elimination the squared norm in coordinates $z$ is
$$
\sum_{i=1}^r
\frac{(\Delta_i z_i+\sum_{j>i} Z_{ij}z_j)^2}{\Delta_i\Delta_{i-1}},
$$
where $Z$ is the upper triangle retained by the elimination, with $Z_{ii}=\Delta_i$. The recursion fixes coordinates from last to first. If the remaining squared radius times $\Delta_i$ is $H$, the squared numerator must be at most $H\Delta_{i-1}$. An integer square root gives both inclusive limits. The next scaled radius is the difference divided by $\Delta_i$. All divisions are checked for zero remainder.

We omit zero and use one vector of each opposite pair, sorting the reduced numerator and denominator as $u>v$. Retain only ratios satisfying the size and proximity bounds. For each $g\in\{1,2,4\}$ we would have $U=gu$ and $V=gv$. Discard $gv<2^{2L}$. Subtracting the formulas for $N+1$ and $N-1$ now forces
$$
u(M+1)^3-v(M-1)^3-2guv=0.
$$
This polynomial is strictly increasing for $M\ge1$. The range $2^L\le M\le2^{2B}$ is sufficient since $N<M<N^2$. Exact bisection excludes every possible integer root in that range.

## 5. Reproduction

Run with Python 3 and python-flint 0.9.0, assertions enabled.

~~~sh
python3 check_endpoint_support.py > /tmp/primary.out
diff -u check_endpoint_support.log /tmp/primary.out
python3 check_endpoint_support.py --audit > /tmp/audit.out
diff -u audit_endpoint_support.log /tmp/audit.out
~~~

[Verifier](check_endpoint_support.py) · [Primary run](check_endpoint_support.log) · [Audit run](audit_endpoint_support.log)

| Count including repeated candidates across blocks or sets | Primary | Audit |
| --- | ---: | ---: |
| Maximal supports | 28,478 | 28,478 |
| Supports needing enumeration | 2,442 | 2,552 |
| Vectors before sign and size filters | 1,218,498 | 1,218,927 |
| Near ratios | 2,238 | 2,175 |
| Cubics requiring bisection | 6,614 | 6,390 |
| Integral roots left | 0 | 0 |

The primary calculation uses Arb intervals. The audit reverses the prime order, changes the scales and block widths, checks the maximal sets by a separate recursion and bounds logarithms with integer arithmetic. It uses $\log((v+u)/(v-u))=2\sum_{j\ge0}(u/v)^{2j+1}/(2j+1)$ with $0\le u/v\le1/3$, bounding the remaining tail by three times the next power. Both paths reuse the lattice and cubic routines. Intermediate counts can depend on the reduced bases. Neither run proves the input results or substitutes for independent mathematical review.

The two surviving ranges of $q$, unrestricted growth of $h$, other multiplicity patterns and the general problem remain open. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction.
