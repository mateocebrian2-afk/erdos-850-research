# Simultaneous endpoint rises at finite heights

26 December 2026 · Erdős #850 · Proposed computer-assisted partial result

Let $M=y+1>N=x+1\ge 2^{27}$ and $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume matching prime supports separately at each position and
$$
X_i\mid Y_i^3\quad(i=-1,0,1),\qquad M\mid N^3.
$$
Thus no fall in multiplicity exceeds a factor of three and rises beyond three are confined to the endpoints. Write $r=\nu_p(X_i)$, $s=\nu_p(Y_i)$ at a common prime. Define
$$
L_i=\max_{p\mid X_i}s/r,\qquad
l=\min(L_{-1},L_1),\qquad H=\max(L_{-1},L_1).
$$
The letters $l,H$ denote the actual factors, including the original multiplicity. For example $H>9$ requires some $s\ge 9r+1$.

## 1. Proposed conclusions

The [earlier bounds](SAME_DIRECTION.md) were $l>13/3$ and $H>8$. We obtain the following strict inequalities. In the last column each $(u,v)$ means that if $l\le u$, then $H>v$.

| Assumptions in addition to those above | Lower bound for $l$ | Lower bound for $H$ | Additional implications $(u,v)$ |
| --- | ---: | ---: | --- |
| None | $9/2$ | $42/5$ | $(13/2,37/4)$, $(7,9)$, $(15/2,35/4)$, $(8,26/3)$ |
| $N\ge2^{64}$ | $14/3$ | $26/3$ | $(6,21/2)$, $(7,10)$, $(8,19/2)$ |
| $N\ge2^{128}$ | $19/4$ | $9$ | $(6,11)$, $(7,21/2)$ |
| $N$ even | $24/5$ | $9$ | $(6,11)$, $(7,10)$ |

These are finite-height restrictions. Section 2 also gives a quantitative rate in the critical range of [PR 79](https://github.com/mateocebrian2-afk/erdos-850-research/pull/79). Neither that PR nor the numerical certificates of [PR 78](https://github.com/mateocebrian2-afk/erdos-850-research/pull/78) are required for the table. The proof uses the [central descent](CENTER_DESCENT.md), the [endpoint support bound](ENDPOINT_SUPPORT.md) and selected polynomial records from [SAME_DIRECTION.md](SAME_DIRECTION.md). The application to smaller starts relies on the earlier computational exclusion, which was not repeated here.

## 2. Retaining powers of the endpoint primes

Write $M/N=a/b$ in lowest terms, $h=N^3/(M b^4)$, $e=2(a-b)^3/(N^2-1)$, $d=(e-2b^3)/a$, $D=d^2h$, $q=M^3/N^5$, $t=\log_N M$. As in the preceding notes, the quantities $h,e,d,D$ are integers, $d\ne0$, and $D>100004$. Put, at the two endpoints,
$$
A_i=Y_i^3/X_i,\qquad C_i=\gcd(X_i,Y_i)^3/X_i,\qquad
P_i=\prod_{s>r}p^r.
$$
Both $A_i,C_i$ are positive integers. Let $R$ be the odd radical of $A_{-1}A_1$, the product of its distinct odd prime factors. The preceding support bound gives $R>100000$ and $R\mid D-4$. We strengthen the local information to
$$
\boxed{C_{-1} C_1\mid 4(D-4)^2,\qquad R P_{-1}P_1\mid 2e.} \tag{1}
$$
For even $N$ we have $2R P_{-1}P_1\mid e$.

Indeed set $w=3\min(r,s)-r=\nu_p(C_i)\ge0$. At an odd endpoint prime, $a,b,h,N,M$ are units and $\nu_p(a-b)\ge\min(r,s)$, so $\nu_p(e)\ge w$. Use the exact identity from [ENDPOINT_SUPPORT.md](ENDPOINT_SUPPORT.md)
$$
D-4=4(N^5/M^3-1)+h e(e-4b^3)/a^2.
$$
As $N,M\equiv-i$ modulo $p^{\min(r,s)}$, we get $\nu_p(D-4)\ge\min(r,s,w)\ge w/2$. If $p\mid R$ then $r<3s$ and $w\ge1$. At a rise $s>r$ we have $w=2r\ge1+r$. Odd primes do not overlap between endpoints. This proves both odd parts.

For odd $N,M$, choose the endpoint with $r\ge2$. The opposite lower valuation is one, so the factor 2 in $e$ cancels that extra denominator and $\nu_2(e)\ge w$ at the chosen endpoint. The same estimate for $D-4$ applies there. The opposite endpoint contributes just two more powers of 2 to the product of the $C_i$. At most one endpoint can have a rise at 2. A rise at the chosen endpoint is covered by $\nu_2(e)\ge 2r$, and a rise at the other needs only the factor 2 in $2e$. For even centers all endpoints are odd and $e$ is even. This proves (1).

**Quantitative consequence.** For any real $\lambda_i\ge1$ put $E_i=\prod_p p^{(s-\lambda_i r)_+}$, where $u_+=\max(u,0)$. Prime by prime,
$$
A_i\le C_i^{(3\lambda_i-1)/2}E_i^3.
$$
For $s\le r$ use $w=3s-r$, and for $s>r$ use $w=2r$. Consequently
$$
\boxed{\prod_{i=\pm1}\left(\frac{A_i}{E_i^3}\right)^{1/(3\lambda_i-1)}
\le 2(D-4).} \tag{2}
$$
At $\lambda_i=L_i>1$ both $E_i$ equal one. Since $A_i>N^{3t-1}2^{-4/1000}$ and $D<4\max(q,1/q)$ by the preceding support argument,
$$
(3t-1)\sum_{i=\pm1}\frac{1}{3L_i-1}
< |3t-5|+\frac{3.01}{\log_2 N}. \tag{3}
$$
The harmless rounding uses $\sum 1/(3L_i-1)\le1$. In particular, with $\eta=|3t-5|+3.01/\log_2 N$, we get $l>(1+(3t-1)/\eta)/3$ and $H>(1+2(3t-1)/\eta)/3$. This quantifies the simultaneous divergence as $t\to5/3$. It also gives information about the excess above a moving threshold. For either endpoint, (1) gives $E_i\ge A_i^{1/3}/[2(D-4)]^{\lambda_i-1/3}$. Thus if $t\to5/3$ and $\lambda_i\eta\to0$, then $E_i=N^{4/3+o(1)}$, using also $E_i^3\le A_i$.

## 3. Upper bounds for the reciprocal height

Test simultaneous caps $L_{-1}\le u$, $L_1\le v$, allowing $v=\infty$ and either assignment to the two endpoints. Write
$$
z=1/\log_2 N,\qquad W=1/(u-1)+1/(v-1)
$$
with an infinite denominator contributing zero. In the table $0<W<1$. Set $c=29/2$ in general and $c=33/2$ for the even-center rows. For $N\ge2^B$ we use
$$
z\le\min(1/B,|3t-5|/c),\qquad
cz<
\begin{cases}
(9t-11)/4-W(t-1)& t<5/3,\\
(29-15t)/4 & t>5/3.
\end{cases} \tag{4}
$$
In particular $11/9<t<29/15$ and $t\ne5/3$.

The first estimate follows from $4\max(q,1/q)>D>100004$. For even centers $d$ is even, so $4R\mid D-4$ and $D>400000$.

**Small $q$.** For a finite cap $u$ at position $i$, $Y_i/X_i\le P_i^{u-1}$. Each ratio is at least $N^{t-1}2^{-1/1000}$ since $(1-2^{-27})/(1+2^{-27})>2^{-1/1000}$. By (1),
$$
e\ge (R/2)N^{W(t-1)}2^{-1/1000},
$$
with $R/2$ replaced by $2R$ in the even case. On the other hand $e=2J b^3q$ where $J=(1-N/M)^3/(1-N^{-2})<1$. As $b^4\le N^3/M$, we have $e<2N^{(9t-11)/4}$. Comparing gives (4), using $25000>2^{14.5+0.001}$ and $100000>2^{16.5+0.001}$.

**Large $q$.** We include the required factor calculation from PR 78. Write $g=b^3h$, $L=2a-6b-dg$, $F=2e$, $G=4b^3-dL$, $T=2b^2+d$. By the central descent, $G>0$, $L>(7/10)\sqrt g$ and $d(N^2-1)=2(a^2-3ab+3b^2-b^3g)$ with $N^2=ag$. Expanding gives
$$
F+G=(D+8)b^3+6db,\quad FG=2T^3,\quad F=4J b^3q.
$$
For each $p\mid R$ we have $a\equiv b\not\equiv0$, $e\equiv0$, $d\equiv-2b^2$, $D\equiv4$ modulo $p$. Hence $R\mid T$ and $R\mid G$ by the sum. When $N$ is even both $d,L$ are even and $4R\mid G$.

Here $q>25001$, $M/N>40000$, $J>9999/10000$ and $d>0$ by $e=2b^3+ad$. From $G>0$ we have $d<6b^{3/2}$. Since $T\ge R>100000$, this forces $b>200$ and $T<2.43 b^2$. Therefore
$$
100000<G=\frac{(2+d/b^2)^3 b^3}{2Jq}<10 b^3/q.
$$
It follows that $q<b^3/10000$. Using $d^2\le D<4q$ now gives $d/b^2<0.02/\sqrt b<0.002$, so
$$
G<4.1 b^3/q\le 4.1 N^{(29-15t)/4}.
$$
The second part of (4) follows from $G\ge R$ or $G\ge4R$, respectively.

## 4. Finite interval certificates

Use the coefficient triples from groups 4 and 7 (zero-based) of [same_direction.json](same_direction.json), concatenated in file order. Recompute the local orders for each polynomial $P$ and each assignment of caps. At position $i$ let $S_i$ be the exponent pairs in $P(T-i,U-i)$, and let $\lambda$ be the assigned cap, equal to 3 at the center. Set
$$
n_i=\min_{(j,k)\in S_i}(3j+k),\qquad
m_i=\min_{(j,k)\in S_i}(j+\lambda k)
$$
for finite $\lambda$, retaining only $n_i$ for infinity. Take $3a_i+b_i=n_i$ and $a_i+\lambda b_i=m_i$, or $a_i=n_i/3,b_i=0$ for infinity. Both weights are nonnegative by the two minima. Each translated term has valuation at least $a_i r+b_i s$ since $(r,s)$ is in the cone spanned by $(3,1)$ and $(1,\lambda)$, using $(0,1)$ for an unbounded rise.

Write $A=\sum a_i$, $C=\sum b_i$ and $\rho=\max(n_{-1},n_1)$, replaced by zero for even centers. At 2 for odd centers one upper endpoint has $s=1$, hence $r\le3$ there. Its entire contribution is at most $\rho$. Thus any nonzero evaluation has
$$
|P(N,M)|\ge 2^{-\rho-(A+C)/1000}N^{A+tC}.
$$
This loss uses the maximum, since we do not specify which endpoint has the small upper valuation.

On a closed interval $[a,b]$ on one side of $5/3$, let $Z$ be the minimum of the three separate upper bounds for $z$ in (4), each maximized over that interval. These are affine on each side. In particular the small-$q$ expression increases since $W<1$. For each global monomial $p_{jk}N^jM^k$ require $\delta_{jk}=j-A+t(k-C)<0$. Verify at both ends that
$$
\sum_{j,k}|p_{jk}|2^{\delta_{jk}/Z+\rho+(A+C)/1000}<1.
$$
Convexity bounds the sum throughout, and $z\le Z$ only decreases each term. This contradicts the lower bound. For a pair of polynomials the resultant in the second variable has no integer root of absolute value at least two, so at least one evaluation is nonzero. The single polynomial is $N-M$. Reversing the caps is legitimate by evaluating at $(-N,-M)$, with the positions exchanged and the same absolute size estimates.

The [interval file](endpoint_weights.json) uses rows $[a,b,k,r]$ with rational endpoints, record index $k$ and reversal bit $r$. Index $-2$ uses (3) directly, replacing $L_i$ by their caps and $z$ by $Z$, and checking at both ends. Index $-1$ is reserved for an empty height range. A zero cap in the case header denotes infinity. The partition covers the full closed interval $[11/9,29/15]$ in each of 19 cases. Of 223 intervals, 35 use (3) and 188 use polynomials.

## 5. Reproduction and limits

Use Python 3 and python-flint with assertions enabled.

~~~sh
python3 check_endpoint_weights.py > /tmp/check_endpoint_weights.out
diff -u check_endpoint_weights.log /tmp/check_endpoint_weights.out
python3 audit_endpoint_weights.py > /tmp/audit_endpoint_weights.out
diff -u audit_endpoint_weights.log /tmp/audit_endpoint_weights.out
~~~

[Primary script](check_endpoint_weights.py) · [Output](check_endpoint_weights.log) · [Audit](audit_endpoint_weights.py) · [Audit output](audit_endpoint_weights.log)

The primary check uses univariate translations, rational upper bounds for powers of two and interpolated resultants. The audit uses direct binomial translations, a different dyadic bound, reciprocal interval heights and direct multivariate resultants. Both use the same coefficient data and mathematical argument. The finite loops on valuation pairs are consistency checks. The proof of (1) is for arbitrary valuations.

The inequalities allow simultaneous unbounded rises at the two endpoints. They do not prove growth of $|d|$ alone or solve the general problem. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
