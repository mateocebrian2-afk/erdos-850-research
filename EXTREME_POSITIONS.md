# Simultaneous extreme changes in matching triples

26 December 2026 · Erdős #850 · Proposed computer-assisted partial result

Let $N=x+1$, $M=y+1$, $M>N\ge 2^{27}$, and write $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. At an occurrence $(i,p)$ of a prime put $r=\nu_p(X_i)$ and $s=\nu_p(Y_i)$. A match means that the prime supports agree separately at each position. In a match the factor of change is $\max(r/s,s/r)$ on the common support. A rise beyond $k$ means $s>kr$ and a fall beyond $k$ means $r>ks$.

## 1. Consequences for a match

* **At least two distinct primes** change by a factor strictly above three.
* **At least three occurrences** change by a factor strictly above $5/2$, spanning at least two positions. A prime at two positions counts twice here.
* If all changes beyond three occur at one position, that position has a fall beyond five and a rise beyond seven at distinct primes. Some change there exceeds ten. For $N\ge2^{40}$ the first two thresholds become six and eight. For $N\ge2^{64}$ the last becomes twelve.
* If changes beyond three occur at more than one position, then either rises beyond three occur at two different positions or falls beyond three do. In particular a single rise and a single fall in different positions cannot account for all changes beyond three, regardless of their sizes.

Thus the exact changes $1\to10$ and $10\to1$ cannot be the only changes beyond three, even at the same position. Larger changes in the same position remain possible under these tests. The concentrated case forces distinct primes $p,q$ with $p^6\mid X_i$, $q^8\mid Y_i$ and $pq\mid M-N$. At least one of the two entries is divisible by an eleventh prime power, possibly from another prime.

The application to **all** potential matches in #850 uses the project's earlier [smaller-start exclusion](README.md) through $x=140000000$ ([last interval](middle_reconstruct_100_140M.log)). That computation was not repeated here. The inequalities below require only the stated size conditions. No integral ratios are assumed.

## 2. Inequalities allowing specified changes to be ignored

At each position set
$$
D_{i,K}=\prod_p p^{(r-Ks)_+},\qquad E_{i,L}=\prod_p p^{(s-Lr)_+},\qquad u_+=\max(u,0).
$$
An omitted direction contributes 1, even if a prime occurs on only one side. Define $P=\prod_i D_{i,K_i}E_{i,L_i}$ with the following choices in position order.

| Letter | Fall threshold | Rise threshold |
| --- | --- | --- |
| B | $K$ | $L$ |
| R | $K$ | omitted |
| F | omitted | $L$ |
| X | omitted | omitted |
| H | $K$ | $L$ |

In a pattern containing H, **B always uses $(3,3)$** and the table parameters apply only at H. Each row, including every reversed pattern, asserts for arbitrary positive starts
$$
N\ge2^B\quad\Longrightarrow\quad P>N^d.
$$
Here the numerical column $B$ gives the size threshold.

| Patterns | $K$ | $L$ | $B$ | $d$ | Intervals by pattern |
| --- | ---: | ---: | ---: | ---: | --- |
| RBF, BRF, RFB | 3 | 3 | 27 | 1/50 | 4, 4, 4 |
| RBF, BRF, RFB | 2 | 4 | 27 | 1/20 | 7, 7, 6 |
| BXB, RBR, FFB, FBF | 5/2 | 5/2 | 27 | 1/40 | 4, 6, 1, 1 |
| RRB | 5/2 | 5/2 | 27 | 1/200 | 8 |
| BXB | 2 | 3 | 27 | 1/20 | 10 |
| HBB, BHB | 10 | 10 | 27 | 0 | 5, 3 |
| HBB, BHB | 5 | omitted | 27 | 0 | 5, 4 |
| HBB, BHB | omitted | 7 | 27 | 0 | 3, 3 |
| HBB, BHB | 6 | omitted | 40 | 0 | 5, 4 |
| HBB, BHB | omitted | 8 | 40 | 0 | 4, 3 |
| HBB, BHB | 12 | 12 | 64 | 0 | 3, 3 |

**Any two positions.** Both BXB bounds apply to any selected pair. For adjacent positions $i,i+1$, use the endpoints with new centers $2X_i+1,2Y_i+1$. The first center is at least $N$. The exponents of 2 in each selected pair both increase by one, so neither excess increases. Other primes are unchanged. This proves the claimed lower bound for the original pair.

**Deleting two occurrences.** Even without matching, let $S$ contain at most two pairs $(i,p)$. Then
$$
\boxed{\prod_{(i,p)\notin S}p^{(r-5s/2)_++(s-5r/2)_+}>N^{1/200}.}
$$
If the deletions are confined to one position, keep the other two by BXB. Otherwise ignore the relevant direction at each deleted position. Two rises give RRB or RBR up to reversal, and two falls give FFB or FBF. For opposite directions the first row applies since lowering both thresholds to $5/2$ only increases the retained product. Zero contributions can be discarded from $S$. This proves the three-occurrence claim, and the two-position claim follows separately from BXB.

**Directions and distinct primes.** If the sets of positions with rises and falls beyond three each have size at most one, and their union has size at least two, they must be different singletons. The first row would give $1>N^{1/50}$. If the union has at most one element, choose H to contain it. The three rows for H at $B=27$ force the stated simultaneous changes, excluding the empty union as well. The higher thresholds follow in the same way. In the concentrated case opposite directions require distinct primes. In the other case an odd prime cannot occur at two positions, and 2 cannot rise beyond three twice or fall beyond three twice. Indeed the only possible repeated prime divides both endpoints and has valuation one at one endpoint of each triple. Thus the same direction at two positions also needs distinct primes.

In fact the product at threshold three restricted to **odd** primes exceeds $N^{1/50}$ in every match. Choose R to ignore the only possible rise beyond three at 2 and F to ignore the only possible fall beyond three at 2. They are at different positions if both exist, and unused letters can be placed arbitrarily at distinct remaining positions. Apply the first row.

## 3. Proof of the certificate criterion

Suppose $P\le N^d$. Take the smallest active rise threshold $\ell$, which is at most four. At its position $Y_i\le E_{i,\ell}X_i^\ell$, hence $M\le 1+N^d(N+1)^\ell$. It follows that
$$
1<t=\log_N M\le\ell+d+1/1000.
$$
Indeed $(1+1/N)^4+1/N\le1+16/N$ and $(1+16/N)^{1000}\le (1-16/N)^{-1000}<2$ by Bernoulli's inequality.

For each integer polynomial $G(Z,W)$ in the certificate use its positive integer orders $n,m$. At each position require every term $T^cU^e$ with nonzero coefficient in $G(T-i,U-i)$ to satisfy
$$
K_i c+e\ge n,\qquad c+L_i e\ge m
$$
in the active directions only. With both active put
$$
a_i=\frac{L_i n-m}{K_i L_i-1},\qquad b_i=\frac{K_i m-n}{K_i L_i-1}.
$$
With just the first take $(n/K_i,0)$ and with just the second $(0,m/L_i)$. With neither take $(0,0)$. We check nonnegativity and $a_i\le m$, $b_i\le n$.

At $(T,U)=(X_i,Y_i)$ every term has valuation at least
$$
h_i=a_i\min(r,K_i s)+b_i\min(s,L_i r),
$$
with missing summands zero. In the cone between $(K_i,1)$ and $(1,L_i)$ this follows by taking nonnegative combinations of the two order inequalities, since $K_i a_i+b_i=n$ and $a_i+L_i b_i=m$. For $r\ge K_i s$ use $cr+es\ge ns$, and for $s\ge L_i r$ use $cr+es\ge mr$. With only the first direction active, $cr+es\ge(K_i c+e)\min(r/K_i,s)$, and the second direction is symmetric. These proofs include zero exponents.

For $G(N,M)\ne0$ we may sum $h_i$ for each odd prime since $h_i>0$ needs both exponents positive and the prime divides at most one $X_i$. At 2, two positive contributions require even endpoints in both triples. We may count the larger contribution. At the endpoint with $r=1$ the contribution is at most $m$, and at the one with $s=1$ it is at most $n$, even if those endpoints differ. The loss is therefore at most $\min(n,m)$.

Write $A=\sum a_i$, $C=\sum b_i$, $H_*=\max_i\{a_i,b_i\}$. Multiplying over the primes gives
$$
|G(N,M)|\ge 2^{-\min(n,m)}P^{-H_*}\prod_i X_i^{a_i} Y_i^{b_i}
\ge 2^{-J}N^{A+tC-dH_*},\qquad
J=\min(n,m)+(A+C)/1000.
$$
Here $(1-1/N)^{1000}>1/2$ bounds the loss from the shifts.

For each monomial $g_{uv}Z^uW^v$ put $\delta_{uv}=u+tv-A-tC+dH_*$. At both ends of each certified interval we check
$$
\delta_{uv}<0,\qquad \sum_{u,v}|g_{uv}|\,2^{B\delta_{uv}+J}<1.
$$
Linearity and convexity extend these tests to the entire interval. Since $N\ge2^B$, the triangle inequality now contradicts the preceding lower bound unless $G(N,M)=0$.

Each interval has either the single witness $Z-W$ or two polynomials whose resultant in $W$ is nonzero and has no integer root with absolute value at least two. Thus the required vanishing is impossible. Reversing the pattern uses $G(-Z,-W)$, which exchanges the two endpoints and preserves the absolute coefficient bounds. The root check covers $-N$ too.

## 4. Reproduction

Run in the repository with Python 3 and python-flint (tested with 0.9.0), assertions enabled.

~~~sh
python3 check_extreme_positions.py > /tmp/check_extreme_positions.out
diff -u check_extreme_positions.log /tmp/check_extreme_positions.out
python3 audit_extreme_positions.py > /tmp/audit_extreme_positions.out
diff -u audit_extreme_positions.log /tmp/audit_extreme_positions.out
~~~

[Coefficients and intervals](extreme_positions.json) · [Verifier](check_extreme_positions.py) · [Verification log](check_extreme_positions.log) · [Cross-check](audit_extreme_positions.py) · [Cross-check log](audit_extreme_positions.log)

The 24 groups contain 107 intervals, with 83 polynomial pairs and 24 single witnesses. Parameters are $[\mathrm{pattern},K,L,B,d]$ with zero coding an omitted threshold. Each row gives two endpoints in units of $10^{-4}$ and two polynomial records, the second null for a single witness. A record gives $n,m$ and the triples $[u,v,g_{uv}]$. The search used integer nullspaces and scaled lattice reduction. Verification needs only the supplied coefficients.

The verifier uses polynomial translations, rational upper bounds rounded upward and the interpolated resultant routine in [check_seven.py](check_seven.py). The cross-check uses binomial expansions, chord or dyadic upper bounds and direct multivariate resultants. Both computations use FLINT and share the certificate data. Neither establishes the correctness of the mathematical reduction independently.

The argument extends [TWO_SIDED.md](TWO_SIDED.md) by allowing the directions and thresholds to vary by position. These necessary conditions leave #850 unresolved.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
