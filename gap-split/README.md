# Erdős #850 | Excluding a match from just one triple

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments, implemented the checks and ran them. Independent mathematical review is pending.

Let $M>N\ge3$ be integers. A match means that $X_h=N+h$ and $Y_h=M+h$ have the same prime divisors for every $h=-1,0,1$. For any two entries $l,l+h$ of one triple, $h=1,2$, put
$$
D=\operatorname{sf}(l(l+h)),\qquad
\theta=\frac{2l+h+2\sqrt{l(l+h)}}h=u+v\sqrt D .
$$
Here $\operatorname{sf}$ keeps primes of odd exponent and $\operatorname{rad}$ keeps all distinct primes. Both $u,v$ are positive integers and $u^2-Dv^2=1$. The product lies strictly between consecutive squares, so $D>1$. Index one means that $\theta$ is the least totally positive unit greater than one at this embedding in the full quadratic integer ring.

## What changes

[PR 110](../gap-one/README.md) screened two lists, requiring a qualifying pair at each center. Here the two main results each start with a pair at **one** center. The other center has no additional restrictions.

* **No height limit.** For either center, every pair of index one has $D>1024$. In fact it suffices to have the least positive Pell solution in the integer subring. The [proof and certificate](LOWER.md) enumerate 1,348 possible centers, then use exponent parities, modular products and forced divisors of the unknown Pell index. There is no bound on that index.
* **Arbitrary indices.** If $M<2^{128}$, every pair of the **larger** triple has $D>2^{28}=268\,435\,456$. We prove the stronger radical inequality in §1. The computation does not range over all integers below $2^{128}$.
* **No height or index limit.** Let $D_{ij}^*=\operatorname{sf}(X_iX_jY_iY_j)$ for the three unordered pairs. Their median is at least 19 and their maximum at least 62. If none of the three ratios $Y_h/X_h$ is a rational square, the bounds become 62 and 1,271. [The mixed fields](MIXED.md) gives the finite local proof and explains how a square ratio forces two large divisors with different signs when the product $Z$ there is small.

None of these results uses an abc estimate or the proposed valuation-product exponent $5/3$. The alternatives do not supersede all the ranges of PR 110. In particular, large pair fields at both centers remain possible under these tests.

## 1. The larger center alone

**Proposition.** Suppose $3\le M<2^{128}$ and at least one pair of its triple has $D\le2^{28}$. Then
$$
\operatorname{rad}((M-1)M(M+1))\ge M.
$$
This suffices since under matching every prime in that radical divides $M-N$, which is positive and less than $M$. The same obstruction applies even if the upper prime supports are only required to be contained in the corresponding lower ones.

For each squarefree $2\le D\le2^{28}$ we need all the positive Pell solutions with $u<2^{129}$. From $u$ include $M=u$ for the endpoints. For odd $u$ include also $M=(u-1)/2$ for the right pair and $M=(u+1)/2$ for the left pair. Keep $3\le M<2^{128}$. These are all the possibilities by the formula for $u$ above.

### Generation

The primary [program](upper.cpp) uses the simple continued fraction of $\sqrt D$. Every positive solution is a convergent, by the error bound $|u/v-\sqrt D|=1/(v^2(u/v+\sqrt D))<1/(2v^2)$ and Legendre's criterion. See also [Pell's Equation, Theorem 1](https://www.math.ntnu.no/emner/MA1301/2008h/pell.pdf). With $m=0,q=1,a=\lfloor\sqrt D\rfloor$ at the start, the updates are
$$
m'=aq-m,\quad q'=(D-m'^2)/q,\quad
a'=\lfloor(\lfloor\sqrt D\rfloor+m')/q'\rfloor .
$$
For convergent number $j$ starting at zero, the norm is $(-1)^{j+1}q'$. Indeed for the current and preceding convergents $u/v,u'/v'$, substitute $(\sqrt D+m')/q'$ as the next complete quotient. Comparing coefficients gives $u=m'v+q'v'$ and $Dv=m'u+q'u'$, hence the formula by the determinant identity.

The program thus needs only the convergent denominators up to the first positive norm one. These denominators are nondecreasing. For $D\ge5$ a wanted solution satisfies $v<2^{128}$, so overflow of unsigned 128-bit multiplication or addition in this positive recurrence safely ends that field. For $D=2,3$ the program uses GMP throughout. It recovers $u$ with a checked exact square root. The small continued-fraction variables fit in 32 bits since $0\le m'<\sqrt D$, $q'\le D$ and $aq\le 2\lfloor\sqrt D\rfloor$. All solutions are powers of the least one by the division argument in [§1 of the companion proof](LOWER.md). The increasing first coordinates follow $u_0=1$, $u_{j+1}=2u_1u_j-u_{j-1}$.

### Radical certificates

For either selected entry $A$, remove the power of 2 to obtain $A_o$. Its odd primes are absent at the other entry. Thus $c=\gcd(A_o,D)$ gives precisely the primes of odd exponent in $A_o$ and $A_o=c t^2$. The exact root $t$ fits in 64 bits since $A_o<2^{128}$, even for $A=2^{128}$. The odd radical is $\operatorname{lcm}(c,\operatorname{rad}(t))$.

Trial division of $t$ stops when the next prime $p$ satisfies $p^3>t_{\rm rem}$. The residual is 1, prime or a product of two primes, so only a square requires taking a root. The program uses $2642245^3<2^{64}<2642246^3$ and checks roots by integer inequalities. For odd $p$, its inverse $v$ modulo $2^{64}$ satisfies $pv=1$ in unsigned arithmetic. Then $p\mid t_{\rm rem}$ exactly when the unsigned product $t_{\rm rem}v$ is at most $\lfloor(2^{64}-1)/p\rfloor$. Multiplication back by $p$ proves the converse because the bounded product fits without wraparound.

Start $r$ at the lcm of the selected radicals. Stop when $r\ge M$. Otherwise include 2 once if needed from the omitted entry and strip powers of 2 there. No remaining prime of this third entry can occur in the selected pair. Strip small primes in increasing order and include each in $r$ just once. A cofactor greater than one with no primes below $p$ contributes at least $p$ to the radical. If it is not a perfect power, it contributes at least $p^2$ whenever composite, and its own value when prime. For the latter case it is necessary to check its size too. The certificate uses the smaller of the cofactor and $p^2$ in this test. Any failure to certify a case is reported.

## 2. Checks and reproduction

An [independent program](audit.cpp) repeats the full range with cyclic reduction, binary Chebyshev evaluation and direct trial division. It obtains odd radicals from $u-1,u+1$ and counts 2 exactly once for the full triple. For the last cofactor it strips all possible perfect powers by exact roots of prime degree before using the smaller of the resulting integer and $p^2$. Both programs use GMP. The continued-fraction run supplies the completeness proof.

With GNU C++17, OpenMP, 64-bit unsigned long and GMP, keep assertions enabled. Run in this directory.

~~~sh
g++ -O3 -march=native -std=c++17 -fopenmp upper.cpp -lgmpxx -lgmp -o upper
g++ -O3 -march=native -std=c++17 -fopenmp audit.cpp -lgmpxx -lgmp -o audit
OMP_NUM_THREADS=7 ./upper > upper.out
OMP_NUM_THREADS=8 ./audit > audit.out
diff -u upper.log upper.out
diff -u audit.log audit.out
python3 lower.py | diff -u lower.log -
python3 mixed.py | diff -u mixed.log -
~~~

The [primary log](upper.log) and [audit log](audit.log) give the same number of Pell terms, center records and sum of centers modulo $1\,000\,000\,007$. Center records may repeat across different choices of pair. The counts are diagnostics. The radical checks themselves prove the finite proposition.

| Diagnostic | Both full runs |
|---|---:|
| Pell solutions counted | 7,786,070 |
| Center records | 20,786,256 |
| Sum modulo $1\,000\,000\,007$ | 73,044,544 |
| Unresolved records | 0 |

In the primary run, the selected pair alone certified 20,506,897 records. The remaining 279,359 needed the third entry.

## 3. A consequence for entire triples

For any center $C$ the square root of the product of its three pairwise squarefree parts is at most $2\operatorname{sf}(C^3-C)$. A prime with odd exponent at just one entry contributes once to both sides before the factor 2. Only 2 can have odd exponent at two entries, contributing once to the square root and nothing to the triple's squarefree part.

Consequently, for a match with $M<2^{128}$,
$$
\operatorname{sf}(M^3-M)>2^{41}.
$$
With all six indices one but unrestricted heights, **both** centers satisfy $\operatorname{sf}(C^3-C)>2^{14}$. In combination with the separate result in PR 110, at least one of them must exceed $2^{29}$ on this scale. The lower bound for each center here is independent of PR 110.
