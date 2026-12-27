# Erdős #850 | Three exact doublings and one excess

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Setting and conclusions

Let $M>N\ge3$ be integers with $X_s=N+s$ and $Y_s=M+s$ having the same prime divisors at $s=-1,0,1$. Fix an endpoint $k=\pm1$ and label the other two positions $e,f$ in either order. Write
$$
g_s=\gcd(X_s,Y_s),\quad F_s=Y_s/\gcd(Y_s,X_s^2),\quad
c_s=g_s/\gcd(g_s,Y_s/g_s),\quad Z=F_eF_f,\quad x=\log M .
$$
Assume
$$
n=X_k,\quad m=Y_k,\quad nm\text{ square},\qquad Z\le M^{1/100}
$$
and exactly **eight distinct primes changing exponent**, counted just once even in the event of two changes at 2. At a given position write $r,w$ for the lower and upper exponents of a prime. At each of $e,f$ there are two retained rises, defined in §2.

[PR 121](../gap-doubling/README.md) excluded four exact doublings in the nine-prime setting. Here the principal case is
$$
\begin{array}{c|cc}
 & \text{first retained rise} & \text{second retained rise}\\ \hline
 e & w=2r & w=2r\\
 f & w=2r+d,\ d\ge1 & w=2r
\end{array}
$$
Write $\ell$ for the first prime at $f$, and put
$$
V=X_e^2/Y_e,\qquad \epsilon=e-f\in\{1,-1\}.
$$
The extra occurrence of 2, if present, is excluded from the table. In particular we use $\ell^d\mid Z$ and do not assume equality in general.

* **At every height**, if $V=P^D$ for a prime $P$ and positive integer $D$, both retained primes $q$ at $f$ are odd and satisfy
$$
\boxed{\nu_q(P^{q-1}-1)=r,\qquad
\frac{D}{\operatorname{ord}_{\mathbb F_q^\times/\{\pm1\}}(P)}
\in\{1,2,3\}.}
$$
In particular $\nu_\ell(P^{\ell-1}-1)>20d$. This applies, for example, if the only primes at $e$ are the selected fall and the two exact rises. For $\epsilon=1$ we also exclude rational fourth powers $V$ without assuming a prime base. See §§3–4.
* **At sufficiently large heights with at most nine primes in total**, exactly one $p\in\{2,3\}$ changes, in a selected extreme role. If it is the fall at $e$, then $V$ is an integer supported on $\{2,3\}$. [Weighted interpolation](WEIGHTS.md) excludes $V=L^a$ for **every odd prime $a\le97$**, and also $a=2$ if $\epsilon=1$. The argument gives a quantitative restriction on how the two rising powers divide the size of $X_f$. In the pure case $V=p^D$, **both** orders in the display are $D$, so $\ell^d=Z\equiv1\bmod 2D$.
* **Under the same asymptotic and prime-count assumptions, when the small prime is selected at $k$**, [the simultaneous order argument](ORDERS.md) treats the cases in which $n/|k-f|,m/|k-f|$ are monomials in the two selected primes there. Both retained primes at $f$ must give high valuations simultaneously for those two bases. If $V$ is also a pure prime power, there are three distinct bases and a further common-divisor restriction.
* [The index-two argument](INDEX.md) excludes $k=-1$, $M+1$ square and the small prime selected at $+1$, even without the doubling assumptions. Thus the remaining upper Pell index two in PR 121 requires the small prime at the center.

The asymptotic statements are ineffective. The results are necessary conditions. They do not exclude every three-plus-one configuration, bound the general height or resolve Erdős #850.

## 2. Inputs

We use [PR 119, INPUTS §§1–2](../gap-indices/INPUTS.md) and [PR 115, ENTRIES §2](../gap-escape/ENTRIES.md). Write $g=g_k$, $n=ga^2,m=gb^2$ with $(a,b)=1$, and $W=Z(M-N)^2/(Y_eY_f)$. Then
$$
M>2^{800},\quad X_s\ge M/(4Z),\quad 0<W<Z,\quad W\in\mathbb Z,
\quad g\le2\sqrt Z,\quad c_sY_s=F_sg_s^2,\quad c_ec_f\le W .
$$
At $e,f$ there is one selected fall with $P^{r-w}>M^{.46}$, and one retained rise for each sign of $b\pm a$. At each such rise
$$
q^r>2^{-75/16}M^{1/5+13/2200}>M^{1/5},\qquad q^w>M^{2/5}. \tag{1}
$$
The two selected primes at $k$ have $q^{|r-w|}>M^{.96}$. All eight selected or retained primes are distinct. The only possible extra change is at 2 shared between endpoints. At the endpoint among $e,f$ an extra rise has lower exponent one, and an extra fall has upper exponent one. In either case its upper power is at most $4F_s$. The product of upper powers at a position $s=e,f$ other than the two retained ones is at most $4F_sc_s$, since unchanged powers and upper powers of falls divide $c_s$ jointly. More precisely the valuations of $F_s,c_s$ are $(w-2r)_+,(2\min(r,w)-w)_+$.

For the asymptotic results only, assume at most nine primes occur including unchanged ones. By [PR 117 §§1–2](../gap-nine/README.md) and [PR 115, FIXED](../gap-escape/FIXED.md), eventually one $p\in S=\{2,3\}$ is selected in an extreme role, the other member of $S$ is the only unchanged prime, and the seven outside primes escape every fixed finite set. Along an unbounded sequence all assertions using this classification apply after discarding finitely many terms.

## 3. A fourth-power obstruction when $e=f+1$

This section uses neither the table nor a bound on the total number of primes. Suppose $V=(A/B)^4$ in positive lowest terms. Then $B^4=F_e$, $Y_e=T^2$ for a positive integer $T$ and $X_e=T(A/B)^2$. In particular $0<A/B<\sqrt T$.

The two retained rises at $f$ occur in $Y_f=(T-1)(T+1)$. Assign each to the factor containing its full upper power, allowing the loss of one 2 for the even prime. They must be in different factors since their product even after this loss is greater than $M^{4/5}/2>T+1$. Take the prime $q$ assigned to $T-1$. Its complementary part in $T-1$ is at most $8Z^2$ by §2, allowing one 2 from the other rise. Also $q^r\mid T-1$ since $w>r$. As $q^r\mid X_e-1$ and $q\nmid B$, we have $q^r\mid A^2-B^2$. Choose $C=A\pm B$ divisible by $q^r$ for odd $q$, or by $2^{r-1}$ for $q=2$.

Put $R=C^2/(B^2(T-1))$. The loss in the $q$-part of the denominator is at most $4q^{(w-2r)_+}\le4F_f$. Thus the reduced denominator is at most $32Z^2 F_f B^2\le32Z^{7/2}$. Writing $u=A/B$ gives
$$
|R-X_e/Y_e|=\left|\frac{(u\pm1)^2}{T-1}-\frac{u^2}{T}\right|
\le\frac{2+2\sqrt T}{T-1}\le8M^{-1/4}.
$$
Here $T^2=Y_e\ge M$. Since $(M-N)/Y_e=\sqrt{W/Z}\sqrt{1-1/Y_e}$, we have $|1-R-\sqrt{W/Z}|\le10M^{-1/4}$. The square root is irrational since $Y_eY_f$ is a product of consecutive integers greater than one. Clearing the denominator yields
$$
2^{-10} Z^{-7}\le |Z(1-R)^2-W|\le30 Z M^{-1/4}.
$$
This contradicts $Z\le M^{.01}$ and $M>2^{800}$.

## 4. Both retained primes when $V=P^D$

This section also needs no bound on the total number of primes. The selected fall at $e$ contributes a positive valuation to $V$, so its base must be $P$. Write $R,u$ for its lower and upper exponents. We have
$$
P\le c_e\le Z,\quad D=2R-u,\quad P^D\le M+1,\quad 92<D<2x
$$
by $P^{R-u}>M^{.46}$. At a retained rise $q$ of $f$,
$$
Y_e(V-\epsilon)=X_f^2+2\epsilon X_f-\epsilon Y_f .
$$
Thus $V\equiv\epsilon\bmod q^r$, with **exact** valuation $r$ of the difference for odd $q$. If $q=2$ then $P$ is odd and lifting in $(P^2)^D-1$ gives $2^r\le(P^2-1)D< M^{1/5}$, impossible.

Let $j$ be the order of $P$ modulo $q$ up to sign, so $j\mid(q-1)/2$ and $j\mid D$. Put $h=D/j$ and choose $\sigma=\pm1$ with $P^j\equiv\sigma\bmod q$. Then $\epsilon=\sigma^h$. Lifting gives
$$
r=\nu_q(P^j-\sigma)+\nu_q(h),\qquad
q^r\le h(P^j+1).
$$
For $h\ge6$ the last bound is at most $5x M^{1/6}<M^{1/5}$, the comparison holding from $x=800\log 2$ onwards. For $h=5$ we have $j>18$ and hence $q\ne5$. There is no lifting loss. But $(M+1)^{1/5}+1<2^{-75/16}M^{1/5+13/2200}$ by $M>2^{800}$. Finally $h=4$ forces $\epsilon=1$ and a fourth power, excluded in §3.

Thus $h\in\{1,2,3\}$. As $j>30$ we have $q> 60$, so $q\nmid D$. Apply lifting again with exponent $(q-1)/j$ to obtain
$$
\nu_q(P^{q-1}-1)=r .
$$
At $\ell$ in the table this gives $r>20d$ by (1) and $\ell^d\le Z\le M^{1/100}$. For $\epsilon=-1$ or $D$ odd, $h$ is odd. It cannot be 3 at both primes since the two lower powers would divide the same $P^{D/3}-\epsilon$ while their product exceeds $M^{2/5}$. If $\epsilon=1$ and $D$ is even then $D\equiv2\bmod4$ by §3. Here $h=3$ would imply $j$ even and $P^j\equiv1\bmod q$, impossible by minimality up to sign. In fact $h=2$ at both primes because the ordinary order divides $D$ and its image modulo signs has odd order.

## 5. Reproduction

Run in this directory with Python 3.9 or later, assertions enabled, and Bash.

~~~sh
set -eo pipefail
python3 check.py | diff -u check.log -
~~~

[The checker](check.py) verifies the numerical margins, dimension counts, polynomial identities and sample finite-group calculations. It cannot certify the asymptotic arguments. The mathematical inputs and uses of the Subspace Theorem require review.
