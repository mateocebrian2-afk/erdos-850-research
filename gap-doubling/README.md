# Erdős #850 | Exact doubling, simultaneous ranks and Pell indices

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Setting and conclusions

Let $M>N\ge3$ be integers. For $s=-1,0,1$ put $X_s=N+s$, $Y_s=M+s$ and assume that $X_s,Y_s$ have the same prime divisors. Choose an endpoint $k=\pm1$ and write $h=-k$. Put
$$
g_s=\gcd(X_s,Y_s),\quad F_s=Y_s/\gcd(Y_s,X_s^2),\quad
n=X_k,\quad m=Y_k,\quad g=g_k,\quad Z=F_0F_h,\quad x=\log M .
$$
Throughout assume
$$
Z\le M^{1/100},\qquad n=ga^2,\quad m=gb^2,\qquad \gcd(a,b)=1,
$$
with exactly **eight distinct primes changing exponent** and **at most nine primes in total**. Count a prime only once even if it changes at both endpoints. For a prime at a position write $r,w$ for its lower and upper exponents.

There are two retained rises at each of $0,h$ as recalled in §2. Exact doubling means $w=2r$. Define
$$
Z_*=\prod_{\text{four retained rises }q} q^{(w-2r)_+}.
$$

**At every height** we obtain the implication
$$
\boxed{\text{Both center rises double exactly}\quad\Longrightarrow\quad
\text{some retained rise at }h\text{ has } w>2r.} \tag{1}
$$
In particular all four cannot double exactly. When $Z_*=1$, the only possible source of $Z$ is an extra rise at 2. There must then be an unchanged odd prime at $k$ and a strict deficit $w<2r$ at a retained center rise. Section 3 gives quantitative versions.

**For sufficiently large matches**, the following additional results hold.

* $\log Z_* \ge \tfrac12\log Z-o(x)$. In particular $Z_*=1$ requires $\log Z=o(x)$. In that case the exponent of the selected rising prime in $m$ tends to infinity, and the lower exponent of at least one retained center rise tends to infinity.
* If the changing member of $\{2,3\}$ is selected at $k$, **both** exponent matrices at $0,h$ have rank two modulo 2 after removing 2 and 3. This strengthens the requirement in [PR 120 §2](../gap-classes/README.md) that at least one has rank two. In particular at a position with both retained upper exponents even, the selected fall has odd upper exponent and some retained rise has odd lower exponent.
* [The Pell argument](INDICES.md) excludes every **fixed odd index greater than one** in all four roles. More precisely, given any fixed bound $B$, eventually the three lower indices equal one and every upper index is one, two or a prime greater than $B$. The exception at two retains all the restrictions of PRs 119 and 120.
* [The power argument](POWERS.md) treats the case of six fundamental units directly. When the small prime is a selected fall, no lower entry is an odd power of exponent greater than one. When it rises at $k$, an odd power in $m$ or $m/2$ forces a prime exponent and a specific short factor. Except for an explicit coincidence of primes this forces an odd upper exponent on a retained rise.

These last conclusions are ineffective. The results leave open six fundamental units, an unbounded prime index in some roles, and the general problem. In particular (1) does not exclude three exact doublings and one excess.

## 2. Arithmetic inputs

Here are the facts used at every height, from [PR 119, INPUTS](../gap-indices/INPUTS.md), [PR 115 §2](../gap-escape/README.md) and [PR 115, ENTRIES §3](../gap-escape/ENTRIES.md). Set
$$
c_s=g_s/\gcd(g_s,Y_s/g_s),\qquad d=(M-N)/(g_0g_h),\qquad W=d^2c_0c_h .
$$
Then $d$ is integral, $g\mid 2d$, $c_sY_s=F_sg_s^2$, $0<W<Z$ and
$$
M>2^{800},\quad X_s\ge M/(4Z),\quad
g\le2\sqrt Z,\quad g_s\ge\sqrt{M/(2Z)}\quad(s=0,h).
$$
For $k=1$, neither $m/2$ nor $n/2$ is an integer square.

At $0,h$ we have one selected fall and two retained rises, with $q^{r-w}>M^{0.46}$ for the fall and $q^r>M^{1/5}$, $q^w>M^{2/5}$ for each rise. At $k$ we have one selected fall and one selected rise with $q^{|r-w|}>M^{0.96}$. These eight primes are distinct. The only possible extra change is a second occurrence of 2. If the extra occurrence is a rise at $h$, then its lower exponent is one, 2 is the selected fall at $k$ and $\nu_2(m)=1$. This follows also from the valuations of two even integers at distance two. The center never shares a prime with an endpoint.

The contribution to $F_s$ is $q^{(w-2r)_+}$. Therefore $Z=Z_*$ unless there is such an extra rise with $s=\nu_2(Y_h)\ge3$. We use $s$ for this exponent in §§3–4.

## 3. The extra rise at 2

Assume this extra rise occurs with $s\ge3$. Then
$$
Z=2^{s-2} Z_*,\quad 2^{\nu_2(n)}> M^{0.96}>4Z\ge 2^s,
\quad N\equiv-k,\quad M\equiv k\pmod{2^s}.
$$
Write $q$ for the odd selected rise prime at $k$. We have $q\mid g$, hence $q\mid d$.

### No unchanged prime at $k$

Here $m=2q^L$, with $L$ positive. Since $2^{s-1}\mid q^L-k$, the exponent $L$ is odd for $k=-1$ by reduction modulo 4 and for $k=1$ by the square exclusion in §2. The quotient $(q^L-k)/(q-k)$ is odd, giving
$$
2^{s-1}\le q+1,\qquad
Z_*>\frac{2q^2}{q+1}c_0 c_h\ge\frac32 q c_0 c_h. \tag{2}
$$
The second bound uses $Z>W\ge q^2c_0c_h$. In fact $Z_* \ge (3/2)\sqrt Z$ here since $q<\sqrt Z$ and $q\ge3$.

### An unchanged prime at $k$ and both center rises exact

There is no unchanged prime at the center, since only one unchanged prime is available and the center is coprime to $n,m$. Let $P$ be its selected fall and write $R=\nu_P(N)>u=\nu_P(M)$. All three center primes are odd. Exact doubling gives
$$
N^2/M=P^D,\qquad D=2R-u>0,\qquad c_0=P^u .
$$
The center is a unit modulo $2q$. We get two opposite congruences
$$
P^D\equiv k\pmod {2^s},\qquad P^D\equiv-k\pmod q ,
$$
since $N\equiv M\equiv-k\bmod q$.

If $k=-1$, $D$ is odd and $2^s\mid P+1$. If $k=1$, the order of $P$ modulo $q$ divides $2D$ but does not divide $D$, so $2^{\nu_2(D)+1}\mid q-1$. Lifting at 2 gives $2^s\le (P+1)2^{\nu_2(D)}$. Indeed for $D$ even the valuation is $\nu_2(P-1)+\nu_2(P+1)-1+\nu_2(D)$ and one of the first two valuations is one. For odd $D$ use $2^s\mid P-1$. In both cases
$$
2^s\le(P+1)(q-1)/2,\qquad
Z_*>\frac{8q^2P^u c_h}{(P+1)(q-1)}>6q c_h. \tag{3}
$$

Equations (2) and (3) prove (1) since $Z=Z_*>1$ in the absence of an extra contribution. If $Z_*=1$, (2) forces an unchanged prime at $k$, and (3) forces a retained deficit at the center since no retained excess is allowed. This argument uses no asymptotic prime classification.

## 4. How much can the extra power of 2 contribute?

For the rest of the note work at sufficiently large heights. By [PR 117 §§1–2](../gap-nine/README.md), exactly one $p\in S=\{2,3\}$ changes, in a selected extreme role. The other prime in $S$ is the only unchanged prime. The seven primes outside $S$ all tend to infinity by [PR 115, FIXED](../gap-escape/FIXED.md).

In the case of §3 we therefore have
$$
m=2\cdot3^e q^L,\quad n=2^{2A+1}3^e q^v,\quad
g=2\cdot3^e q^v,\quad L>v\ge1,\quad L\equiv v\bmod 2,
$$
where $A>0$, $e\ge0$, $q>3$ and
$$
2^{s-1}\mid 3^e q^L-k,\qquad 3^e q^v\mid d,\qquad
3^{2e}q^{2v}< Z . \tag{4}
$$
In particular $L\log q>0.96x$. We claim
$$
s\log 2\ \le\ \log q+o(x). \tag{5}
$$
For $e=0$ this follows from §3. For $e>0$ pass to subsequences with $L$ tending to infinity or fixed.

**Growing $L$.** Apply [Bugeaud–Laurent, Theorem 3 and Corollary 1](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4), in the rational form of [PR 119, LOCAL §5](../gap-indices/LOCAL.md), to $q^{2L}-3^{-2e}$ at 2. The bases $q,1/3$ are independent 2-adic units with height parameters $\log q,\log3$. Since $e/\log q=O(L)$, the normalized exponent parameter is $O(L)$. Thus
$$
(s-1)\log 2\ll (\log q)(1+\log L)^2
\ll x(1+\log L)^2/L=o(x).
$$

**Fixed $L$.** Write $e=Lb+c$, $0\le c<L$, fix $c$ and put $J=3^b q$. If $s$ stays bounded there is nothing to prove. Otherwise take a convergent subsequence in $\mathbb Z_2$ with $s\to\infty$. Its limit $\gamma$ satisfies $3^c\gamma^L=k$. This root is simple in characteristic zero so $\nu_2(J-\gamma)\ge s-O_L(1)$ along the subsequence. Use the integer vector $(J,1)$, projections at infinity and 3, and the forms $X-\gamma Y,Y$ at 2. The product over the three places is
$$
\ll J\,3^{-b} 2^{-s}=q\,2^{-s}.
$$
If (5) failed by $\epsilon x$ for fixed $\epsilon>0$, this would be $\ll M^{-\epsilon}$ while $J\le 2M$. The [Subspace Theorem, Evertse 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) would put these vectors in finitely many rational lines, impossible as $q\to\infty$. This proves (5).

Since $q^2<Z$, we have proved
$$
\boxed{\log Z_*\ge\tfrac12\log Z-o(x).} \tag{6}
$$
If $Z_*=1$, (4) and (5) force $\log Z=o(x)$ and hence $L\to\infty$. Moreover $e>0$ by (2). For any retained center deficit $r<w<2r$ at a prime $Q$, we have
$$
Q^{2r-w}\mid c_0,\qquad
\frac r{2r-w}>\frac{x}{5\log Z}\longrightarrow\infty
$$
by §2. Some such deficit is necessary by §3. Thus its lower exponent must also grow. This leaves an intermediate range because [PR 119, LOCAL](../gap-indices/LOCAL.md) requires $x<10^6\log^2(4Z)$.

## 5. Both multiplicity matrices when the small prime is selected at $k$

Let $A_s$ have rows $(r,w)$ at primes outside $S$ dividing $X_sY_s$, for $s=0,h$. Suppose the small prime is selected at $k$. The other selected prime there is $q>3$. Each of $n,m$ is a product of an $S$-unit and a positive power of $q$. On the side opposite the selected large power of $p$ the endpoint entry is $b_0 q^L$, where $b_0$ is an integral $S$-unit and
$$
L\log q>0.96 x,\qquad q\le 2\sqrt Z .
$$
Thus $L>100$ eventually. On the side of the large power of $p$ the two neighbors have gcd of outside-$S$ exponents one by [PR 120, Theorem B](../gap-classes/NEIGHBORS.md).

On the opposite side, for each fixed integer $a_0\ge2$ neither neighbor can eventually have all exponents outside $S$ divisible by $a_0$. Otherwise write that neighbor as $cJ^{a_0}$, fixing $c$ on a subsequence by reducing the exponents of 2 and 3 modulo $a_0$. Then
$$
cJ^{a_0}-t=b_0 q^L,\qquad t=s-k\in\{\pm1,\pm2\}.
$$
The polynomial on the left has $a_0$ simple roots. Apply the [superelliptic lemma in the index note](INDICES.md) to bound $J$, a contradiction. This excludes every fixed divisor, with no assertion of uniformity in $a_0$.

In particular both columns of $A_s$ are nonzero modulo 2. They cannot coincide, since then $X_sY_s$ would be a square times an $S$-unit, excluded by [PR 120 §2](../gap-classes/README.md) using $nm$ square. This proves rank two at **each** position. If the two retained upper exponents at $s$ are even, only the selected fall can make the upper column nonzero, and rank two requires an odd retained lower exponent as well.

### A consequence for the six individual square classes

When the exponent of $q$ at $k$ is odd, the six entries generate a group of rank **five** modulo squares and $S$-units. Indeed the three row blocks have disjoint prime supports outside $S$, with ranks $2,2,1$. The compositum of the six fields obtained by taking square roots of individual entries has degree 32 over the rationals, since $nm$ is a square. The same degree holds relative to any fixed multiquadratic field for sufficiently large matches, by escape of the seven primes.

In the branch $Z_*=1$ this oddness always holds eventually. Indeed $s\to\infty$ in (4), so if $L$ were even then $3^e\equiv k\bmod8$. This forces $k=1$ and $e$ even, making $m/2$ a square, excluded in §2. More generally the same argument works in (4) whenever $s\ge4$. For $Z_*=1$ both $v$ and $L$ are therefore odd, and [the lower power exclusion](POWERS.md) applied to $n$ and $n/2$ gives the simultaneous conditions
$$
\gcd(2A+1,e,v)=\gcd(A,e,v)=1 .
$$

## 6. Reproduction and limits

From this directory use Python 3.9 or later with assertions enabled and Bash.

~~~sh
set -eo pipefail
python3 check.py | diff -u check.log -
~~~

[The checker](check.py) tests the two congruences, the local order bound, the parity implication, the formulas and the dimension counts in the other notes. Its examples are synthetic. It does not impose a search cutoff on the mathematical statements or certify the uses of Diophantine approximation.
