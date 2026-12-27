# Erdős #850 | An excess greater than 2²⁴ after deleting any one prime

27 December 2026 · Proposed computer-assisted partial result for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the argument, generated the lattice certificates and ran the checks. The original submission received [VERIFIED from Erdős Problem a Day](https://erdosproblemaday.com/submission/8pta01). The reviewers reproduced the logs and checksums and read the lattice argument. An independent implementation of the lattice reduction remains open.

## 1. Statement

Let $M>N\ge3$ be integers. For each $h\in\{-1,0,1\}$ write $X_h=N+h$, $Y_h=M+h$ and assume that $X_h$ and $Y_h$ have the same prime divisors. Define
$$
 F_h=\frac{Y_h}{\gcd(Y_h,X_h^2)}
 =\prod_p p^{\max(0,\nu_p(Y_h)-2\nu_p(X_h))}.
$$
For **every** pair of distinct positions $i,j$, the proposed bound is
$$
 \boxed{ M\ge 2^{64}\quad\Longrightarrow\quad F_iF_j>2^{24}=16\,777\,216. }
$$
There is no bound on multiplicity decreases or increases. In particular at least two of the three integers $F_h$ exceed 4096. If we delete the contributions of any one prime from the product of all three, the remaining product still exceeds $2^{24}$. Indeed only 2 could contribute twice and one of two even upper endpoints has valuation 1. Thus two positions are untouched. The prime can vary with the match.

This improves the numerical threshold of 315 in [the earlier pair bound, B2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/1434fccf1ecf9118382c769001968f69e8c00467/cross-position/PAIR.md). The argument below includes its own initial height bound and uses no previous exhaustive search. The hypothesis on $M$ is explicit. No nonexistence theorem for all heights is claimed.

## 2. Why a small product would constrain the omitted position

Suppose $i<j$, let $k$ be the omitted position, and put $Z=F_iF_j\le B=2^{24}$, $\Delta=M-N$. Write
$$
 g_h=\gcd(X_h,Y_h),\quad a_h=X_h/g_h,\quad b_h=Y_h/g_h,\quad
 c_h=g_h/\gcd(g_h,b_h).
$$
For every $h$, comparing prime exponents gives
$$
 c_hY_h=F_hg_h^2,\qquad c_h a_h^2=F_h X_h^2/Y_h,\qquad
 \operatorname{rad}(a_h)\mid c_h,\qquad\operatorname{rad}(a_hb_h)\mid g_h .
$$
Here the radical is the product of distinct prime divisors. A prime of $a_h$ divides $g_h$ by matching supports and is absent from $b_h$. This explains the third relation.

All three gcds divide $\Delta$, and the only possible overlap is a single factor 2 between the endpoints. Hence $t=2\Delta/(g_i g_j g_k)$ is a positive integer. Put $g=g_k$, $n=X_k=ga$ and $m=Y_k=gb$, with $a=a_k$, $b=b_k$. We have
$$
 W=t^2 g^2 c_i c_j=\frac{4Z\Delta^2}{Y_iY_j}<4Z .
$$

Since $X_h^2/Y_h=Y_h-2\Delta+\Delta^2/Y_h$, the positive integer
$$
 Z(X_j^2/Y_j-X_i^2/Y_i)=(j-i)Z(1-\Delta^2/(Y_iY_j))
$$
is less than $8ZN/M$, by $1-\Delta^2/(Y_iY_j)<2(N+1)/(M+1)$. Thus $M<8BN$ and $n\ge2^{37}$. For either $h=i,j$,
$$
 c_h a_h^2\ge X_h^2/Y_h>N^2/(3M)>M/(192 B^2).
 \tag{1}
$$
In particular $c_h\ge2$, since $c_h=1$ implies $a_h=1$ and $192B^2<2^{64}$. Consequently
$$
 g<4096,\quad \min(c_i,c_j)\le C=\lfloor8192/g\rfloor,\quad
 \max(c_i,c_j)\le L=\lfloor2B/g^2\rfloor.
$$
Now $b>a>1$ and $\gcd(a,b)=1$. Both have prime divisors only from $g$. Take any prime $q\mid b$. There are 8,911 possible rows $(g,q)$ by listing every $2\le g<4096$ with at least two distinct primes and every $q\mid g$ prime. The prime divisors of $a$ are among the other primes of $g$.

## 3. A finite initial height from the quadratic approximation

Natural logs are used here. Take $\alpha=1-\sqrt{W/(4Z)}$. It is irrational because $Y_iY_j$ is a product of consecutive integers or $M^2-1$, neither a square. We have $\alpha>1/(8Z)$ since $4Z-W\ge1$. Also
$$
 |n/m-\alpha|=
 \frac{\Delta |Y_k-\sqrt{Y_iY_j}|}{Y_k\sqrt{Y_iY_j}}
 <\frac{2\Delta}{(M-1)^2}<\frac2M.
$$
Thus the nonzero number $\Lambda=\alpha^{-1}a/b-1$ satisfies $|\Lambda|<16B/M$. If $W/(4Z)=u/v$ reduced, the primitive polynomial of $\alpha$ is $vX^2-2vX+v-u$. From its roots,
$$
 2h(1/\alpha)=2h(\alpha)=\log(v(1+\sqrt{u/v}))<\log(8B)<27.
$$

Use [Matveev's real-field estimate, Theorem 2 in Luca and Oyono, INTEGERS 13 (2013), A33](https://math.colgate.edu/~integers/n33/n33.pdf#page=3). For a nonzero product-minus-one of $s$ positive algebraic factors with nonzero integer exponents in a real field of degree $D$, the negative logarithm of its absolute value is less than
$$
 1.4\cdot30^{s+3}s^{4.5}D^2(1+\log D)(1+\log B_0)\prod H_l ,
$$
where $B_0$ bounds the absolute exponents and $H_l\ge\max(Dh(\gamma_l),|\log\gamma_l|,0.16)$ for each factor.

Use $D=2$, the single factor $\alpha^{-1}$ of height parameter 27 and the $r$ distinct primes in $a/b$ with parameters $2\log p$. Here $1\le r\le5$ since their product divides $g<4096$. Their parameters sum to less than 24. Take $x=\log M$, $B_0=4x$, which suffices since $a,b\le M+1$. By AM-GM and $1.4D^2(1+\log D)<10$,
$$
 x<T\log(12x),\qquad
 T=28+10\cdot27\cdot30^{r+4}(r+1)^5(24/r)^r<2^{77}.
$$
The last comparison for $1\le r\le5$ is checked in [dual.py](dual.py). At $x=2^{85}$ we have $\log(12x)<89$, and $x/\log(12x)$ is increasing for $x\ge1$. Hence $x<2^{85}$ and $\log_2 M<2^{86}$.

## 4. Bounding the powers that can divide a neighbor

Choose $h$ with $c_h=\min(c_i,c_j)$ and set $d=|h-k|\in\{1,2\}$. Every prime $\ell\mid a_h$ must satisfy $\ell\le C$ and $\nu_\ell(ga\pm d)\ge2$. Only the following possibilities need consideration.

* An odd $\ell$ cannot divide $g$.
* For $\ell=2$ we need $g,d$ of the same parity, because $a$ is odd when $g$ is odd. If $d=2$, divisibility by 4 further forces $\nu_2(g)=1$ and $a$ odd.

List the primes of $g$ other than $q$ and $\ell$ in a set $P$. They include all primes of $a$ for this test. If $P$ is empty there is no such $\ell$, since $a>1$. Express $ga/d$ as a product of bases $x_1,\ldots,x_s$ by using every prime in $P$ and absorbing its exponent in $g/d$ into the corresponding exponent of $a$. Append the remaining rational factor of $g/d$ if it differs from 1, with exponent 1. These bases are $\ell$-adic units. The exponent vector is nonzero and its coordinates have absolute value below $2^J$ for $J=90$ by §3. We repeat with $J=16$ after the first reduction.

For $r\ge2$ write $Q=\ell^r$, $e=(\ell-1)\ell^{r-1}$. On rational units use
$$
 f(x)=\frac{(x^e\bmod Q^2)-1}{Q}\pmod Q .
$$
Euler's theorem gives divisibility by $Q$, and multiplication modulo $Q^2$ shows $f(xy)=f(x)+f(y)$. If $ga/d\equiv\pm1\bmod\ell^{r+1}$ then $(ga/d)^e\equiv1\bmod\ell^{2r}$. Indeed $e$ is even and each raising to the power $\ell$ gains at least one digit by the binomial theorem. Thus the exponent vector would belong to
$$
 \mathcal L=\{u\in\mathbb Z^s:\ \sum_l u_l f(x_l)\equiv0\bmod Q\}.
$$
[bounds.py](bounds.py) chooses $r$ and produces an integer row basis $A$ for each required congruence. Only the following facts about that basis are needed. [dual.py](dual.py) verifies them without performing lattice reduction.

1. All rows satisfy the congruence and $|\det A|\gcd(Q,f(x_1),\ldots,f(x_s))=Q$. Thus the row lattice is contained in the kernel and has exactly its index.
2. With $G_j$ the leading principal Gram determinant of order $j$ and $G_0=1$, every $G_j/G_{j-1}>s\,2^{2J}$. These ratios are the squared lengths of the orthogonalized rows. In a nonzero integer combination take the last row with nonzero coefficient and project orthogonally to the complement of the preceding rows. This proves that the combination is too long to be the exponent vector.

It follows that $\nu_\ell(X_h)\le r+\nu_\ell(d)$. For each of the two offsets we maximize the product of $\ell^{r+\nu_\ell(d)}$ over the possible radicals up to $C$, including the empty product. The generator may overestimate a contribution by 2 when $P$ is empty, while the verifier can omit this impossible prime. The maximum $U$ across offsets bounds $a_h$. By (1),
$$
 M<192 B^2 C U^2.
$$
The first pass gives $M<2^{1597}$ in every row, well below $2^{16000}$. With this latter looser bound each coordinate is below $2^{16}$ even after absorbing the factors of $g/d$. The second pass gives $M<2^H$ with row-specific $H\le413$. This uses 84,824 basis records, counting both passes and repeated local data. The verifier regenerates the list of required primes and all row indices. It recomputes the quotient map by modular inverses and checks the determinants directly.

## 5. Two finite enumerations

For each row with $H>64$ enumerate all $n=ga$ with $2^{37}\le n\le2^H$, using nonnegative powers of all primes of $g$ except $q$. In fact $n\le M<2^H$. For a retained $n$, enumerate $m=gb>n$ with $q\mid b$, using only primes of $g$ not dividing $a$. Necessarily $m\le 2^H$ and $m\le 8B(n+1)$ by $M<8BN$ and integrality. The algorithms allow duplicate tests belonging to different rows. Both use exact arithmetic and recompute $F_iF_j$ by gcd for the remaining center tests.

For $d=h-k$ and $R\ge c_h$ define
$$
 A_d(R)=\prod_{\ell\le R,\ \ell\mid n+d}\ell^{\nu_\ell(n+d)-1}
$$
over primes. We have $a_h\mid A_d(R)$ because every prime of $a_h$ also divides $g_h$ and $c_h$.

**Primary enumeration.** [scan.cpp](scan.cpp) can skip a row when $g$ is even and $2ug^2\ge4B$, where $u$ is the smallest odd integer greater than one coprime to $g$. Indeed at least one of the two other entries is then odd. Its $c_h$ is odd, at least 2 and coprime to $g$, since any odd prime of $g$ is absent at both neighbors. The other $c$ is at least 2.

At the position with smaller $c_h$ we require $n<32BC A_d(C)^2$ by (1), $M<8BN$ and $N\ge n-1$. When $n\ge32BC$, a prime square with prime at most $C$ must divide at least one of $n\pm1,n\pm2$, which is a quick preliminary test. Both positions together require
$$
 gn<32B A_{i-k}(L)A_{j-k}(L)
$$
since $a_i a_j\ge g(n-2)^2/(2\Delta)>gn/(32B)$ by $\Delta<M<8B(n+1)$ and $n\ge2^{37}$. These filters leave two choices of lower entry and shift and three final upper tests. [Trace](trace.log)

**Second enumeration.** [second.cpp](second.cpp) includes every row with $H>64$ and omits the joint filter. It takes $C'$ to be the largest integer with $(C'g)^2<4B$. At least one admissible shift must satisfy
$$
 (n+d)^2\le C' A_d(C')^2 (8B(n+1)+3)
$$
by $X_h^2\le c_h a_h^2 Y_h$. The program omits odd primes dividing $g$ and omits 2 if $4\mid g$, when no neighboring entry can be divisible by 4. The preliminary rejection with all $A_d=1$ follows from $(n-2)^2\ge n^2/2$ and $8B(n+1)+3<16Bn$. This second enumeration keeps 17,548 lower entries out of 266,496,035, then 932,927 candidate pairs leading to 1,006,669 center tests. No product is at most $2^{24}$. These counts include repetitions and are not counts of matching triples.

## 6. Reproduction

Use a fresh copy of this directory on 64-bit Linux with Python 3.10 or later, GCC with C++17 and OpenMP, GMP with C++ bindings, and standard shell utilities. Keep assertions enabled. Run the following from the directory.

~~~sh
sh run.sh
git diff --exit-code -- '*.log' generated.sha256
~~~

The generator creates the height table and lattice data locally. The two generated files are identified by [checksums](generated.sha256). They are not required as downloads. The second command compares the outputs in a Git checkout. Expected logs are [bounds](bounds.log), [lattice audit](dual.log), [primary enumeration](scan.log), [survivors of the primary filters](trace.log) and [second enumeration](second.log).

Both enumeration programs rely on the same height argument. The two checks of the lattices and the two enumerations provide internal replication. The result leaves open matches where all pair products are larger than the threshold.
