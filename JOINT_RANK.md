# Counting two rank failures at once in Erdős #850

22 December 2026 · Analytic result proposed for review

Write $P(n)$ for the set of primes dividing $n>0$. We continue
[the density argument](DENSITY_RANK.md) using the same three binary
matrices. All estimates are asymptotic. Write $L=\log(X+2)$ and
$H=\log L$.

**Theorem.** Among $1\le x\le X$, the number with a positive $y\ne x$
such that $P(x+i)=P(y+i)$ for $i=0,1,2$ is

$$
O\left(\frac{X(\log\log X)^7}{\sqrt{\log X}}\right).
$$

There is no bound on $y$. This follows from the following estimates
for the certificates themselves. A matrix fails at tolerance $K$ if
some nonzero selection of its columns sums to a vector of weight at
most $K$. Multiply each table entry by $O(XH^7)$ for the count.

| Tolerance | At least one failure | At least two failures |
|---|---|---|
| $0$ | $L^{-(3-2\sqrt2)}$ | $L^{-1/2}$ |
| $\lfloor H/1000\rfloor$ | $L^{-0.16}$ | $L^{-0.49}$ |

The key is to charge a pair of failures to the position with fewer
small prime divisors. This allows reciprocal weights on two different
positions. Section 6 shows why a proof of full rank for every large
start cannot work. None of these bounds implies finiteness of the
solutions of #850.

## 1. Divisors representing failure

For each $i$, put $n=x+i$. Matrix $i$ has columns indexed by primes
$p\mid n$ and rows by odd primes $q\mid x+t$ at the other two positions
$t$. Its bit is 1 if $(p/q)=-1$ (Legendre symbol). No rows overlap.
Failure means there is a squarefree $d>1$ dividing $n$ such that
$(d/q)=-1$ at most $K$ times. For an actual collision, at least two
matrices fail at tolerance zero. Indeed the parity differences of
exponents lie in the respective kernels since the two entries are
both $i-t\bmod q$. If two differences were zero, the corresponding
pair products would have identical prime sets and squarefree parts,
which forces equal starts by [Størmer's theorem and the pair reduction](PAIRWISE_SUPPORT_RANK.md#1-classical-squareclass-separation-all-pairs-of-coordinates).
The same argument as in [Section 1 of the previous note](DENSITY_RANK.md)
allows up to $K$ missing odd prime occurrences when two upper supports
are contained in the corresponding lower supports and $y>x$.

Write $n=m\ell$ with $m=\min(d,n/d)\le\sqrt{X+2}$. For a row at
$t\ne i$, put $h_t=i-t$. Then

$$
(d/q)=(c_t m/q),\qquad
c_t=1\ \text{if }m=d,\qquad c_t=h_t\ \text{otherwise}.
$$

In the second case $dm=n\equiv h_t\bmod q$. We count both choices
separately. Call a representation special if one of $c_t m$ is a
positive square. This can only happen in the second case with
$m=r^2$ or $2r^2$, and the other signed integer is a nonsquare
(the offsets are $-1,-2$ or $1,-1$ or $2,1$). The special cases will
be counted without any weights on prime counts.

## 2. A small-prime estimate

Use primes $5\le q\le z=\exp(L/(10^5 H))$. Write $w(N)$ for the
number of these primes dividing $N$. We may ignore starts with more
than $T=\lceil 40H\rceil$ such primes in the entire triple at cost
$O(XL^{-20})$. Indeed each prime occurs in one position. Choosing $T$
primes and their positions costs at most

$$
2(X+2)\frac{(3\sum_{5\le q\le z}1/q)^T}{T!}\ll XL^{-20}
$$

by CRT, since $z^T<e^{L/100}$ and $\sum 1/q\le H+O(1)$ by
[Mertens](https://wiki.math.ntnu.no/_media/ma3150/2019v/chebyshev_mertens.pdf).

Here is the weighted version needed below. In an interval of length
$N\ge e^{L/2}$, at each such prime mark at most three distinct residue
classes, giving them weights $b_{q,s}\in[0,2]$, with 1 on unmarked
classes. Sum the product of the local weights over integers hitting
at most $T$ marked primes. The result is

$$
\ll N\exp\left(\sum_{q}\frac{\sum_s(b_{q,s}-1)}q\right). \tag{1}
$$

Indeed specify the exact marked primes and one class at each. Write
$D$ for their product and $\nu_q$ for the number of marked classes
at $q$. On the resulting progression all other marks must be avoided.
The count is at most a constant times
$(N/D)\prod_{q\nmid D}(1-\nu_q/q)$.
To check uniformity apply upper Bonferroni to the remaining primes
through $J=2\lceil100H\rceil$. CRT rounding costs at most $3^Jz^J$
since subset products are distinct and at most $z^J$. This is
$\le e^{L/100}$ for large $L$, whereas $N/D\ge e^{0.49L}$.
The omitted main terms relative to $N/D$ have absolute sum at most
$\sum_{j>J}(4H)^j/j!\ll L^{-10}$. The product is $\gg L^{-3}$.
Multiply by the weights and sum over specifications, extending the
nonnegative upper bounds to all subsets. This gives
$O(N)\prod_q(1+\sum_s(b_{q,s}-1)/q)$, proving (1).

## 3. Uniform control of the character factors

For $c\in\{\pm1,\pm2\}$ with $cm$ nonsquare let $\chi_{c,m}(t)$
be the Jacobi symbol $(cm/t)$ for odd positive $t$, and zero for even
$t$. It is a nonprincipal Dirichlet character modulo $8m$ by quadratic
reciprocity. Use $\sigma=1+1/\log z$ and put
$B_c(m)=L(\sigma,\chi_{c,m})>0$, using $L(s,\chi)$ for the Dirichlet
function. As in [the previous note, Section 3](DENSITY_RANK.md),

$$
\sum_{5\le q\le z}\chi_{c,m}(q)/q=\log B_c(m)+O(1),
\qquad B_c(m)\ll\log(2m). \tag{2}
$$

Indeed changing the weights below $z$ costs $O(1)$ by Mertens, the
tail above $z$ costs $O(1)$ by Chebyshev and partial summation, and
the Euler powers of degree at least two cost $O(1)$. The upper bound
follows by summing to $8m$ and using periodic cancellation thereafter.

**Average improvement.** In $M<m\le 2M$ for sufficiently large $M$,
apart from $O(M/(\log M)^{10})$ exceptions, each applicable $B_c(m)$
is $O(\log\log M)$, uniformly in $\sigma>1$ in the sense that the
exceptional set may depend on the fixed $\sigma$.

We include the proof. Use the
[Pólya–Vinogradov inequality](https://people.math.harvard.edu/~elkies/M259.02/l1x.pdf#page=2)
in the form $O(\sqrt f\log(2f))$ for a nonprincipal character of
modulus $f$. For an induced character of conductor $g$,
inclusion-exclusion over primes dividing $f$ but not $g$ costs at
most $\tau(f/g)\le2\sqrt{f/g}$ copies of the primitive bound.

Truncate at $U=M^{3/4}$. The tail is $O(\sqrt M\log(2M)/U)$ by
partial summation. The part up to $Y=(\log M)^{16}$ costs
$O(\log\log M)$. For the intervening sum, take its second moment
averaged over all $m$ in the block, including those with $cm$ square
in this finite polynomial only. For odd $a,b$ in $(Y,U]$ with $ab$
nonsquare, the product of the two characters as a function of $m$
is a constant times the nonprincipal character $(m/(ab))$. Its
contribution in absolute value after summation over such pairs is

$$
\ll \frac{\log(2M)}M
 \left(\sum_{a\le U}a^{-1/2}\right)^2
 \ll U\log(2M)/M.
$$

For $ab$ square, write $a=sr^2,b=st^2$ with $s$ squarefree. The
contribution is at most

$$
\sum_{s\ge1}\frac1{s^2}
 \left(\sum_{r>\sqrt{Y/s}}r^{-2}\right)^2
 \ll \frac{\log(2Y)}Y
$$

by splitting at $s=Y$. The second moment is $O((\log M)^{-10})$,
so the assertion follows by discarding values of absolute size above
1 for the intervening sum, then taking the union over the four $c$.

In particular, for fixed $0<A\le1$ and nonnegative $\beta_t$ with
$\sum\beta_t\le2$, restricting to nonsquare $c_t m$ throughout,

$$
\sum_{m\le\sqrt{X+2}}
 \frac{A^{w(m)}}{m}\prod_t B_{c_t}(m)^{\beta_t}
 \ll L^A H^{2+1-A}. \tag{3}
$$

Indeed the exceptional terms cost $O(1)$ by (2) and summing the
dyadic blocks. The other character factors cost $O(H^2)$ in total
per term. The reciprocal sum without the character factors is bounded
by the Euler product with factors $1+A/(q-1)$ on the cutoff primes
and $1+1/(q-1)$ on the other primes up to $\sqrt{X+2}$.
Mertens gives $O(L(\log z)^{A-1})=O(L^A H^{1-A})$.

## 4. Weighing one failure against its neighbors

Use $(K,v)=(0,0)$ or $(\lfloor H/1000\rfloor,1/1000)$.
Interpret $v^{-K}=1$ in the first case and $0^0=1$.
For positions $i,j,k$ in any order put $w_t=w(x+t)$, and fix
$1/2\le A\le1$ and $1\le b_j,b_k\le2$. On starts not discarded in Section 2
with a nonspecial witness at $i$, we claim

$$
\sum_x A^{w_i}b_j^{w_j}b_k^{w_k}
\ll XH^7 v^{-K} L^{2A-3+(1+v)(b_j+b_k)/2}. \tag{4}
$$

To see this, count by $m,\ell$ of Section 1. Multiply by $v^{-K}$
and assign an extra factor $v$ for each negative sign among the cutoff
rows. This still majorizes the desired weight for each witness. For
$q\mid m$ in the cutoff the local weight is exactly $A$, since $q$
cannot divide a neighboring term. Their product is $A^{w(m)}$.
At the other cutoff primes there are three distinct residue classes
of $\ell$, with weights

$$
A\quad(m\ell=0),\qquad
b_t\frac{1+v+(1-v)\chi_{c_t,m}(q)}2
\quad(m\ell=h_t,\ t=j,k)
$$

where the equalities in parentheses are modulo $q$.
Use (1) on $0<\ell\le(X+2)/m$ since each relevant start hits at
most $T$ of the marks. We can drop the other restrictions in this
nonnegative sum. Write $E=A-3+(1+v)(b_j+b_k)/2$.
The bound at this $m$ is

$$
\ll \frac{X}{m}v^{-K} A^{w(m)} H^3
 (\log z)^E \prod_{t=j,k} B_{c_t}(m)^{(1-v)b_t/2}. \tag{5}
$$

Indeed (2) handles the signed sums, with zero at divisors of $m$.
Omitting those divisors in the constant term costs at most
$\exp(3\sum_{q\mid m}1/q)\ll H^3$ by splitting at $L$, applying
Mertens below it and counting the larger divisors by $\log m/\log L$.
Now apply (3). The power of $H$ is at most
$3+2+1-A-E\le 7$ since $E\ge A-2$ and $A\ge1/2$.

For a **special** representation just count starts, using unit
weights $A=b_j=b_k=1$ before the sign penalty. Ignore the position
with square $c_t m$. The one remaining character gives, by (1) and (2),

$$
\ll X H^3 v^{-K} (\log z)^{-(1-v)/2}
 \sum_{m=r^2\ \mathrm{or}\ 2r^2} \frac{\log(2m)}m
 \ll X H^4 v^{-K} L^{-(1-v)/2}. \tag{6}
$$

## 5. Using the weights

**Two failures.** Discard the special cases by (6). From two failing
positions choose $i,j$ with $w_i\le w_j$. The weight $2^{w_j-w_i}$
is at least 1. Summing (4) over the six orders with
$(A,b_j,b_k)=(1/2,2,1)$ gives a power $-1/2+3v/2$ of $L$, before
the factor $v^{-K}$. No independence between the two failures is
needed. For positive tolerance the penalty is at most
$L^{(\log 1000)/1000}$, yielding the claimed exponent since
$\log 1000<7$.

**One failure.** When $w_i\le w_j+w_k$, use (4) with
$(A,b_j,b_k)=(1/\sqrt2,\sqrt2,\sqrt2)$. The exponent is
$-3+2\sqrt2+v\sqrt2$. When $w_i>w_j+w_k$, count even without a
failure condition by weighting starts with $(\sqrt2)^{w_i-w_j-w_k}$
and applying (1) directly to $x$ with local weights
$\sqrt2,1/\sqrt2,1/\sqrt2$. This gives
$O(X(\log z)^{-3+2\sqrt2})$. Including (6) and the large-count
tail proves the other column of the table.

## 6. An infinite obstruction to the basic certificate

Take $u=73+510r$ for any integer $r\ge0$, and put

$$
x=(u^2-25)/17,\quad x+1=(u^2-8)/17,\quad x+2=(u^2+9)/17.
$$

These are positive integers since $u\equiv5\bmod17$.
The start is even and $x\equiv2\bmod5$. The middle and last matrices
both fail at tolerance zero. Use the squarefree parts of $x+1$ and
$2(x+2)$ respectively as column selections. They are nontrivial
since $x+1$ and $2(x+2)$ are both 3 modulo 5. The latter selection
is supported on $x+2$ since this number is even.

* At an odd prime of $x$ the middle value is 1. At an odd prime $q$
  of $x+2$, it is $-1$, a square since $u^2=-9\bmod q$ and $3\nmid u$
  implies $q\ne3$.
* At an odd prime of $x$ the value $2(x+2)$ is 4. At an odd prime
  of $x+1$ it is 2, a square since $u^2=8\bmod q$ there.

Removing square factors preserves these symbols. Consequently the number
of starts through $X$ failing the two-full-matrix test is $\gg\sqrt X$.
This lower bound concerns **test failures** alone.

A single external row removes the displayed middle vector throughout
this family. Whenever $x\equiv1,2\bmod5$, all three numbers avoid 5.
Any matching start must also avoid 5 throughout, so both middle terms
are nonsquares modulo 5. The quotient is a square there. The additional
row $(p/5)$ on the middle support is therefore valid, yet the displayed
selection has symbol $-1$. This does not exclude other kernel vectors.
The row is an instance of the project's existing external residue method.

## Reproduction and scope

Run **python3 joint_rank_checks.py** with assertions enabled alongside
[density_checks.py](density_checks.py). It checks local weighted
averages, the numerical margins and the eight family members through
one million. It also reproduces these [finite counts](joint_rank_checks.log)
for starts through 100,000.

| Number of failing basic matrices | Starts |
|---|---:|
| 0 | 25,010 |
| 1 | 46,841 |
| 2 | 23,565 |
| 3 | 4,584 |

The single extra row certifies 4,122 additional starts relative to
the basic two-full-matrix test, for 75,973 in total. This comparison
does not include the existing stronger lifted or multi-prime tests.
The proof of the asymptotic statements is independent of the program.

Prepared with ChatGPT at the request of Luis Cebrian Fraile for the
project directed by Mateo Cebrian Fraile. External review and assessment
of priority are pending. The general question remains open.
