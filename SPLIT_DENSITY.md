# A three-quarter logarithmic saving for actual partners in Erdős #850

23 December 2026 · Proposed proof for independent review

Let $P(n)$ be the set of primes dividing $n$. Count integer starts $1\le x\le X$
for which there exists a positive integer $y\ne x$ with
$P(x+t)=P(y+t)$ for $t=0,1,2$. Write $N(X)$ for this count,
$L=\log(X+2)$ and $H=\log L$.

**Proposed theorem.** For some absolute constant $K$,

$$
 N(X)\ll X H^K L^{-3/4}.
$$

There is no height restriction on $y$. This does not prove that the set
is finite or empty. The saving uses a stronger test than the basic
two-failure condition of [SHARP_RANK.md](SHARP_RANK.md).
In particular it is consistent with the proposed lower bound there.

The proof uses Sections 1–2 of Mateo's [density theorem v2](DENSITY_THEOREM.md)
and two ideas from [the earlier sharp-exponent note](SHARP_RANK.md).
First we rework its Section 3 with variable scales and **both** divisor
ranges narrowed near the product boundary. Then, in its three special
patterns, we keep the squareclasses of $v-1$ and $v+1$ separately.
Their joint restrictions give the same saving. No lower bound for
a varying quadratic $L$-value is needed.

## 1. Sieve conventions and uniformity

Write $U\preceq V$ for $U\ll H^{O(1)}V$. Below there are only a fixed
number of nested estimates and at most $O(H)$ choices per scale.
Put $n_t=x+t$. Here $\operatorname{sf}(n)$ denotes the product of primes with odd valuation in $n$. We may take $X$ sufficiently large. Use
$T=\lceil40H\rceil$ and

$$
 Z_R=\exp(R/(10^5 H)),\qquad 1\le R\le L.
$$

Write $w_R(d)$ for the number of primes $5\le q\le Z_R$ dividing $d$,
and $w=w_L$. By Lemma 2.0 of v2 discard $\sum_t w(n_t)>T$ at cost
$O(XL^{-20})$. Our cutoff is smaller than the one in that lemma.

Here are details on the estimates we use repeatedly.

* **Intervals.** On an interval of length $Y\ge\exp(R/5)$, with up to
  three marked residue classes at each cutoff prime, weights $b$ in
  $[0,1]$ there and 1 elsewhere, sum the product of the weights on
  integers hitting at most $T$ marked primes. The bound is
  $\ll Y\exp(\sum_q\sum_b(b-1)/q)$. This is Lemma 2.1 of v2 with
  rescaled parameters. Indeed specify the hits, then use even
  Bonferroni depth $J=2\lceil100H\rceil$ on the rest. The specified
  modulus is $\le Z_R^T$, the rounding error per specification is
  $\le(3Z_R)^J$ when $Z_R\ge5$, and
  $Z_R^T(3Z_R)^J\le\exp(R/100)$ in that case. The tail
  $\sum_{r>J}(4H)^r/r!$ is $O(L^{-20})$ and the avoidance product
  is $\gg L^{-3}$. Thus the two errors are absorbed for $Z_R\ge5$.
  If $Z_R<5$ use the trivial bound. As in v2, sum over all specifications
  by positivity. In a progression apply this in the progression variable
  away from primes of the step. Any subset of the primes is allowed.
* **Reciprocals.** We have
  $\sum_{5\le q\le Z_R}1/q=\log R+O(\log H)$, including empty cutoffs.
  Removing primes of a nonzero integer of size $\le (X+2)^4$ costs
  $O(\log H)$ by splitting at $L$. Consequently a local sum of weights
  with constant term $\lambda$ on three classes gives a factor
  $\preceq R^{\lambda-3}$ if its other terms are bounded nonnegative
  multiples of signs $(a/q)$ with reciprocal sums $\le O(\log H)$.
  Throughout, parentheses with denominator $q$ denote Legendre symbols.
  Fixed signs with $a=-1,2,-2$ satisfy this by (2.1) of v2.
* **Variable signs.** For a positive integer $d\le (X+2)^2$ consider
  all nonsquare arguments $a=cd$, $c\in\{\pm1,\pm2\}$. Remove square
  powers of 2 from any larger constant first. We use $R=L$ and
  dyadic $R=2^r\le L$, $r\ge0$. There is a common exceptional set
  $\mathcal E$ of $d$ outside which every such reciprocal sum is
  $\le O(\log H)$. For all $d$ the upper bound is
  $\log\log(16d)+O(1)$. Indeed apply (2.1) and Lemma 2.4 of v2 at
  $\sigma=1+1/\log Z_R$ for nonempty cutoffs. In that proof take
  $Y_0=(\log M)^{100}$ instead of $(\log M)^{16}$. The second moment
  is $\ll M^{0.9}+M\log Y_0/Y_0$, so at most
  $O(M/(\log M)^{90})$ exceptions per sufficiently large block
  $(M,2M]$ per choice have $L(\sigma,\chi_a)>100\log\log M+3$.
  The latter threshold is $O(H)$ in our range. Take the union over
  $O(H)$ choices. Bounded $d$ need no exceptions.

For use in summing the errors let $J(d)=1$ off $\mathcal E$ and
$J(d)=\log^{10}(16d)$ on it. In any single sieve below a loss
$J(d)$ suffices for all signs of argument $cd$ together, since the
sum of their coefficients is at most 3. With $\tau$ the divisor function,

$$
 \sum_{d\in\mathcal E}\frac{\tau(d)\log^{30}(16d)}d\preceq1. \tag{1}
$$

The portion $d\ge\exp(L/5)$ is $\preceq L^{-10}$. Indeed on each
dyadic block Cauchy–Schwarz and $\sum_{d\le 2M}\tau(d)^2\ll M\log^3(2M)$
give $\ll H^{1/2}(\log M)^{30+3/2-45}$ for large $M$. The divisor
estimate follows by $\tau^2\le\tau_4$ and summing three harmonic
factors, where $\tau_4$ counts ordered quadruples of product $d$.

In particular, for two fixed divisors $a,b\le X+2$, if at least one of
$a,b,ab$ is exceptional, the unrestricted sum of
$J(a)J(b)J(ab)/(ab)$ over such pairs is $\preceq L$. For exceptional
$ab$ use (1) directly. Otherwise use (1) on an exceptional factor
and $\sum_{b\le X+2}J(b)/b\preceq L$ on the other. When both factors
are at least $\exp(L/5)$ the same exceptional sum is $\preceq L^{-9}$.
We will remove these pairs **after** applying the first sieve, before
any second sieve.

## 2. A reciprocal estimate with two sets of signs

Consider $m,n\le X+2$ with $\gcd(m,n)\mid2$, $w(m),w(n)\le T$,
neither a square nor twice a square, and $m,n,mn\notin\mathcal E$.
For fixed $c,c'\in\{\pm1,\pm2\}$ require

$$
 (cn/q)=1\quad(q\mid m),\qquad (c'm/q)=1\quad(q\mid n)
 \qquad(q\ge5\text{ prime}).
$$

Then the sum of $1/(mn)$ over these pairs is $\preceq L$.
Moreover if both are in $[\exp(L/2-2R),\exp(L/2)]$ with $1\le R\le L/8$,
the sum is $\preceq R^2/L$.

For the first assertion order $m\le n$, exchanging the constants if
needed, and split $S\le\log n<2S$ at dyadic $S$ (bounded $n$ costs
$O(1)$). At fixed $m$ put
$D=\prod_{5\le q\le Z_S,\ q\mid m}q\le Z_S^T$.
The first signs allow at most $D\,2^{-w_S(m)}$ classes of $n$ modulo
$D$. In each progression in a full dyadic block meeting this range,
sieve $n$ with weight $(1+(c'm/q))/2$ at zero for $q\nmid D$ up to
$Z_S$. The length after division by $D$ is at least $\exp(S/5)$ for
large $S$, and bounded scales can be absorbed. This costs
$\preceq 2^{-w_S(m)} S^{-1/2}$ in reciprocal weight per block.
There are $O(S)$ blocks. The Euler product gives
$\sum_{m\le\exp(2S)}2^{-w_S(m)}/m\preceq S^{1/2}$, by subtracting
half the cutoff reciprocal sum from $\log(2S)+O(1)$. Thus each scale
costs $\preceq S$.

In the strip use the same proof at cutoff $Z_L$ on both variables.
Each is at least $\exp(L/4)$, so after dividing by $D$ the interval
bound still applies on full dyadic blocks. There are $O(R)$ blocks
for each. Each $n$ block costs $\preceq2^{-w(m)}L^{-1/2}$.
On each $m$ block the reciprocal sum of $2^{-w(m)}$ with $w(m)\le T$
is $\preceq L^{-1/2}$ by the interval sieve with weight $1/2$ at zero.
This proves the strip estimate.

## 3. Two ordinary witnesses

By Corollary 1.3 and Lemma 1.2 of v2 at least two distinct positions
have nontrivial $d_i=\operatorname{sf}(n_i(y+i))$, where $\operatorname{sf}$
is the squarefree part. Each divides $n_i$ and satisfies $(d_i/q)=1$
at odd primes of either other term. In this section we only use these
test conditions. Fix a witness $d_i$ and put $m=\min(d_i,n_i/d_i)$.
At $q\mid n_t$ for $t\ne i$ the required sign is $(c_{it}m/q)=1$,
where $c_{it}=1$ if $m=d_i$ and $c_{it}=i-t$ otherwise.
Call the witness ordinary if neither tested argument is a square.

For one ordinary witness with fixed $m$ and orientation, sieve
$n_i=m\ell$ on $\ell$ at $Z_L$. Away from $m$ the two other classes
each have weight $(1+(c_{it}m/q))/2$. This gives
$\preceq (X/m)L^{-1}J(m)$. Thus all ordinary witnesses with $m$ a
square, twice a square or exceptional cost $\preceq X/L$ by summation
and (1). Discard these starts. Call the remaining ordinary witnesses
regular.

Take two regular witnesses at $i,j$ with divisors $m,n$. They have
$\gcd(m,n)\mid2$ and $mn\le X+2$. Each has an odd prime of odd
valuation, so their product does too. On the progression
$m\mid n_i,\ n\mid n_j$ the step is between $mn/2$ and $mn$.
For $q\nmid mn$ the three local weights, in order $i,j,k$, are

$$
 (1+e)/2,\quad (1+f)/2,\quad (1+g)(1+h)/4,
$$

where $e=(c_{ji}n/q)$, $f=(c_{ij}m/q)$, $g=(c_{ik}m/q)$,
$h=(c_{jk}n/q)$. All five nonconstant signs including $gh$ have
nonsquare arguments. At primes dividing $mn$ the cross restrictions
of Section 2 are necessary.

* If $\log((X+2)/(mn))\ge L/8$, take the largest dyadic $R\le L/8$.
  The interval sieve gives $\preceq X L^{-7/4}J(mn)/(mn)$.
  Exceptional products cost $\preceq XL^{-7/4}$ by (1). Section 2
  gives $\preceq XL^{-3/4}$ for the rest.
* Otherwise group $R\le\log((X+2)/(mn))<2R$ dyadically, including
  gaps below 1 with $R=1$. Both divisors are in the strip of Section 2
  since each is $\le\exp(L/2)$. The interval in the progression
  variable has length at least $X/(mn)$, sufficient at $Z_R$ for large
  $R$. For bounded $R$ the trivial count is $\ll X/(mn)$.
  The cost per pair is $\preceq X R^{-7/4}J(mn)/(mn)$.
  Exceptional products are negligible by the tail in (1). The rest
  cost $\preceq X R^{-7/4}R^2/L\le XL^{-3/4}$ per scale up to powers of $H$.

The two bounds use the constant local sum $1/2+1/2+1/4=5/4$.
This strengthens the $0.56$ saving of Section 3 of SHARP_RANK for
two ordinary failures. In particular it verifies the upper-bound step
flagged for review in the v2 research log, using different scales.

## 4. Reduction to a split term

A nonordinary (special) witness must have $m=n_j/d_j$ at its position
$j$, with $(j-t)m$ a square for some other position $t$. Then $j-t$
is 1 or 2 and $y+j$ has squareclass $m$ since $n_j d_j=m d_j^2$.
The table lists the possibilities. The index $k$ bears the remaining
restriction $(\psi/q)=1$ for every odd $q\mid n_k$. The third index
$i$ is where we split $y+i$.

| $i$ | $j$ | $k$ | $y+j=cv^2$ | $y+i=g(v^2-1)$ | $\psi$ |
|---:|---:|---:|---|---|---:|
| 0 | 1 | 2 | $v^2$ | $v^2-1$ | $-1$ |
| 1 | 2 | 0 | $v^2$ | $v^2-1$ | $2$ |
| 0 | 2 | 1 | $2v^2$ | $2(v^2-1)$ | $2$ |

These signs also follow by reducing $cv^2$ at primes of $y+k$.
Two special witnesses at distinct positions restrict different terms,
costing $\preceq X/L$ by the interval sieve on $x$ with two half-density
restrictions. If a regular witness occurs at $k$, use the one-witness
count of Section 3 on $n_k=m\ell$ with the extra restriction on $n_k$.
The zero class of $\ell$ away from $m$ now has weight
$(1+(\psi/q))/2$. Also all odd primes of $m$ satisfy the restriction,
so $\sum 1/m\preceq L^{1/2}$ over allowed $m\le X+2$ by the Euler
product. This gives $\preceq XL^{-3/2}L^{1/2}=X/L$.

Thus after Section 3 and these exclusions, a match must have a special
witness at $j$, a regular one at $i$, and the identity class at $k$.
Only the regularity at $i$ and the table will be needed. We now use
the actual partner. Write

$$
 a=\operatorname{sf}(v-1)=\alpha A,\quad
 b=\operatorname{sf}(v+1)=\beta B,\quad
 n_i=ABC,
$$

where $\alpha,\beta\in\{1,2\}$ and $A,B$ are odd. Here $v\ge2$,
$\gcd(A,B)=1$ and both divide $n_i$ by equality of supports.
The integer $C$ may share primes with either. Its odd squareclass is
nontrivial: the odd part of $d_i$ equals the odd part of
$\operatorname{sf}(C)$ since $n_i(y+i)$ has squareclass
$g\alpha\beta C$. If $d_i=2$ then $m=\min(2,n_i/2)$ is 1 or 2,
already excluded. Thus $C$ is neither a square nor twice a square.

For primes $q\ge5$ we have the following necessary conditions.

* At $q\mid n_j$, $v=0\bmod q$, so $(-a/q)=(b/q)=1$.
* At $q\mid n_k$,
  $(\psi/q)=((i-k)gab/q)=1$, since $g(v^2-1)\equiv i-k$.
  Equivalently the second sign is $(g\alpha\beta C/q)$ since
  $ABC\equiv i-k$.
* At $q\mid n_i$ put $u=(-2a/q)$ and $z=(2b/q)$. At least one of
  $u,z$ is 1. In fact $v\equiv-1$ forces $u=1$, and $v\equiv1$
  forces $z=1$. In particular $q\mid A$ requires $z=1$ and
  $q\mid B$ requires $u=1$.

These last cross restrictions, and the two separate signs at $j$,
are the information missing from the basic two-failure count.

## 5. The split count when $A,B>1$

Fix the two smallest of $A,B,C$, breaking ties arbitrarily. Write
$F$ for their product. Then $F\le (X+2)^{2/3}$ and the remaining
factor ranges up to $(X+2)/F$. Sieve on that factor at $Z_L$.
Away from $F$ there are three distinct classes, corresponding to
$q\mid n_i,n_j,n_k$ respectively. All representable starts have at
most $T$ hits. We may enlarge the range to include all positive
remaining factors up to the bound. Fix the finitely many choices of
row and $\alpha,\beta$ throughout.

### 5.1. Fix $A,B$

For $q\nmid AB$ the three indicators are

$$
 \frac{3+u+z-uz}{4},\qquad
 \frac{(1+(-a/q))(1+(b/q))}{4},\qquad
 \frac{(1+(\psi/q))(1+((i-k)gab/q))}{4}.
$$

The first is the union condition. The **negative term cancels**:
$uz=(-ab/q)$ is exactly the product term in the second indicator.
Every remaining nonconstant term has a nonsquare argument by
coprimality and $A,B>1$. The sum of constants is $5/4$.
Hence the count at fixed $A,B$ is

$$
 \preceq \frac{X}{AB} L^{-7/4}J(A)J(B)J(AB).
$$

If any argument index is exceptional, Section 1 gives the desired
$\preceq XL^{-3/4}$ after summation. Otherwise use Section 2 on
$A,B$ with $c=2\beta$, $c'=-2\alpha$, by the last bullet of Section 4.
This also gives $\preceq XL^{-3/4}$.

### 5.2. Fix $U,C$ where $U=A$ or $B$

Write $V$ for the remaining one of $A,B$. Define
$(\eta,\theta)=(-2\alpha,2\beta)$ for $U=A$, and
$(\eta,\theta)=(2\beta,-2\alpha)$ for $U=B$. Thus at $q\mid V$
we need $(\eta U/q)=1$, and at $q\mid U$ we need $(\theta V/q)=1$.

First consider $q\nmid UC$. At the $i$ class $q\mid V$, the weight
is $(1+(\eta U/q))/2$. At the $j$ class substitute
$V\equiv(i-j)/(UC)$ in the two signs at $j$ from Section 4.
They have arguments, up to square factors,

$$
 \begin{cases}
 -\alpha U,\quad \beta(i-j)UC & (U=A),\\
 \beta U,\quad -\alpha(i-j)UC & (U=B).
 \end{cases}
$$

Their product has the squareclass of a signed power of 2 times $C$.
At the $k$ class use $\psi$ and $g\alpha\beta C$. If $UC$ is neither
a square nor twice a square, all nonconstant arguments are nonsquares.
The three constant weights are $1/2,1/4,1/4$. If $UC$ is a square
or twice a square, drop the $j$ condition involving $UC$. The sum of
constants is then $5/4$, and
$\sum_{UC=r^2,2r^2}J(U)J(C)J(UC)/(UC)\ll1$ by the divisor bound
$\tau(d)\ll_\epsilon d^\epsilon$ and convergence with any fixed log
power. This case costs $\preceq XL^{-7/4}$.

In the nonsquare case the initial count is
$\preceq X L^{-2}J(U)J(C)J(UC)/(UC)$.
Exceptional pairs therefore cost $\preceq X/L$. For the others
we keep additional conditions on $V$ at $5\le q\le Z_L$ dividing $UC$.

* At $q\mid U$ at most half the classes are allowed by $(\theta V/q)=1$.
  This includes $q\mid\gcd(U,C)$.
* At $q\mid C$, $q\nmid U$, write $s_q=(\eta U/q)$. If $s_q=-1$
  we need $(\theta V/q)=1$ by the union condition even if $q$ might
  divide $V$ (that possibility is then excluded). If $s_q=1$ allow
  every class. The permitted fraction is at most $(3+s_q)/4$.

The CRT combines these restrictions with modulus at most $Z_L^T$,
since $w(UC)\le T$. On each allowed progression the interval length
in the progression variable is at least $(X+2)^{1/3}/Z_L^T\ge\exp(L/5)$.
At primes away from $UC$ the change of variable preserves the three
weights. Consequently the initial nonexceptional bound gets multiplied by

$$
 2^{-w(U)}
 \prod_{\substack{5\le q\le Z_L\\q\mid C,\ q\nmid U}}\frac{3+s_q}{4}.
$$

At fixed $U$ the reciprocal sum over $C\le X+2$ with this product
weight is $\preceq L^{3/4}$: the log Euler product is bounded by

$$
 \log L+\frac14\sum_{\substack{5\le q\le Z_L\\ q\nmid U}}
 \frac{-1+s_q}{q}+O(1)\le \tfrac34\log L+O(\log H)
$$

by Section 1 and $U\notin\mathcal E$. This bound allows any overlaps
with $U$. The remaining sum of $2^{-w(U)}/U$ is $\preceq L^{1/2}$.
The result is $\preceq XL^{-2+3/4+1/2}=XL^{-3/4}$.

## 6. Trivial odd parts

If $A=1$ then $(-\alpha/q)=1$ on primes of $n_j$, a fixed nonsquare
condition. If $B=1,\ \beta=2$ the same holds with $(2/q)=1$.
Together with the fixed restriction at $k$ either costs $\preceq X/L$.

It remains that $b=1,\ A>1$. Now $n_i=AC$. Primes $q\ge5$ of $A$
must satisfy $(2/q)=1$, so $\sum 1/A\preceq L^{1/2}$ over allowed
$A$. At $j$ we require $(-\alpha A/q)=1$, and at $k$ both signs of
Section 4 still apply.

* For $A\le C$ fix $A$ and sieve $C$. Use no restriction on the $i$
  class, the one at $j$ and both at $k$ in the form involving $a,b$.
  The constants are $1,1/2,1/4$. Since $A$ is odd squarefree and
  $>1$, all remaining arguments are nonsquares. The cost is
  $\preceq XL^{-5/4}\sum J(A)/A\preceq XL^{-3/4}$ by (1) and the
  restriction on $A$.
* For $C<A$ fix $C$ and sieve $A$. At the $i$ class use $(2/q)=1$.
  At $j$ substitute $A\equiv(i-j)/C$, and at $k$ use the form
  involving $C$. By the nontrivial odd squareclass of $C$ the
  constants are $1/2,1/2,1/4$. The cost is
  $\preceq XL^{-7/4}\sum J(C)/C\preceq XL^{-3/4}$.

In each case the variable runs over an interval of length at least
$\sqrt{X+2}$ before the harmless endpoint rounding. This completes
the proposed bound.

## 7. Verification and scope

Run **python3 split_density.py** with assertions enabled to reproduce
[the controls](split_density.log). The [script](split_density.py) uses
identity starts as positive controls for the local split, including
primes that overlap $C$, checks 36 indicator expansions by exact
Fourier inversion on four signs, enumerates ordinary witness pairs
through 5,000, and checks the exponent arithmetic. Identity starts
do not test the nontriviality of the odd squareclass of $C$ in a
collision. None of the finite checks proves the analytic estimates.

### A finite test that uses only the start

List all basic witnesses $d>1$ at each position and label them by
Section 3. Retain starts with failures at two positions. If there are
two ordinary positions, two special positions, or an ordinary witness
at the restricted position $k$ of any special witness, leave the start
untouched. Otherwise for each applicable special row and ordinary
witness $d_i$ enumerate all coprime odd squarefree $A,B$ with
$AB\mid n_i$ and both choices for each of $\alpha,\beta$. Require
$d_i=\operatorname{sf}(g\alpha\beta C)$ and all three bullets of
Section 4, including at the odd prime 3 (the same reductions hold
there). Retain the start if some choice works. This relaxation need
not enforce every parity or support condition on $v$.

Every match passes. Conversely the count of **survivors** also satisfies
the proposed upper bound: Sections 3–4 already count the untouched
branches and all irregular ordinary witnesses. Sections 5–6 use only
the enumerated conditions for the remaining branch. Thus the improvement
can be expressed as a stronger necessary test on $x$ alone.

| Through $X=100000$ | Starts |
|---|---:|
| At least two basic failures | 28,149 |
| Of those, sent to the split test | 12,041 |
| Rejected by that test | 6,687 |
| Total left including untouched starts | 21,462 |

The basic count agrees with v2. Run **python3 audit_split.py** for
[a second implementation](audit_split.py) that enumerates pairs of
witnesses and reconstructs $b$ from $a$ and the required squareclass
of $ab$. Both programs give the same three counts. These are counts
of local conditions. The project already excludes this interval by
other methods.

Prepared with ChatGPT (Codex) for Luis Cebrian Fraile, building on
Mateo Cebrián Fraile's density theorem v2 and the joint project notes.
The earlier submission **5ytjnk** concerns v2 only. This proposed
strengthening has not been independently reviewed or submitted.
