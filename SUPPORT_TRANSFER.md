# One external modulus and support families of unbounded size

22 December 2026 · Erdős #850 · Computer-assisted result for review

For each of 16 examples, any one of the three positions can be
enlarged by **arbitrarily many distinct primes**, subject to residue
conditions below, while preserving uniqueness for the resulting ordered
supports. We also allow changes in the other two positions. This gives
48 families of support specifications. Existence for each specification
is neither needed nor asserted. The unrestricted problem is open.

The examples come from [Mateo's one-internal-prime note](https://github.com/mateocebrian2-afk/erdos-850-research/blob/55f6435310641296180c1fec8416ff3c2b5a1615/ONE_INTERNAL.md).
Its [seed calculation](https://github.com/mateocebrian2-afk/erdos-850-research/blob/55f6435310641296180c1fec8416ff3c2b5a1615/one_internal.py)
and [subsequent lifts](https://github.com/mateocebrian2-afk/erdos-850-research/blob/55f6435310641296180c1fec8416ff3c2b5a1615/EXPONENT_SYNC.md)
start with a specified parity vector for each example. We run the
projection over **all** parity vectors with one common external modulus,
then transfer the result to different prime sets. This is a finite route
for actual integer triples. It needs neither the sparsity assumption of
[PR 11](EXPONENT_WINDOWS.md) nor a height cutoff.

## 1. Concrete example

Let $Q$ be the product of the 48 primes on the first line of the
[log](support_transfer.log). There is **no** integer $y>20047111$ with

* $31\mid y$ and $y\bmod Q$ in the multiplicative subgroup generated
  by $7,31,92383$,
* every prime of $y+1$ in $\{2,1583\}$,
* every prime of $y+2$ in $\{3,523,4259\}$.

In particular the first condition permits individual prime factors
outside the subgroup provided their product with multiplicities lies
in it. The two other conditions permit missing primes.

Indeed the three displayed generating sets are the supports of
$x,x+1,x+2$ at $x=20047111$. Represent the residue of $y$ by a product
of generators (nonnegative powers suffice in a finite group). By
Section 2 the exponent vectors of all three products must agree modulo
60060 with those for one of $1,7,x$. Since $30\mid60060$, the actual
middle term must be congruent respectively to $2,8,x+1$ modulo 31.
Only the last is 1. Thus the two actual neighbors have their original
exponent parities. The one-sided Størmer lemma in Section 3 gives the
contradiction. The general checker uses 7 for the first alternative,
but 31 by itself works here.

## 2. Exact finite projection

Fix an anchor $x$ in the log and $S_i=P(x+i)$, where $P$ denotes the
set of prime divisors. Use $R=\{2,3,5,7,11,13\}$ and
$M=2\prod_{r\in R}r=60060$. Take the primes from 5 through 331 and
also 521, omitting divisors of any anchor triple and retaining only
$q$ with $2r\mid q-1$ for some $r\in R$. Their product is $Q$.

Consider nonnegative exponent vectors $e_i$ on $S_i$ whose three
products are consecutive modulo $Q$. Zero exponents are allowed.
**Their reductions modulo $M$ are exactly the valuation vectors of
the starts on the corresponding log line.** Across the 16 anchors
these are 44 classes, counted separately per anchor. Each anchor and
its listed smaller starts realize their classes by ordinary integer
triples. No implication of full exponent equality is intended.

To check the upper bound write $e_{ip}=b_{ip}+2w_{ip}$ with
$b_{ip}\in\{0,1\}$, and $F_i=\prod p^{b_{ip}}$. Try every bit pattern
(including both occurrences of 2 separately if present). For each
$q\mid Q$, a common start $z$ ranges from 1 through $q-3$ because all
three products are units. Each $(z+i)/F_i$ must be a square modulo $q$.
For each $r\in R$ with $2r\mid q-1$ we also have

$$
\left((z+i)/F_i\right)^{(q-1)/(2r)}
=\prod_{p\in S_i}(p^{(q-1)/r})^{w_{ip}\bmod r}\pmod q.
$$

Maintain a set of possible vectors $w_i\bmod r$ for each $(r,i)$.
Discard a row $z$ if any required set contains no vector giving its
value. For each set retain only vectors represented by a surviving
row at that prime. Repeat until stable. No actual solution is lost,
since its own row and vectors always support one another. Independence
between different sets could leave false positives. Here every survivor
has singleton sets, checked against an actual witness. CRT determines
$e_i\bmod M$. The search through starts 1 to 48 plus the anchor merely
supplies witnesses for these singletons.

## 3. Transferring to other prime supports

Fix a position $a$ and select the line for $a$ under $x$ in the log.
In order of the smaller starts $u$, it gives a tuple $(p,k,i)$ for
each such $u$. Put $m_p=(p-1)/\gcd(p-1,M)$. The certified facts are

$$
p\in S_k,\quad i\ne k,\quad i\ne a,\quad
(u+i)^{m_p}\not\equiv(i-k)^{m_p}\pmod p.
$$

Both residues are units. Write $L_j$ for $Q$ times the product of
the **distinct** marker primes $p$ with comparison index $i=j$.

**Transfer theorem.** Consider any exact finite ordered supports
$T_0,T_1,T_2$ with the following properties.

1. For each tuple $(p,k,i)$ keep $p\in T_k$.
2. For each $j$ and each $z\in T_j$ give a nonnegative integer column
   $(A_{j,bz})_{b\in S_j}$ satisfying
   $$z\equiv\prod_{b\in S_j} b^{A_{j,bz}}\pmod {L_j}.$$
3. At both $j\ne a$ the columns of $A_j$ are linearly independent
   modulo 2. At $a$ there is no rank requirement.

Then at most one positive start has these exact supports.

**Proof.** For such a start $y$ let $f_j$ be the valuation vector of
$y+j$ on $T_j$. The products on the old bases with exponents $A_j f_j$
are congruent to $y+j$ modulo $L_j$. Thus Section 2 applies modulo $Q$.
If its class is $u<x$, use the corresponding tuple. At index $i$ we
have $A_i f_i\equiv(v_b(u+i))_{b\in S_i}\bmod M$. Every old base at
$i$ is a unit at $p$ since $p$ is odd and $0<|i-k|\le2$. Raising the
product comparison modulo $p$ to $m_p$ eliminates exponent differences
because $p-1\mid M m_p$. It gives

$$
(u+i)^{m_p}\equiv(y+i)^{m_p}\equiv(i-k)^{m_p}\pmod p,
$$

a contradiction. Hence only the anchor class remains. At $j\ne a$
injectivity modulo 2 makes the parity vector of $f_j$ unique. Two
actual starts would therefore have equal squarefree parts of the
product of these two positions and equal prime supports there. This
contradicts the following classical consequence.

**One-sided Størmer lemma.** For two positive starts $x'<y'$ and a
fixed pair of positions, the product at $y'$ cannot have the same
squarefree part and a subset of the primes of the product at $x'$.
Indeed an adjacent product $v(v+1)$ becomes $(2v+1)^2-1$ after
multiplication by 4, while $v(v+2)=(v+1)^2-1$. This preserves the
two hypotheses, yielding $n^2-1$ at the larger start and $m^2-1$
at the smaller with $2\le m<n$. In $n^2-1$ retain exponent 1 at
each prime of odd valuation and 2 at each prime of positive even
valuation, forming $D$. Then $n^2-1=Dw^2$ with every prime of $w$
dividing $D$, and $m^2-1=Dv^2$ by the hypotheses. Here $D$ is
nonsquare. By [Størmer's theorem, Klazar Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf)
the larger solution is fundamental, impossible. See the project's
[earlier proof](PAIRWISE_SUPPORT_RANK.md).

**Size of the families.** Retain all original primes with identity
columns. At position $a$, adjoin arbitrarily many new primes congruent
to 1 modulo $Q$ with zero columns. Here $L_a=Q$. More generally any
prime in the generated subgroup works. Infinitely many choices follow
from Dirichlet's theorem. At either other position one can replace a
non-marker prime by a fresh prime in the same class modulo $L_j$ if
it is a unit there. These are infinite families of input supports,
not a claim that infinitely many such supports are attained by triples.

## 4. Verification

Run from the root with Python 3.8+ and assertions enabled.

~~~sh
python3 support_transfer.py > reproduced.log
diff -u support_transfer.log reproduced.log
python3 audit_transfer.py
~~~

The first program uses bit sets and precomputed character values.
The second reads the log, checks the modulus factors, uses explicit
tuples and direct products, traverses constraints in reverse order,
and checks the markers by taking a ratio. Both implement the same
mathematical proof. They check 3,840 parity patterns, 44 classes and
84 marker comparisons. Neither a general solution nor a new contiguous
search bound follows. Prepared with ChatGPT at the request of Luis
Cebrian Fraile. External review and assessment of priority are pending.
