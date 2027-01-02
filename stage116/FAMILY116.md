# Exclusion by a character chosen from the opposite endpoint

Write $D=|u-v|$, $E=2u+v$, $P=uvDE$, $u,v>0$ coprime.
A step means the reduced fraction $u/v=(y-x)/(x(x+1)(x+2))$ of a putative match.

## The Lean result

Use [OmitFamily116](OmitFamily116.lean), [SignFamily116](SignFamily116.lean) and [JointFamily116](JointFamily116.lean).
A modulus $s>2$ **agrees** with a prime $q$ when
$q\equiv\epsilon\pmod 3$ and $q^{\lfloor s/2\rfloor}\equiv\epsilon\pmod s$ for the same $\epsilon\in\{1,-1\}$.
For an odd prime $s$ the second sign is the Legendre symbol by Euler's criterion.

Suppose $3\nmid 2u$ and both conditions below hold.

1. Some divisor $s>2$ of $u$ agrees with every prime of $vD$.
2. For every prime $l\mid E$, some divisor $s_l>2$ of $u$ agrees with every prime of $v$ and every prime of $E$ other than $l$.

Then **every Stage 114 layer modulo a positive multiple of $3P$ fails**, so the step is impossible.
The second choice can vary with $l$. The proofs are `layerFamily116` and `jointFamily116`.

Indeed choose positive representatives of the three targets by the exact screen equivalence.
Multiplying each by the gcd of the polynomial $Z_i$ with $v$ gives $N_i\equiv Z_i\bmod M$,
hence $N_i\equiv v\bmod u$. All prime factors of $N_1$ divide $vD$.
At either endpoint choose a prime $l$ of the **opposite** target gcd.
Then $l\mid E$ and the disjoint gcds imply that the representative here cannot contain $l$, since $l\mid M$.
The only extra prime factors in $N_i$ can come from $v$.

Apply the indicated divisor to each row. Agreement is multiplicative and $1,-1$ are distinct modulo each chosen divisor, so $N_i\equiv v\bmod3$ for all three rows.
This contradicts $Z_0+Z_2-2Z_1=2u$.
The more general `omitFamily116` and `excludeFamily116` accept any modulus $m$ and any proof that congruence to $v$ modulo $u$ transfers to $m$ on the given supports.

### A concrete two-parameter system

[ProgressFamily116](ProgressFamily116.lean) proves the implication below for all nonnegative integers $a,b$.
Take

$$
\begin{aligned}
r&=25253+135720(a+2b),& d&=12541+135720b,\\
v&=1039021+8459880a+11129040b,& u&=1841645+8459880a+19815120b.
\end{aligned}
$$

Whenever $r,d,v$ are prime, $(u,v)=1$, $D=64d$, $E=11\cdot17\cdot r$, $3\nmid P$ and the step is impossible.
For instance $a=b=0$ gives $1841645/1039021$, verified by `exampleFamily116`.
The divisors $5,13,29$ of $u$ each disagree with exactly one endpoint prime, respectively $11,17,r$.
The center passes the necessary binary square test of Stage 112 since $d\equiv u\pmod8$.
No assertion is made about passing every internal layer.

## Infinitude argument outside Lean

For the displayed system, all three prime forms have pairwise nonparallel linear parts. They are locally admissible.
For primes dividing $135720=72\cdot1885$ use the constant terms for $r,d$.
For $v$ the two coefficients are divisible by every prime of $135720$ and its constant term is a unit.
At any other prime $q$ the three zero loci together have at most $3q<q^2$ points.
The complexity-one case of Green and Tao, [Linear equations in primes](https://arxiv.org/abs/math/0606088),
applies on the boxes $N\le a,b\le2N$ and gives infinitely many such steps.
Here each of the other two forms can be placed in its own class in the definition of complexity.

### Arbitrarily many prime factors in all three supports

More generally, prescribe any $n\ge2$, $j\ge2$, $k\ge1$.
There are infinitely many excluded reduced steps with
$\omega(E)=n$, $\omega(D)=j$, $\omega(v)=k$, with $3\nmid P$ and $\nu_2(D)=6$.
Here $\omega$ counts distinct prime factors. The existence argument uses Dirichlet's theorem, CRT and the same complexity-one theorem.

Choose $n$ distinct primes $s_i\equiv5\pmod8$, set $S=\prod s_i$, $L=72S$, and write $\chi_i$ for the corresponding Legendre symbols.
By CRT and Dirichlet choose distinct odd primes $P_h$ for $1\le h<n$, each $-1\bmod 3$, with $\chi_i(P_h)=+1$ precisely when $i=h$ and $-1$ otherwise.
Let $B=\prod_{h<n}P_h$.
Choose coprime squarefree $F,H$ with respectively $j-2,k-1$ prime factors, all $1\bmod L$ and disjoint from $B$. Empty products are 1.

Set $W=LH^2$. Choose a unit $r_0\bmod W$ with $r_0\equiv-1\bmod3$ and the last sign pattern
$\chi_i(r_0)=+1$ precisely when $i=n$. Put $E_0=Br_0$.
Choose $d_0\bmod W$ by

$$
3d_0\equiv E_0\pmod8,\qquad d_0\equiv 2E_0\pmod9,\qquad
64d_0\equiv-E_0\pmod S,\qquad 128Fd_0\equiv E_0-3H\pmod{H^2}.
$$

For two integer variables $a,b$ use the forms

$$
r=r_0+Wa,\qquad d=d_0+Wb,\qquad t=\frac{Br-128Fd}{3H}.
$$

They have integral coefficients and pairwise nonparallel linear parts.
All are units at primes of $W$. Indeed $r,d$ are units by construction. For $v=Ht$ one has
$v\equiv E/3\pmod8$, $v\equiv-E\pmod3$, $v\equiv E\pmod S$ with $E=Br$, and $t\equiv1\pmod H$.
At any other prime $q\ge5$ each form has nonzero linear part modulo $q$ since $B,F$ are coprime.
Thus again at most $3q<q^2$ points are excluded.
Take dilates of a fixed positive rectangle where the three linear parts are positive and pairwise different, possible by taking $a/b$ large and avoiding finitely many slopes.
The prime forms theorem supplies infinitely many triples of distinct primes $r,d,t$ larger than all the fixed factors.

Now $D=64Fd$, $u=v+D$, $2u+v=E$, $(u,v)=1$, $3\nmid P$, and $S\mid u$.
Also $u\equiv Fd\pmod 8$.
For every $i$, $\chi_i(2)=-1$ and $\chi_i(-1)=1$.
Since $v\equiv E$ and $64d\equiv-E$ modulo $S$, both $\chi_i(t)$ and $\chi_i(d)$ equal $\chi_i(E)=(-1)^{n-1}$.
This agrees with their common sign $-E\bmod3$.
The primes of $F,H$ all have positive signs.
Hence every $s_i$ works for the center and each $s_i$ works for the endpoints after omitting the corresponding $P_i$, where $P_n=r$.
The Lean criterion above therefore excludes all these steps.

