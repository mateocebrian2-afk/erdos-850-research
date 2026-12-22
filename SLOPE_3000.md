# Rational multiplier bound through 3000 for Erdős #850

Mateo Cebrián Fraile · 22 December 2026 · Computer-assisted partial theorem

Suppose $1\le x<y$ and $X_i=x+i$ and $Y_i=y+i$ have equal prime supports for each $i=0,1,2$. Write

$$
\frac{y-x}{X_0X_1X_2}=\frac ab,\qquad \gcd(a,b)=1,\qquad F=b+2a.
$$

**Then $F>3000$.** This strengthens the [earlier bound of 1000](RATIONAL_SLOPE.md). Both starts and all exponents are unrestricted. The conclusion is a lower bound on a parameter, leaving arbitrarily large parameters untreated.

## Reduction and enumeration

We use sections 1–2 of [the earlier proof](RATIONAL_SLOPE.md), including the Størmer argument there. In brief, reduce $Y_i/X_i=u_i/d_i$, put $S_i=\{p:p\mid u_i\}$, and write $t=b/(d_0d_1d_2)$. Then $t=1$ or $2$. Distribute each prime power exactly dividing $b/t$ to one denominator. If $t=2$ then $d_1$ is odd. The nonempty $S_i$ are disjoint, with $S_0,S_2$ drawn from the primes of $F$, and $S_1$ from those of $|b-a|$. The case $a=b=1$ fails at the endpoints. Exclude 2 from the endpoints when $t=1$. Impose $\gcd(d_i,u_i)=1$.

The original C++ sieve applies the single-position tests, the square-pair exclusion and the joint tests with exponents modulo 2. The [patch](slope3000.patch) enlarges the arrays and loops and splits the denominators into seven disjoint progressions. Only the bound and the partition change. In particular powers of 2 tested as factors of $a$ are at most 1024, still within the direct small-modulus routine. Larger prime powers tested by the order routine are odd. All their moduli are at most $3000^2$.

| Stage | Count |
|---|---:|
| Reduced fractions | 1,368,093 |
| Fractions with assignments | 1,056,124 |
| Assignments | 138,233,970 |
| After single-position tests | 3,032,292 |
| After square-pair exclusion | 118,764 |
| After joint parity tests | 860 |
| After [reciprocity, section 3](RECIPROCITY.md) | 560 |
| After exponents modulo 6 | 6 |
| After exponents modulo 4 | 4 |
| After exponents modulo 10 | 0 |

The reciprocity test applies when 2 belongs to an endpoint support and $4\mid b$. There are 212 violations of $8\mid b$ and another 88 violations of the odd-part condition. As a control, dropping this test and processing these 300 rows separately also eliminates them, 298 modulo 6 and two more modulo 10.

## Finishing the rows

For each $m=6,4,10$ start afresh. Represent the exponent vector on $S_i$ modulo $m$ by $z_i=\prod_{p\in S_i}p^{e_p}$ with $0\le e_p<m$. At any unit modulus $Q$ for these primes, $u_i$ must lie in the coset $z_i\langle p^m:p\in S_i\rangle$. For odd prime powers the unit group is cyclic. Find the subgroup order by dividing the group order by prime factors whenever the resulting power still kills all generators. For powers of 2 enumerate the subgroup. Enforce the single-position congruences from the earlier proof for these same exponent vectors.

Then for each odd prime $q<400$ not dividing $ab$, search for a common $x\bmod q$ satisfying

$$
b u_i=d_i\big(b+a(x+j)(x+k)\big)\pmod q,
\qquad \{i,j,k\}=\{0,1,2\}.
$$

If $q\in S_i$ require $x+i=0$ and $u_i=0$ modulo $q$, even when the representative exponent is zero. Otherwise enumerate the indicated coset. Each possible $x$ gives a Cartesian product of three sets of vectors, stored as three bit masks. Take the union over $x$ and intersect with the previous union by pairwise intersections of products. This retains the same exponent classes at all primes. Every genuine assignment survives every such test. A single empty intersection suffices to reject it.

Of the 554 rows eliminated for $m=6$, 176 fail already at a single position. All joint exclusions in the main calculation occur by prime 43. The final four rows are the two reflected pairs with $(a,b)=(503,1944),(929,16)$, eliminated at 41 and 31 respectively. The [log](slope3000.log) records the denominators, numerator radicals and rejection reason for each row.

## Independent counts and reproduction

The Python [checker](slope3000.py) counts raw assignments directly. For $n$ odd endpoint primes put $C(n)=3^n-2\cdot2^n+1$ by inclusion-exclusion. With $h=v_2(b)$ the number of endpoint choices including the placement of the denominator's 2-part is $C(n)$ for $h=0$. Otherwise it is

$$
(3+c)C(n)+C(n+1)-C(n),\qquad c=1\ (h=1),\quad c=2\ (h>1).
$$

Indeed $t=1$ gives three possible positions for the 2-part. For $t=2$ without 2 in the endpoint supports there are $c$ options. With 2 in an endpoint support there is only one possible placement, since any remaining 2-part must go to the opposite endpoint. Multiply by the number of nonempty middle subsets. Only 3 can be shared between the two prime pools, so subtract the choices using it twice. Each odd prime power of $b$ has three placements. The counts agree with the first three lines of the table. Python also rechecks that each of the 860 rows passes the old tests. The full initial sieve beyond 1000 uses one C++ implementation, run twice.

From the repository root with Python 3.10+, GNU patch, Bash and g++, keep assertions enabled.

~~~bash
set -e
patch --silent -o - audit_slope.cpp < slope3000.patch > run3000.cpp
g++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all run3000.cpp -o run3000
for j in {1..7}; do ./run3000 3000 "$j" 7 > "block-$j" & done
wait
python3 slope3000.py block-{1..7} > check3000.tmp
diff -u slope3000.log check3000.tmp
~~~

For a quick replay of the final stage use the following commands. This trusts the stored list of 860 inputs for completeness.

~~~bash
python3 slope3000.py > replay.tmp
diff -u slope3000.log replay.tmp
python3 reciprocity.py | diff -u reciprocity.log -
~~~

Developed with OpenAI ChatGPT (GPT-6, Codex). Independent mathematical review is pending.
