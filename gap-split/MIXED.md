# Three mixed square classes and the alternative of a square ratio

Use the notation of [the main note](README.md). For $h=-1,0,1$ put
$$
e_h=\operatorname{sf}(X_hY_h),\qquad
D_{ij}^*=\operatorname{sf}(e_i e_j).
$$
The equality $e_h=1$ means exactly that the two corresponding entries have the same square class. The three $e_h$ are pairwise distinct. Indeed $e_i=e_j$ gives the same Pell field at the two centers for that pair, impossible by [the support argument](LOWER.md#1-a-fixed-pair-field-determines-at-most-one-center). In particular $D_{ij}^*>1$ always, and at most one ratio is a rational square.

## 1. Uniform bounds

With arbitrary heights and indices the following are necessary.

| Hypothesis | Median of $D_{ij}^*$ at least | Maximum at least |
|---|---:|---:|
| Matching | 19 | 62 |
| Matching and all $e_h>1$ | 62 | 1,271 |

These are lower bounds from local tests. We make no assertion that the boundary values can be realized.

**Short enumeration.** Write $a=e_{-1},b=e_0,c=e_1$. They are squarefree, $\gcd(a,b)=\gcd(b,c)=1$ and $\gcd(a,c)\le2$, since supports agree and no odd prime occurs at two shifts. The three values are
$$
ab,\quad bc,\quad ac/\gcd(a,c)^2.
$$
To test median $\le A$ or maximum $\le B$, at least two edges of the triangle have value at most $L=\max(A,B)$. Each vertex occurs on such an edge. Since $e_i$ divides $\gcd(e_i,e_j)D_{ij}^*$, all three are at most $2L$. Generate $a<c$ and explicitly test both orientations. Then $ab<bc$, so $ab\le L$ is necessary as well.

**Odd primes.** If an odd prime $p$ occurs at shift $i$, then at $j\ne i$ the two entries are both $j-i$ modulo $p$. Hence $(e_j/p)=1$. This applies in particular to every odd prime divisor of $e_i$. For each of $p=3,5,7,11,13,17$ we also test the case where at least two of the three symbols differ from $+1$. Then $p$ cannot occur at any shift. The center residues must both lie in $2,\ldots,p-2$. Enumerate the symbol triples of $(r+j)(s+j)$ for all such $r,s$.

**Reciprocity and the prime 2.** Record a center's parity and, for each entry, the pair
$$
(v,t)=(\nu_2(C+j)\bmod 2,\ \operatorname{odd}(C+j)\bmod8),
$$
where $\operatorname{odd}$ removes all powers of 2. Centers $3,\ldots,257$ cover every possible record. If the largest valuation is at most 3 the record depends only on the center modulo 64. If it is at least 4, replace the unique entry with that valuation by $2^d t$ with $d=4$ or $5$ of the same parity and $t\in\{1,3,5,7\}$. This preserves the neighboring odd parts modulo 8, including for a neighbor at distance two of valuation one.

At either center and for $i\ne j$, set $e_i=2^\alpha E$ with $E$ odd. Every prime of $T=\operatorname{odd}(C+j)$ sees $e_i$ as a nonzero square, so the Jacobi symbol $(e_i/T)$ is one. Also $C+j\equiv j-i\pmod E$. Quadratic reciprocity gives
$$
1=(2/t)^\alpha
(-1)^{((E-1)/2)((t-1)/2)}
(-1/E)^{[j<i]}(2/E)^{[|j-i|=2]+v}.
$$
Use the convention that a symbol with denominator 1 equals one. This formula needs only the record and $e_i$. Finally the two center parities coincide and the entry records multiply to the records of $e_j$, adding the exponent bits modulo two and multiplying odd residues modulo eight. Every odd residue is its own inverse modulo eight. The [finite check](mixed.py) finds zero survivors in each forbidden range, as recorded in [the log](mixed.log).

## 2. Rank in the fundamental case

Assume in addition that all six Pell indices are one and that none of the six pair fields has a unit of norm $-1$. Then the rank of the six entry classes in $\mathbb Q_{>0}^{\times}/(\mathbb Q_{>0}^{\times})^2$ is exactly
$$
3+\#\{h:e_h>1\}\ \in\{5,6\}.
$$
Indeed, no entry is a square. In an adjacent pair $l,l+1$, a square entry would make $\sqrt l+\sqrt{l+1}$ a unit of norm $\pm1$ in the pair field whose square is $\theta$. Norm $-1$ is excluded, and norm one would give a smaller totally positive unit. Likewise an endpoint cannot be twice a square, by using $\sqrt{l/2}+\sqrt{(l+2)/2}$ for the two endpoints.

At shift $h$ the two nonzero classes span a space of dimension one if $e_h=1$ and two otherwise. The middle support is disjoint from both endpoint supports. The two endpoint spans could intersect nontrivially only in the class of 2. Neither individual endpoint entry has class 2, so such an intersection requires $e_{-1}=e_1=2$, already excluded. Thus the sum is direct. In particular failure of either stronger bound in §1 forces rank five under these extra hypotheses.

## 3. Splitting the common divisors when a ratio is square

The following estimates do **not** require the hypotheses of §2. Choose consecutive shifts $i<j$ and let $k$ be the remaining endpoint. Define
$$
\Delta=M-N,\quad g_h=\gcd(X_h,Y_h),\quad F_h=Y_h/\gcd(Y_h,X_h^2),
\quad c_h=g_h/\gcd(g_h,Y_h/g_h),\quad Z=F_iF_j .
$$
We have $c_hY_h=F_hg_h^2$ by canceling the gcd and using coprimality of $X_h/g_h,Y_h/g_h$. Since $g_i,g_j$ are coprime divisors of $\Delta$, put $d=\Delta/(g_i g_j)\in\mathbb N$. Then
$$
R=\frac{\Delta^2}{Y_iY_j}=\frac{d^2c_i c_j}{Z}\in(0,1).
$$
The square root of $R$ is irrational because $Y_iY_j$ is nonsquare.

When $e_l=1$, write $X_l=g_l a^2$, $Y_l=g_l b^2$ with $b>a\ge1$ coprime, since the reduced quotient is a square. For any other shift $h$ put
$$
B_{h,\pm}=\gcd(g_h,b\pm a).
$$
These two divisors have gcd at most 2. Along any sequence with $\log Z=o(\log M)$ we obtain the following alternative.

* If the square ratio occurs at $l=i$ or $j$, the other member $h$ of that consecutive pair satisfies $B_{h,+},B_{h,-}=M^{1/4+o(1)}$.
* If the square ratio occurs at $l=k$, **each** $h=i,j$ satisfies $B_{h,+},B_{h,-}\ge M^{1/8-o(1)}$.

Thus in the first case at least one of $g_i,g_j$ and in the second case both have two large divisors coprime apart from a possible factor 2. A prime power cannot have these divisors.

**First case.** We have $(b-a)(b+a)=d g_h$, hence $B_{h,\pm}\ge(b\pm a)/d$. In the stated regime, $d^2c_i c_j<Z$ and $F_iF_j=Z$ give $d,c_i,c_j,F_i,F_j=M^{o(1)}$. Thus $g_i,g_j=M^{1/2+o(1)}$ and $\Delta=M^{1+o(1)}$. Now $b^2=Y_l/g_l$ and $b-a=\Delta/(g_l(b+a))$ give the claimed sizes.

**Second case.** We prove an explicit estimate valid at all heights. Fix $h=i$ or $j$, with $h'$ the other member. For either sign put $m=Y_k$, $n=X_k$ and
$$
L=\frac{g_h}{\gcd(g_h,b\pm a)},\qquad
z=\frac{(\sqrt m\pm\sqrt n)^2}{Y_h}
=\frac{g_k c_h}{F_h}\left(\frac{b\pm a}{g_h}\right)^2,\qquad
\frac Rz=\frac{(\sqrt m\mp\sqrt n)^2}{Y_{h'}}.
$$
The sum of the two squared numerators is $4m-2\Delta$. Replacing both denominators by $m$ changes $z+R/z$ by at most $8/(M-1)$ because the shifts differ by at most two. Also $|2\sqrt R-2\Delta/m|\le4/(M-1)$ since $\Delta<m$ and the geometric mean of $Y_i,Y_j$ differs from $m$ by at most two. Thus
$$
|z+R/z-4+2\sqrt R|\le 12/(M-1).
$$
Since $M\ge4$, $0<z\le z+R/z\le4(M+1)/(M-1)<7$, giving $|z+R/z-4-2\sqrt R|\le6$. It follows that
$$
0< |(z^2-4z+R)^2-4Rz^2|\le\frac{3528}{M-1}.
$$
The strict inequality holds since $z,R$ are rational and $\sqrt R$ is irrational. In the expanded polynomial $z^4-8z^3+(16-2R)z^2-8Rz+R^2$, the denominator divides $F_h^4F_{h'}^2L^8$. Consequently
$$
M-1\le 3528\,F_h^4F_{h'}^2 L^8.
$$
Finally $g_h\mid g_k(b-a)(b+a)$ and $\gcd(g_h,g_k)\le2$, so $L\mid2(b\mp a)$ and $L\le2 B_{h,\mp}$. This proves for both signs
$$
\boxed{B_{h,\pm}\ge \frac12\left(\frac{M-1}{3528\,F_h^4F_{h'}^2}\right)^{1/8}}.
$$

These are necessary conditions. The estimates leave open simultaneous large divisors of opposite signs, as well as the case of three nonsquare ratios.
