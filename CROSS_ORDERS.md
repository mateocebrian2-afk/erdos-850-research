# Higher orders at two positions and a strict bound of 19/3

25 December 2026 · Erdős #850 · Computer-assisted proof submitted for review

For positive starts $x<y$ set $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Assume matching prime supports at corresponding positions. Suppose two distinct positions have ratios
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\qquad w=\nu_q(X_i)
$$
with $p,q$ prime and $a,b>0$. Then $v,w\ge1$. The bases are distinct, since a common base would require two even endpoints with both upper entries divisible by four.

**Proposed theorem.** With both bases variable,
$$
 \boxed{\Lambda=\max(a/v,b/w)>19/3.}
$$
In particular at one of these positions the upper valuation at the changing prime exceeds $22/3$ times its lower valuation. The proof uses the third support in the consecutive-ratio case. It does not require the third ratio to be integral.

The [previous argument](REMAINDER_BOUNDS.md) used a fourth power at each opposite position. Here we impose higher orders on a whole polynomial at both positions, and use two such polynomials at a time. Divisibility and size force both evaluations to vanish. An exact resultant excludes a common zero. This proof includes its own small cases and does not invoke earlier exclusions or an abc estimate.

## 1. Coordinates and the exceptional gap

Order the indices so $j>i$, and put $d=j-i\in\{1,2\}$. Then $U>R$ since the upper triple is a positive translate of the lower one. Put
$$
 h=U-R,\qquad z=\frac{2X_j}{d}-1,\qquad P=zh.
$$
Here $h,z$ are positive integers and $z\ge2$. The placement identities are
$$
 h X_i=d(R-1),\qquad h X_j=d(U-1).
$$
Hence $R=1+(z-1)h/2$, $U=1+(z+1)h/2$ and $P=R+U-2$. In particular $U<3R$, $R,U\le P$, $R>P/4$, $U>P/2$ and $RU>P^2/8$.

**If $h=1$**, then $X_i=d(R-1)$ and $X_j=dR$. Since $q\mid X_i$ and $q\mid R+1$, we have $q\mid2d$, so $U=2^b=:T\ge4$. The two lower entries are $d(T-2),d(T-1)$, with corresponding upper entries $dT(T-2),d(T-1)^2$.

* If $d=1$ and the remaining entry comes last, its two values are $T$ and $T^2-2T+2$. The latter exceeds 2 and is 2 modulo 4.
* If $d=1$ and it comes first, its two values are $T-3$ and $T(T-2)-1$. The second is 2 modulo the first. The first is odd and the second exceeds 1.
* If $d=2$, the middle values are $2T-3$ and $2T(T-2)+1$. Twice the latter is $-1$ modulo the former.

Each contradicts support matching. Thus $h\ge2$. This step matters even for very large powers of two.

## 2. A divisibility test of arbitrary order

Assume $\Lambda\le L/3$, for an integer $L$ chosen below. Write $\epsilon=0$ for two odd bases and $\epsilon=1$ if one base is 2. For an integer polynomial $F(Z,H)$ require all monomials to have the same total degree modulo two, so $F(-Z,-H)=\pm F(Z,H)$. Let $m=\deg_H F$. Define
$$
 B_F(A,S)=(1-A)^m F\left(2A-1,\frac{1-S}{1-A}\right)\in\mathbb Z[A,S].
$$
We say it has order at least $N$ here if every nonzero term $A^r S^s$ in $B_F$ satisfies
$$
 3r+Ls\ge N. \tag{1}
$$

**Claim.** Either $F(z,h)=0$ or
$$
 |F(z,h)|\ge 2^{-\epsilon N/3}(RU)^{N/L}. \tag{2}
$$

**Proof.** Substitute $A=X_j/d$, $S=R$. Then $1-A=-X_i/d$ and $(1-R)/(1-A)=h$. If $p$ is odd, $\nu_p(A)=v$ and $1-A$ is a unit at $p$. Each term in (1) has valuation at least $rv+sa\ge aN/L$, because $v\ge3a/L$. This applies to the sum and to $F(z,h)$.

If $p=2$, we need only $\nu_2(F(z,h))\ge aN/L-N/3$. When $v=1$ the right side is nonpositive. Otherwise $\nu_2(A)\ge v-1\ge1$, so $1-A$ is a unit. For $r\le N/3$ the loss from $rv+sa$ is at most $r\le N/3$. For $r>N/3$ use $r(v-1)\ge (N/3)(v-1)\ge aN/L-N/3$.

At the other position take $A=-X_i/d$, $S=U$. The arguments become $(-z,-h)$, giving the same valuation bounds at $q$ by parity. Multiplying the two prime contributions for the nonzero integer proves (2). This also explains why the loss at 2 occurs at most once.

**Construction.** For a chosen set of monomials of one parity, give their coefficients unknown integer values. Expand
$$
 Z^iH^j\longmapsto (2A-1)^i(1-A)^{m-j}(1-S)^j.
$$
Set all coefficients with $3r+Ls<N$ to zero. This is a linear system over the rationals. A null vector with denominators cleared gives a candidate. For example $F=3-H^2+2ZH$ gives
$$
 B_F(A,S)=-A^2+(4-6A+4A^2)S-S^2.
$$
We used monomials ordered by the size exponent in Section 3, varied the parity and required two successful candidates on each interval. The [certificate](cross_orders.json) supplies the integer coefficients themselves, so the search for null vectors need not be trusted or rerun.

## 3. Size and simultaneous nonvanishing

Suppose $P\ge2^B$ in a row of the following table. The first three rows allow smaller $L$ to reduce the finite search.

| Bases | $L$ | Assumed upper bound | $B$ | Intervals |
| --- | ---: | ---: | ---: | ---: |
| Odd | 9 | 3 | 36 | 2 |
| Odd | 15 | 5 | 60 | 4 |
| Odd | 18 | 6 | 132 | 9 |
| Odd | 19 | $19/3$ | 360 | 9 |
| One even | 19 | $19/3$ | 480 | 8 |

Write $t=\log z/\log P$, so $h=P^{1-t}$. We have $z\ge X_j/2\ge R^{3/L}/2$. Also $h-1=U-1-R$ and $d(U-1)=hX_j$, so $h-1$ is divisible by $p^{\min(a,v)}$ for odd $p$, with a loss of at most one power of 2 otherwise. Since $h-1>0$, we have $h\ge R^{3/L}/2$. Consequently
$$
 \min(t,1-t)\ge 3/L-(1+6/L)/B\ge1/10.
$$

For $F=\sum c_{ij} Z^i H^j$ set $e_{ij}(t)=it+j(1-t)-2N/L$. At each endpoint of an interval, the [checker](check_cross.py) verifies $e_{ij}(t)<0$ for every term and
$$
 \sum |c_{ij}|\,2^{B e_{ij}(t)+3N/L+\epsilon N/3}<1. \tag{3}
$$
The exponents are affine and the sum is convex in $t$, so the inequalities hold throughout the closed interval. Since $P\ge2^B$ and $RU>P^2/8$, the triangle inequality and (3) give
$$
 |F(z,h)|<2^{-\epsilon N/3}(P^2/8)^{N/L}<2^{-\epsilon N/3}(RU)^{N/L}.
$$
Thus $F(z,h)=0$ by (2).

Each interval has **two** such polynomials. The checker computes their resultant in $H$ over $\mathbb Z[Z]$, verifies it is nonzero and rules out any integer root $Z\ge2$. A common zero at $(z,h)$ would force the resultant to vanish at $z$, including if leading coefficients specialize to zero. This is the contradiction.

**Certificate details.** Each case is $[L,B,\epsilon,\text{rows}]$. A row $[l,r,[N_1,k_1],[N_2,k_2]]$ covers $[l/10000,r/10000]$ and references two zero-based polynomial indices with their required orders. A term $[i,j,c]$ means $cZ^iH^j$. The checker verifies parity, (1), coverage, (3) and all resultants. It rounds each exponent up to a multiple of $1/64$ and bounds the fractional power of two from above by integer square roots and a final exact power check. It strips factors of $Z,Z-1,Z+1$ from the resultants. It then seeks a prime modulo which the remaining polynomial has no root, or checks its rational roots by exact factorization. The [log](check_cross.log) covers 52 polynomials and 30 distinct ordered pairs across 32 intervals.

This proves $P<2^B$ in each applicable row.

## 4. Finite exclusion through 19/3

Assume $\Lambda\le19/3$. For two odd bases classify by the larger degree $D=\max(a,b)$.

* If $D=1$, the larger prime $U=q$ divides $d(R-1)$, impossible since it is odd and $R<q$.
* For $D=2,3$ use $L=9$, and for $D=4,5$ use $L=15$, since $\Lambda\le D$.
* For $D\ge6$ and $\Lambda\le6$ use $L=18$.
* For $6<\Lambda\le19/3$ use $L=19$. A side exceeding 6 has degree at least $6v+1$ and at most $19v/3$ with its own valuation $v$. Hence $v\ge3$ and $D\ge19$.

When one base is 2 use the last row of Section 3 for all degrees. Both ratios are below $2^B$ in every case.

Now we may reorder the positions, putting a largest degree first for odd bases and base 2 first otherwise. Use $g=|U-R|\ge2$ and $d=|i-j|$. The conditions
$$
 X_i=d(R-1)/g,\qquad X_j=d(U-1)/g,\qquad q\mid X_i,\quad p\mid X_j
$$
are necessary. In particular $g\le 2(R-1)/\max(1,p-2)$ since $X_i\ge X_j-2\ge p-2$. Also
$$
 |q-R^{1/b}|\le\frac{g}{R^{(b-1)/b}}
 \le\frac{2(R-1)}{q R^{(b-1)/b}}<6
$$
by the difference of powers, $X_i\ge q$ and $R<3U$. Thus checking the floor of the exact root plus or minus six suffices in every degree, including degree one.

**[C++ and GMP](cross_search.cpp).** Sieve odd first primes below $2^{\lceil B/a_{\min}\rceil}$ and enumerate degrees from the row minimum up to the height or degree cap. In the even case enumerate $2^a$ for $1\le a<B$. For second degrees below the table cutoff use the root interval. Tabulate all odd integer powers of degrees at least the cutoff below $2^B$ and search that sorted table by the bound on $g$. Composite second bases only enlarge the search. Check $g\mid2(R-1)$, then $q\mid 2(R-1)/g$ and $p\mid2(U-1)/g$. Using distance two includes every distance-one match by doubling both entries.

**[Python audit](audit_cross.py).** For odd bases enumerate by first degree and require $b\le a$. For base 2 include every possible second degree. Use verified integer Newton roots for all degrees, retain only odd $q\mid R-1$, then test both distances separately. The implication $q\mid R-1$ follows from $q\mid d(R-1)$ and oddness. The two programs share the mathematical reduction.

| $B$ | First degrees | GMP table cutoff | First rows | GMP tests | Python tests | Survivors in either |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 36 | 2–3 | 4 | 23,562 | 145,440 | 19 | 0 |
| 60 | 4–5 | 6 | 4,074 | 77,549 | 61 | 0 |
| 132 | $\ge6$ | 8 | 350,218 | 11,850,599 | 5,097 | 0 |
| 360 | $\ge19$ | 20 | 106,481 | 18,731,989 | 39,001 | 0 |
| 480 | 1–479 at 2 | 30 | 479 | 6,600,483 | 55,043 | 0 |

Counts include repeated representations and overlapping ranges. The [GMP log](cross_search.log) counts tests before gap divisibility, including gaps of one before they are skipped. The [Python log](audit_cross.log) counts tests after the odd-base filter and gap exclusions. Neither enumeration left a candidate. With Sections 1–3 this proves the proposed strict inequality, including exclusion of equality at $19/3$.

## Reproduction and scope

Use Python 3 with SymPy, GNU C++17 and GMP. Keep assertions enabled. From the repository root run

~~~sh
python3 check_cross.py > /tmp/check_cross.log && diff -u check_cross.log /tmp/check_cross.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all cross_search.cpp -lgmpxx -lgmp -o /tmp/cross_search
/tmp/cross_search > /tmp/cross_search.log && diff -u cross_search.log /tmp/cross_search.log
python3 audit_cross.py > /tmp/audit_cross.log && diff -u audit_cross.log /tmp/audit_cross.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument, constructed the certificate and ran the checks twice. Independent review is pending. This leaves larger normalized exponents and the general problem open. The certificate establishes no optimal threshold for the method.
