# A relative cubic excess for the three coordinates

22 December 2026 · Erdős #850 · Analytic reduction and finite computation for review

For positive starts $x<y$ with matching prime sets at each position put $X_i=x+i$, $Y_i=y+i$ for $0\le i\le2$. Consider the product of the three denominators of $X_i^3/Y_i$, each reduced separately,

$$
V=\prod_i\frac{Y_i}{\gcd(Y_i,X_i^3)}
 =\prod_{i,p}p^{\max(0,v_p(Y_i)-3v_p(X_i))}.
$$

**Proposed computer-assisted theorem.** Every such pair satisfies $V>1000$. This gives a relative version of the [fourth-power obstruction](FOURTH_POWER_FREE_THEOREM.md), using all three of the [cubic ratios](CUBIC_RATIO.md) and the [excess comparison](PELL_EXCESS_BARRIER.md). In particular one reduced denominator exceeds 10. The argument does not bound $V$ from above.

## 1. Analytic comparison

Let $D=y-x$, $g_i=\gcd(X_i,Y_i)=\gcd(X_i,D)$, $b_i=X_i/g_i$, $G=g_0g_1g_2$, and $\epsilon=1$ for odd $x$, 2 otherwise. The lcm of the three $g_i$ is $G/\epsilon$, since consecutive entries are coprime and the endpoints have gcd $\epsilon$. Thus $D=KG/\epsilon$ for a positive integer $K$. Write in lowest terms

$$
Y_i/g_i^3=A_i/W_i,\qquad W=\prod_i W_i.
$$

At each prime the numerator exponent is the positive part of $v_p(Y_i)-3v_p(X_i)$, so $\prod_i A_i=V$. Moreover every prime of $A_iW_i$ divides $g_i$ by matching supports. If a prime $p$ divides $b_i$, the lower exponent is strictly larger than the upper one, giving $v_p(W_i)=2v_p(Y_i)$. A prime cannot decrease at two positions. Only 2 could be shared and one of the two lower even endpoints has valuation 1. We get

$$
K^3 W=\epsilon^3 V\frac{D^3}{Y_0Y_1Y_2}<\epsilon^3 V.
$$

**Already $V>1$ without computation.** If $V=1$, odd starts are impossible. For even starts, $W<8$ and the upper endpoint of valuation 1 at 2 contributes a factor 4 to $W$. Therefore $W=4$. The other two entries would be consecutive positive cubes, impossible.

**Spacing.** For $x>4$ let $T_i=Y_i/X_i^3=A_i/(W_i b_i^3)$. These decrease strictly, since $(z+D)/z^3$ decreases. For adjacent $i,j$,

$$
0<|T_i/T_j-1| < (1+1/x)^3-1 <4/x.
$$

For the smaller ratio use $1-1/t<t-1$ for $t>1$. The last inequality follows by expanding the cube. On the other hand $T_i/T_j$ has an integer numerator over $W_i b_i^3 A_j$. Hence

$$
x<4W_i b_i^3 A_j\quad (|i-j|=1).
$$

Suppose $V\le1000$. The [existing smaller-start proof](SMALLER_START_BOUND.md) and the fresh [one-million run](cubic_gap_starts.log) allow $x>10^6$. Then $W<8000$.

* If at least two $b_i$ are 1, some such $W_i<\sqrt{8000}$, contradicting spacing with $A_j\le1000$.
* If just one $b_i=1$, the other two positions have distinct decreasing primes. Their $W$ factors together are at least $2^2 3^2=36$, so $W_i<8000/36$. Again $4W_i A_j<10^6$.

Thus every position has a decrease. These arguments apply without any assumption that the starts divide one another.

## 2. A small coefficient space, with unbounded exponents

Choose one decreasing prime $P_i$ at each position. The three primes are distinct. Their product squared divides $W$, so $900\le W<8000$. Four distinct decreasing primes would cost at least $(2\cdot3\cdot5\cdot7)^2$. Thus each $b_i=P_i^{a_i}$ with $a_i\ge1$. The primes include 2, since $(3\cdot5\cdot7)^2>8000$, and none exceeds 13 since $(2\cdot3\cdot17)^2>8000$.

For odd $x$, $W<V\le1000$ and all decreasing primes occur exactly to exponent 2 in their corresponding $W_i$. For even $x$, if 2 decreased at the upper endpoint having valuation at least 2, it would contribute at least 16 there and 4 at the other endpoint. This costs $16\cdot4\cdot3^2\cdot5^2>8000$. Therefore 2 decreases at the endpoint with upper valuation 1. Its $W_i$ has valuation 2 at 2. The opposite endpoint has lower valuation 1 and upper valuation at least 2, so contributes at most one more factor 2 to $W$. Each odd decreasing prime has exponent exactly 2 in its $W_i$, since another factor $3^2$ would already cost $900\cdot9>8000$.

Finally $K$ is odd since 2 decreases and its valuation in $D$ is the smaller valuation, equal to 1, as is the valuation in $G/\epsilon$. Thus $K=1$ as $27\cdot900>8000$. The coefficient space is now finite, though the $a_i$ and $g_i$ have no height limits.

The [enumerator](cubic_gap.py) distributes the remaining factor $W/(\prod P_i)^2$ over the three positions. It imposes the parity rules just proved and the fact that no odd prime occurs across different coordinates. It enumerates all $A_i$ with $W/\epsilon^3<V\le1000$, using their pairwise coprimality since at most one upper position can have an excess at 2. Also $\gcd(A_i,W_i)=1$ and $\gcd(V,W)\mid4$, since overlap is possible only across the two endpoints at 2, in which case $W$ contains exactly two factors of 2. These restrictions give 42 choices of $(\epsilon,P,W_i)$ and 48,932 coefficient rows.

## 3. Congruences and the last two rows

For each odd prime $q\mid A_jW_j$ and $i\ne j$, we have $X_i\equiv Y_i\equiv i-j\bmod q$. Therefore

$$
A_i(i-j)^2\equiv W_i P_i^{3a_i}\pmod q. \tag{1}
$$

The first filter uses just $q\mid W_j$, allowing the $a_i$ to vary with $q$. It leaves 19,392 rows.

At odd auxiliary primes $q\nmid W$ try every common start $y\bmod q$ and all three residues $g_i$ satisfying

$$
A_i g_i^3\equiv W_i(y+i)\pmod q,
\qquad q\mid A_i\ \Longrightarrow\ g_i\equiv0\pmod q.
$$

For $\{i,j,k\}=\{0,1,2\}$ require

$$
\frac{A_i}{W_i}g_i^2-\frac{g_j g_k}{\epsilon}\ \in\ \langle P_i\rangle
\quad\text{in }\mathbb F_q^\times.
$$

Indeed this is $b_i=(Y_i-D)/g_i$, cancelling $g_i$ over the rationals **before** reduction. It remains required even at $g_i\equiv0\bmod q$. The prime $q$ is skipped if it divides $W$. The [log](cubic_gap.log) records the projections through 73.

Only two reflected rows remain. At the position $i$ where 2 decreases we have $A_i=19,W_i=4$. The opposite endpoint has decreasing prime 5 and the middle has $A_1=13$. Equation (1) with these two foreign positions forces, for the same $a_i$,

$$
2^{3a_i}\equiv19\pmod5,\qquad
4\cdot 2^{3a_i}\equiv19\pmod{13}.
$$

The first requires $a_i\equiv2\bmod4$, the second $a_i\equiv1\bmod4$. This proves the claimed exclusion.

## 4. Reproduction and limits

Run with Python and assertions enabled on a system supporting fork.

~~~sh
python3 verify_smaller.py 1000000 4 > starts.tmp
diff -u cubic_gap_starts.log starts.tmp
python3 cubic_gap.py > gap.tmp
diff -u cubic_gap.log gap.tmp
python3 audit_cubic_gap.py
~~~

The [second enumeration](audit_cubic_gap.py) starts from every integer $900\le W<8000$ and allocates its prime exponents directly. It compares all coefficient rows and 30,990 auxiliary-prime decisions, using cleared denominators and direct positive powers. It also checks coverage and totals of the small-start log. See [audit output](audit_cubic_gap.log). The audit shares the mathematical reduction and does not independently prove the earlier Pell verifier.

This is a necessary lower bound. Large $V$ and unknown supports remain. The coefficient argument is independent of any proposed asymptotic height comparison or Skolem hypothesis. Prepared with ChatGPT for Mateo Cebrian Fraile's project. External review and novelty assessment pending.
