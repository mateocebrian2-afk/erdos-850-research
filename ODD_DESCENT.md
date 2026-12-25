# A uniform 10a > 39v bound and a square-root estimate for the deficit

25 December 2026 · Erdős #850 · Computer-assisted result proposed for review

For positive starts $x<y$ write $X_j=x+j$, $Y_j=y+j$, $0\le j\le2$. Assume the corresponding prime sets agree at all three positions. Suppose $Y_j/X_j=p^a$ for a prime $p$, and $X_i\mid Y_i$ at a different position. Put $v=\nu_p(X_j)$.

**Proposed result.** For all positions and all primes,
$$
 \boxed{10a>39v}.
$$
In particular $a\ge4v$ for $v\le10$. If two positions have pure prime-power ratios, the bound applies to each of them. The third ratio may be nonintegral.

For **odd endpoints**, if $d=4v-a>0$ then we also obtain
$$
 d\log_2 p < 3+2\sqrt{v\log_2 p}.
$$
In particular the lower bound on $a/v$ tends to 4 uniformly as $p^v$ grows. The interval $39v/10<a<4v$ has not been eliminated in general. No earlier numerical height bound is used.

[UNIT_GAP.md](UNIT_GAP.md) covers adjacent positions and even endpoints with $p$ odd, giving $a\ge4v$. Section 6 below covers even endpoints at 2. Sections 1–5 concern only the odd endpoints. All logarithms in this note are to base 2.

## 1. The endpoint equation

Write $j-i=2e$ with $e=\pm1$, $X_j=mQ$, $Q=p^v$, $A=X_i=mQ-2e$, $R=p^a$, $U=Y_i/X_i$. Here $m$ is odd and $p\nmid m$. By [the elementary crossed Jacobi argument, Section 1](ODD_ENDPOINTS.md), $8\mid y-x$, hence $R\equiv1\pmod8$. Since $A$ is odd, $U=R+2e(R-1)/A$ gives $H=(R-1)/A\in\mathbb Z_{>0}$.

We need only $a<4v$. First suppose $a\ge v$. Reducing $AH=R-1$ modulo $Q$ gives $2H=KQ+e$ with $K$ odd and positive. Therefore
$$
 (mQ-2e)(KQ+e)=2R-2. \tag{1}
$$
In fact $a\ge v$ is automatic, since $R\ge A+1\ge Q-1$ and $R<Q$ would imply $R\le Q/3$. For $a<2v$, (1) gives $2R\ge Q(Q-1)$ by taking $m=K=1$ and minimizing over $e$. Thus $R\le Q^2/3$ forces $Q=3$, $R=3$, impossible modulo 8.

For $a\ge2v$ put $B=R/Q^2$. Expanding (1) gives
$$
 n=(2K-m)/Q=mK e-2eB.
$$
This integer is odd. Write $N=|n|$, $c=e\,\mathrm{sgn}(n)$ and $L=\min(m,2K)$. The factors $m$ and $2K$ give
$$
 L(L+NQ)=4B+2cN. \tag{2}
$$

**Small exponents.** If $2v\le a\le3v$, write $J=Q/B=p^{3v-a}$. Necessarily $QJ\equiv1\pmod8$ since $R=Q^3/J$. For $Q\ge9$, (2) gives $4B\ge1+N(Q-2)\ge Q-1$, so $J\le4Q/(Q-1)$ and $J=1$ or 3. Also $N\le(4Q-1)/(Q-2)\le5$ and $L\le4/N+2/Q<5$. The equation
$$
 (JLN-4)Q=J(2cN-L^2)
$$
cannot have both sides identically zero because $N$ is odd. For $J=1,3$, $L=1,2,3,4$, $N=1,3,5$ and $c=\pm1$, the only odd integral rows with $Q\ge9$ are $(J,L,N,c,Q)=(1,1,5,1,9),(1,3,1,-1,11),(3,1,1,-1,9)$. Only the first passes $QJ\equiv1\pmod8$. Then $m=1,e=1,A=7,U=937$, contradicting support equality.

For $Q=3,5,7$ we have $v=1$, and $a=3$ fails modulo 8. At $a=2$ the odd divisors of $Q^2-1$ are respectively $\{1\},\{1,3\},\{1,3\}$. Requiring $A+2e$ to be a positive multiple of $Q$ leaves only $(Q,A,e)=(3,1,1),(5,3,1)$. The corresponding $U=25,41$ fail support equality. Henceforth $3v<a<4v$.

## 2. Tracking powers of two in the descent

Set $M=p^{a-3v}$ and $D=Q/M=p^d$. Both are multiples of $p$. We have $R=MQ^3$, $D\equiv1\pmod8$, so $D\ge9$. Since $2K\equiv m\pmod p$, (1) gives $p\nmid N$. Now $B=MQ$. Set $C=D/4$, $L_0=L$, $T_{-1}=4M$ and $T_0=4M-NL$. Equation (2) gives $QT_0=L^2-2cN$. Consequently
$$
 L_0^2-CNL_0T_0-CT_0^2=2cN.
$$
Use the transformation from the unit-distance proof over the rationals:
$$
 L_{r+1}=L_r-CNT_r,\qquad T_{r+1}=T_r-NL_{r+1}.
$$
It preserves the quadratic form, and $T_{r-1}=T_r+NL_r$, so
$$
 T_{r+1}+T_{r-1}=(2+CN^2)T_r. \tag{3}
$$
The denominator 4 prevents an immediate integral descent. Instead, $4^r L_r,4^rT_r$ are integers of the same 2-adic valuation, either 0 or 1. This holds initially because $L$ is odd or twice an odd number and $N$ is odd. In the scaled transition the new first entry is 4 times the old first entry minus $DN$ times the old second. The new second entry is 4 times the old second minus $N$ times the new first. This proves the assertion by induction. In particular neither coordinate can vanish.

There is a first $k\ge0$ with $|T_{k+1}|\ge|T_k|$. Indeed $|T_0|<4M$ since (2) implies $NL\le4M+2N/Q$, $N(Q-2)<4MQ$ and $Q>4$. If the absolute values kept decreasing, (3) would give $|T_{r-1}|>(1+CN^2)|T_r|$ at every step. Then both coordinates would tend to zero contrary to the nonzero invariant. For $k\ge1$ we can multiply these inequalities for $r=0,\ldots,k-1$ only. This gives
$$
 4M>(1+CN^2)^k |T_{k-1}|\ge (1+CN^2)^k4^{1-k}.
$$
Hence
$$
 M>\left(\frac{DN^2+4}{16}\right)^k \tag{4}
$$
also for $k=0$, since $M>1$.

## 3. A bound at the minimum

Negate the pair if necessary so $T=T_k>0$. We may also replace $L_k$ by $CNT-L_k$ to make the chosen coordinate $P\ge CNT/2$. This reflection preserves the form and interchanges the two neighboring values of $T$ in (3). Write $Z=P-CNT$. Then $|T-NZ|\ge T$, and $Z$ is, up to sign, either $L_{k+1}$ or $L_k$. In particular $Z\ne0$.

For $Z<0$, $|PZ-CT^2|\ge CNT|Z|/2$. For $Z>0$ we have $NZ\ge2T$ and $PZ-CT^2=Z^2+CNZT-CT^2\ge CNTZ/2$. As the absolute value is $2N$, we have $T|Z|\le16/D$. Thus the nonzero integers $u=4^k T$ and $z=4^{k+1} Z$ satisfy, with $R_k=64\cdot16^k$,
$$
 1\le |uz|\le R_k/D,\qquad
 N(Duz-32c\cdot16^k)=4Du^2-z^2. \tag{5}
$$
The second identity follows by clearing the form in $Z,T$. The coefficient of $N$ is nonzero since the odd integer $D>1$ cannot divide a power of 2. Hence
$$
 D\le R_k,\qquad N\le4D\lfloor R_k/D\rfloor^2. \tag{6}
$$

**Square-root estimate.** For $D>64$ put $s=\log_2 D$. Then $k\ge(s-6)/4$ by (6). Equation (4) gives $v\log_2 p-s=\log_2 M>(s-6)(s-4)/4$, so $(s-3)^2<4v\log_2 p-15$. For $D\le64$ the stated weaker square-root estimate follows from $s\le6$ and $v\log_2p>s\ge\log_2 9$. This part is independent of the finite computation.

## 4. Bounding the search for 10a ≤ 39v

Assume $10a\le39v$, equivalently $M\le D^9$. For $k\ge1$, (4) gives $N<4D^{(9/k-1)/2}$. In particular $k\ge9$ implies $N\le3$.

When $D\ge2^{16}$, (6) gives $k\ge3$ and (4) gives $k\le11$ since $(D/16)^{12}\ge D^9$. Also $M>(D/16)^3>D^2$, hence $D^2\mid M$. In this range we claim
$$
 D^2\le R_k(4+(k+1)N). \tag{7}
$$
Modulo $D$, $L_r\equiv L$ and $T_k\equiv-(k+1)NL$. The denominators are powers of 2. Thus either $4u+(k+1)Nz$ or $4u-(k+1)Nz$ is divisible by $D$, using the sign for which this is, up to sign, $4^{k+1}(T_k+(k+1)NL_j)$ with $j=k$ or $k+1$ before reflection.

To check nonvanishing, modulo $D^2$ the recurrence gives
$$
 L_j\equiv L\left(1+\frac{DN^2}{4}\frac{j(j+1)}2\right),\qquad
 T_k\equiv-NL\left(k+1+\frac{DN^2}{4}\binom{k+2}3\right).
$$
Indeed, sum the first differences using $T_r$ modulo $D$, then use $T_k=4M-N\sum_{j=0}^kL_j$. The indicated combination before scaling is congruent to
$$
 \frac{DN^3 L}{4}\sum_{i=1}^{j}i^2\pmod {D^2}
$$
for $j=k$ or $k+1$. The sum is between 1 and 650, strictly below $D$, and $NL$ is a unit at $p$. Thus the multiple of $D$ is nonzero. Its absolute value is bounded by $(4+(k+1)N)R_k/D$ by (5), proving (7).

For $D\ge2^{24}$, (4) forces $k\le10$ since $(D/16)^{11}\ge D^9$. We must have $k\ge9$. Indeed $k\le5$ contradicts (6). If $k=6$ then $N<4D^{1/4}$, so (7) gives $D^{7/4}<64\cdot16^6\cdot32$, impossible. For $7\le k\le8$ we would have $N<4D^{1/7}$, so (7) would give $D^{13/7}<64\cdot16^8\cdot40$, also impossible. At $k=9$ we have $N\le3$, giving $D^2\le64\cdot16^9\cdot34<2^{48}$. At $k=10$ we have $N=1$ since $4D^{-1/20}<3$. Now (7) gives $D^2\le64\cdot16^{10}\cdot15<2^{50}$. In all cases $D<2^{25}$.

## 5. Two bounded enumerations

For each odd prime power $D=p^d<2^{25}$ congruent to 1 modulo 8, take $M=p^b$ for $1\le b\le9d$, $Q=DM$. We permit $N=1,3$ throughout. Below $D=2^{24}$ we enlarge the range for $0\le k\le8$ by (4) and (6). For $D\ge2^{16}$ discard a proposed upper bound for a given $k$ only if even that upper bound fails (7). The programs allow all smaller odd $N$ coprime to $p$. For each sign $c$ the necessary equation is
$$
 L(L+NQ)=4MQ+2cN,\qquad L\in\mathbb Z_{>0}.
$$

| Implementation | $(D,M)$ | Signed tests | Final tests | Positive roots |
|---|---:|---:|---:|---:|
| [Discriminant](odd_descent.cpp) | 4,657,158 | 3,611,898,814 | 2,929 | 0 |
| [Factor search](audit_odd_descent.cpp) | 4,657,158 | 4,992,113,396 | 12,191 | 0 |

For $k=0$ only (6) provides the upper bound. For $k>0$ the first program uses an integer root of $M$ in (4), relaxing $DN^2+4$ to $DN^2$. It tests the discriminant modulo small primes, then with GMP. The audit generates the prime powers by smallest factors and takes $M$ in descending order. It retains the first power of two that fails an upper bound and uses this larger value to test (7). It directly tabulates possible products $L(L+g)$ modulo small primes and uses binary search for the remaining products. Neither check needs to test the third position because no positive root remains. See the [primary](odd_descent.log) and [audit](audit_odd_descent.log) outputs.

## 6. The even endpoints at 2

If $p=2$ and both endpoints have integral ratios, $v=1$ is impossible. The other lower endpoint would be divisible by 4 and its upper partner would have to remain so, whereas the endpoint with ratio $2^a$ becomes divisible by 4 too. For $v\ge2$, [UNIT_GAP.md](UNIT_GAP.md) gives $a\ge4(v-1)$, already enough when $v>40$.

For $2\le v\le40$ check $4(v-1)\le a<4v$. Put $X=X_j/2$ and $A=X_i/2=X-e$. Then $A$ divides $2^a-1$ and $X\equiv2^{v-1}\pmod{2^v}$. Each divisor and each orientation determine $X$ and $Y=2^a X$. Test support equality first for $2A,2(Y-e)$ and then for $2X-e,2Y-e$.

[The verifier](check_dyadic_gap.py) uses the [factor lists](dyadic_factors.json) and checks every product and primality claim. For each distinct proposed prime $r>2$ it verifies the complete factorization of $r-1$ recursively. It finds a residue whose order modulo $r$ is exactly $r-1$ by testing the exponent $r-1$ and its quotient by each distinct prime factor. This proves primality since a composite modulus has fewer than $r-1$ units. SymPy supplied the initial lists and no external package is needed for verification.

The [check](check_dyadic_gap.log) covers 156 exponent pairs and finds 178 integral placements. Four pairs pass both endpoints, with the smaller and larger starts $(28,448),(60,1920),(124,7936),(252,32256)$. Each fails at the middle. In particular even endpoints at 2 also satisfy $a\ge4v$ for $v\le40$.

## 7. Reproduction and limits

Use a 64-bit Linux system with GNU C++17 and GMP development headers, assertions enabled, and Python 3.8 or later.

~~~sh
for src in odd_descent audit_odd_descent
do
  g++ -O3 -std=c++17 -Wall -Wextra "$src.cpp" -lgmpxx -lgmp -o "/tmp/$src" || exit 1
  "/tmp/$src" > "/tmp/$src.log" || exit 1
  diff -u "$src.log" "/tmp/$src.log" || exit 1
done
python3 check_dyadic_gap.py > /tmp/check_dyadic_gap.log
diff -u check_dyadic_gap.log /tmp/check_dyadic_gap.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks. The C++ programs share the same mathematical reduction. Independent mathematical review is pending. No claim is made that two prime powers above these bounds cannot occur simultaneously.
