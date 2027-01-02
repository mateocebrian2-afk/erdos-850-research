# Stage 105 — Separation at distinct positions and primes

**Partial result for [Erdős #850](https://www.erdosproblems.com/850).** Let $0<x<y$ be integers, $a_i=x+i$ and $b_i=y+i$ for $0\le i\le2$. A match means that $a_i$ and $b_i$ have exactly the same prime divisors for every $i$. For a prime on this common support put

$$
\alpha_{ip}=\nu_p(a_i),\qquad \beta_{ip}=\nu_p(b_i),\qquad
\rho_{ip}=\beta_{ip}/\alpha_{ip}.
$$

## Main result

**Every match has two occurrences satisfying all three conditions at once**

$$
\boxed{ i\ne j,\qquad p\ne q,\qquad \rho_{ip}>3+\rho_{jq}. }
$$

[Stage 104](../stage104/README_ETAPA104.md) allowed the two occurrences to be at the same position. [twoSites105](Parity105.lean) removes that possibility as the only source of large gaps. The proof uses no restriction on the height, the number of primes or their exponents. The formal statement clears the positive denominators.

For the escape test let $g_i=\gcd(a_i,b_i)$, $D=\prod_i(a_i/g_i)$, $\Delta=y-x$, $Q=\prod_i b_i$ and $R=\operatorname{rad}(Q)$. Suppose $R\mid\Delta$, equivalently every prime of $b_i$ divides $a_i$ at that position. Compute the ratios on the **upper** supports. If every pair of occurrences with $i\ne j$ and $p\ne q$ has $\rho_{ip}\le 3+\rho_{jq}$, then

$$
\exists\,p\text{ prime},\qquad p\mid D,\quad p\nmid\Delta.
$$

Indeed, the absence of such a prime would give a match by [matchOfNoEscape96](../stage96/Heavy96.lean). See [escape105](Main105.lean). The test requires no comparisons inside a position and no comparison of the two occurrences of 2.

A second result gives an exact local divisibility test for the common quotient $c$ in Section 4. In particular any prime above 5 dividing both $c$ and $b_i$ must satisfy $\beta_{ip}=3\alpha_{ip}$ under upper support inclusion. [paired105](Main105.lean) combines the two results.

## 1. Large ratios and a fifth power

First require different positions and allow the same prime. Write $X=x+1$, $Y=y+1$. The key input [centerScaledFive105](CenterFive105.lean) is that under a match with $x\mid y$ and $x+2\mid y+2$, the chain

$$
 X^k\mid Y^r\mid X^{k+5}
$$

is impossible for any $k\ge0,r\ge1$. For $M=\operatorname{lcm}(x,x+2)$ we have $X\equiv Y$, $X^2\equiv1\bmod M$ and $X^2-1\mid 2M$. The two successive quotients multiply to $X^5$. After ordering them by parity, $U\equiv1$ and $V\equiv X\bmod M$. Multiplicative independence at the center excludes the quotients that are powers of $X$. Write

$$
 2U=a(X^2-1)+2,\qquad 2V=b(X^2-1)+2X.
$$

Here $a\ge3$ and $b\ge1$. For $a=1$, the equation $2U=X^2+1$ and $U\mid X^5$ would force $U=1$ by coprimality. For $a=2$ we would have $U=X^2$. Expanding $UV=X^5$ gives

$$
 ab(X^2-1)+2Xa+2b=4X(X^2+1).
$$

[ArithmeticFive105](ArithmeticFive105.lean) proves $j=4X-ab>0$, $b<2X$ and
$j(b(X^2-1)+2X)=2(2X-b)^2$. This gives $jb<8$ and $X<64$. All remaining possibilities fail an integer test proved by kernel reduction.

If $a_i\mid b_i$ for all three positions, take $k,m$ maximal with $X^k\mid Y$ and $(x+2)^m\mid y+2$. There are center ratios below $k+1$ and above $k+5$. The right endpoint has ratios below $m+1$ and above $m+3$ by the Stage 103 right endpoint theorem. For $m\le k+1$ compare the high center with the low right endpoint. For $m\ge k+2$ reverse their roles. See [pure105](Pure105.lean).

Now suppose some ratio at position $i$ is at least 4 and no gap above 3 crosses positions. Both remaining positions have all ratios at least 1. By the preceding paragraph $i$ has a ratio below 1, so the remaining positions have all ratios at most 4. At $i=0$ the right endpoint theorem gives a contradiction. At $i=2$ the Stage 103 center loss theorem does so. At $i=1$ the fifth power argument gives a center ratio above 5. Both endpoints then satisfy $a_j^2\mid b_j\mid a_j^4$.

The two lower divisibilities alone imply $y>x^4$. Even $x$ is impossible modulo 4. For odd $x$ write $\Delta=x(x+2)w$. The square divisibilities give $x(x+2)\mid 2w+x+1$. This positive multiple is even, so $w\ge x^2$. See [fourth105](Both105.lean) and [high105](High105.lean).

## 2. A separate estimate for each group of positions

Suppose now that all ratios are below 4. [belowFive95](../stage95/Either95.lean) supplies $x\ge 7\,573\,500$ and $Y<X^2$. The maximum ratio is $3+u$ with $0<u<1$ by Stage 103. At a maximizing position take $\ell$ to be the minimum of $u$ and the smallest ratio there. If no pair from different positions has a gap above 3, the intervals for the maximizing position and for each remaining position are respectively

$$
 [\ell,3+u],\qquad [u,3+\ell].
$$

Put $L_0=\log x$, $T_0=\log y$, $z=\log2$, $A=\log g_i$ and $B=\sum_{j\ne i}\log g_j$. We have $L_0\ge22z$, $T_0\le2L_0+z$ and $A+B\le T_0+z$ since $\prod g_j\le2\Delta$. Bound $\min(1,\rho)$ below by the chord on each interval, multiply by $\alpha\log p$ and sum. This yields

$$
\begin{aligned}
(3+u-\ell)A&\ge(1-\ell)T_0+\ell(2+u)L_0,\\
(3+\ell-u)B&\ge2((1-u)T_0+u(2+\ell)L_0).
\end{aligned}
$$

For $d=u-\ell$, $H=d^2+d\ell+5d+9\ell$, elimination gives

$$
(d^2\ell+4d^2+d\ell^2+11d\ell+12d+9\ell^2+18\ell)L_0-H T_0\le 9z.
$$

* If $3u\ge1$, use $H\le9u$ and the upper bound for $T_0$ to get $2uL_0\le9z+9uz$, impossible for $L_0\ge22z$.
* If $3u\le1$, put $S=\prod_i \bigl(b_i/\gcd(b_i,a_i^3)\bigr)$. The Stage 104 bounds $30\le\gcd(D,\Delta)$ and $\gcd(D,\Delta)^2<8S$ give $S\ge64$. Also $y+2\le8Sx$ and $(3+u)\log S\le3u\log(y+2)$ by summing $(3+u)(\beta-3\alpha)_+\le u\beta$. Hence $3T_0\le5L_0$ and $18z\le5uL_0$. The displayed elimination inequality then gives $3uL_0\le9z$, a contradiction.

See [Rows105](Rows105.lean), [Chord105](Chord105.lean), [Small105](Small105.lean), [Convex105](Convex105.lean), [Mass105](Mass105.lean) and [different105](Different105.lean).

## 3. Ruling out a single prime at the two endpoints

Suppose every gap above 3 between different positions uses the same prime twice. By [samePrime104](../stage104/SamePrime104.lean) it must be 2, the positions $i,j$ are opposite endpoints, $\beta_{j2}=1$ and $\rho_{i2}\ge4$. Comparing with the odd primes in the center gives $X\mid Y\mid X^4$.

Under this center condition neither endpoint can satisfy $a_k\mid b_k$. For the left endpoint this follows from the Stage 103 center loss theorem. For the right endpoint set $M=x+2$, $U=Y/X$, $V=X^4/Y$. Right endpoint divisibility gives $U=aM+1$, $V=bM-1$. The product $UV=X^3$ implies $b=a+3$ and $M=ab+3$ by [endpointCenterFour105](ParityOne105.lean). Now $x=ab+1$ and $\Delta=XaM$, so every prime dividing $x$ must divide 2. This contradicts the two distinct prime divisors required at each position by Stage 98.

The odd primes at $j$ have ratios at least 1 by comparison with the high 2. Thus $\alpha_{j2}\ge2$ and $\alpha_{i2}=1$. The drop at $i$ and the absence of the desired pair give $b_j\mid g_j^4$. At $i$ and at the center all odd primes have ratios at most $7/2$ by comparison with the low 2.

* When $\beta_{i2}\ge6$, we get $X^3\mid Y$ and $Y^2\mid X^7$. Put $Z=Y/X^3$. Then $Z>1$ by multiplicative independence, $Z^2\mid X$ and $Z\equiv1\bmod g_j$ since $Y\equiv X$ and $X^2\equiv1\bmod g_j$. This gives $g_j^4<X^2<b_j$. See [parityCube105](ParityCube105.lean).
* Otherwise $b_i^2\le8g_i^7$. All three entries satisfy $b_k\mid a_k^5$, so the Stage 95 bounds apply again. From $Xg_ig_j\le2\Delta$ we get $y^{15}X^{28}\le 8^4(g_ig_jX)^{28}\le2^{40}y^{28}$. Since $y<X^2$ this forces $X^2<2^{40}$, contradicting the lower bound on $x$. See [paritySize105](ParitySize105.lean).

This proves [twoSites105](Parity105.lean).

## 4. A single quotient for the three positions

Assume only $R\mid\Delta$. Define

$$
\begin{gathered}
 n_i=b_i/g_i,\quad N=\prod_i n_i,\quad G_i=\gcd(b_i,a_i^3),\quad e_i=b_i/G_i,\quad S=\prod_i e_i,\\
 \epsilon=\gcd(x,2),\quad s=\epsilon D,\qquad
 t=\epsilon\Delta/\prod_i g_i,\qquad L=\gcd(N,\Delta^2)=N/S.
\end{gathered}
$$

The formula for $t$ follows from the Stage 96 scale identity. The three factors $L_i=\gcd(n_i,\Delta^2)$ divide $a_i^2$ and are pairwise coprime. An even $L_i$ requires $4\mid b_i$, so the two endpoints cannot both contribute a factor of 2. The shift congruences give

$$
 L_i\mid s-t-3(i-1)tX.
$$

Multiply by $X^2+1$ and reduce modulo $L_i$ using $(X+i-1)^2\equiv0$. The three expressions give the same integer $J$. [Lift105](Lift105.lean) proves

$$
 J=s(X^2+1)+t(5X^2-1)=Lc,\qquad
 Qc=\epsilon S F,\qquad F=X^5-5X^3+(5X^2-1)Y,\quad c>0.
$$

For $x\ge6$ the [simultaneous conclusion](Together105.lean) is

$$
 (5X^2-4)Lc\equiv4t\pmod D,\qquad
 \gcd(D,Lc)\mid4,\quad\gcd(S,c)\mid5\epsilon,\quad\boxed{\gcd(DS,c)\mid40}.
$$

For the first bound use the congruence and $\gcd(D,t)=1$. For the second, put $W=5X^2-1$. At each position we have $F=a_i^3 h_i+b_iW$, with

$$
 h_0=x^2+5x+5,\qquad h_1=X^2-5,\qquad h_2=(x+2)^2-5(x+2)+5.
$$

Cancel $G_i$ in $(\prod G_j)c=\epsilon F$. As $a_i^3/G_i$ and $e_i$ are coprime, $\gcd(e_i,c)\mid\epsilon\gcd(e_i,h_i)$. A common prime of $e_i$ and $h_i$ divides $a_i$ by support inclusion, hence divides 5. If $5\mid a_i$, then $25\nmid h_i$. The $e_i$ are pairwise coprime. See [FactorLift105](FactorLift105.lean), [Cancel105](Cancel105.lean), [FiveGcd105](FiveGcd105.lean) and [Loss105](Loss105.lean).

Two additional bounds apply to this same system.

* For any $A\mid\Delta$ coprime to $N$, [inactive105](Inactive105.lean) gives $A^2t<\epsilon S$. It permits the full multiplicity in $\Delta$ at primes absent from $N$.
* For $Y^3\ge6X^5$, [centerCost105](Lift105.lean) gives $c+\gcd(X/g_1,Y^2)\le\epsilon S$.

## 5. Exact tripling and the odd divisors of the quotient

Let $x\ge6$ and suppose $Qc=\epsilon S F$. This identity suffices for the next local test even without upper support inclusion. Set $\lambda_1=1$ and $\lambda_0=\lambda_2=4$. Then for every odd $d\mid a_i$, [localTest105](Local105.lean) proves

$$
 \boxed{d\mid c\quad\Longleftrightarrow\quad dG_i\mid5a_i^3+\lambda_i b_i.}
$$

Indeed $d$ is coprime to $\epsilon$ and to both $G_j$ for $j\ne i$. Cancel $G_i$ first, using $G_i\mid F$. The preceding identity for $F$ shows that modulo $dG_i$ it equals $5a_i^3+4b_i$ at an endpoint and $-(5a_i^3+b_i)$ at the center. In particular the entire odd part of $\gcd(c,a_i)$ can be computed from that pair alone.

If $R\mid\Delta$ and $p>5$ divides $b_i$ and $c$, then $p\mid a_i$. Unequal valuations of $5a_i^3$ and $\lambda_i b_i$ give their minimum as the valuation of the sum, equal to $\nu_p(G_i)$, contradicting the test for $d=p$. Hence

$$
 \boxed{p>5,\ p\mid b_i,\ p\mid c \quad\Longrightarrow\quad
 \beta_{ip}=3\alpha_{ip}.}
$$

[exactTriple105](Exact105.lean) proves this also by direct prime power divisibility. In the main separation theorem the larger ratio is strictly above 3. Its prime divides $S$, and if above 5 it cannot divide $c$.

**Why exact tripling matters.** For $x=13,y=685$ the center entries are $14=2\cdot7$ and $686=2\cdot7^3$. Here $Qc=\epsilon S F$ holds with $c=581=7\cdot83$. Thus the shared prime really can divide $c$ with identical center support. Both endpoints fail the match condition. See [centerExample105](Local105.lean). This is only an example for the local test.

## 6. Scope and verification

The smaller ratio in the main theorem need not be below 1 as a consequence of the inequality alone. The test for $c$ does not force any prime above 5 to divide both $c$ and $Q$. An unconditional escape prime, or another contradiction for every match, remains to be proved. The next question is whether the congruence modulo $D$ and the three local tests can force incompatible divisors of the same $c$, including the possibility that its large primes all lie outside $Q$.

With Python 3.10+, Lean and leanc 4.24.0 and Mathlib v4.24.0 with its packages on LEAN_PATH, run from the repository root

~~~sh
python3 stage105/verify105.py
python3 stage105/check105.py
~~~

[verify105.py](verify105.py) follows the imports of [Main105](Main105.lean) and by default builds 113 earlier modules and 25 new ones. The [recorded verification](verification.log) uses the prebuilt earlier modules and recompiles the entire new stage in an isolated directory. The audit checks 19 statement types and prints the dependencies of 51 public theorems. Of these, 47 use only the standard axioms or a subset. Four results (different105, twoSites105, escape105, paired105) also depend on Lean.ofReduceBool and Lean.trustCompiler through the [Stage 95 finite computation](../stage95/FinStep95.lean). The quotient, local criterion, fifth power argument and large ratio argument use only standard axioms. No new native computation supplies a proof.

[check105.py](check105.py) tests the auxiliary arithmetic independently on all 259,081 pairs of equal parity with $6\le x<y\le1024$. All 777,243 local odd gcd identities hold. Among 37,715 shared prime occurrences above 5, 21 also divide $c$ and all 21 have exact tripling. The script separately checks 992 triples for the fifth power calculation. See [check105.log](check105.log). These computations test identities on a broader domain than matches. They provide no input to Lean.
