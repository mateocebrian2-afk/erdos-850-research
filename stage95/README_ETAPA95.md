# Stage 95 — Products of denominators, the common difference and simultaneous changes

**Partial results on [Erdős #850](https://www.erdosproblems.com/850).** A match means integers $0<x<y$ with the same prime divisors in $x+i$ and $y+i$ separately for each $i=0,1,2$. No assumption is made on the number of primes. The question of existence remains open here.

For this note write $X=x+1$, $Y=y+1$, $\Delta=y-x$, $P=X^3-X$, $Q=Y^3-Y$. For each position put

$$
g_i=\gcd(x+i,y+i),\qquad d_i=(x+i)/g_i,\qquad n_i=(y+i)/g_i.
$$

Use $G=\prod g_i$, $D=\prod d_i=P/G$, $N=\prod n_i=Q/G$. In particular **$D$ denotes the denominator product**. Stage 94 used this letter for the difference. At a prime $p$ in position $i$ write $r=\nu_p(x+i)$ and $s=\nu_p(y+i)$.

| Result | Scope | Lean |
|---|---|---|
| A two-sided estimate on $D$ from the two cubic block values and the difference | All $0<x<y$ | [sandwich95](Upper95.lean) |
| The exact formula $D Z \gcd(D,\Delta)\gcd(N,\Delta)=P$ | Same parity | [balance95](Balance95.lean) |
| The two divisibilities $D\mid\Delta$ and $N\mid\Delta^4$ cannot both hold | Every match | [incompatible95](Balance95.lean) |
| Some occurrence satisfies $r>2s$ or $s>5r$ | Every match | [either95](Either95.lean) |
| For every pair $i<j$, $x<2^{27}(C_i C_j)^8$ with $C_i$ defined in Section 3 | Every match | [pairs95](Pairs95.lean) |
| At least two positions each have $r>2s$ or $s>3r$ | Matches with $x\ge 2^{27}$ | [spread95](Pairs95.lean) |
| An infinite family with both types of change under lower-to-upper inclusion alone | Fails the reverse inclusion | [oneWay95](OneWay95.lean) |

## 1. Upper bounds and an exact identity

Let $M=\gcd(P,Q)$, $A=P/M$, $B=Q/M$. For every integer $k\ge0$ put $H_k=\gcd(\Delta,(AB)^k)$. Then

$$
 D H_k\mid P,\qquad \frac{P}{2\Delta}\le D\le\frac{P}{H_k}.
$$

The upper bound uses no unknown multiplicities on its right. For $k\ge\lfloor\log_2\Delta\rfloor$, $H_k$ contains the full prime powers of $\Delta$ at all primes dividing $AB$. Its computation can use modular powering. To prove this, note that $\Delta=g_i(n_i-d_i)$ and $\gcd(n_i-d_i,n_i d_i)=1$. Thus $\gcd(\Delta,(n_i d_i)^k)\mid g_i$. Multiplying over the positions gives the stronger [stripBound95](Strip95.lean)

$$
 D\gcd(\Delta,(DN)^k)\mid P .
$$

Since $G\mid M$, one has $A\mid D$ and $B\mid N$. For the lower bound use $G\mid 2\Delta$. Adjacent gcds are coprime and the gcd shared by the two endpoints divides two. These bounds by themselves cannot give a contradiction since $H_k\le\Delta$.

Define the factors that measure changes beyond a given slope by

$$
 R_j=\prod_i\frac{x+i}{\gcd(x+i,(y+i)^j)},\qquad
 S_j=\prod_i\frac{y+i}{\gcd(y+i,(x+i)^j)},\qquad
 Z=\prod_i\frac{g_i}{\gcd(g_i,d_i n_i)} .
$$

Here $R_1=D$, $S_1=N$. At a single occurrence the three exponents are $(r-js)_+$, $(s-jr)_+$ and $(\min(r,s)-|r-s|)_+$, respectively. In particular $Z$ retains the full contribution at an unchanged occurrence. For all $a,b\ge0$, with $T=ab+a+b$, [denomQuiet95](Gap95.lean) gives

$$
 D^T Q^a Z^{ab}\mid P^{ab+a} R_{a+1}^{b}S_{b+1}^a .
$$

The local inequality is obtained by splitting into $r\ge s$ and $r\le s$. For $a=b=1$ the valuations agree exactly and [exactGap95](Exact95.lean) gives $P Q Z=G^3 R_2 S_2$. For $(a,b)=(1,4)$ the formula becomes $D^9 Q Z^4\mid P^5 R_2^4 S_5$.

For equal parity [collapse95](Collapse95.lean) gives, for every $k\ge0$,

$$
 R_{k+1}=\frac D{\gcd(D,\Delta^k)},\qquad
 S_{k+1}=\frac N{\gcd(N,\Delta^k)}.
$$

Indeed $r>s$ implies $\nu_p(\Delta)=s$. The three reduced denominators are pairwise coprime. A prime shared by both endpoint denominators could only be two, and an even denominator requires the lower entry to be divisible by four. Both endpoints cannot have that property. Reverse the inputs for the numerators. This argument does **not** require $\gcd(D,N)=1$. A reversal of the two-adic valuations at the endpoints can put two into both products. Substitution in the equality for $a=b=1$ gives the formula for $D Z\gcd(D,\Delta)\gcd(N,\Delta)$ in the table.

## 2. A restriction at every height

For $Y\le X^2$, [reverse95](Reverse95.lean) proves

$$
 XY^2 < 2^{18}\Delta^2 R_2^3 S_5^2 .
$$

The [interpolation polynomial](ReverseForm95.lean) is $F=(Y-X)^2 H(X,Y)$. The expansion of $H(2+u,2+u+v)$ has nonnegative coefficients and positive constant term. For $64\le X<Y\le X^2$ the [size calculation](ReverseSize95.lean) gives $H\le700X^8Y^4$. At each position put $U=\gcd(x+i,(y+i)^2)$, $V=\gcd(y+i,(x+i)^5)$. The [local proof](ReverseLocal95.lean) uses $U\mid V^2$ and $V\mid U^5$ to prove $U^3 V^2\mid F$. Since $U^3 V^2\mid(y+i)^8$, joining the three divisibilities costs at most $2^8$. Hence $P^3 Q^2\mid 2^8 R_2^3 S_5^2 F$. The case $X<64$ follows directly from $Y\le64\Delta$.

Combining this with [growth91](../stage91/Height91.lean) above the square gives, for equal parity,

$$
 X < 7\,573\,500\,(R_2 S_5)^3 .
$$

This inequality uses only the standard axioms. To handle the small range, assume $S_5=1$, equivalently $y+i\mid(x+i)^5$ for all three positions. Write $C=7\,573\,500$. For $1\le x<C$, either side of the square gives $\Delta\le C(x+1)$. For $x<64$ also use $\Delta\le x^5$. A match forces $m=\operatorname{rad}(P)\mid\Delta$.

The [finite check](Slide95.lean) considers $y=x+mn$ throughout this interval, rejecting by the three fifth-power divisibilities. [SoundStep95](SoundStep95.lean) proves coverage. The independent sieve in [check_step95.py](check_step95.py) gives [these counts](step95.log).

| Lower entries | Nonempty progressions | Candidates | After site 0 | After site 1 | After site 2 |
|---:|---:|---:|---:|---:|---:|
| 7,573,499 | 23,797 | 11,553,733 | 114 | 3 | 0 |

Consequently a match with $S_5=1$ requires $x\ge C$, $Y<X^2$ and $R_2\ge4$ by [belowFive95](Either95.lean). In particular $R_2=S_5=1$ is impossible. By the collapse identities this is exactly the forbidden pair $D\mid\Delta$, $N\mid\Delta^4$. The enumeration applies only under the upward cap of five.

## 3. Two positions are necessary once the lower entry is large

Put

$$
 C_i=\frac{x+i}{\gcd(x+i,(y+i)^2)}
     \frac{y+i}{\gcd(y+i,(x+i)^3)} .
$$

For **each** pair $i<j$ in a match, [pairs95](Pairs95.lean) gives

$$
 x < 2^{27}(C_i C_j)^8 .
$$

Thus even after discarding the position with the largest change, the remaining two factors must grow with $x$. Multiplying all three inequalities gives $x^3<2^{81}(R_2 S_3)^{16}$. When $x\ge 2^{27}$ at least two positions have $C_i>1$. The disjunction at each position is independent. The proof does not require the two witnessing primes to differ or the directions to be opposite.

Here is the argument. Write $a=x+i$, $b=y+i$, $h=j-i$, $L=C_i C_j$. Suppose $2^{27}L^8\le x$.

1. The unused gcd is at least six. Indeed, if the lower entry has two prime divisors then their product divides the gcd. If it has just one, the upper entry must be a larger power of that prime. Hence $3g_i g_j\le\Delta$. At both sites the local inequality $a^2 b\le g_i^5 C_i^2$ applies with the corresponding entries. Combining gives $3^5a^4<b^3 L^2$ and then $2048 L^2 a<b$ by [scaledGap95](ScaledGap95.lean).
2. The [two forms](Forms95.lean) $f,j$ are invariant under $(a,b,h)\mapsto(a+h,b+h,-h)$. At either site $a\mid C_i b^2$ and $b\mid C_i a^3$. Substitution gives $(ab)^2\mid C_i^2 f$ and $ab\mid C_i j$. To join the sites, cancel the downward factor in $C_i$ against $ab$. The remaining divisor is $b\gcd(a,b^2)$, which divides $b^3$. Its gcd with the other remaining divisor divides $h^3\le8$. [JoinPair95](JoinPair95.lean) treats both forms, including the endpoint case $h=2$.
3. If $b^2<256La^3$, [sizeScaled95](PairSize95.lean) gives $0<64L^2(-f)<a^4b^4$. The joined divisibility forces the opposite weak inequality.
4. If $b^2\ge256La^3$, apply [pairHeight94](../stage94/PairRise94.lean) with multiplier $L$. This gives $b^3<33 L^2 a^5$, hence $128 L b\le a^2$. The [second estimate](PairJ95.lean) gives $0<8Lj<a^2 b^2$, again impossible.

The pair argument is independent of the finite enumeration and of any abc input. It complements [Stage 94](../stage94/README_ETAPA94.md), whose two strict increases and two decreases have different height hypotheses. Those conclusions cannot simply be asserted simultaneously at all heights.

## 4. What still needs to be proved

Let $R=\operatorname{rad}(Q)$, the product of the distinct primes of the upper block. [criterion95](Criterion95.lean) and [radicalTest95](RadicalTest95.lean) establish two exact tests for a match.

$$
\begin{aligned}
 & D\mid\Delta^{\lfloor\log_2 D\rfloor}
   \quad\text{and}\quad N\mid\Delta^{\lfloor\log_2 N\rfloor},\\
 \text{or equivalently}\quad
 & R\mid\Delta
   \quad\text{and}\quad D\mid\Delta^{\lfloor\log_2 D\rfloor}.
\end{aligned}
$$

The first line explains the limitation of the exclusion at powers $(1,4)$. A prime may divide the difference but occur to a much higher power in $D$ or $N$. The second line isolates a concrete target. For every $y$ with $R<y$ and every $1\le m\le\lfloor(y-1)/R\rfloor$, set $x=y-mR$. One must show that **some prime of $D(x,y)$ is absent from $mR$**. For fixed $y$, upper-to-lower inclusion alone is possible exactly when $R<y$, by [reverseExists95](RadicalTest95.lean).

A test of the other direction rules out a tempting shortcut. [OneWay95](OneWay95.lean) gives an entire progression with $x=134277128$ and

$$
 y=3769320287522655439046414499998+5067922509349427698112705062500\,t,\qquad t\ge0.
$$

Every prime of every lower entry divides its upper counterpart. The following changes take place at shared primes for every $t$.

| Site | Prime | Lower exponent | Upper exponent |
|---:|---:|---:|---:|
| 0 | 2 | at least 3 | 1 |
| 1 | 3 | at least 3 | 1 |
| 1 | 7 | 1 | at least 6 |
| 2 | 5 | 1 | at least 6 |

Yet $11\mid y$ and $11\nmid x$. These pairs are **not matches**. Even two large increases, two large decreases, a mixed position and forward support inclusion can coexist. An argument using only those conditions cannot finish the proof.

## 5. External results and the scope of the Lean proof

[Abc95](Abc95.lean) separates the elementary facts $R\mid\Delta$ and $DR\mid P$ from any estimate for $R$. The rational abc inequality with exponent $3/2$ and constant $K$, evaluated at $1+y(y+2)=Y^2$, yields

$$
 Y^4 D^3\le K^2P^3,\qquad Y^4\le K^2\Delta^3,\qquad Y<K^2 .
$$

The last step uses $\Delta<Y$. The rational inequality is an **explicit hypothesis** of [abcHalf95](Abc95.lean). It is unused in Sections 1–4.

* Andrew Sutherland's [verification report](https://math.mit.edu/~drew/alpoge-anon-claude/projects/11-abc-roth-subspace-class-groups/index.html) records successful checks for the rational statement in Lean 4.34.1. The [statement file](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/AbcInequalityRationals.lean) specifies $K=2^{2^{2^{102}}}$ at $n=1$. The statement file is a specification. This project has not imported the separate proof into its Lean 4.24.0 build.
* The [Hexagon preprint on #850](https://hexagonmath.org/pdf/2612.05329v1) reports $\log Y<2^{31\,403\,743}$ using the fixed-parameter comparison in its Section 5. That comparison has not been verified here. A height cutoff at this scale leaves a very large finite problem.

## 6. Reproduction

Use Lean and leanc 4.24.0, Mathlib v4.24.0 and its dependencies on LEAN_PATH, and Python 3.10 or later. Run from the repository root on Linux.

~~~bash
python3 -B stage95/verify95.py
python3 -B stage95/check_step95.py
python3 -B stage95/check_identities95.py
~~~

The default command recompiles the entire source graph. The [retained run](verification.log) uses `--prebuilt` with earlier stages on LEAN_PATH. This mode rebuilds every new module and the Lean plugin dependency Trial94. The [verifier](verify95.py) checks seven explicit signatures and the axiom lists of all public theorems. Of **70 public theorems in 26 new modules**, four use compiler trust via `native_decide` in [FinStep95](FinStep95.lean). These are `checkedStep95`, `belowFive95`, `either95` and `incompatible95`. All others use at most the standard Lean axioms. The Python scripts supply no inputs to Lean.

The [independent arithmetic checks](identities95.log) cover all 130,816 pairs $1\le x<y\le512$, including 65,280 pairs of equal parity. They test the exact support criterion, gap bounds and selected gcd identities. The small test is a regression check only.
