# A quadratic inequality for the multiplicities of matching triples

26 December 2026 · Erdős #850 · Proposed proof for independent review

Let $M>N\ge 2$ and let $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume matching prime supports separately at each position. Put $t=\log_N M$. At a fixed position write $r_p=\nu_p(X_i)$, $s_p=\nu_p(Y_i)$, summing over the common primes. Logs without a base are natural.

## 1. Statements

For $z\ge0$ define the decreasing step function
$$
B_i(z)=\sum_{s_p/r_p\ge z}r_p\log_N p.
$$
Along any hypothetical sequence of matches with $N\to\infty$ and bounded $t$ we obtain
$$
\boxed{\sum_{i=-1}^1\int_0^\infty B_i(z)^2\,dz\le t+o(1).} \tag{1}
$$
Each integral is the finite sum over **ordered** prime pairs
$$
\sum_{p,q}\min(r_p s_q,s_p r_q)\log_N p\log_N q.
$$
This follows by integrating the products of the two interval indicators. Two consequences are as follows.

* For any fixed $K,L\ge1$ with $KL<25$, there are only finitely many matches with $r_p\le K s_p$ and $s_p\le Lr_p$ everywhere. In particular every fixed symmetric cutoff below 5 gives finiteness.
* Suppose $X_i\mid Y_i^3$ at every position and $Y_j\mid X_j^3$ at **one designated position** $j$. For any such sequence,
$$
t\longrightarrow 5/3,\qquad
h_j=\frac{\gcd(X_j,Y_j)^4}{X_jY_j}=N^{o(1)}.
$$
At **each** other position the maximum of $s_p/r_p$ tends to infinity. The reversed pattern, with all rises bounded by three and falls bounded by three at one position, gives only finitely many matches. This treats both the adjacent and the separated pair of possible large rises. At $j=0$ the parameter is precisely the $h$ of [CENTER_DESCENT.md](CENTER_DESCENT.md). The bound becomes $h<b^\varepsilon$ for every fixed $\varepsilon>0$ with at most finitely many exceptions, where $b=N/\gcd(N,M)$.

The conclusions are ineffective. The explicit estimates of [CENTRAL_H.md](CENTRAL_H.md) remain useful at finite heights. This proof uses neither an abc inequality nor a lower-start search. It does not settle existence.

## 2. A fixed curve contains only finitely many matches

We first show that for every fixed nonzero $P\in\mathbb Q[Z,W]$ there are only finitely many matches with $P(N,M)=0$. This part requires no bound on $t$.

Suppose otherwise. Pass to an irreducible factor over $\mathbb Q$ with infinitely many such points, clear denominators and call the result $P$ again. It is geometrically irreducible, since otherwise distinct conjugate components would have to meet at infinitely many rational points. Neither $Z-W$ nor a factor $Z-c$ or $W-c$ with $c\in\{-1,0,1\}$ can be this factor.

**Constructing integral coordinates.** For each $c=-1,0,1$ write
$$
P(Z,c)=(Z-c)^a G(Z),\qquad G(c)\ne0
$$
with $a\ge0$ and $G$ integral. At our points $M-c$ divides $(N-c)^aG(N)$. Every prime dividing $M-c$ divides $N-c$ by matching. Outside the primes dividing $G(c)$, such a prime cannot divide $G(N)$. Hence
$$
\frac{(N-c)^a}{M-c}
$$
is integral outside a fixed finite set of primes. Interchange the coordinates and use the analogous factorization of $P(c,W)$ for the reverse quotient. Take the union of the six exceptional prime sets and include the archimedean place in $S$.

Adjoin the six rational functions to the two affine coordinates and take the closure of the graph in affine space. The resulting curve has infinitely many $S$-integral points. On its smooth projective model, every pole of any graph coordinate lies over infinity. In particular this holds at every pole of $Z$ or $W$ and at every point where both are finite and one takes a value $c\in\{-1,0,1\}$ while the other differs from $c$. Indeed the corresponding denominator then vanishes with nonvanishing numerator.

By [Siegel's theorem in its S-integral form, Turchet, Theorem 1.1.1](https://ricerca.mat.uniroma3.it/users/aturchet/files/PhD_Thesis-Turchet.pdf#page=29), the smooth projective model must have genus zero with at most two geometric points over infinity.

**Counting points.** Choose the coordinate of larger degree on this model, calling it $A$, and the other $B$, of degrees $m\ge n$ respectively. A constant has degree zero and $m\ge1$. By [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B), the four fibers of $A$ above $-1,0,1,\infty$ together contain at least $4m-(2m-2)=2m+2$ distinct points. Apart from points over infinity, all these must be zeros of $A-B$ by the graph construction.

The nonzero function $A-B$ has pole degree at most $m+n$. If $n<m$ this is at most $2m-1$. If $n=m$, both coordinates are nonconstant, so infinitely many distinct pairs allow a subsequence with both coordinates tending to infinity (a fixed coordinate value has finite fiber). Lifting off the finitely many singularities and taking a convergent subsequence on the compact complex model gives a common pole. At this pole the order of the difference is bounded by the maximum of the two orders, saving at least one from the sum. Again the pole degree is at most $2m-1$.

Thus at least $(2m+2)-(2m-1)=3$ distinct points lie over infinity, a contradiction. This proves the assertion, including the case of one constant coordinate. In particular any infinite sequence of distinct matches has $N\to\infty$, since there are only finitely many matches for each fixed $N$.

## 3. Interpolation with a fixed set of slopes

This extends the translated monomial conditions in [TWO_SIDED.md](TWO_SIDED.md). Fix a finite partition $0=z_0<z_1<\cdots<z_k$ and put
$$
H_i(z)=\int_0^z B_i(u)\,du=\sum_p\min(zr_p,s_p)\log_N p.
$$
We first prove
$$
\sum_i\sum_{j=1}^k
\frac{(H_i(z_j)-H_i(z_{j-1}))^2}{z_j-z_{j-1}}\le t+o(1). \tag{2}
$$
If this fails by a fixed positive margin, pass to a subsequence on which $t\to\tau$ and every $H_i(z_j)$ converges. These quantities are bounded. Let $w_{ij}$ be the limit of the interval average of $B_i$ on interval $j$. For each $i$ these numbers are nonnegative and decreasing in the weak sense. Set $w_{i,k+1}=0$, $\delta_{ij}=w_{ij}-w_{i,j+1}$ and
$$
E=\sum_{i,j}(z_j-z_{j-1})w_{ij}^2>\tau.
$$

**Local regions.** At position $i$ take the Minkowski sum of the nonnegative quadrant and the $k$ segments joining $(z_j\delta_{ij},0)$ to $(0,\delta_{ij})$. Call this upper region $\mathcal P_i$. Two facts follow directly.

1. For $r,s\ge0$, the minimum of $rx+sy$ on $\mathcal P_i$ is $\sum_j\delta_{ij}\min(z_jr,s)$, by minimizing separately on every segment.
2. The area of its complement in the quadrant is
$$
\frac12\sum_{j,l}\min(z_j,z_l)\delta_{ij}\delta_{il}
=\frac12\sum_j (z_j-z_{j-1})w_{ij}^2.
$$
Indeed, follow the lower boundary from the horizontal axis to the vertical axis using the segments in decreasing order of $z_j$. Each contributes a triangle of area $z_j\delta_{ij}^2/2$ and a rectangle of area $\delta_{ij}\sum_{l<j}z_l\delta_{il}$. The second equality follows by expanding the minimum into interval lengths.

**One fixed polynomial.** Choose $\sqrt{\tau E}<C<E$. For a large integer $m$ allow global monomials $Z^aW^b$ with $a+\tau b\le m C$ in a polynomial $F$. At each $i$ set to zero every coefficient of $T^aU^b$ in $F(T-i,U-i)$ for which $(a,b)\notin m\mathcal P_i$. Only nonnegative integer exponents are considered. Counting lattice points by area, the number of unknowns and an upper bound on the number of homogeneous linear equations are respectively
$$
m^2 C^2/(2\tau)+O(m),\qquad m^2 E/2+O(m).
$$
The errors follow by covering each fixed polygon boundary after scaling with $O(m)$ unit squares. Since $C^2/\tau>E$, choose $m$ once and obtain a nonzero integer polynomial by rational linear algebra. The real slopes merely select monomials. They do not enter the coefficients of the linear system.

**Evaluation.** By section 2 the chosen $F$ is nonzero at all but finitely many of the matches. At each position its translated terms give
$$
\nu_p(F(N,M))\ge m\sum_j\delta_{ij}\min(z_jr_p,s_p).
$$
Different positions involve disjoint primes except possibly 2 at the two endpoints. In that case one lower endpoint has valuation one, so ignoring its contribution at 2 costs at most $m\max_i\sum_j z_j\delta_{ij}$ powers of 2. Hence
$$
\log_N |F(N,M)|\ge m\sum_{i,j}\delta_{ij}H_i(z_j)-o(1)=mE-o(1),
$$
where the last equality uses summation by parts and the limiting averages. The global monomials give $\log_N|F(N,M)|\le mC+o(1)$ since $F,m$ are fixed and $t\to\tau$. This contradiction proves (2).

**Passing to the integral.** On $[0,Z]$ the error between the integral of $B_i^2$ and the sum of interval lengths times squared averages is at most the mesh times $B_i(0)^2$. Indeed each interval contributes at most its length times its squared oscillation, and the sum of oscillations is at most $B_i(0)$. Also
$$
\int_Z^\infty B_i^2\le B_i(Z)\int_0^\infty B_i\le (\log_N Y_i)^2/Z.
$$
Both $B_i(0)=\log_N X_i$ and $\log_N Y_i$ are uniformly bounded. Choose a large fixed $Z$ and small fixed mesh before passing to the limit in (2). This proves (1).

## 4. A product threshold for two fixed multiplicity bounds

If $1/K\le s_p/r_p\le L$ everywhere, then $M\le N^L$ by the center. For $KL=1$ the entries coincide. Otherwise $B_i$ is $\log_N X_i$ up to $1/K$ and zero beyond $L$. Its total integral is $\log_N Y_i$. Applying the mean-square inequality on $[1/K,L]$ and passing to a limit $t\to\tau$ gives
$$
3\left(\frac1K+\frac{(\tau-1/K)^2}{L-1/K}\right)\le\tau,
\qquad 3(K\tau+L/\tau)\le KL+5.
$$
Thus $6\sqrt{KL}\le KL+5$, or $(\sqrt{KL}-1)(\sqrt{KL}-5)\ge0$. This proves finiteness for $KL<25$. At $KL=25$ the argument requires $\tau=\sqrt{L/K}$ and gives no exclusion when this limit is admissible.

## 5. Two possible large rises and no large fall

Assume $r_p\le3s_p$ everywhere and $s_p\le3r_p$ at position $j$. Then $t\le3+o(1)$ by that position. Put $w_i=\log_N\gcd(X_i,Y_i)=H_i(1)$, $u_i=\log_N X_i=1+o(1)$ and $v_i=\log_N Y_i=t+o(1)$. The function $B_i$ is $u_i$ up to $1/3$. Its integral over $[1/3,1]$ is $w_i-u_i/3$. At $j$ the integral over $[1,3]$ is $v_j-w_j$ and the remaining tail vanishes.

Use (2) with cuts $1/3,1,3$, retaining the last interval only at $j$. Subtract $t$ and complete squares to get
$$
\boxed{\frac38(t-5/3)^2+\frac18(4w_j-1-t)^2+
\frac32\sum_{i\ne j}(w_i-1/3)^2\le o(1).} \tag{3}
$$
Indeed the contribution at $j$ before the subtraction is $1/3+3(w_j-1/3)^2/2+(t-w_j)^2/2+o(1)$. Thus $t\to5/3$, $w_j\to2/3$ and both other $w_i\to1/3$.

At $j$ the exponent $4\min(r_p,s_p)-r_p-s_p$ is nonnegative. It follows that $h_j$ is a positive integer with $\log_N h_j=4w_j-u_j-v_j=o(1)$. Also $b_j=X_j/\gcd(X_j,Y_j)=N^{1/3+o(1)}$, so $h_j=b_j^{o(1)}$.

At $i\ne j$ put $A_i=Y_i^3/X_i$. Then
$$
\gcd(X_i^2,A_i)=\frac{\gcd(X_i,Y_i)^3}{X_i}=N^{o(1)},
$$
by $\min(2r_p,3s_p-r_p)=3\min(r_p,s_p)-r_p$. In particular the product of distinct primes of $A_i$ is $N^{o(1)}$ by matching. Yet $A_i=N^{4+o(1)}$. If $s_p\le Lr_p$ at this position along a subsequence for some fixed $L\ge1$, then $3s_p-r_p\le(3L-1)\min(2r_p,3s_p-r_p)$, contradicting these sizes. This proves divergence of the maximum at each of the two positions. It does not say that the same prime must realize the maximum along the sequence.

In fact, for any fixed $L\ge1$ the part of $A_i$ from primes with $s_p\le Lr_p$ is $N^{o(1)}$ by the same estimate. On the other primes $\min(2r_p,3s_p-r_p)=2r_p$, so their lower contribution is $N^{o(1)}$. Consequently
$
\prod_{s_p>Lr_p}p^{s_p}=N^{4/3+o(1)}\qquad (i\ne j).
$
Thus the primes above any fixed cutoff $L\ge1$ account for four fifths of the logarithm of each of the two upper entries in the limit.

**Reversing the pattern.** Suppose instead that $s_p\le3r_p$ everywhere and $r_p\le3s_p$ at one designated position. Then $1<t\le3$. Swap $N,M$ in the proof of (2) and (3), using $M$ as the logarithm base. The curve lemma applies by interchanging the polynomial variables, and the interpolation only needs a positive finite limiting height ratio, here in $[1/3,1]$. Equation (3) would require $1/t\to5/3$, which is impossible. Hence there are only finitely many such matches. In particular if all rises are bounded by three, all but finitely many matches require a fall beyond three at **every** position, by taking the union over the three choices.

## 6. The central parameter and what remains

When $j=0$, write $M/N=a/b$ in lowest terms. Then $h_0=N^3/(M b^4)=h$. In particular, for either $\varepsilon=1/2$ or $1/3$, and indeed for every fixed $\varepsilon>0$, there are at most finitely many matches in this case with $h\ge b^\varepsilon$. No threshold is computed.

With the [central descent](CENTER_DESCENT.md) notation, $q=M^3/N^5$, $D=d^2h$ and $0<D<4\max(q,1/q)$ at sufficiently large heights. Hence (3) yields
$$
\max(q,1/q)=N^{o(1)},\qquad D=N^{o(1)},\qquad |d|=N^{o(1)}.
$$
The [endpoint support argument](ENDPOINT_SUPPORT.md) separately requires $D$ and $\max(q,1/q)$ to grow faster than every fixed power of $\log N$. These requirements are compatible. For example $\exp(\sqrt{\log N})$ has both growth properties, without any suggestion that it occurs in a match. The limit $t\to5/3$ does not imply $q\to1$. Bounded $|d|$ is still possible under the inequalities if $h$ absorbs the required growth. Excluding that regime, or turning the finiteness claims into explicit bounds, requires further work.

## 7. Checks and dependencies

Run with Python 3 and SymPy, with assertions enabled.

~~~sh
python3 check_multiplicity_integral.py > /tmp/check_multiplicity_integral.out
diff -u check_multiplicity_integral.log /tmp/check_multiplicity_integral.out
~~~

The [script](check_multiplicity_integral.py) and [output](check_multiplicity_integral.log) check sample polygon areas, minima, lattice counts, prime-pair sums, valuation identities, endpoint overlaps and the symbolic square completions. The proof is analytic and algebraic. These finite checks cannot establish the curve lemma or the limiting argument. Sections 2–5 are independent of previous computational exclusions. Only the comparison in section 6 uses earlier results about $d$ and $D$.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
