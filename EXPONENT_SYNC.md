# Synchronizing one coordinate outside a set of primes of finite reciprocal sum

22 December 2026 · Erdős #850 · Research argument for review

This continues [the one-internal-prime question](ONE_INTERNAL.md). Section 1 gives a sufficient criterion without Skolem's conjecture. Section 2 checks a finite range of exponent moduli for the 16 earlier witnesses. **The computation does not establish the infinite hypothesis of Section 1.**

## 1. A restriction on possible counterexamples

Use the finite supports $S_i$ of $x+i$, their union $P$, and external primes $q\notin P$ as before. An exponent system $E_{ip}$ consists of a compatible residue modulo every positive integer for each $p\in S_i$, i.e. elements of $\widehat{\mathbb Z}$. At an external prime put

$$Y_i(q)=\prod_{p\in S_i}p^{E_{ip}\bmod(q-1)}\pmod q.$$

Assume these are consecutive, $Y_j(q)-Y_i(q)=j-i$ in $\mathbb F_q$, at every external prime. Only squarefree external moduli are needed below.

**Proposition.** Choose one index $i$ and any positive integer $A$ supported in $S_i$. Form the set of odd primes

$$\mathcal B=\{r:\ E_{ip}\not\equiv v_p(A)\pmod r\text{ for some }p\in S_i\}.$$

If $\sum_{r\in\mathcal B}1/r<\infty$, then $t=A-i\ge1$, the integers $t+j$ are supported in $S_j$, and all the $E_{jp}$ are their actual valuations, including at every prime power. No parity assumption on $A$ is required.

Thus a nonintegral system must disagree with **every** fixed supported integer on each coordinate over a set of primes with divergent reciprocal sum. Infinitely many disagreements alone would be a weaker requirement.

### A bound for exceptional progressions

Measure sets of primes up to $X$ by the sum of their reciprocals divided by $\log\log X$. For any $d\ge2$,

$$
\sum_{q\le X,\ q\ {\rm prime},\ q\equiv1\bmod d}1/q
\ll (1+\log\log X)/\varphi(d)\qquad (X\ge 3).
$$

Below $2d$ there is at most one term. On $[2^j d,2^{j+1}d)$ for $j\ge1$, apply the [Brun–Titchmarsh inequality, Lemma 11.1](https://math.dartmouth.edu/~carlp/aks240817.pdf) at the upper endpoint and divide by the lower endpoint. This gives $O(1/((j+1)\varphi(d)))$ per interval, proving the bound with a uniform constant. Consequently a tail of forbidden progressions with convergent sum of $1/\varphi(d)$ has arbitrarily small upper weight. Finite Chebotarev sets have the usual Frobenius proportions in this weighting by partial summation, using the prime-counting form of [Chebotarev's theorem](https://encyclopediaofmath.org/wiki/Chebotarev_density_theorem).

### Transfer from the selected position

Enlarge $\mathcal B$ by the odd members of $P$. Fix any odd prime $r$ outside the enlarged set. Seek primes $q$ with the following conditions.

* $q\equiv-1$ modulo 8 and all odd members of $P$.
* $q-1$ is squarefree, divisible by $r$ and divisible by no member of $\mathcal B$.

For any finite truncation of the exclusions, including $r^2\nmid q-1$, these are CRT conditions of positive density. Their densities are bounded away from zero for fixed $r$. Outside the fixed primes the permitted fractions are $1-1/(s-1)$ for odd $s\in\mathcal B$ and $1-1/(s(s-1))$ for other odd primes $s$. Both products converge to positive numbers. The tail bound above gives positive lower weight with all exclusions imposed.

We may in addition require any fixed positive rational $Z$ that is not an $r$-th power in $\mathbb Q$ to be a non-$r$-th power modulo $q$, omitting the finitely many bad reductions. Indeed $K=\mathbb Q(\zeta_r,Z^{1/r})$ has degree $r$ over $\mathbb Q(\zeta_r)$. A root in the cyclotomic field would put the positive real root there. Its conjugates would all be real since complex conjugation is central in an abelian extension. For odd $r$ it would be rational, a contradiction. The extension over the cyclotomic field is Galois of degree dividing the prime $r$, proving the degree claim. Conjugation inverts this cyclic group, so the commutator subgroup contains it. Thus the intersection of $K$ with any cyclotomic field containing $\zeta_r$ is precisely $\mathbb Q(\zeta_r)$. Over each permitted finite CRT automorphism, $r-1$ of the $r$ extensions act without a fixed root. This is a union of conjugacy classes, giving the same extra factor $(r-1)/r$ at every truncation. The tail argument still applies.

For these $q$, every base in $S_i$ is a square modulo $q$ by quadratic reciprocity and the condition at 8. Its order divides $(q-1)/2$, a product of distinct good odd primes. Hence $Y_i(q)=A\bmod q$. Write $N_j=A+j-i$. No $N_j$ is zero, since all $Y_j$ are units. As the three integers are consecutive and one positive, they are all positive.

Take $a_j=\prod_{p\in S_j}p^{E_{jp}\bmod r}$. Then $a_j/N_j$ is an $r$-th power modulo every such $q$, since $Y_j(q)=N_j\bmod q$ and $r\mid q-1$. The preceding non-power condition forces it to be an $r$-th power in $\mathbb Q$. This works for every good odd $r$. No prime outside $S_j$ can have positive valuation in $N_j$, as this valuation would be divisible by infinitely many primes. Moreover $E_{jp}=v_p(N_j)\bmod r$ for all good odd $r$.

### Recovering all prime powers

Put $\Delta_{jp}=E_{jp}-v_p(N_j)$. For any $\epsilon>0$ there is a fixed integer $D$ such that outside a set of primes $q$ of upper weight at most $\epsilon$, all ratios $Y_j(q)/N_j$ have order dividing $D$. To see this, treat 2 as exceptional too. For primes $s$ beyond a large cutoff, exclude $s\mid q-1$ for exceptional $s$ and $s^2\mid q-1$ for the others. The two tails are small by the bound above. For each of the finitely many small $s$ exclude a sufficiently high $s$-power dividing $q-1$. Take $D$ the product of those small prime powers. The remaining factors of $q-1$ divide every $\Delta_{jp}$.

For fixed $D$ and adjacent $A'=N_j$, $C'=N_{j+1}=A'+1$, the polynomials

$$X^D-1,\qquad (A'X+1)^D-(C')^D$$

have only the root 1 in common over $\mathbb C$. Indeed equality in $|A'X+1|\le A'+1$ forces $X=1$. Divide both by $X-1$. The quotients are coprime over $\mathbb Q$, so Bézout's identity after clearing denominators excludes a common root modulo all but finitely many primes. The ratios must therefore be 1 outside the exceptional set and finitely many more primes. Letting $\epsilon$ tend to zero shows $Y_j(q)=N_j$ simultaneously on a set of weight one.

Suppose some difference vector is nonzero modulo $n$. Set $d=2n$ and $Z=\prod_{p\in S_j}p^{\Delta_{jp}\bmod d}$. It is not a rational $n$-th power. It cannot have a $d$-th root in $\mathbb Q(\zeta_d)$, since the positive root would have only real conjugates, necessarily its two possible signs. Its square would then be rational. A nonidentity automorphism of the splitting field fixing $\zeta_d$ fixes no root. Chebotarev supplies positive weight of primes $q\equiv1\bmod d$ with $Z$ not a $d$-th power modulo $q$. But $Y_j(q)=N_j$ makes $Z$ a $d$-th power there. This contradiction proves the proposition.

### Consequence for the mixed test

If every test at $Bm$ passes for fixed internal $B$ and squarefree external $m$, choose witnesses for successive products of the first external primes and take a diagonal subsequence stabilizing all exponent residues modulo each fixed integer. This gives a system as above, retaining the prescribed parities. If the reciprocal-sum hypothesis holds at one position, the proposition gives a subset witness. At $p^k\mid B$ with $p\in S_i$, the neighboring coordinate uses only units at $p$ and its exponents stabilize modulo $\varphi(p^k)$. Therefore the original products at $i$ eventually agree with $t+i$ modulo $p^k$. This precludes every marked deficiency of [the earlier note](ONE_INTERNAL.md) whose marked power divides $B$.

In particular, when there is no suitable subset witness, for any fixed comparison integers at the three positions and any finite budget $C$, some finite external product forces **every** passing vector at $Bm$ to exceed $C$ in reciprocal disagreements on **each** position. Here one can count only primes up to some finite cutoff. Otherwise use the first $j$ external primes and count disagreements up to $j$, pass to a subsequence with the same low-cost position and take a diagonal limit. Every partial sum is at most $C$, contradicting the proposition. This corollary allows the possibility that the modulus rejects all products.

## 2. Finite synchronization through 10,000

For each of the 16 earlier $(x,t)$ there is an explicit squarefree external modulus forcing **every exponent at every position** to agree with the corresponding valuation of $t+i$ modulo

$$\operatorname{lcm}(1,2,\ldots,10000).$$

Use the product of primes through 331 and all primes in the [lifting log](exponent_sync.log), omitting all primes of $P$ for that case and removing duplicates. This is a finite result about all passing vectors. There are 122 exponent positions across the cases. The exponent modulus has 14,447 bits. The [generator and verifier](exponent_sync.py) first reruns the [previous seed](one_internal.py), giving divisibility of all exponent differences by 60060.

For each subsequent prime power $v=r^k$, choose external primes $q=vd+1$ with $r\nmid d$ and $d$ dividing the previously guaranteed exponent modulus. In the odd stages all coordinates agree modulo $v/r$ as well. Write each difference as $(v/r)w_p$. Then $d\mid w_p$, so the ratio of each product to $t+i$ modulo $q$ is an $r$-th root of unity. Enumerate these roots on the first coordinate and retain $q$ for this case only if $t\bmod q$ is the unique possible start across the three coordinates.

For a retained prime choose a generator $b$ of the $r$ roots and label $p^{(q-1)/r}=b^{c_p}\bmod q$. The ratio is 1, giving $\sum_p c_p w_p=0\bmod r$ after multiplying by $d$. Check full column rank separately on each support across all the primes retained for this case. This proves divisibility by $v$.

**The prime 2.** Run the dyadic stages last from $v=8$ through 16384, keeping one fewer factor of 2 for base 2 than for odd bases. For odd bases write the difference as $(v/2)w_p$. For base 2 write it as $(v/4)w_2$. Here $d$ is odd and divides each $w_p$. Since $q\equiv1\bmod8$, the coefficient for base 2 uses $2^{(q-1)/4}\in\{1,-1\}$, with the others using $p^{(q-1)/2}$. The same rank argument gains a factor of two for every base. The last stage gives the required 8192 for base 2.

Run from the repository root with assertions enabled.

~~~sh
python3 exponent_sync.py > reproduced.log
diff -u exponent_sync.log reproduced.log
g++ -O3 -std=c++17 audit_exponent_sync.cpp -o audit_sync
./audit_sync < exponent_sync.log
~~~

The [second checker](audit_exponent_sync.cpp) starts at 60060. It verifies the 1,274 lifting stages via a separate prime sieve, direct intersections of translated root sets and rank on the transposed matrices. It checked 10,016 distinct lifting primes up to 3,774,811 and 386,794,512 translated triples, with full rank in all 48 systems at every stage. The first two integers on each numerical log line give $v,r$ and the remaining integers are the auxiliary primes.

The calculations give no estimate on the exceptional reciprocal sum beyond this finite range. In particular no increase in the smaller-start bound, proof of general mixed separation or solution of #850 follows. Prepared with ChatGPT for Mateo Cebrian Fraile's project. External review and novelty assessment pending.
