# A local obstruction even with primitive exponent changes

Mateo Cebrián Fraile · Erdős #850 · Analytic result proposed for review

The [joint power tests](JOINT_DEGREES.md) finish a sample. Can one force two exponent gcds to have a common prime by requiring congruences at **all** support primes, together with a limited number of other primes? The following construction gives a negative answer in a precise model. It strengthens [the earlier parity obstruction](LOCAL_TRIPLE_BARRIER.md) by imposing **gcd 1 on each individual change vector**, and allowing the external primes to be chosen after the anchor is known.

## 1. Quantifiers

For every sufficiently large integer $k$ put $N=2^{k^6}$. There exists an odd positive integer $x$ with three squarefree entries $X_i=x+i$ each having at least $k$ distinct prime factors. Let $P$ be the union of their supports. **For every** set $S$ of at most $\lfloor k/2\rfloor$ additional primes below $N$, there are at least
$$
2^{3k-3|S|-O(\log k)}
$$
distinct triples of prescribed squarefree parts $F_i$ satisfying both statements below. The choices of $F_i$ may depend on $S$.

* No three consecutive positive integers with those squarefree parts and the specified exact supports exist.
* For every modulus supported on $P\cup S$, there are arbitrarily large individual integers $Y_i=X_i Z_i$ with the exact supports of $X_i$ and squarefree parts $F_i$, consecutive modulo that modulus. For each $i$ we have
$$
\gcd_{p\mid X_i} v_p(Z_i)=1 .
$$
Thus no ratio $Y_i/X_i$ is a perfect power of any degree greater than 1. In particular these local examples satisfy the [pairwise coprimality condition](THUE_RANK.md) simultaneously for every prime degree.

The witnesses may vary with the modulus. Even so, a subsequence can keep the changes compatible modulo every fixed exponent modulus in the limit, as detailed below. This is a result about necessary congruences. It supplies **no counterexample to #850**. It does not exclude using size, exact factorization, more external primes or one sufficiently large external prime.

## 2. Selecting primes with almost disjoint predecessor factors

We need the three blocks $A_i$ in [sections 2–3 of the earlier construction](LOCAL_TRIPLE_BARRIER.md), with one extra condition on the union $A$:
$$
\gcd(p-1,q-1)=2\qquad (p,q\in A,\ p\ne q).
$$
Here and below the three blocks have size $k$ each. The new choice of $N$ leaves $\log N$ polynomial in $k$.

Put $Z=2^{5k^4}$. Start with primes $N<p<2N$ congruent to 3 modulo 4 for which no odd prime $\ell\le Z$ divides $p-1$. There are at least $N/k^{70}$ such primes for large $k$. Here is a derivation to specify the sieve input.

Use odd Bonferroni truncation at the largest odd $m\le k$. For any product $d$ of at most $m$ distinct odd primes through $Z$, the restrictions $p=3\bmod4$, $p=1\bmod d$ select one reduced class modulo $4d$. We have $4d\le4Z^k<N^{1/3}$ eventually. By [Bombieri–Vinogradov, R. C. Vaughan, section 1, pp. 1–3](https://personal.science.psu.edu/rcv4/Bombieri.pdf), in the prime-counting version applied at $N,2N$, the sum of absolute errors for all these distinct moduli is $O(N/(\log N)^{20})$. The main term before truncation is
$$
\frac{\operatorname{Li}(2N)-\operatorname{Li}(N)}2
\prod_{3\le\ell\le Z,\ \ell\ {\rm prime}}\left(1-\frac1{\ell-1}\right).
$$
Indeed the class densities are $1/(2\varphi(d))$. Put $\lambda=\sum_\ell1/(\ell-1)$ over the same primes. The Euler-product bound $\sum_{\ell\le Z}1/\ell\le e\log(1+\log Z)$ gives $\lambda\le30\log k$ for large $k$. Thus the product is at least $\exp(-2\lambda)\ge k^{-60}$. The absolute tail of its expansion past $m$ is at most $\sum_{j>m}\lambda^j/j!=o(k^{-60})$. With $\log N=k^6\log 2$ this proves the stated lower bound.

Make a graph on these $n$ candidates. Join $p,q$ if they have an odd common divisor of their predecessors, or if $v_p(q^{p-1}-1)>1$ or the corresponding reversed condition holds. For fixed $p$ there are $O(k^6)$ prime factors of $p-1$, all odd ones above $Z$, so the first condition gives $O(k^6(N/Z+1))$ neighbors. For the other conditions there are $O(n\sqrt N)$ edges in total. Indeed for fixed $p$ the products of unordered pairs of distinct exceptional $q$ are distinct integers below $4N^2$ in $p-1$ root classes modulo $p^2$, each with bounded multiplicity. This gives $O(\sqrt N)$ exceptional $q$ in that direction.

The random ordering bound $n/(1+\text{average degree})$ gives an independent set larger than $2^{3k^4}$ for large $k$, since $Z=2^{5k^4}$. All its primes have the extra gcd property. As in the earlier construction, use the quadratic-residue tournament on primes 3 modulo 4, extract a transitive set of $3k^4$ vertices, and choose $k$ primes from each successive block of $k^4$. Writing $B_i=\prod_{p\in A_i}p$, one can ensure
$$
B_j u\not\equiv j-i\pmod p
\quad(p\in A_i,\ i\ne j,\ 1\le u\le k^2)
$$
by the same sampling bound $6k^3/(k^4-k+1)<1$. All cross-block Legendre symbols are constant for each ordered pair of blocks.

## 3. Completing the anchor before choosing external primes

Write $M=B_0B_1B_2$. Choose $x_0$ in $[0,4M)$ with $x_0=1\bmod4$ and $x_0=-i\bmod B_i$. Apply [section 3 of the earlier proof](LOCAL_TRIPLE_BARRIER.md#3-completing-an-actual-squarefree-triple) **with no external primes** to $x=x_0+4Mh$, $1\le h\le M^2$. It gives squarefree $X_i$, only $O(\log k)$ primes in $P\setminus A$, and $p\nmid q-1$ for every $p\in A$, $q\in P\setminus A$. The estimates there remain valid with $\log M=O(k^7)$ in place of $O(k^5)$: the sum of reciprocal primes remains $O(\log k)$ and $k(1+\log M)/N=o(1)$. The large residual prime estimate still uses the avoidance of the $u\le k^2$ residues above.

Now allow any $S$ in section 1. Put $R=(P\cup S\cup\{2\})\setminus A$. We have $|R|\le |S|+O(\log k)$. Since $S$ is below $N$, it preserves $p\nmid q-1$ for $p\in A,q\in R$. The same nondivisibility holds between distinct selected primes by their common interval.

## 4. Simultaneous primitive changes

Fix a position $i$. Use only the $k$ primes in $A_i$ as bases for $Z_i$. At depth $a\ge1$ put
$$
D_i(a)=\prod_{q\in R}q^a\prod_{p\in A\setminus A_i}p.
$$
Let $G$ be the group generated by these bases modulo $D_i(a)$ and $T$ its exponent. Let $L_i$ be the integer vectors of exponents giving the identity there. For any prime $r$, the image of $L_i$ modulo $r$ is exactly the kernel of the map $\mathbf F_r^k\to G/G^r$ induced by the bases. A product in $G^r$ can be corrected by subtracting an $r$-multiple of an exponent vector. Since $|G/G^r|=|G[r]|$, count elements killed by $r$.

* For $r=2$ there are at most $2^{|R|+2}$ possibilities by [the sign argument](LOCAL_TRIPLE_BARRIER.md#4-many-fixed-parity-choices). The components in $R$ contribute at most $2^{|R|+1}$, and the other selected components have at most two simultaneous sign patterns.
* For every odd $r$, each prime power in $R$ contributes at most $r$ by the structure of its unit group. Among *all* selected foreign primes at most one has $r\mid p-1$, by the new gcd condition. Thus there are at most $r^{|R|+1}$ possibilities.

Consequently every image has dimension at least $k-|R|-2$. For parity the images decrease with $a$ and stabilize. Choose once and for all any nonzero parity in their intersection except the all-ones vector. This gives at least $2^{k-|R|-2}-2$ choices per block.

For a fixed depth choose a vector in $L_i$ with that parity and nonzero reduction modulo every odd prime dividing $T$. To see simultaneous feasibility, choose one vector in $L_i$ for each prescribed reduction and take an integer linear combination with coefficients equal to 1 at the corresponding prime and 0 at the others by CRT. This includes the prime 2 whether or not $2\mid T$.

We still need the higher powers of the selected primes. Require
$$
y=x\bmod q^a\quad(q\in R),\qquad y=-j\bmod p^a\quad(p\in A_j).
$$
At a foreign $p\in A_j$, the desired value $(i-j)/X_i$ of $Z_i$ is 1 modulo $p$. Set
$$
B=2\operatorname{lcm}_{q\in P\cup S\cup\{2\}}(q-1)
   \prod_{q\in R}q^{a}.
$$
This is divisible by $T$ and coprime to every selected prime. For odd primes dividing $B$ but not $T$, nonzero reductions can also be required in the preceding CRT step since $T\mathbf Z^k\subset L_i$.

Add $B$ times an integer vector of corrections. For each foreign $p$ first arrange that the first coordinate of the **resulting** exponent vector equals 1 modulo $p$. Use the second coordinate to attain the required value of $Z_i\bmod p^a$. Indeed for the second base $g$ we have $p-1\mid B$, $p\nmid B$ and $v_p(g^B-1)=1$, so $g^B$ generates the group of units equal to 1 modulo $p$, by lifting. This fixes the correction modulo $p^{a-1}$, or imposes no condition for $a=1$. At each own selected prime just prescribe first coordinate 1 modulo that prime. These prescriptions on the correction vectors are independent by CRT modulo the distinct $p^a$.

The resulting vector is nonzero modulo every prime dividing $L=B\prod_{p\in A}p^a$. Adding multiples of $L$ to individual entries preserves the congruences at every unit component and the parity. Make the first entry positive and at least $a$. At every prime divisor of that entry outside $L$, make the second entry nonzero by CRT, possible since $L$ is a unit there. Increase all other entries as necessary to at least $a$. No prime now divides every entry. This proves gcd 1 and makes each product vanish at its own selected prime powers. The entries and products can be taken arbitrarily large. Perform this construction separately in all three blocks, with the same $y$ residues.

## 5. Removing actual solutions and interpreting the result

Since $X_i$ is squarefree the chosen parity deletes precisely its indicated primes from $F_i=\operatorname{sf}(Y_i)$. For any fixed first two $F_i$ at most one last choice can occur at an actual start with these supports, by [Størmer's pair argument](PAIRWISE_SUPPORT_RANK.md). Deleting it if necessary and multiplying the remaining counts gives the bound in section 1.

For fixed surviving $F_i$, take one witness at each depth. Successively extract subsequences on which the finite vectors of changes are constant modulo $2!,3!,4!,\ldots$ and take a diagonal subsequence. This fixes compatible exponent residues of all orders, with nonzero changes at each coordinate modulo every prime. Each fixed depth of the required numerical congruences still holds eventually. The limit need not be an integer solution.

Thus a proof that tries to force a common prime divisor of two change gcds must use information beyond these local tests. In particular, increasing the number of power classes alone cannot suffice here. The restriction on $S$ matters, and the proof does not give a single false pattern that survives every possible set of external primes.

Developed with OpenAI ChatGPT (GPT-6, Codex). This is an analytic extension of the earlier construction. Independent review and assessment of priority are pending.
