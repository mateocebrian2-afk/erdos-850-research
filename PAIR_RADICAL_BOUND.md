# Pair radicals and reduced differences in Erdős problem 850

Mateo Cebrian Fraile · 21 December 2026 · Computer-assisted partial result

Suppose $1\le x<y$ and $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$. Write $\operatorname{rad}(m)$ for the product of distinct prime divisors, with empty product 1.

**Theorem.** For any two different positions $j,k$ in the triple,

$$\operatorname{rad}((x+j)(x+k))>2\,000\,000.$$

For any position $i$, reduce $(y+i)/(x+i)=a_i/b_i$ to lowest terms, and write $h_i=a_i-b_i=(y-x)/\gcd(x+i,y+i)$. Then

$$\operatorname{rad}(h_i)>1\,000\,000.$$

The stronger inequality $\operatorname{rad}(h_i)>2\,000\,000$ holds if $i=1$, if $x$ is odd, or if $h_i$ is even. In particular any integral quotient must exceed 1,000,001. No bound on either start is assumed.

## Reduction to pair radicals

Let $j,k$ be the two positions other than $i$. For a prime $p$ of $x+j$, we have $p\mid y+j$, hence $p\mid y-x$. Unless $p\mid i-j$, we also have $p\nmid x+i$, so $p\mid h_i$. The same holds for $k$. Only 2 can be lost, and only for two even endpoints. Thus the complementary pair radical divides $\operatorname{rad}(2h_i)$ and divides $\operatorname{rad}(h_i)$ in each of the stated stronger cases. The corollary follows. This argument allows the three fractions to have different denominators.

## Enumerating all centers

Put $N=2\,000\,000$. We enumerate every integer $X>1$ with $R=\operatorname{rad}(X^2-1)\le N$. Put $D=\mathrm{sf}(X^2-1)$, the product of primes of odd valuation, and $C=R/D$. Here $D>1$ since $X^2-1$ is strictly between consecutive squares. Both $D,C$ are squarefree and coprime.

We use Sections 2 and 4 of [the smaller-start proof](SMALLER_START_BOUND.md), independently of its numerical bound. In brief, $X^2-1=DC^2Z^2$ with all primes of $Z$ dividing $DC$. [Størmer's theorem](https://kam.mff.cuni.cz/~klazar/stormer.pdf) forces the fundamental solution for $DC^2$. If

$$A_n+B_n\sqrt D=(A+B\sqrt D)^n$$

comes from the fundamental positive solution for $D$, the only possible $X$ is $A_n$ at the least $n\ge1$ with $C\mid B_n$. This index is the least common multiple of the first indices for the primes of $C$, computed exactly as in the linked proof.

For each squarefree $D$ from 2 to $N$, strip from $B$ all copies of primes of $D$. Let $E$ be the radical of the remaining integer. Since $B\mid B_n=CZ$, necessarily $E\mid C$. Trial division may stop with rejection once the next possible prime times the accumulated radical would exceed $\lfloor N/D\rfloor$ and a nontrivial remainder remains. Enumerate every squarefree multiple $C$ of $E$ up to that cap coprime to $D$. Failure to obtain a fundamental solution within the computational budget aborts the run.

For $n=1$ the support test has already succeeded. Otherwise compute

$$T=\prod_{p\mid R}p^{v_p(B_n)}.$$

The program raises the unit to power $n$ modulo successive powers of each $p$ until the second coefficient is nonzero. This terminates because $B_n>0$. It avoids constructing very large coefficients containing irrelevant primes. Every genuine center has $T=B_n$, so $1+DT^2$ must be a square. Keep its positive square root if integral. The program also checks directly that the radical of the square minus one is exactly $R$. These checks ensure that every retained center is genuine, even without assuming that passing the square test by itself certifies $T=B_n$.

## Recovering and comparing pairs

For a gap of two take $(X-1,X+1)$. For a gap of one use $((X-1)/2,(X+1)/2)$ when $X$ is odd. Conversely every such positive pair arises this way. In the adjacent case multiplication of its product by 4 preserves its radical since one member is even. Each pair is grouped by gap and its two **ordered** radicals, obtained using the already known prime divisors of $R$.

Every two distinct pairs in one group, with smaller entries $z<s$, are tested. For gap two the missing entries are $z+1,s+1$. For gap one test both $z+2,s+2$ and $z-1,s-1$ where positive. Each test recomputes radicals directly by trial division. An equality would abort the run. As all tests fail to extend the matches, no solution can have any pair radical at most $N$. This proves the theorem.

## Reproduction

Use Linux with CPython 3.10+ and assertions enabled. Keep the scripts together with verify_smaller.py and crosscheck.py.

~~~sh
python3 pair_radicals.py 2000000 7 > run.log && diff -u pairs.log run.log
python3 check_pairs.py > small.log && diff -u check_pairs.log small.log
~~~

The small comparison computes fundamental solutions directly for all 2,217 nonsquare coefficients $RC$ with squarefree $R\le1000$ and $C$ a proper divisor of $R$. It recovers exactly the same 122 centers. A second check factors both neighbors for every center from 2 through 100,000 under this small radical limit. The full proof relies on the exhaustive run above.

## Full run and a consequence for the common difference

The full run visits 1,215,876 squarefree values of $D$ and retains 6,723 after the initial support restriction. It examines 1,440,325 choices of $(D,C)$, recovering 7,159 centers. The largest is 602,654,095 with radical 563,178. The 10 adjacent matches and 23 gap-two matches give 43 failed extensions. The log lists gap type, ordered radicals and the two starts of each match. These are counts of unordered pairs of different starts, including all three comparisons for a group of size three.

Let $L=\operatorname{rad}(x(x+1)(x+2))$. Then $L\mid\operatorname{rad}(y-x)$ since every prime at any matching position divides the difference. Each odd prime in $L$ occurs in exactly two of the three pair radicals. The prime 2 occurs in two when $x$ is odd and all three when $x$ is even. Their product is therefore $L^2$ or $2L^2$, respectively. Applying the theorem to all three gives

$$\operatorname{rad}(y-x)\ge L>2\,000\,000\,000.$$

For odd $x$ the last lower bound strengthens to $(2\,000\,000)^{3/2}$. These restrictions concern prime support, and do not resolve the unrestricted problem.

Mateo Cebrian Fraile directed the project. ChatGPT developed the proof and code with adversarial review by a separate AI agent. External review and assessment of priority are pending. The method uses classical Pell theory and Størmer's theorem. For other searches see [RELATED_WORK.md](RELATED_WORK.md).
