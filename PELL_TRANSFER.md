# Extending the three square cases in Erdős #850

22 December 2026 · Mateo Cebrián Fraile · Partial result for review

This extends [Luis Cebrian's PR 16](https://github.com/mateocebrian2-afk/erdos-850-research/blob/47dcaa2887/SQUARE_PELL.md) (hereafter SP) and uses the three patterns from [PR 15, section 5](https://github.com/mateocebrian2-afk/erdos-850-research/blob/6c18c8be47/SHARP_RANK.md). Nothing below requires the proposed density estimate in PR 15. We use the fundamental-unit and divisibility arguments of SP, sections 1–2.

Two distinct positive starts match if they have the same prime divisors at each of offsets 0, 1, 2. Use the single-term core
$D(n)=\prod_{p^e\parallel n}p^{1+((e-1)\bmod 2)}$.
Thus $n=D(n)b^2$ with every prime of $b$ dividing $D(n)$. This is different from the squarefree part of the triple product.

| Row | Special term | $k$ | $c$ | $h$ | $T$ |
|---|---|---:|---:|---:|---:|
| A | $y+1=v^2$ | 2 | 1 | -1 | $v$ |
| B | $y+2=v^2$ | 0 | 1 | 2 | $v$ |
| C | $y+2=2v^2$ | 1 | 2 | 2 | $2v$ |

**Finite theorem.** In each row, $D(y+k)\le10^7$ rules out any partner of $y$, smaller or larger. There is no square-quotient restriction on the partner. The three rows give 9,221 tagged entries and 9,217 distinct starts. SP obtained 2,912 starts at $10^6$. These are sparse sets and some were already covered by other searches.

**Analytic theorem.** For each row we construct infinitely many smaller starts $x$ for which the coprime auxiliary solution in SP cannot exist, yet no larger partner can realize **any** of the three patterns with its indicated square quotient $(y+k)/(x+k)$. The forced common divisor in the auxiliary equation can be arbitrarily large.

## 1. Restricting the other two positions

Write $D=D(y+k)$ and $y+k=Db^2$. If a smaller partner $x$ satisfies the square-quotient condition, equal supports and equal exponent parities imply $x+k=Da^2$ for some $1\le a<b$ supported on $D$. For $i\ne k$ every odd prime of $y+i$ divides the difference $D(b^2-a^2)$ and cannot divide $D$, since it would divide $i-k$. The prime 2 may divide the gap between the endpoints. We retain a factor of 2 in the general necessary condition

$$
\operatorname{rad}\left(\prod_{i\ne k}(y+i)\right)\mid 2(b^2-a^2).
$$

The factor 2 permits a change of endpoint valuations when $D$ is even. The computational test strips both 2 and the primes of $b^2-a^2$.

## 2. An obstruction when coprimality is impossible

Fix a row and choose any $j\ge1$. Use the following $b=p^e$ and congruences for an even positive integer $t$. Choose a prime $q>b^2$ distinct from all displayed small primes, and require $q\mid t$.

| Row | $b$ | Further conditions |
|---|---|---|
| A | $13^{4j}$ | $t=0\bmod3,\ t=1\bmod5$ |
| B | $7^{10j}$ | $t=1\bmod3,\ t=0\bmod11$ |
| C | $7^{4j}$ | $t=0\bmod3,\ t=2\bmod5$ |

Also impose $v_p(t^2-h)=2e+1$. A simple root exists modulo $p$ since $5^2=-1\bmod13$ and $3^2=2\bmod7$. Lift to $p^{2e+1}$ and choose a lift that fails at the next power. These are compatible CRT conditions. Let

$$
D=\frac{t^2-h}{c b^2},\qquad x=D-k,\qquad y_*=Db^2-k.
$$

There are infinitely many such $t$ with $D$ cube-free. Indeed fix a progression with step $J$ equal to the product of the chosen prime-power moduli (including 2). At $p$ the valuation of $D$ is 1. At 2 it is respectively 0, 1, 0. At $q$ and the remaining prescribed odd primes it is zero by substitution. For primes $\ell\nmid J$ at most two classes of the progression parameter modulo $\ell^3$ are forbidden, since the roots are simple. Avoiding these for $\ell\le B$ leaves density at least $\prod_{\ell\ge3,\ \ell\ {\rm prime}}(1-2/\ell^3)>0$. Among the first $N$ parameters the tail costs $O(N/B^2+N^{2/3})$ by summing $2(N/\ell^3+1)$ up to $O(N^{2/3})$, as $D=O(N^2)$ for this fixed progression. Choose $B$ large first. We may thus take arbitrarily large positive starts.

Now $(t,b)$ is a supported solution of $t^2-cDb^2=h$. By SP every positive solution $(t',w)$ of $t'^2-cDw^2=h$ has $b\mid w$. Since $p\mid D=x+k$, no such $w$ is coprime to $x+k$. Nonetheless a larger partner in this row with a square quotient must have core $D$, hence must be $y_*$ by uniqueness in SP. This candidate fails. The prime $q$ divides its special term, is odd and does not divide $D$. A match would force $q\mid b^2-1$ by section 1 with $a=1$, contrary to $q>b^2$.

The same construction works with $p$ replaced by a squarefree product $P$ of arbitrarily many odd primes away from $3,5,11$ at which $h$ is a square. Impose valuation $2e+1$ separately at every factor of $P$, with $b=P^e$. The two small congruences in the table are unchanged because $b^2$ is 1 modulo each of their primes by Fermat's theorem. For $h=-1$ a new prime can be obtained from $(2N)^2+1$ and for $h=2$ from $2N^2-1$, where $N$ contains the forbidden and previously chosen primes. In the latter case $(2N)^2$ is 2 modulo each new prime. Thus $P$ divides both $D$ and every $w$, as claimed.

To exclude the other rows, substitution in the table gives respectively

* A gives $5\mid x$ and $3\mid x+1$.
* B gives $11\mid x+2$ and $3\mid x+1$.
* C gives $3\mid x+2$ and $5\mid x$.

At a prime of $x+2$ the A condition requires $-1$ to be a square, impossible at 3 and 11. At a prime of $x$ the B condition requires 2 to be a square, impossible at 5. At a prime of $x+1$ the C condition requires 2 to be a square, impossible at 3. This finishes the analytic theorem. It leaves other patterns open.

## 3. Finite proof and reproduction

For each core use the fundamental positive integral unit $U+V\sqrt{cD}$ of SP, section 1. Compute $b^2=(U+1)/(2D)$ in A and $b^2=(U-1)/(cD)$ in B and C. Check integrality, square, support and $T$ exactly. [The enumerator](slope_pell.cpp) changes Luis's program only to divide the range $2\le cD\le2\cdot10^7$ into disjoint residue classes. The [driver](pell_transfer.py) checks the output including core, worker assignment and uniqueness, and independently reconstructs all tags through $y=10^7$ by trying square roots.

For a separate check on the narrower square-quotient patterns, $b=1$ eliminates 8,466 tags. For the other 755, enumerate all admissible $a<b$ and strip the allowed primes in section 1 from the other two terms. Each comparison leaves a nontrivial remainder.

For the full finite theorem [pell_all.py](pell_all.py) uses the [existing exact verifier](verify_smaller.py) with trial factorization replacing its interval sieve. The [smaller-start proof](SMALLER_START_BOUND.md) is symmetric in the two starts in these steps. A singleton support is excluded by its section 1. Otherwise enumerate parity differences in the kernels of the three quadratic-character matrices at the odd primes of other positions. The three squareclasses must be distinct by Størmer. Convert to partner squarefree parts and test the three terms together modulo 32, 5, 7, 13 and 17. On every surviving triple of parts, use the fundamental solution and first permissible index for each pair as in sections 2–4 of that proof. A failed support or modular comparison for any pair suffices. Exhausting the step budget without a contradiction is a failure of the run. There were 2,245 singleton exclusions, 6,367 local exclusions and 605 starts requiring Pell checks.

~~~sh
g++ -O3 -std=c++17 slope_pell.cpp -lgmpxx -lgmp -o slope_pell
python3 pell_transfer.py > repeat.log && diff -u pell_transfer.log repeat.log
~~~

Use Linux with GMP, 64-bit long and Python 3.10+ with assertions. See [log](pell_transfer.log). The proof and code were developed with OpenAI ChatGPT (GPT-6, Codex) for Mateo Cebrián Fraile, building on Luis Cebrian's work. Independent review is pending.
