# A smaller-start bound for Erdős problem 850

Mateo Cebrian Fraile · 21 December 2026 · Computer-assisted partial result

**Theorem.** Suppose $1\le x<y$ are integers and $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$. Then $x>10^7$. There is no upper bound on $y$ in the hypothesis.

Here rad is the product of distinct prime divisors. Write $\mathrm{sf}(n)$ for the product of primes with odd exponent, with both products equal to 1 at 1. Let $S_i$ be the set of primes of $x+i$. The point of the proof is to replace the infinite possible exponents in $y+i$ by finite parity choices, then to test at most one Pell solution for each pair of positions and choice. No earlier numerical height bound is assumed.

## 1. Initial exclusions

The case $x=1$ forces $y=1$. The following known prime-power exclusion appears in [Project OMEGA-850](https://github.com/Epiqplayz/erdos-850-radical-triples/blob/8ec5dab4eb892f4d81906c6991c3174946d546a8/paper/erdos850_omega_paper.tex). See also [Chowdhury](https://github.com/saajidchowdhury/erdos-850/blob/6a8d9b11e92fa9b4fd4666a0f19117096a27a1bf/paper.tex).

If $S_i$ is a singleton, write $x+i=p^a$, $y+i=p^b$, $1\le a<b$. For $i=0,1$, a primitive prime divisor of $p^{2b}-1$ divides $p^b+1$ and cannot divide $p^a+1$. This contradicts the next coordinate. By Zsigmondy's theorem the sole exception here is $(p,b)=(2,3)$. For $i=0$ the pairs $(2,8),(4,8)$ fail at position 2. For $i=1$ the pairs $(1,7),(3,7)$ fail at position 0.

For $i=2$ use a primitive divisor of $p^b-1$ against $p^a-1$. The exception $(p,b)=(2,6)$ gives $y=62$ and $x$ among $2,6,14,30$, all missing 31. In the other exception $b=2$ and $p+1$ is a power of two. Then $a=1$, $p$ is odd and $\gcd(p-2,p^2-2)$ divides 2. The odd $x=p-2$ cannot have the same support as $y=p^2-2>1$.

## 2. A unique candidate per pair

For either start $t$ and positions $i<j$, put $R=\prod_{p\in S_i\cup S_j}p$ and $D=\mathrm{sf}((t+i)(t+j))$. Set $X=2(t+i)+1$ for adjacent positions and $X=t+1$ for the endpoints. Then $X^2-1$ is respectively four times the pair product or the pair product itself. The adjacent product is even. Thus in both cases its transformed radical is $R$ and its squarefree part is $D>1$, since $X^2-1$ lies strictly between consecutive squares.

Put $C=R/D$ and $d=DC^2$. Every prime of $R$ occurs in $X^2-1$ to at least the exponent in $d$, which is 1 for an odd valuation and 2 for an even one. Thus

$$X^2-dZ^2=1,\qquad Z>0,\qquad \operatorname{rad}(Z)\mid R=\operatorname{rad}(d).$$

By [Størmer's theorem, Klazar Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf), this must be the fundamental positive solution for $d$. In particular $R,D$ and the positions determine $t$ uniquely.

## 3. Covering all parity choices

Put $w_i=\mathrm{sf}((x+i)(y+i))$. If $w_i=w_j$ then the two pair products have the same squarefree part, contradicting uniqueness. Thus the three $w_i$ must be pairwise distinct.

Each $w_i$ is a squarefree divisor supported on $S_i$. For every odd $q\in S_j$ with $j\ne i$, we have $(x+i)(y+i)\equiv(i-j)^2\not\equiv0\pmod q$. Therefore the Legendre symbol of $w_i$ at $q$ is positive. Encode the negative signs of the primes in $S_i$ as bits in a row. The possible subsets lie in the binary kernel of these rows. The verifier eliminates the highest set bit of each row, then solves for pivots in increasing order for each free variable. All XOR combinations give the whole kernel. If fewer than two kernels have positive dimension, at least two values are forced to be 1.

For every distinct triple in the Cartesian product compute $F_i=\mathrm{sf}(\mathrm{sf}(x+i)w_i)$, necessarily $\mathrm{sf}(y+i)$. For each modulus $32,5,7,13,17$, enumerate residues $F_i u^2$ for all residues $u$, requiring divisibility by the underlying prime precisely when it belongs to $S_i$. Keep the triple only if these sets admit three consecutive residues in order at every modulus. Any actual $y$ passes these necessary conditions.

## 4. Testing the unique candidate without constructing its full size

For a surviving triple take $D=F_i F_j/\gcd(F_i,F_j)^2$ for each pair. Reject $D=1$ by Section 2. Write

$$A_n+B_n\sqrt D=(A+B\sqrt D)^n,$$

where $(A,B)$ is the fundamental positive solution for $D$. These are all positive solutions by the Pell theorem (Klazar, Proposition 3). The verifier uses the [continued fraction criterion](https://www.math.ntnu.no/emner/MA1301/2008h/pell.pdf). Every positive solution is a convergent of $\sqrt D$ since its approximation error is less than $1/(2B_n^2)$. With step 1 the integer part, the convergent norm at step $s$ is $(-1)^s q_s$, where $q_s$ is the next complete denominator. This follows by the continued fraction recurrence starting at $m_0=0,q_0=1$, with $m_{s}=q_{s-1}a_{s-1}-m_{s-1}$ and $q_s=(D-m_s^2)/q_{s-1}$. Hence the first even step with $q_s=1$ gives the least positive solution. Its norm is checked directly.

The required solution has $B_n=CZ$, so $B\mid B_n$ by expansion and every prime of $B$ must divide $R$. Strip those primes by division and reject if anything remains. Moreover, by Section 2 the index must be the **least** positive $n$ with $C\mid B_n$. Indeed these indices correspond exactly to positive solutions for $d$, and $A_n$ increases strictly.

For each odd prime $p\mid C$, work modulo $p$ with a formal symbol $u$ satisfying $u^2=D$. The unit $\alpha=A+Bu$ has conjugate $\alpha^{-1}$. Thus $p\mid B_n$ iff $\alpha^n$ equals its conjugate, equivalently $(\alpha^2)^n=1$. The order of $\alpha^2$ divides $p-(D/p)$, with the Legendre symbol in parentheses, since $u^p=(D/p)u$. The program checks this multiple, factors it by trial division and removes prime factors whenever the power still equals 1. For $2\mid C$, $D$ is odd and $A,B$ have opposite parity. Modulo 2 the unit is 1 or $u$ and $u^2=1$, giving least index 1 or 2 respectively. Since $C$ is squarefree the least common multiple of the local indices, initially 1, gives the required index.

Compute $A_n$ modulo twice the product of all primes in the three supports and all primes through 47. For an adjacent pair $A_n$ must be odd and $y=(A_n-1)/2-i$. For the endpoints $y=A_n-1$. The extra factor 2 makes division exact modulo every tested prime. Reject if any $y+h$ has incorrect divisibility at a tested prime. A contradiction at one pair suffices. Passing a test never counts as an exclusion.

## 5. Exhaustion and audit

Run on Linux with CPython 3.10+ and assertions enabled. The recorded run used 3.12.16 and the standard library. Run from this directory.

~~~sh
python3 verify_smaller.py 10000000 7 > rerun.log && diff -u verified.log rerun.log
python3 crosscheck.py > checks.log && diff -u crosscheck.log checks.log
~~~

The sieve provides smallest prime factors through 10,000,002. The program checks contiguous blocks of 100,000, including both endpoints. A continued fraction budget of 1,500, 12,000, 100,000 or 500,000 steps limits work only. Exhaustion without a contradiction is explicitly reported and prevents successful completion.

| First decisive stage | Starts |
| --- | ---: |
| 1 or a prime-power coordinate | 1,936,248 |
| No parity triple survives the local conditions | 7,467,281 |
| All surviving triples contradicted by pair tests | 596,471 |
| Unresolved | 0 |

Among 1,149,856 surviving triples, 8,985 have a square pair, 588,632 fail the prime support test on $B$ and 552,239 fail the modular test. The totals count triples separately from starts. This exhausts the stated range and proves the theorem.

The supplementary checks compare direct subset enumeration through 10,000, test 593 small lifts against direct continued fractions for $d$, and retain all 10,000 actual triples in a test of the pair routine alone. They are regression tests. The theorem depends on the full integer computation. See [the comparison of other projects](RELATED_WORK.md) for context.

Mateo Cebrian Fraile directed the project. ChatGPT developed the proof and code with adversarial review by a separate AI agent. External human review and priority assessment are pending.
