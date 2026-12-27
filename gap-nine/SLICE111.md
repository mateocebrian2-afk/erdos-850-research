# Third computation for the finite radical bound in PR 111

This is a new implementation of the requested slice of [PR 111, §§1–2](../gap-split/README.md). OpenAI ChatGPT (Codex, GPT-6) wrote and ran it for Mateo Cebrián Fraile's project. Independent external review is pending.

**Result.** For $3\le M<2^{128}$, if any two entries of $M-1,M,M+1$ have product with squarefree part $D\le 2^{16}$, then
$$
\operatorname{rad}((M-1)M(M+1))\ge M.
$$
Here the squarefree part keeps primes of odd exponent, and the radical keeps every prime once. The check covers all positive Pell indices in this slice. PR 111's larger range up to $2^{28}$ is outside this rerun.

## Reproduction and comparison

Run from the directory containing [slice111.py](slice111.py), with Python 3.9 or later and assertions enabled. The script uses standard-library integer arithmetic. It reads no files or precomputed tables. One run with CPython 3.12.16 on Linux took about 7.3 seconds and 39 MiB peak resident memory.

~~~sh
python3 slice111.py | diff -u slice111.log -
~~~

The [new log](slice111.log) records 39,843 squarefree fields and 201,857 distinct centers. A center with several qualifying pairs has one record per pair. For comparison I also ran [the original program](../gap-split/upper.cpp) on the same slice.

~~~sh
g++ -O3 -std=c++17 -fopenmp ../gap-split/upper.cpp -lgmpxx -lgmp -o upper111
OMP_NUM_THREADS=3 ./upper111 65536
~~~

| Diagnostic | Python | Original C++ |
|---|---:|---:|
| Positive Pell solutions with $u<2^{129}$ | 76,790 | 76,790 |
| Center records | 205,345 | 205,345 |
| Sum of centers with repetitions modulo $1\,000\,000\,007$ | 846,217,656 | 846,217,656 |
| Unresolved records | 0 | 0 |

The first Python test includes the prime 2 of the full triple from the outset. It certifies 174,433 records, compared with 174,131 certified by the original pair alone. The comparison of counts is diagnostic. The proof of the slice uses the enumerator and the per-record tests below.

## 1. Enumeration by neighboring fractions

For a pair $l,l+h$, $h=1,2$, write $l(l+h)=Dz^2$. The positive integers $u=(2l+h)/h$ and $v=2z/h$ solve $u^2-Dv^2=1$. The product lies strictly between consecutive squares, so $D>1$. Every relevant solution has $u<2^{129}$. From each solution form the following records, keeping only $3\le M<2^{128}$. Here $T$ denotes the entry outside the selected pair.

| Condition | $M$ | $T$ |
|---|---:|---:|
| Always | $u$ | $u$ |
| Odd $u$ | $(u-1)/2$ | $(u-3)/2$ |
| Odd $u$ | $(u+1)/2$ | $(u+3)/2$ |

For odd $u$, the identity $Dv^2=u^2-1$ and squarefreeness of $D$ imply $2\mid v$. Thus the pair product is $Dv^2$ in the first row and $D(v/2)^2$ in the other two. The script also verifies the product identity on each record.

For each squarefree $D$ the script follows the Stern–Brocot path around $\sqrt D$ directly up to the numerator cutoff. It does not need a fundamental solution or a recurrence for powers. Start with neighbors
$$
a/b=s/1<\sqrt D<c/f=(s+1)/1,\qquad s=\lfloor\sqrt D\rfloor,\quad bc-af=1.
$$
Test the initial upper neighbor. Replace the neighbor on the same side as the mediant by that mediant. The determinant stays one. Any reduced fraction strictly inside the interval has numerator at least $a+c$ and denominator at least $b+f$, because its numerator-denominator vector is a positive integer combination of the two neighboring vectors. This justifies stopping at $a+c\ge2^{129}$.

For completeness every positive Pell solution is reduced and
$$
0<u/v-\sqrt D=\frac{1}{v^2(u/v+\sqrt D)}<\frac{1}{2v^2}.
$$
No distinct rational of denominator at most $v$ can lie between $\sqrt D$ and $u/v$, since the separation from $u/v$ would be at least $1/v^2$. This places $u/v$ in the initial interval and ensures that while it is interior, the next mediant cannot discard it. It must occur as an upper neighbor.

The script batches consecutive replacements on one side. Set $w=ac-Dbf$. The maximal counts for lower and upper runs respectively are
$$
\left\lfloor\frac{s-w}{c^2-Df^2}\right\rfloor,\qquad
\left\lfloor\frac{s+w}{Db^2-a^2}\right\rfloor .
$$
For example a lower run adds $j(c,f)$ to $(a,b)$ while $j<(\sqrt D\,b-a)/(c-\sqrt D\,f)=(\sqrt D-w)/(c^2-Df^2)$. The upper formula follows by taking the reciprocal ratio. Both integer floors are exact because the denominators are positive integers and $\sqrt D$ is irrational.

Only the final upper neighbor in a run needs testing. After one upper replacement its denominator $q$ exceeds $b$. If the next mediant were also upper, its separation from this neighbor would be $1/(q(q+b))>1/(2q^2)$. The current neighbor would violate the Pell error bound. This proves completeness even when a batch passes the numerator cutoff.

## 2. A certificate starting from the Pell denominator

For every record the exact radical equals
$$
\operatorname{rad}(2Dv)\operatorname{rad}(T_{\rm odd}).
$$
Indeed the triple contains an even entry, and no odd prime divides two entries. Begin with the squarefree base $\operatorname{lcm}(2,D)$. Strip all its prime factors from $v$ using repeated gcds, leaving $t$. Split $t$ into $x=\gcd(t,u-1)$ and $y=t/x$. Every odd prime power of $t$ occurs squared in just one of $u-1,u+1$ by the Pell equation. Hence $x^2\mid u-1$, $y^2\mid u+1$ and $\gcd(x,y)=1$. Both $x,y$ are below $2^{65}$. The script checks these divisibilities and computes each radical exactly.

The sieve packs odd primes through $2^{22}$ into squarefree block products. For an odd remainder $n$ and a block $B$, the gcd $\gcd(n,B)$ contributes each of its primes once. Repeated gcds remove all their powers. Before a block starting at $p$ every remaining prime is at least $p$. Once $p^3>n$, at most two prime factors with multiplicity remain. An integer square root therefore decides whether the contribution is $\sqrt n$ or $n$. The final sentinel suffices since $(2^{22})^3>2^{65}$.

If the resulting base radical is below $M$, process the odd part of $T$ with the same blocks. Write $r$ for the accumulated radical, $t$ for the remainder and $K=\lceil M/r\rceil$. It suffices to prove $\operatorname{rad}(t)\ge K$. This holds immediately if $K=1$, or if $t>1$ and $p\ge K$. When $t\ge K$ and $p^2\ge K$, failure would require $t=b^e$ for a single prime $p\le b<K$ and $e\ge2$. Two distinct primes would already contribute at least $K$, and a prime $t$ would itself suffice. The script rules out every integer base in that interval by binary search for each exponent satisfying $p^e\le t$. If this test is inconclusive, the next block is processed. Any unresolved record raises an exception.

The script also compares the Pell generator against a direct scan for $D\le512$, $u<4096$, checks the small base radicals by trial division and tests the power predicate by enumeration. Finally, a direct scan of all three pairs for every $3\le M<4096$ recovers exactly the same 3,590 records, including the omitted entry and $D$.
