# Directed search by smoothness: exact, but subsumed by the existing bounds

No human review; the general problem remains open.

If rad(x+i)=rad(y+i) for i=0,1,2 and all six numbers have largest prime factor <= P, then x and x+1, x+2 are consecutive P-smooth numbers. With n=x, n(n+2)=(n+1)^2-1=D*Y^2 for a squarefree P-smooth D>1 and Y P-smooth, and X=n+1 solves X^2-D*Y^2=1. By Lehmer (1964) such X are among the first max(3,(P+1)/2) powers of the fundamental solution. `smooth_triples.py P` enumerates all squarefree P-smooth D, keeps the powers with X and Y P-smooth, and pairs the resulting triples by equal radicals per coordinate.

Check: for P=13 it returns exactly the 24 consecutive 13-smooth triples found by brute force up to 3*10^6.

Results (no pair with equal radicals in any run):

| P | squarefree D | consecutive P-smooth triples n | largest n |
|---|---|---|---|
| 29 | 1,023 | 74 | 13,310 |
| 31 | 2,047 | 90 | 13,454 |
| 37 | 4,095 | 114 | 17,575 |
| 41 | 8,191 | 141 | 212,380 |

So there is no solution with all six numbers 41-smooth. This is also implied by x>140,000,000, since every such x would be at most 212,380. The method only becomes new when the largest smooth triple exceeds the current bounds, which needs P in the hundreds; there the fundamental solutions of D (D up to the product of all primes <= P) are astronomically large, so the method does not scale. Conclusion: a directed search by smoothness is exact but contributes nothing beyond the interval bound.
