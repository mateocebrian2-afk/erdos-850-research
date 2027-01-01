# Stage 75 — rational approximation in the inverse family

This directory follows PR #170. The main entry points are `Result75.lean`
and `Close75.lean`. See also [stage 76](../stage76/README_ETAPA76.md)
for the twelve residual cases and [stage 77](../stage77/README_ETAPA77.md)
for stronger height and degree bounds.

## Scope

Write U = 2^a. We use the original `Cubic850.Family850` with natural
parameters (p,q,a,b,c,d,t,u,r) defined in the stage 29 archive.
Here p and q are primes, p ≥ 5, q ≥ 11, a,c ≥ 3, 6 divides b, b > 0,
d ≥ 5, r > 0, u ≥ 3 is odd, t > 2u, and

    U p^b + 1 = 3^r q
    2^c p^d + 1 = 3^t q^u.

We impose **p > 970000000000000**, c < a and u ≤ 15.
The prime threshold is an input. We do not infer it from the equations.
The original positive_core theorem gives r = 1, odd t, a ≥ 5 and the
structural coprimality conditions used here.

## Results

* `Stage75.count75` checks the length of the original remaining74 list
  with the kernel. `exclude137` rules out every member even for U ≤ p³,
  given the equations and conditions in its signature. The independent
  CSV audit checks all 137 charts and the 1065 associated order pairs.
* `inverse75` gives U > p^(b/2) for the full range of b. `exponent75`
  then gives 50d > (75u + 98)b.
* `frontier75` shows that U ≤ p^(2b/3) forces b = 6, u = 3,
  p³ < U ≤ p⁴ and d in the following list.

      119 121 125 127 131 133 137 139 143 145 149 151

  These are candidate exponents in the enlarged region. Their exclusion
  is proved separately in stage 76.

## Proof

Let X = U p^b, T = t − u, Z = 3^(T/2) and G = d − bu.
The exact shifted equation is Z²(1+X)^u = 1 + 2^c p^d.
The inherited strict height bound supplies G > 2b and Z² < p^G.
For U ≤ p^(b/2), the ternary determinant gives G < 40b.
The necessary ternary alternative is derived in Ternary75.lean.

Choose k with (3k−2)b < G ≤ (3k+1)b. For the seven odd values of u
and k from 1 to 13, make75.py computes the integer Padé polynomials A,B
of degrees at most 2k,k for (1+x)^(-u/2). Lean checks the coefficients
of (1+x)^u A²−B² through degree 3k. For N=3k+1 and n=bN≤d,
the residual is divisible by X^N. A prime-to-p denominator and the
shifted equation force p^n to divide B(X)Z−εA(X) for some sign ε.
The size bounds make the difference zero. This is impossible because
the residual would equal 2^c p^d B(X)², of binary valuation c+2v < aN,
where v is the certified binary valuation of B(X).

For the larger height, degrees j,k are chosen independently. The precision
is min(d,b(j+k+1)). Weighted75 retains X^(u−1) in the size bound for
B(X)Z. At small b, Light75 retains X^u and uses the factor 2^v common
to both evaluations. The rational determinant plans yield an upper bound
d < S + cutoff75(S) for S=(b+e)u if U ≤ p^e. The 18 symbolic and 48
small-b interval certificates cover the claimed range. Their endpoints
and polynomial identities are proved in Lean. No bound on p from above
is needed.

## Reproduction

Use Lean 4.24.0 and Mathlib v4.24.0. From the repository root, extract
`research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip`
and locate the directory containing Finitud850.lean. Run the following
inside a matching Mathlib environment, using absolute paths.

    lake env bash /path/to/repo/stage75/verify75.sh /path/to/Residuo15_850

The default rebuilds imported project sources in a temporary directory.
The optional second argument `--reuse` reuses existing earlier-stage
objects. The recorded run used that option after compiling the earlier
sources locally. All 26 new modules were rebuilt and the 97 theorem
reports were checked against the three standard axioms. The Python
generators and CSV checks are reproducible aids. Kernel checks of the
new theorems do not require trusting Python or the native compiler.
