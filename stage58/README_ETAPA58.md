# Stage 58 — uniform weighted Matveev cap for descending solutions

## Result
The new theorem `Stage58.uniformCap58` was compiled in Lean 4.24.0 against Mathlib 4.24.0 and the Stage56 analytic modules. Its axiom report lists only `propext, Classical.choice, Quot.sound`. The external published theorem `MatveevQThree56` remains an explicit parameter, not an added axiom. No finite-sieve theorem is used in this new argument.

Suppose p is prime, p > 10^8, a >= 2, b >= 6, d < b, 2 <= u < t < 2p, and 2^(a-2) divides t-u. Suppose the two exact equations are
`2^a p^b + 1 = 3q` and `2^c p^d + 1 = 3^t q^u`.
Use the already stated earlier descending height estimate `2^(10c) < q^313` (the last conclusion of `Cubic850.Baja23.basic`, from the archived original source). Then Matveev implies
**b < 420,000,000,000** and u <= 42, hence
**B = b/gcd(b,d) < 420,000,000,000**.

The bound on u itself is weaker than the older u<=29 or <=27 reductions; its role here is to remove *any* upper bound on u from the hypotheses of the new cap. The same b cap previously proved for u=5,7 now follows uniformly and does not require the strong earlier inequality 3^t<q.

## Proof
Let X=2^a p^b, Y=2^c p^d, T=t-u, e=c-au and M=bu-d. The equations give Y+1=3^T(X+1)^u. For u>=2, the strict binomial gap proves Y>3^T X^u; this also implies c>=au. Thus
`0<L=log Y-log(3^T X^u)=e log 2-T log 3-M log p<u/X`.
Since 2^(a-2)|T and T<t<2p, we have 2^a<=8p<=p^2. Consequently log X <= (b+2)log p and q<=X.

The earlier height estimate implies c log 2 < (313/10)log q <= (313/10)(b+2)log p <= 42 b log p (because b>=6). Since L>0 and e<=c, all three weighted terms e log 2, T log 3, M log p are bounded above by 42 b log p. In particular M<=42b implies u<43 using d<b. This gives u<p, so log L <= (1-b)log p. The three-logarithm version of Matveev with B_weight=42b gives

`-K log p log(63 exp(1) b) < log L`,

where the already formalized bound K<13,100,000,000 applies. As 63 exp(1)<180, cancellation gives b<1+13,100,000,000 log(180b). At b0=420,000,000,000, log(180b0)<32 (certified exactly by the rational lower estimate exp(1)>2.718). The tangent inequality log(b/b0)<=b/b0-1 then contradicts b>=b0.

## Scope
This is an analytic extension, not a new exclusion of every exponent or a proof of the complete Erdős problem. The original structural derivation of the inherited inequalities is still undergoing the Stage57 genuine recompilation. The new module does not claim that those hypotheses follow from arbitrary triples sharing prime support. For u=3,9,11,...,27 (except for any subcases previously independently excluded), obtain or audit separate finite exclusion tables, using this uniform normalized cap. The proof does not depend on the eight finite tables for u=5,7.

Reproduce after building the Stage56 analytic modules: include stage58 in the same LEAN_PATH, then `lean -o UniformCap58.olean UniformCap58.lean`. The accompanying log records the successful axiom report.
