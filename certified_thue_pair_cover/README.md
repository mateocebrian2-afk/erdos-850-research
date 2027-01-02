# Exact cubic Thue completion of a fixed support, with a minimum pair cover

Continuation of [PR 270](../joint_primary_mask_lifting/README.md). Local mask lifting can leave genuine modular survivors. Rather than increase modulus cutoffs indefinitely, we turn each remaining cubic **mask pair** into a binomial Thue equation with right-hand side 1, solve it without assuming GRH, and check its actual integer center. The covering problem minimizes the number/weighted cost of equations we need to solve. This gives another effective procedure for a fixed ordered support (effective fixed-support finiteness is classical via Størmer); it does not bound the unknown support globally and is not a solution of #850.

## 1. Exact algebraic reduction and checking

Fix N≥3 and its known prime support S_i at i∈{-1,0,1}. Let z_i be an admissible projected exponent-change mask modulo 3 from PR 270. Put
```
 A_i = product_(p in S_i) p^((v_p(N+i)+z_ip) mod 3).
```
Any partner M with this mask necessarily has M+i=A_i u_i^3 with u_i a positive integer. No restriction on the size of u_i or M is imposed.

For either adjacent pair, with offsets i,i+1, the necessary and sufficient equation for those **two numerical entries** to be adjacent is
```
 B v^3 - A u^3 = 1,     A=A_i, B=A_(i+1), u,v>0.
```
A solution recovers the center M=A u^3-i. Test the exact three ordered prime supports by repeated division by the known primes; this suffices to decide whether M≠N really is a partner, without factoring M. A≠B and gcd(A,B)=1 hold for nontrivial adjacent cube-free coefficients; if gcd>1, difference 1 is impossible, and if A=B=1 two positive cubes cannot differ by 1. These elementary cases require no solver.

By [Bennett 2001, Theorem 1.1](https://personal.math.ubc.ca/~bennett/B-Crelle2.pdf), the equation |B v³−A u³|=1 has at most one positive solution. Thus a small explicitly found solution of either sign is already a complete certificate for the desired signed equation. In particular the other sign rules out the target. For every other pair we use PARI/GP with the following **unconditional** initialization:
```
 t=thueinit(B*x^3-A,1);
 thue(t,1)
```
See the [official PARI function documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html) (thue/thueinit): the initialization flag 1 certifies results without GRH, and the solver supports nonmonic polynomials. The returned list is independently checked against the exact equation; its completeness uses the external certified PARI algorithm. Negative and zero cube bases are discarded. Timeouts, errors, incomplete output and skipped equations are **not** interpreted as empty lists.

For independent representation checks we also multiply the equation by B² and use the equivalent monic form
```
 (B v)^3 - A B^2 u^3 = B^2.
```
Here the first variable must be divisible by B. The two representations are compared in the implementation. Lean checks the reduction, monic identity, center recovery, and application of the uniqueness premise; it does not formalize the number-field solution procedure.

## 2. Selecting an exact minimum cover of the masks

Every surviving triple of cube-free coefficients (A,B,C) can be decided by solving either adjacent Thue equation, for the pair (A,B) or for (B,C). In fact a fully solved pair is sufficient regardless of the third coefficient: every numerical pair yields a unique M, and we check all three supports directly.

Construct a bipartite graph: left vertices are distinct (A,B), right vertices are distinct (B,C), and each surviving coefficient triple yields one edge. To guarantee that every triple is covered, choose a vertex cover. Unit weights minimize the number of equations solved. We use explicit positive integral heuristic weights (cheap immediate witnesses get weight 1; otherwise weight 1000 plus the two coefficient bit lengths) to avoid unnecessarily expensive number fields. This is only a cost proxy, not a theorem about PARI runtime.

A minimum weighted vertex cover is found by ordinary integral max-flow/min-cut: source-to-left and right-to-sink capacities are the vertex weights, left-to-right edges have capacity greater than the sum of all weights. The cut gives left vertices outside the reachable side and right vertices inside it. The implementation verifies the resulting coverage and equality of the cut weight to the computed flow; independent brute-force audits check the optimum on small graphs. The method is at least as flexible as solving every pair from one projection. It also lets a failed solver call be replaced by the other endpoint of any still-uncovered edge.

If enumeration of complete mask triples exceeds its cap, the program may instead use **every** independent pair of projected primary masks in one adjacent projection. This is a safe superset (provided the projections themselves were fully generated); it does not require the omitted third mask to satisfy local tests. It chooses the smaller manageable projection, or reports a cap instead of pretending completeness.

## 3. What constitutes a full exclusion

Each successful equation call (whether immediate Bennett witness or complete PARI list) is a solved vertex. If all mask edges have at least one solved endpoint, and none of their recovered centers is a distinct match, then every possible partner is excluded, independently of height. A branch with unidentified primary masks, a time-limited, failed or skipped equation, or an edge left without a solved vertex remains open. Solver budgets and the heuristic vertex weights are practical choices; the mathematical reduction itself has no height or coefficient bound.

The program prints separate counts for solved and uncovered edges, and each actual tested equation and outcome. A candidate with the same full supports would be reported as a match, not counted as excluded. This is an effective finite support-specific analysis, not a uniform finite enumeration of all supports.

## 4. Tests

The first target is N=415, the local residual in PR 270, which is independently completed here without using the earlier small-witness-at-the-endpoint certificate. The program compares both polynomial representations in PARI, tests the minimum cover against exhaustive weighted covers and then seeks additional residual supports in a modest numerical band after the rank/local checks. A separate set of high starts is constructed by CRT forcing seven prescribed odd primes into each endpoint; this is meant to stress the support methods, not to simulate random numbers. Exact factor and primality certification is inherited from PR 269; inputs that fail that certification are skipped. The small-band comparisons concern an already explored range, and high inputs are individual tests only.

ThueCover.lean checks the arithmetic and cover soundness with the external uniqueness statement as a named premise; the finite integer solution completeness is provided by PARI in flag-1 mode, not by Lean. The next mathematical challenge would be to derive a height-independent obstruction across **all** support triples rather than repeatedly resolving particular ones.
