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


## 5. Lazy three-way mask join before choosing equations

When the full mask product exceeds PR 270's triple cap, it is unnecessary to abandon the third coordinate. Choose the smaller adjacent mask projection and store for each pair (a,b) a bitset T(a,b) of possible third-mask indices. Initialize it using the at-most-one-trivial-coordinate rule. For each tested modulus Q let U_i(z) be PR 270's bitset of admissible center residues for that mask. If the chosen positions are i,j and the remaining position k, update exactly:
```
 C = U_i(a) intersect U_j(b)
 T(a,b) <- T(a,b) intersect {c : C intersect U_k(c) is nonempty}.
```
Discard the pair only when its index bitset becomes empty. Because the **same third mask** is retained across every test, this is equivalent to intersecting the full Cartesian mask triples with every tested local predicate. It uses no independence assumption. If the cap/time limit is reached, the remaining records form a safe superset. When their total cardinality is manageable, materialize the surviving triples and choose a weighted cover; otherwise solve the complete retained pair projection.

A further simple interpretation is that the actual distinct matching centers must give disjoint edges in the cubic coefficient graph: two centers sharing either adjacent pair would contradict Bennett's uniqueness. Thus the maximum matching number, equivalently the unweighted minimum vertex cover size, bounds their number even before solving the equations. This is a fixed-support bound, not a proof that the graph has no realizable edge.

## 6. Verified results and the remaining high support

[Full CI 53327560355](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53327560355) and [targeted CI 53328259564](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53328259564) both passed. The second includes the lazy join. There were 160 brute-force weighted minimum-cover comparisons, 200 independent lazy-join comparisons, seven independent PARI monic/nonmonic representation checks, and six named Lean lemmas (standard axioms only). Run check.py without --quick to reproduce the moderate full comparison.

* For N=415, three focused cubic mask edges were covered by two equations rather than solving both full projections. The selected (center,right) coefficient pair (25,26) has the unique positive solution (1,1), giving M=25 which lacks prime 83. For the (left,center) pair (3,172225), the certified PARI call gives no positive solution. This is a separate complete resolution of the residual case, using adjacent equations only.
* For centers 10,001 through 100,000, the already existing saturated rank test certified 78,227 supports and the joint local-mask test certified the remaining 11,773. Thus no new Thue call was needed for that moderate comparison. The range was already studied previously; this is a method comparison, not a new exclusion range.

The adversarial CRT construction gives a genuinely difficult individual input N=7014144371276872831, whose exact factorization is:
```
 N-1 = 2*3*5*7*11*13*17*19*204751*3531757
 N   = 14207*493710450572033
 N+1 = 2^7*23*29*31*37*41*43*47*463*1867
```
The factorizations and factors' primality are checked by the inherited recursive proof routine. Both rank and the original capped joint-mask procedure leave this input unresolved. The first fallback selected 729 independent adjacent coefficient pairs; the lazy join instead starts from 176,660 legal triples represented by 728 pair records (projected position mask counts 243,3,243). It reduces these to 7,386 triples. The resulting graph has 403 left and 206 right vertices; the verified minimum weighted cover uses 187 equations. The graph and cover do not assume there are any actual matches. An independent BigInt implementation rederived the three projected kernels via linear lifting modulo 9, then independently reproduced the final 403 pair records and 7,386 triples.

The targeted run attempted six of the selected equations: three completed (two certified PARI calls and one Bennett witness) and three returned unknown within the practical limits. The three completed vertices cover 72 edges; 7,314 mask edges are **not yet certified**. No alternative center was found, but this high support is explicitly unresolved. This is a reduction of the computational frontier, not an exclusion or a global resolution.

In particular, the next promising exact target is to apply the lazy join to higher primary degrees, retaining consistency of the third mask without the previous triple cap, and to use their projections to remove cubic edges before further expensive number-field calls.
