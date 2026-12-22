# Coupling two external primes in the odd gap-two problem

22 December 2026 — Mateo Cebrian Fraile's research project, with explicit attribution to Luis Cebrian Fraile's contributed sieves.

The general [odd gap-two question](ODD_ENDPOINTS.md) remains unresolved.

## Dependencies and new step

Luis's [exact support-residue sieve](https://github.com/mateocebrian2-afk/erdos-850-research/blob/ae0dcc1b21991c919981b4e6f5fea8bfddb9a168/SUPPORT_RESIDUE_SIEVE.md) and [linked-exponent sieve](https://github.com/mateocebrian2-afk/erdos-850-research/blob/ae0dcc1b21991c919981b4e6f5fea8bfddb9a168/LINKED_EXPONENT_SIEVE.md) are used unmodified via imports. We adapt them from three positions to two positions at distance two. We then simultaneously impose two external-prime constraints on the same integer exponent vector, which the preceding linked-exponent sieve identifies as a next direction. Modular sieves for S-unit equations are established methods. No priority claim is made for those methods.

Take an odd x with endpoint supports S_0, S_2 and a candidate pair F of squarefree parts of y,y+2 from odd_candidates.py. By the earlier odd congruence and Størmer argument every hypothetical odd gap-two partner y>x gives one of these candidates. The difference of exponent vectors at each offset is w_i+2u_i, where w_i encodes the difference of square classes and u_i is integral.

The two exact support-residue sets modulo m from Luis's sieve must contain residues r and r+2. The implementation uses his fixed moduli. Next, at any prime in the opposite support, the rational quotient of the corresponding endpoints is 1 modulo that prime. This uses the shared supports and the fixed distance two. Each vector u_i satisfies the affine 2-primary congruences of his linked-exponent proof, computed by the generic function system(). The number of support sets does not change this function.

For every external prime q in EXTERNAL, let L_q denote the 2-primary character logarithm modulo 2^k, where 2^k is the exact power of 2 dividing q−1. It is the discrete logarithm of a^((q−1)/2^k) in the subgroup of order 2^k, with a fixed generator. In the exact residue set at q, retain only the residues whose relative character logarithms at the corresponding endpoint are attainable under the support congruences. This is Luis's single-external-prime test applied to the two offsets.

## Coupled external constraints

For an external prime q, let T_q be the finite set of pairs of character logarithms

    (L_q(t/x), L_q((t+2)/(x+2)))

for t satisfying the preceding exact and linked residue tests modulo q. Division means multiplication by the modular inverse. The primes are outside both support sets, so all arguments are units.

Write a_i,q = (2 L_q(p) : p in S_i) and b_i,q = sum of L_q(p) w_i,p over p in S_i. For any actual y represented by the candidate, there exists a vector t_q in T_q for which

    a_i,q · u_i = (t_q)_i − b_i,q    (mod 2^k)

at each offset. The same u_i works at every external prime, since u_i consists of differences of actual integer exponents.

For two external primes q,r, enumerate each element of T_q × T_r. Append its two affine equations at each offset to the support equations. Reject iff no element of the product gives feasible systems at both offsets. Any real partner induces one feasible element, so rejection is sound at every height. The affine feasibility routine is the exact method proved in Luis's manuscript. Nonnegative exponent restrictions and odd-primary logs may be omitted safely, since relaxing necessary conditions cannot introduce a false contradiction.

The implementation sorts primes by the size of T_q and takes the six smallest, breaking ties by prime. It tests all their pairs for which the size of the product is at most 64. These choices merely limit cost. A skipped pair never warrants exclusion. Failure to exclude is reported as a surviving candidate.

## Direct witness

For x=217 and the candidate squarefree parts F=(1,219), the support sets are (7,31) and (3,73). The direct enumeration in odd_linked_check.py computes the attained pairs of 2-primary character logs at primes 5 and 17, subject to all opposite-support 2-primary congruences. At modulus 5 the only possible joint pair of logs across the offsets is (1,2). At 17 the possibilities are (0,0), (4,10), (10,6).

For the first offset, the attainable (mod 5 log, mod 17 log) pairs are (1,0), (1,8), (3,0), (3,8). For the second, they are (0,0), (0,4), (0,8), (0,12), (2,2), (2,6), (2,10), (2,14). Consequently, the constraint at 5 forces the second offset's log at 17 to belong to {2,6,10,14}, while the first offset's log must be in {0,8}. None of the three allowed pairs at 17 meets both requirements. Each prime separately passes; their combination fails. No bound on exponents is involved.

The direct checker computes character logs by enumerating powers rather than using the imported log routine. It enumerates all needed residues of each u_i modulo the largest power of two in its equations. It also checks 999 actual odd starts with their true square parts as positive controls.

## Controlled experiment

For the 50,000 odd starts 3 through 100,001, the original odd candidate generator produces 33,820 candidate records. The exact support-residue test eliminates 18,872; the joint support feasibility test eliminates 2,703; the additional independent external prime tests eliminate 91 and linkage to the support equations at a single external prime eliminates 2,697 more. Thus 9,457 remain. Applying the new two-external-prime test to them excludes another 1,020, leaving 8,437 (10.79% fewer than the single-external-prime stage). This is a controlled comparison of necessary conditions, not in itself a complete interval verification.

To reproduce the two comparison logs and witness, use Linux and Python 3.10+ without -O. From the repository root:

```sh
python3 odd_linked.py --hi 100001 --single-external --output one.dat > one.log
diff -u linked_odd_pilot.log one.log
python3 odd_linked.py --hi 100001 --output two.dat > two.log
diff -u linked_odd_joint_pilot.log two.log
python3 odd_linked_check.py > check.log
diff -u odd_linked_check.log check.log
```

All counts refer to candidate records rather than distinct starts. Reference to Luis's exact and linked methods is retained in the code and this manuscript. Mateo Cebrian Fraile directed the project; the adaptation, extension and computations were developed with ChatGPT.

## Interval extension

**Theorem.** No odd gap-two pair with x<y can have x≤5,500,000, without any upper bound on y.

The previous [odd-endpoint theorem](ODD_ENDPOINTS.md) covers x≤5,000,000. The new verifier covers exactly the remaining odd starts 5,000,001 through 5,499,999. It enumerates 50 contiguous blocks of 5,000 odd starts, generating 239,409 candidates under the earlier parity criteria. The exact support-residue sieve, support-joint test, extra prime test, one-external linked test and two-external linked test exclude respectively 113,654, 20,022, 958, 22,488 and 7,126 records. This leaves 75,161, which are passed unchanged to the original C++ Pell stage. That stage rejects 13,377 for odd fundamental first coordinate, 59,122 for an outside prime in the second coordinate, and 297 for incompatible ordered support. The final 2,365 candidates are rejected by exact least-index parity in 868 cases and nonsquare valuation reconstruction in 1,497. No candidate remains. All three stages completed successfully. The earlier theorem covers the lower interval and is essential for the combined cutoff. The final line of the reused odd_finish.py refers to the upper cutoff and should be read in this combined sense; by itself that script verifies only the candidate rows supplied to it.

```sh
bash run_odd_linked.sh > rerun.log
cat linked_odd_extension.log linked_odd_extension_pell.log linked_odd_extension_finish.log > expected.log
diff -u expected.log rerun.log
```

This requires the same C++17, OpenMP and GMP development setup as run_odd.sh. No bounds on the partner's exponents or on y are imposed. The interval computation does not resolve odd starts above 5.5 million. The 12-million proposed bound in Luis's contribution concerns the full three-position conditions and is a separate result.
