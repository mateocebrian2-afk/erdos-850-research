# Research on Erdős problem 850

**Computer-assisted partial result (21 December 2026).** For positive integers x<y with equal radicals at three consecutive coordinates, assume x+i divides y+i for i=0,1,2. Write M=(y-x)/lcm(x,x+1,x+2). The certificate excludes every integer M from 301 through 1000. This extends the interval reported by Chowdhury (through 300) in this branch only. It is not a solution of the general open problem.

Project initiated and directed by Mateo Cebrian Fraile; mathematical research, implementation and first adversarial review were performed using ChatGPT and an AI subagent. No human peer review or acceptance by the catalog is claimed.

## New analytic result (21 December 2026)

For every coordinatewise-divisible solution, **omega(g+2M) >= 3**, where g=gcd(x,x+2) and omega counts distinct prime factors. This rules out the entire two-prime case without bounding M, extending Chowdhury's earlier one-prime exclusion and two-prime shape reduction. See [TWO_PRIME_THEOREM.md](TWO_PRIME_THEOREM.md) for the self-contained proof. AI adversarial review found no unresolved objections and supplied a simplification; external review is pending. The general problem remains open. The optional `two_prime_experiment.py` gives illustrative counts only and is not part of the proof.

## Simultaneous-square obstruction (21 December 2026)

If both endpoint quotients are squares, then **omega(M) >= 3** and **rad(c0 c2) < N/8** for N=1+2M/g. This is a separate analytic result, useful to rule out support patterns even with three distinct prime factors of the endpoint parameter. See [SQUARE_ENDPOINT_THEOREM.md](SQUARE_ENDPOINT_THEOREM.md). [square_pattern_experiment.py](square_pattern_experiment.py) illustrates the criterion on finite ranges; the proof does not depend on computation. Adversarial AI review passed; human review pending.

## Review and reproduction

Python 3.8+; only the standard library is required. From this directory, without Python's optimization flag:

```sh
python3 verify.py
python3 adversarial_verify.py
```

These verifiers independently enumerate the support patterns and validate the supplied exact certificates. The second was written by the adversarial subagent. No external downloads are needed. See PROOF.md for the argument and RESEARCH.md for literature, scope, failed approaches and next steps.

The search scripts provide reproducible discovery steps: run `bash rebuild.sh` (which can take several minutes). The certified result rests on the included certificates and exact checks rather than on the search code or heuristic evidence. The rebuild wrapper assembles the search stages; the delivered certificate was checked directly by both verifiers.

## Files
- PROOF.md: proof and limitations.
- RESEARCH.md: research log.
- certificates.jsonl: one row for each of the 1,400 parameter pairs.
- verify.py, adversarial_verify.py: exact checking code.
- verification.log, adversarial_verification.log: checked outputs.
- search.py, partition.py, valuation.py, strengthen.py, kernel.py, finalize.py, composite.py, rebuild.sh: search and generation.


## Two-divisibility prime-power obstruction (21 December 2026)
For any two divisible coordinates i,j, define k=(y-x)/lcm(x+i,x+j). Then **omega(k)>=2**. The new adjacent-coordinate case does not require the third coordinate to divide and is proved using elementary valuations, congruences, LTE, and exact small cases. The nonadjacent case follows from earlier known reductions and is also proved independently in this write-up. See [TWO_DIVISIBILITY_THEOREM.md](TWO_DIVISIBILITY_THEOREM.md) and [two_divisibility_experiment.py](two_divisibility_experiment.py). Adversarial AI review passed; external review and novelty confirmation pending.


## Even two-prime multipliers (21 December 2026)
For any two divisible coordinates, k=(y-x)/lcm(x+i,x+j) cannot be **2p or 2p^2 for an odd prime p**. The theorem also gives necessary restrictions on the surviving configurations with k=2p^a, including p^(d-a)<=12p^a+1 for the genuinely nondivisible adjacent case. See [EVEN_TWO_PRIME_MULTIPLIERS.md](EVEN_TWO_PRIME_MULTIPLIERS.md) and [even_two_prime_check.py](even_two_prime_check.py). Adversarial AI review passed; external review and novelty confirmation pending.
