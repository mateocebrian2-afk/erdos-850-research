# A finite multiplier exclusion for Erdős problem 850

**Computer-assisted partial result (21 December 2026).** For positive integers x<y with equal radicals at three consecutive coordinates, assume x+i divides y+i for i=0,1,2. Write M=(y-x)/lcm(x,x+1,x+2). The certificate excludes every integer M from 301 through 1000. This extends the interval reported by Chowdhury (through 300) in this branch only. It is not a solution of the general open problem.

Project initiated and directed by Mateo Cebrian Fraile; mathematical research, implementation and first adversarial review were performed using ChatGPT and an AI subagent. No human peer review or acceptance by the catalog is claimed.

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
