# Smaller-start extension through 22 million

22 December 2026 · Erdős #850 · Computer-assisted result pending review

**Claim.** If positive integers $x<y$ have the same prime divisors at
each of the three positions $x+i,y+i$, $0\le i\le2$, then
$x>22{,}000{,}000$. No upper bound on $y$ is assumed.

## Computation

This combines the [20-million result](EXTENSION_20M.md) with 40 consecutive
blocks of 50,000 starts in the [new log](mixed_extension_22m.log).
The interval used the unchanged [reconstruction driver](extend_middle_reconstruct.py)
at [4aac84e](https://github.com/mateocebrian2-afk/erdos-850-research/tree/4aac84eef68556017ed90b049f4ebea40d03d940).
It takes the previous interval and the [quartic result through five million](QUARTIC_SQUAREFREE_BOUND.md)
as inputs. Neither was rerun for this extension.

| Stage | Candidate triples still possible |
|---|---:|
| Baseline after initial exclusions | 248,098 |
| Quartic cutoff and fixed support residues | 66,615 |
| Middle reconstruction | 23,509 |
| Single-prime linkage | 1,840 |
| Simultaneous linkage | 0 |

The table counts possible parity triples, not starts. The
[baseline](SMALLER_START_BOUND.md) covers every partner using squarefree
parts. The [fixed residue filter](SUPPORT_RESIDUE_SIEVE.md) and
[middle reconstruction](MIDDLE_RANK_RECONSTRUCTION.md) apply necessary
conditions to each candidate. All 23,509 middle-stage survivors were
continued-fraction budget cases. They went forward to the
[linked](LINKED_EXPONENT_SIEVE.md) and [simultaneous](MULTI_LINKED_SIEVE.md)
sieves. No case remained for the final Pell fallback. This computation
uses the work of Mateo Cebrian Fraile's project and Luis Cebrian Fraile's
contributed sieves.

The new [odd-order comparison](MIXED_CHARACTERS.md) is a separate
experiment on 100,000 starts and one worked example. It is not a
dependency of this extension.

## Reproduction

Linux, Python 3.12.16, standard library, multiprocessing fork and assertions enabled.
Run from the repository root.

~~~sh
python3 extend_middle_reconstruct.py --lo 20000001 --hi 22000000 --block-size 50000 --workers 7 > run22.out
diff -u mixed_extension_22m.log run22.out
python3 audit_mixed_extension.py > audit22.out
diff -u mixed_extension_audit.log audit22.out
~~~

The [audit](audit_mixed_extension.py) reuses the 20-million block checks,
including the independent sieve for all 346,767 starts with a prime-power
coordinate. It checks coverage, stage accounting and totals. See the
[audit output](mixed_extension_audit.log). The audit does not independently
reimplement the complete elimination. The general question remains open.
