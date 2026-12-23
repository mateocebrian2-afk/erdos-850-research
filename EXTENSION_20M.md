# Four million additional smaller starts for Erdős #850

22 December 2026 · Computer-assisted extension for review

**Result.** For positive integers $x<y$ with
$\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$,
the combined lower bound is $x>20{,}000{,}000$. The calculation does
not impose an upper bound on $y$. The general existence question remains open.

## Dependency and computation

This extends [the 16-million result](MIDDLE_RANK_RECONSTRUCTION.md)
using the unchanged `extend_middle_reconstruct.py` from
[commit c155e98](https://github.com/mateocebrian2-afk/erdos-850-research/tree/c155e98f94f2e8e56f9cf46e6b0f8ae45e57eed9).
It takes the previous interval and the [quartic cutoff](QUARTIC_SQUAREFREE_BOUND.md)
through 5,000,000 as inputs. Neither was recomputed here.
The separate [shared endpoint criterion](SHARED_ENDPOINTS.md) is not
used for this interval.

The [smaller-start reduction](SMALLER_START_BOUND.md) covers every
potential partner by its three squarefree parts. After the prime-power
and baseline exclusions, the quartic cutoff applies to the partner
and the [fixed residue test](SUPPORT_RESIDUE_SIEVE.md) checks necessary
congruences. The [middle-index test and reconstruction](MIDDLE_RANK_RECONSTRUCTION.md)
then apply. All continued-fraction budget cases pass to the
[linked](LINKED_EXPONENT_SIEVE.md) and [simultaneous](MULTI_LINKED_SIEVE.md)
sieves. This computation uses the work of Mateo Cebrian Fraile's project
and Luis Cebrian Fraile's contributed sieves.

The first numeric column counts starts. All later columns count
candidate triples, which may occur more than once per start.

| Interval | Starts | Baseline | After quartic and fixed | After middle | After single linkage | After simultaneous |
|---|---:|---:|---:|---:|---:|---:|
| [16,000,001–17,000,000](shared_extension.log) | 1,000,000 | 122,807 | 32,894 | 11,051 | 900 | 0 |
| [17,000,001–20,000,000](shared_extension_20m.log) | 3,000,000 | 368,921 | 99,107 | 34,125 | 2,668 | 0 |
| Total | 4,000,000 | 491,728 | 132,001 | 45,176 | 3,568 | 0 |

All 45,176 candidates surviving the middle stage were budget cases.
Every one was subsequently excluded. No final Pell fallback was needed.
The intervals are contiguous with the preceding result, giving the stated bound.

## Two exact reconstructions

In two cases the middle and endpoint indices agreed and the canonical
endpoint test passed. The predicted central valuations forced $y=x$.
The two blocks containing these candidates were replayed with the same
driver to identify the inputs.

| Start | Candidate squarefree parts | Endpoint d | Common index | x(x+2)/d |
|---:|---|---:|---:|---:|
| 19,154,512 | (10834, 19154513, 2) | 5,417 | 684,090 | 67,730,361,504 |
| 19,419,123 | (3, 4854781, 5) | 15 | 1,213,695 | 25,140,158,461,825 |

Both quotients are nonsquares, so the reconstructed start itself
cannot realize that candidate. This records the effect at this stage.
A later sieve might also exclude them.

## Reproduction

Linux, Python 3.12.16, standard library, multiprocessing fork, assertions enabled.
Run from the repository root.

~~~sh
python3 extend_middle_reconstruct.py --lo 16000001 --hi 17000000 --workers 7 --block-size 50000 > first.out
diff -u shared_extension.log first.out
python3 extend_middle_reconstruct.py --lo 17000001 --hi 20000000 --workers 7 --block-size 50000 > second.out
diff -u shared_extension_20m.log second.out
python3 audit_shared_extension.py > audit.out
diff -u shared_extension_audit.log audit.out
~~~

The [audit](audit_shared_extension.py) checks coverage, stage counts and
totals for all 80 blocks. A separate sieve of primes and prime powers
recounts all 699,733 starts with a singleton support. The audit also
replays both reconstructions with the project's middle routines and
checks the nonsquares by integer square root. See the [output](shared_extension_audit.log).
This audit does not independently reimplement the full computation.
The result is pending external mathematical and computational review.
