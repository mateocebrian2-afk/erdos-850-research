# Stage 33 — Four-corner, twenty-moment certificate for descending u = 15

**Author:** Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).

This snapshot extends stage 32 (#130). The notation is `n = c / 1169`
(natural-number quotient), `K = 100 n`, `R = c/K`, and `T = t/K`.
We work under the established predicate `Cubic850.Baja23 p q a b c d t 15`.
The original Erdős problem #850 is **not** claimed solved.

## Analytic and arithmetic improvements

* `Factorial33.lean` proves by elementary logarithm inequalities
  `sum_{f < M} log(f!) >= M^2/2 * log M - 3*M^2/4`.  Together with
  `M >= 4096`, this improves the earlier factorial lower estimate
  by at least `6*M*log 2` (relative to its coefficient of log M).
  `Coste33.lean` reduces the per-block finite-size cost from 14 to 8
  times the size of the block and log 2.
* `Shift33.lean` and `Transport33.lean` retain the exact vertical
  shift `5/2` in the four columns. The arithmetic lower bound is
  `(71.1041 K^2 + 1.209 K(c-1169n)) log 2 + 52.5 K log 3`,
  using the previously verified `sharpCombined` for the first term.
* Use the coupled budget `A(R,T)=(R-1.5849624 T/2)/15` instead of
  replacing the actual R by its global upper bound. The upper cost
  is compared with `71.1039+1.209(R-11.69)`.
* `Data33.lean` contains 10 fixed bands of T, 20 Chebyshev moments per
  each of seven blocks, and explicit rational multipliers. Each
  band uses 2 endpoints of R and 2 endpoints of T. `Grid33.lean`,
  `Assignment33.lean`, and `CornerBound33.lean` prove the upper
  envelope bound over the full rectangle, not merely at sample points.
  Convexity in R is exact, with a second-derivative correction in T.
  Both quadrature and the finite column lattice are corrected using
  certified curvature bounds. 
* `Turbo33.lean` provides an equivalent faster calculation. `Fast33.lean`
  proves that integer-scaled Chebyshev recurrence and outward rounding
  to multiples of 1/100000000 yield an upper bound for the same total.
  It does not assume equality after rounding.

## Certificate boundaries

The range of R is [11.69,11.725]. The T bands are:

| T endpoints | grid per column | worst exact rational excess, rounded up (1e-6) |
|---|---:|---:|
| 0.030–0.035 | 2048 | -315 |
| 0.035–0.040 | 2048 | -1148 |
| 0.040–0.050 | 2048 | -2059 |
| 0.050–0.060 | 2048 | -5946 |
| 0.060–0.080 | 1024 | -4083 |
| 0.080–0.100 | 1024 | -12141 |
| 0.100–0.120 | 1024 | -20933 |
| 0.120–0.150 | 1024 | -20895 |
| 0.150–0.180 | 1024 | -32845 |
| 0.180–0.220 | 1024 | -34334 |

The excess is `total - (71.1039+1.209(R-11.69))`.
`exact33.py` independently checks these 40 inequalities using exact fractions
and an integer Chebyshev recurrence. `exact33.log` records the execution.

## Verification

The source order is in `orden33.txt`. Use the same Lean 4.24 / Mathlib
environment as stage 32, with the previous stages' olean directories
in LEAN_PATH. `verificar33.sh` compiles the modules of this snapshot.
The exact Python checker uses only the standard library.
The optional `probe33.py`/`gen33.py` coefficient searches use NumPy/SciPy
and stage 32's exploratory `upper32.py`; they are not trusted inputs to Lean.

### Status of the assembled result

The analytic proof and the closure theorem
`Cubic850.N32.Corners33.exclusionLow15_from_checks` compile locally
with no sorryAx. Its only certificate argument is the explicit finite
family of 40 rational inequalities, all independently verified by
`exact33.py`. The final `native_decide` run for the rounded evaluator
is computationally expensive; the status is reported in
`verification-status.txt`. The `Final33.lean` source is included so
that the native certificate can be rerun and assembled, but is not
claimed compiled unless explicitly listed as such.

`SmallT33.lean` independently proves the unconditional consequences
`181 <= t`, `1/K <= T/181`, and
`0 <= R-11.69 < 1169*T/181` of the descending hypothesis. These are
important for the next narrow-T analysis: the normalized size losses
can be tied to T instead of uniformly paying the worst-case K bound.

### Next step (exploratory, not a proof)

`limit33.py` and `limit33.log` investigate the asymptotic point T=0,
R=11.69. With 48 moments, the limiting numerical excess is about
+0.0006242 using the current coarse logarithm-ratio bounds. Replacing
the 1/1000 log-ratio ceiling by 1/10000, and the bound 0.6931 for log 2
by 0.69314718, saves approximately 0.0024656 in the factorial part
alone at this point, yielding a projected excess of about -0.0018414.
This is a numerical diagnostic for the next stage, not a mathematical
claim for any T interval.

