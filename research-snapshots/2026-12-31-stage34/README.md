# Stage 34 — Descending u=15: exact certificates for the last normalized interval

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).

This work extends stages 32 and 33. With $n=\lfloor c/1169\rfloor$, $K=100n$, $R=c/K$, $T=t/K$, stage 32 excluded $T\ge0.22$ in the descending `Baja23 ... 15` hypothesis; stage 33 reduced the problem to $T<0.03$, conditional in Lean on 40 rational inequalities checked independently by exact arithmetic. Stage 34 treats the whole remaining interval $[0,0.03]$, using 48 Chebyshev moments.

**This is a proof project for a single descending exponent, not the entire Erdős #850 problem.** The exact computation is an independently reproducible certificate. The verification-status file distinguishes checked Lean modules from the native certificate calculations and final assembly.

## New unconditional arithmetic lemma

`TMin34.lean` proves `Cubic850.N34.t_min263 : Baja23 p q a b c d t 15 → 263 ≤ t`.
In the interval 181≤t<263, the prior results $t\equiv15\pmod8$, $\gcd(t,15)=1$ and $p>10^8$ reduce to t=191,199,223,239,247. Factor lists for $3^{t-15}-1$ are verified for product, size and pairwise gcd. Every small factor is <(10^8)^5. The large cofactor at t=247 is excluded by a new modular-order certificate (`Order34.lean`), not by an unverified assertion of primality. For that cofactor Q, $F=13,555,082,607,560$ is the order of the certified residue modulo every prime divisor p of Q. Thus $F\mid p-1$, and $Q<F^5<p^5$, which is incompatible with p^5|Q. Modular exponentiation is implemented by repeated squaring and proved correct.

This improves the coupling to $1/K\le T/263$, $R-11.69<1169T/263$. In each band $T\in[l,h]$ we use
$$
  \operatorname{cap}=\min(1/33400,h/263),\qquad
  R\in[11.69,11.69+\min(0.035,1169h/263)].
$$

## Sharper analytic certificate

* `Curv34.lean` proves an arbitrary-degree one-sided bound on the second derivative of an entire Chebyshev polynomial after collecting its coefficients. It retains all cancellations and the sign of the constant coefficient. This replaces the termwise sum of absolute second derivatives. The theorem applies to any index set and any finite number of moments.
* `Fine33.lean` (completed after the stage 33 snapshot was published, included here) proves the logarithm-ratio lemma for any positive denominator and the finer factorial bound with any certified lower bound for log 2.
* `Fast34.lean` implements the shared Chebyshev recurrence with exact integer arithmetic and proves the upward-rounded total is a rigorous upper bound.
* The cost uses log-ratio ceilings with denominator 100000 and log 2 bounds 0.6931471803 and 0.6931471808. It pays 77 cap instead of 77/33400, and the column lattice error uses cap² instead of the previous fixed bound.
* `data34.json` contains 16 candidate bands and the rational coefficients (integers divided by 100000). `make_data34.py` deterministically emits `Data34.lean` from JSON. The optimizer is not trusted. All coefficient/curvature/log-ratio inequalities and the 64 corners are checked independently by `exact34.py` and `exact34.cpp`.

## Independent exact verification

The C++ checker evaluates $T_j(z)$ with shared denominators. If $z=Z/D$, it calculates $C_j=D^j T_j(z)$ using $C_0=1,C_1=Z,C_{j+2}=2ZC_{j+1}-D^2C_j$. Scores use one common denominator for all blocks and nodes of a column, so the maximum and weighted trapezoid sums are exact integers. For each column only the final fraction is normalized. GMP integer comparisons also verify the logarithmic ratio powers. Python uses Fraction for the remaining quantities.

Build and run:
```sh
g++ -O3 -std=c++17 exact34.cpp -lgmpxx -lgmp -o exact34
python3 exact34.py
```

All 64 new checks passed. Worst corner excesses relative to (71.1041+1.209(R-11.69)), rounded **upward** to millionths:

| T band | worst excess × 10^6 |
|---|---:|
| [0.000, 0.001] | -1892 |
| [0.001, 0.002] | -1717 |
| [0.002, 0.003] | -1479 |
| [0.003, 0.004] | -1235 |
| [0.004, 0.005] | -976 |
| [0.005, 0.006] | -721 |
| [0.006, 0.007] | -474 |
| [0.007, 0.008] | -304 |
| [0.008, 0.009] | -721 |
| [0.009, 0.011] | -1152 |
| [0.011, 0.013] | -1749 |
| [0.013, 0.015] | -2613 |
| [0.015, 0.018] | -3424 |
| [0.018, 0.021] | -4700 |
| [0.021, 0.025] | -5931 |
| [0.025, 0.030] | -7516 |

The Lean target is the slightly smaller 71.10405 + 1.209(R−11.69), leaving a strict contradiction against the arithmetic floor (margin 0.00005). The worst verified rational excess against the floor is at most −304/10^6.

The analytic theorem in Cierre34 is designed to combine the two explicit rational certificate families with the earlier checked arithmetic. The exact results are evidence for the entire descending u=15 branch, but the native Lean certificate evaluation remains a distinct verification obligation. See verification-status.txt for the state at publication.

## Reproduce

Lean 4.24 / Mathlib, with previous snapshot olean directories in LEAN_PATH. In particular compile `Fine33.lean` (included) in the new directory, then `orden34.txt` in order. `CheckParams34.lean` is the native check for the fine curvature and ratio parameters. The exact C++ and Python checker is independent of Lean (`g++ -O3 -std=c++17 exact34.cpp -lgmpxx -lgmp -o exact34 && python exact34.py`); the solver `smooth34.py` is exploratory and not part of the trusted proof.
