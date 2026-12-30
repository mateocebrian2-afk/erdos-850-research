# Erdős problem 850 — verified research snapshot, 30 December 2026

**Author:** Mateo Cebrián Fraile. AI-assisted research, numerical exploration and Lean formalization (ChatGPT). This is a partial-progress submission, **not a proof of the full problem**.

## Main results

* The Lean theorem `Cubic850.cinco850` reduces the descending branch (`Family850`, `d < b`) to odd exponents u in {3,5,7,9,15}. The former conditional u=11 exclusion is now unconditional: `Cubic850.once850` and `Cubic850.Momentos26.Cert11.techo11` close the analytic envelope using a rational certificate checked in Lean. The upper bound is 24.36 K² log 2 versus a lower bound 24.37 K² log 2.
* The new exact residue-class Vandermonde inequality implies, for the four-column normalized minor of the remaining u=15 case, simultaneous v_3(|D|) >= 0.152 K² and v_5(|D|) >= 0.170 K². Combined with the binary valuation, `Cubic850.N29.preparedFour15` proves log|D| >= 22.44 K² log 2. Here K=5 floor(c/46), K>=30000. This does **not** close u=15.
* The variable-height grid rank theorem `Cubic850.Interp20.variable_independent` permits arbitrary block sizes and column heights (subject to the cardinality and injectivity conditions in its statement). The new residue estimate keeps the actual residue populations and normalizes all prime contributions to the same integer.
* Numerical exploration (not a proof) finds negative continuous-limit gaps for seven groups at theta=t log 3/log q=0.5, 0.75, and 1, but a small positive gap at theta=0. These are isolated samples, not verified interval bounds. The endpoint theta=1 is only a limit, not an admissible tuple.

Further work must close u=15 (including finite rounding and analytic upper bounds), the other remaining exponents, and the inverse orientation. No full solution is claimed.

## Complete reproducibility package

Download [Residuo15_850_fuentes.zip](Residuo15_850_fuentes.zip), extract it, and follow its README and verification scripts. It contains the cumulative formalization (889 top-level Lean modules), earlier notes/proofs, certificates, source generators, exploration scripts, and compile logs. All ten stage-29 modules and the stage-28 closure were verified locally with Lean 4.24.0 and Mathlib v4.24.0; the new analytical lemmas use the standard Lean classical axioms. The finite certificates inherit Lean's native_decide compiler trust. The archive is the self-contained source tree; the separately browsable Lean files here are an index/selection, not a standalone Lake package.

```sh
unzip Residuo15_850_fuentes.zip
cd Residuo15_850
sha256sum --quiet -c SHA256SUMS
lake update
lake exe cache get
JOBS=2 lake env bash verificar29.sh
```

See the Spanish [stage 29 report](README29.md), [stage 28 report](README28.md), [stage 27 report](README27.md), and previous reports. Numeric experiments are explicitly separated from formal theorems.
604dbd35d6b768213b5ac4282a9ca2d0232e7ae6410910a45e8f2fbb8df569e6  Residuo15_850_fuentes.zip
