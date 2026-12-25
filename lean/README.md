# Lean files for Erdős #850

This Lake project (Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) has three libraries:

* `Erdos850Formal` with `Erdos850Sieve`: a proof that every match has a changing prime of at least 29 (`Erdos850.erdos850_changing_prime_ge_29`), with Størmer's theorem and the congruence sieve formalised. See [../FORMAL_VERIFICATION.md](../FORMAL_VERIFICATION.md). Build with `lake build Erdos850Formal`; the `native_decide` in `Erdos850Formal/Main.lean` runs for about 50 minutes on two cores. The build output, including `#print axioms`, is in [Erdos850Formal.log](Erdos850Formal.log).
* `Erdos850AbcBridge`: the bridge from the explicit abc inequality to effective finiteness, described below.

## Lean bridge: explicit abc ⟹ effective finiteness

`Erdos850AbcBridge.lean` takes the published statement `AbcInequalityRationals.Statement` (L. Alpöge, 7 December 2026) as a hypothesis. From it the file proves:

| Theorem | Content |
| --- | --- |
| `lt_bound_of_abc` | if `x < y` and `(y+i).primeFactors ⊆ (x+i).primeFactors` for `i = 0, 1, 2`, then `y + 1 < tower 3 102 ^ 2` |
| `tower_sq_eq` | `tower 3 102 ^ 2 = 2 ^ 2 ^ (2 ^ 102 + 1)` |
| `pair_lt_bound` | both members of an Erdős 850 pair are below the bound |
| `erdos_850_pairs_finite` | the set of Erdős 850 pairs is finite |
| `erdos_850_iff_bounded` | the Formal Conjectures statement `Erdos850.erdos_850` holds if and only if a pair exists below the bound |

The file contains no `sorry` (the word appears once, in a comment). `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The mathematics is in [../EFFECTIVE_FINITENESS.md](../EFFECTIVE_FINITENESS.md).

## Provenance of the copied statements

* `AbcInequalityRationals`: `statements/AbcInequalityRationals.lean` of [AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude), commit `d4095ec` (sha256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`). Three things are omitted: the import line, the placeholder `theorem statement : Statement := sorry`, and the line `open NumberField Height IsDedekindDomain Real Module`. A line-by-line diff shows nothing else differs. With `open Real Module` restored, the elaborated definitions printed with `pp.all` are byte-identical. The other three namespaces are not defined by the imports used here.
* `FC.Erdos850.erdos_850_statement`: `FormalConjectures/ErdosProblems/850.lean` of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), commit `9212377` (sha256 `ded4750e6f747320683510751c2bb51a1b96d34eb3cd40c35d953563dd5a7b4e`), as a `def … : Prop`.

## How it was checked (23 December 2026)

* Lean v4.34.1 (official release archive) and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, the versions of the Lean proofs. `lake-manifest.json` pins the same revisions of every dependency as Sutherland's project 11.
* The Mathlib cache server was not reachable from the build machine. The 2,044 modules that the imports need were therefore built from source.
* `lake env lean Erdos850AbcBridge.lean` exits with status 0. The output is in [Erdos850AbcBridge.log](Erdos850AbcBridge.log), with the file's sha256.

This folder is itself a Lake project. With elan installed, run `lake exe cache get` (it downloads Mathlib's build) and then `lake build` in this folder. The same build was also run from a copy of this folder, against the Mathlib built from source, and it succeeds. Alternatively, place the file in any Lake project that requires Mathlib at that commit, such as Sutherland's project 11, and run `lake env lean Erdos850AbcBridge.lean`.

## What the bridge does not do

A bridge relates two statements. It does not check any proof of its hypothesis; that check is Sutherland's ([verification](https://math.mit.edu/~drew/alpoge-anon-claude/)). The proof of `AbcInequalityRationals.Statement` is in project 11. It has not been imported here, because building it means compiling about 14.6 million lines. To obtain the bound with no hypothesis, put this file's theorems in that project, replace the copied statement by `import Statements.AbcInequalityRationals`, and apply them to `AbcInequalityRationalsProof.theoremProved`. This has not been done.
