# A Lean proof that the largest changing prime is at least 29

25 December 2026 · Erdős #850 · Machine-checked in Lean 4

[LARGEST_CHANGES.md](LARGEST_CHANGES.md) proved that every match has a changing prime of at least 29. Its proof had three parts that needed a human reader: the soundness of each test of the congruence sieve, Størmer's theorem behind the parity test, and the faithfulness of two C++ programs. This note replaces all three with a Lean development in [lean/](lean/).

## The theorem

From [lean/Erdos850Formal/Main.lean](lean/Erdos850Formal/Main.lean):

```lean
theorem erdos850_changing_prime_ge_29 (x y : ℕ) (hne : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    ∃ p, p.Prime ∧ 29 ≤ p ∧ ∃ i ≤ 2, (x + i).factorization p ≠ (y + i).factorization p
```

The statement uses only Mathlib's `Nat.primeFactors` and `Nat.factorization`. Its hypotheses are those of `Erdos850.erdos_850` in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures). Checking it means reading these six lines; nothing else in the development needs a human reader.

The same files also prove, without computation, that every match has at least three changing primes (`three_le_card_S`), and that at most one of the three ratios is a square (`not_two_square`).

## What Lean checks, and what it trusts

The development has no `sorry`. `#print axioms` reports:

```
'Erdos850.erdos850_changing_prime_ge_29' depends on axioms: [propext, Classical.choice, Quot.sound,
 Erdos850.allSmallSetsExcluded_true._native.native_decide.ax_1_1]
'Erdos850.three_le_card_S' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos850.not_two_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos850.Sieve.checkSet_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The fourth axiom of the main theorem is the one that `native_decide` creates. It records that the compiled program returned `true` on the 466 sets of primes up to 23. Lean compiles the sieve to native code and runs it, instead of reducing it in the kernel. The main theorem therefore trusts the Lean compiler and runtime as well as the kernel, the usual trust base for large Lean computations. Everything else, including the soundness of the sieve (`checkSet_sound`) and Størmer's theorem, uses only the three standard axioms. No part of the proof relies on the C++ programs or on any human check of them.

## How the proof is organised

| File | Content |
|---|---|
| `Erdos850Formal/Basic.lean` | Matches, the sets `E x y i` and `S x y`; every changing prime divides `y - x`; an odd prime changes at one offset only; `2` cannot increase at both endpoints; `|S| ≥ 3`; the progression identity |
| `Erdos850Formal/Stormer.lean` | **Størmer's theorem**: a positive solution of `x² - d y² = 1` whose `y` has all its prime factors in `d` is the fundamental solution. This follows M. Klazar's proof and uses Mathlib's `Pell.IsFundamental.eq_pow_of_nonneg` |
| `Erdos850Formal/Squares.lean` | At most one of the three ratios is a square, via Størmer applied to `x(x+2) = (x+1)² - 1` and `4X(X+1) = (2X+1)² - 1` |
| `Erdos850Formal/Residues.lean` | Soundness of every test on the true exponent digits: at a changing odd prime, modulo `p²`, at `2`, at an outside prime, at a pinned prime, and the parity test |
| `Erdos850Sieve.lean` | The sieve as a Lean program (core Lean only, compiled to native code) |
| `Erdos850Formal/SieveLemmas.lean` | Correctness of modular powers, trial division, the logarithm tables and the enumerations, and completeness of the indexed join |
| `Erdos850Formal/SieveSound.lean` | `checkSet_sound`: if `checkSet S chain true = true`, no match has `S` as its set of changing primes. The proof follows the true digits through every period |
| `Erdos850Formal/Main.lean` | The computation over the 466 sets of at least three primes up to 23, and the final theorems |

The sieve is the one of [CHANGING_SIEVE.md](CHANGING_SIEVE.md) and [LARGEST_CHANGES.md](LARGEST_CHANGES.md), with the chain $2,4,12,60,180,360,720,1440,15840$, outside primes up to 1441, the pinned-prime test with up to 64 pinned primes below 5000 per pure offset, and the indexed join at the first outside prime of each period. It differs from the C++ programs in how it computes, not in what it tests:

* its discrete-logarithm tables (for the primes below 5000) are checked when built, and `ppmL_eq` proves that residues read from them agree with direct modular exponentiation. A table that failed its check would simply not be used;
* it verifies each multiplicative order used by the pinned-prime test (`p^o ≡ 1` and `p^(o/r) ≢ 1` for every divisor `r > 1` of `o`) instead of trusting a search;
* it runs every set, including those that earlier notes excluded by other means, so the result does not depend on CHANGING_SIEVE or PRODUCT_CHANGES.

The parity test cannot be dropped. Without it no set closes: the all-zero digits, which stand for exponents divisible by every period, pass every congruence test. Formalising Størmer's theorem was therefore necessary.

## Reproduction

```sh
cd lean
lake exe cache get   # Mathlib's prebuilt files; without it Mathlib builds from source
lake build Erdos850Formal
```

The build used Lean 4.34.1 and Mathlib `d13f23b` on a machine with two cores. The Mathlib cache was unreachable, so Mathlib was built from source, which took about two hours. After that, `Main.lean` took 2,845 and 2,493 seconds in two runs, almost all of it in the `native_decide`; each other file takes under half a minute. Within the computation, the nine primes up to 23 take about forty minutes, nearly all of it on placements with 2 at both endpoints and five primes at one offset. [lean/Erdos850Formal.log](lean/Erdos850Formal.log) records the build with the `#print axioms` output.

## What this does not cover

Only $|S|\ge3$, the parity statement and $\max S\ge29$ are formalised. The other results of the paper, $\prod_{p\in S}p>10^6$, $|S|=3\Rightarrow\max S>10^5$ and $|S|=4\Rightarrow\max S>1000$, still rest on the C++ programs, and the last two also on the height bound $x>1.4\cdot10^8$. Raising the bound to 31 with the same program stalls on the ten primes up to 29 (see RESEARCH.md and [lean_max31_attempt.log](lean_max31_attempt.log)). The existence question of Erdős #850 remains open.

## Provenance

Claude (Anthropic) wrote the Lean files and this note on 25 December 2026. Lean checked them; no person has reviewed them.
