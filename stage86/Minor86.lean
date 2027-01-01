import Dim86
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace Stage86
open MvPolynomial Finset Module
noncomputable section
set_option maxHeartbeats 1200000

/-- All bivariate binomial indices of total degree strictly less than K. -/
def Row86 (K : ℕ) := Σ i : Fin (K+1), Fin i.val

instance (K : ℕ) : Fintype (Row86 K) := by unfold Row86; infer_instance
instance (K : ℕ) : DecidableEq (Row86 K) := by unfold Row86; infer_instance

variable {K : ℕ}

def Row86.r (i : Row86 K) := i.2.val
def Row86.s (i : Row86 K) := i.1.val - 1 - i.2.val

theorem Row86.lt (i : Row86 K) : i.r+i.s < K := by
  unfold r s
  have := i.2.isLt
  have := i.1.isLt
  omega

private theorem eqRow86 {i j : Row86 K} (hr : i.r = j.r) (hs : i.s = j.s) : i=j := by
  unfold Row86.r at hr
  unfold Row86.s at hs
  have hi := i.2.isLt
  have hj := j.2.isLt
  have hf : i.1.val = j.1.val := by omega
  exact Sigma.ext (Fin.ext hf) ((Fin.heq_ext_iff hf).mpr hr)

theorem cardRow86 (K : ℕ) : Fintype.card (Row86 K) = K*(K+1)/2 := by
  unfold Row86
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) (K+1), sum_range_id]
  simp [mul_comm]

/-- From independent rows, select a square minor with all rows. -/
theorem select86 {F ρ ι : Type} [Field F] [Fintype ρ] [DecidableEq ρ] [Fintype ι]
    (A : Matrix ρ ι F) (h : LinearIndependent F A.row) :
    ∃ e : ρ → ι, Function.Injective e ∧ (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F A.col
  letI : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card ρ = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_cols,
      ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card h).symm
  let b := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ b, ha.comp b.injective, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact hli.comp b b.injective

private def fall86 (F : Type) [Field F] (i : Fin 2) : ℕ → MvPolynomial (Fin 2) F
  | 0 => 1
  | k+1 => fall86 F i k * (X i - C (k:F))

private theorem degFall86 (F : Type) [Field F] (i : Fin 2) (k : ℕ) :
    (fall86 F i k).totalDegree ≤ k := by
  induction k with
  | zero => simp [fall86]
  | succ k ih =>
    rw [fall86]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ih ((totalDegree_sub _ _).trans (by rw [totalDegree_X,totalDegree_C]; decide)))

private theorem evalFall86 {F : Type} [Field F] (z : Fin 2 → F) (i : Fin 2) (k : ℕ) :
    eval z (fall86 F i k) = (descPochhammer F k).eval (z i) := by
  induction k with
  | zero => simp [fall86]
  | succ k ih => rw [fall86,map_mul,map_sub,eval_X,eval_C,ih,descPochhammer_succ_eval]

private theorem fac86 {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (fun hh => (Nat.not_dvd_of_pos_of_lt (by omega) hk)
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)) (ih (by omega))


private def bin86 (p : ℕ) [Fact p.Prime] (i : Fin 2) (k : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  C (k.factorial : ZMod p)⁻¹ * fall86 (ZMod p) i k

private theorem degBin86 (p : ℕ) [Fact p.Prime] (i : Fin 2) (k : ℕ) :
    (bin86 p i k).totalDegree ≤ k :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact degFall86 _ _ _)

private theorem evalBin86 {p k n : ℕ} [Fact p.Prime] (hp : p.Prime) (hk : k < p)
    (z : Fin 2 → ZMod p) (i : Fin 2) (hz : z i = n) :
    eval z (bin86 p i k) = (n.choose k : ZMod p) := by
  rw [bin86, map_mul, eval_C, evalFall86, hz, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀ (fac86 hp hk)]


private theorem recover86 {p : ℕ} (a : Row86 K → ZMod p)
    (h : ∀ x y : ℕ, (∑ i : Row86 K, a i *
      ((x.choose i.r : ZMod p) * (y.choose i.s : ZMod p))) = 0) :
    ∀ i, a i = 0 := by
  intro i
  suffices ∀ m : ℕ, ∀ j : Row86 K, j.r+j.s=m → a j=0 from this _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j hj
    have hz := h j.r j.s
    rw [Finset.sum_eq_single j] at hz
    · simpa using hz
    · intro l _ hne
      by_cases hr : j.r < l.r
      · simp [Nat.choose_eq_zero_of_lt hr]
      by_cases hs : j.s < l.s
      · simp [Nat.choose_eq_zero_of_lt hs]
      have hlt : l.r+l.s < m := by
        by_contra! hge
        exact hne (eqRow86 (by omega) (by omega))
      rw [ih _ hlt l rfl, zero_mul]
    · simp


/-- Bivariate binomial interpolation. Separation by all polynomials of
    total degree less than K yields a nonsingular binomial minor, even
    when the two natural coordinates are arbitrary lifts modulo p. -/
theorem minor86 {ι : Type} [Fintype ι] {p K : ℕ} (hp : p.Prime)
    (hk : 0 < K) (hkp : K < p) (x y : ι → ℕ)
    (hsep : ∀ f : MvPolynomial (Fin 2) (ZMod p), f.totalDegree < K →
      (∀ t, eval ![(x t : ZMod p), (y t : ZMod p)] f=0) → f=0) :
    ∃ e : Row86 K → ι, Function.Injective e ∧
      (Matrix.of fun i j : Row86 K =>
        (Nat.choose (x (e j)) i.r : ZMod p) * (Nat.choose (y (e j)) i.s : ZMod p)).det ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := Matrix.of fun (i : Row86 K) (j : ι) =>
    (Nat.choose (x j) i.r : ZMod p) * (Nat.choose (y j) i.s : ZMod p)
  apply select86 A
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let f : MvPolynomial (Fin 2) (ZMod p) :=
    ∑ i : Row86 K, C (a i) * (bin86 p 0 i.r * bin86 p 1 i.s)
  have hf : f.totalDegree < K := by
    suffices f.totalDegree ≤ K-1 by omega
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_mul _ _).trans
    exact (Nat.add_le_add (degBin86 _ _ _) (degBin86 _ _ _)).trans (by have := i.lt; omega)
  have he (m n : ℕ) :
      eval ![(m:ZMod p), (n:ZMod p)] f =
        ∑ i : Row86 K, a i * ((m.choose i.r : ZMod p) * (n.choose i.s : ZMod p)) := by
    unfold f
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    have hi := i.lt
    rw [map_mul, eval_C, map_mul, evalBin86 (n:=m) hp (by omega) _ 0 rfl,
      evalBin86 (n:=n) hp (by omega) _ 1 rfl]
  have hz : f=0 := by
    apply hsep f hf
    intro t
    rw [he]
    have hh := congrFun ha t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
    exact hh
  apply recover86 a
  intro m n
  rw [← he,hz,map_zero]

end
end Stage86
#print axioms Stage86.Row86.lt
#print axioms Stage86.cardRow86
#print axioms Stage86.select86
#print axioms Stage86.minor86
