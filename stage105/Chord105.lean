import All104
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A linear lower bound for the logarithm of each gcd and an upper
bound on the cubic excess, both obtained prime by prime. -/
namespace Stage105
open Stage98 Stage95
set_option maxHeartbeats 1500000

private theorem incLog105 {a b : ℕ} (ha : 0<a) (hs : same98 a b) :
    b.primeFactors ⊆ a.primeFactors := by
  intro p hp
  obtain ⟨hu,hv,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hu,(hs p hu).mpr hv,ha.ne'⟩

private theorem sumLog105 {n a : ℕ} (hn : 0<n) (hs : n.primeFactors ⊆ a.primeFactors) :
    Real.log n = ∑ p ∈ a.primeFactors, (n.factorization p : ℝ)*Real.log p := by
  have he : n = ∏ p ∈ a.primeFactors, p^(n.factorization p) := by
    exact (Nat.factorization_prod_pow_eq_self hn.ne').symm.trans
      (Finsupp.prod_of_support_subset n.factorization hs (fun p k => p^k) (by simp))
  have hc : (n : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ)^(n.factorization p) := by
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun z : ℕ => (z:ℝ)) he
  rw [hc,Real.log_prod]
  · simp only [Real.log_pow]
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).pos
  positivity

private theorem localChord105 {A B l u : ℝ} (hl : 0≤l ∧ l≤1) (hu : 0≤u)
    (h : l*A ≤ B ∧ B ≤ (3+u)*A) :
    (1-l)*B+l*(2+u)*A ≤ (3+u-l)*min A B := by
  rcases le_total A B with hm|hm
  · rw [min_eq_left hm]
    linarith only [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hl.2)]
  rw [min_eq_right hm]
  linarith only [mul_le_mul_of_nonneg_left h.1 (by linarith : 0≤2+u)]

theorem chord105 {a b : ℕ} (ha : 0<a) (hb : 0<b) (hs : Stage98.same98 a b)
    {l u : ℝ} (hl : 0≤l) (hl1 : l≤1) (hu : 0≤u)
    (h : ∀ p : ℕ, p.Prime → p∣a → l*(a.factorization p:ℝ) ≤ (b.factorization p:ℝ) ∧
      (b.factorization p:ℝ) ≤ (3+u)*(a.factorization p:ℝ)) :
    (1-l)*Real.log b + l*(2+u)*Real.log a ≤ (3+u-l)*Real.log (a.gcd b) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hga := Nat.primeFactors_mono (Nat.gcd_dvd_left a b) ha.ne'
  rw [sumLog105 hb (incLog105 ha hs),sumLog105 ha (Finset.Subset.refl _),
    sumLog105 hg hga,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply,Nat.cast_min,
    ←mul_assoc,←mul_assoc,←mul_assoc,←add_mul]
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact mul_le_mul_of_nonneg_right (localChord105 ⟨hl,hl1⟩ hu (h p hp' hd))
    (Real.log_natCast_nonneg p)


private theorem localExcess105 {A B u : ℝ} (hb : 0≤B) (hu : 0≤u) (h : B ≤ (3+u)*A) :
    3*B ≤ (3+u)*min B (3*A) := by
  rcases le_total B (3*A) with hm|hm
  · rw [min_eq_left hm]
    linarith only [mul_nonneg hu hb]
  rw [min_eq_right hm]
  linarith only [h]

theorem excess105 {a b : ℕ} (ha : 0<a) (hb : 0<b) (hs : Stage98.same98 a b)
    {u : ℝ} (hu : 0≤u)
    (h : ∀ p : ℕ, p.Prime → p∣a → (b.factorization p:ℝ) ≤ (3+u)*(a.factorization p:ℝ)) :
    (3+u)*Real.log (Stage95.part95 b a 3) ≤ u*Real.log b := by
  let g := b.gcd (a^3)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hb
  have hba := incLog105 ha hs
  have hga := (Nat.primeFactors_mono (Nat.gcd_dvd_left b (a^3)) hb.ne').trans hba
  have hu' : 3*Real.log b ≤ (3+u)*Real.log g := by
    rw [sumLog105 hb hba,sumLog105 hg hga,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    unfold g
    rw [Nat.factorization_gcd hb.ne' (by positivity),Finsupp.inf_apply,Nat.cast_min,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
      ←mul_assoc,←mul_assoc]
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mul_le_mul_of_nonneg_right (localExcess105 (by positivity) hu (h p hp' hd))
      (Real.log_natCast_nonneg p)
  have he : part95 b a 3 * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hv := partPos95 hb a 3
  have hm := congrArg (fun z : ℕ => Real.log z) he
  dsimp only at hm
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hm
  rw [show Real.log (part95 b a 3)=Real.log b - Real.log g from eq_sub_of_add_eq hm]
  linarith only [hu']
end Stage105
