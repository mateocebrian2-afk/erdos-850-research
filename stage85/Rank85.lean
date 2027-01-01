import Taylor85
namespace Stage85
open Matrix Real Finset Module
set_option maxHeartbeats 1800000
variable {n : ℕ}

private theorem detLeibniz85 {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ)
    (hd : A.det ≠ 0) (B : ℝ) (hb : ∀ σ : Equiv.Perm (Fin m),
      ∏ j, |A (σ j) j| ≤ exp B) :
    log |A.det| ≤ (m : ℝ) * log (m : ℝ) + B := by
  apply (log_le_iff_le_exp (abs_pos.mpr hd)).mpr
  rw [exp_add, exp_nat_mul, exp_log (by positivity), Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), exp B := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simpa [hs] using hb σ
    _ = (m.factorial : ℝ) * exp B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow m)
      (exp_pos _).le


theorem rankCut85 (A B : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) (hV : ∀ i, A i ∈ V)
    (s : Finset (Fin n)) (h : (Matrix.of (s.piecewise A B)).det ≠ 0) :
    s.card ≤ finrank ℝ V := by
  let v : s → Fin n → ℝ := fun i => A i.val
  have hv : LinearIndependent ℝ v := by
    have hh := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp
      (fun i : s => i.val) Subtype.val_injective
    have he : v = (fun i => (Matrix.of (s.piecewise A B)) i) ∘
        (fun i : s => i.val) := by
      funext i j
      simp [v,Finset.piecewise,i.property]
    rw [he]
    exact hh
  have hs : Submodule.span ℝ (Set.range v) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hV _
  have := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hv,Fintype.card_coe] at this

private theorem mixed85 (hn : 0<n) (J : ℝ) (hJ : 0<J)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) (hV : ∀ i, A i ∈ V)
    (hr : 100*finrank ℝ V ≤ 27*n)
    (ha : ∀ i j, |A i j| ≤ exp (1.07*J)) (hb : ∀ i j, |B i j| ≤ exp (-0.55*J))
    (s : Finset (Fin n)) :
    |(Matrix.of (s.piecewise A B)).det| ≤ exp ((n:ℝ)*log n-0.11*n*J) := by
  by_cases he : (Matrix.of (s.piecewise A B)).det = 0
  · rw [he,abs_zero];exact (exp_pos _).le
  have hs := rankCut85 A B V hV s he
  let w := fun i : Fin n => (if i ∈ s then 1.62*J else 0) + (-0.55*J)
  have hw : ∀ i j, |(Matrix.of (s.piecewise A B)) i j| ≤ exp (w i) := by
    intro i j
    by_cases hi : i ∈ s
    · simpa [w,Finset.piecewise,hi,show 1.62*J + -(0.55*J) = 1.07*J by ring] using ha i j
    · simpa [w,Finset.piecewise,hi] using hb i j
  apply (Real.log_le_iff_le_exp (abs_pos.mpr he)).mp
  have hh (σ : Equiv.Perm (Fin n)) :
      ∏ j, |Matrix.of (s.piecewise A B) (σ j) j| ≤ exp (∑ i, w i) := by
    rw [Real.exp_sum,←Equiv.prod_comp σ (fun i => exp (w i))]
    exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hw _ _)
  apply (detLeibniz85 hn _ he _ hh).trans
  have hs' : (100:ℝ)*s.card ≤ 27*n := by
    exact_mod_cast (show 100*s.card≤27*n by omega)
  unfold w
  rw [sum_add_distrib,Finset.sum_ite_mem,univ_inter,sum_const,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hs' hJ.le,
    mul_pos (show (0:ℝ)<n by positivity) hJ]

/-- An entrywise perturbation bound for a matrix of small rank. -/
theorem lowRank85 (hn : 0<n) (J : ℝ) (hJ : 0<J) (hs : log n+1 ≤ 0.1*J)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) (hV : ∀ i, A i ∈ V)
    (hr : 100*finrank ℝ V ≤ 27*n)
    (ha : ∀ i j, |A i j| ≤ exp (1.07*J)) (hb : ∀ i j, |B i j| ≤ exp (-0.55*J)) :
    |(A+B).det| < 1 := by
  have he : (A+B).det = ∑ s : Finset (Fin n), (Matrix.of (s.piecewise A B)).det :=
    (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap.map_add_univ A B
  rw [he]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun s _ => mixed85 hn J hJ A B V hV hr ha hb s))
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,←Real.exp_log (by norm_num : (0:ℝ)<2),
      ←Real.exp_nat_mul,←Real.exp_add,Real.exp_lt_one_iff]
  have hh : log 2 < 1 := by linarith [log_two_lt_d9]
  have hn' : 0 < (n:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hs hn'.le,mul_lt_mul_of_pos_left hh hn',mul_pos hn' hJ]

end Stage85
#print axioms Stage85.rankCut85
#print axioms Stage85.lowRank85
