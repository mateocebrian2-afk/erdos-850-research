import Main115

/-! Center a representative using the two extreme values. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

theorem center116 {u v M z a b : ℕ} (hu : 0<u)
    (ha : a ≡ poly112 z u v 0 [MOD 2*u*M])
    (hb : b ≡ poly112 z u v 2 [MOD 2*u*M]) :
    ∃ X : ℕ, X≤a+b ∧ (z+1 ≡ X [MOD M] ∨ z+1+X ≡ 0 [MOD M]) := by
  have ht : 2*u≠0 := by positivity
  have h : 2*u*(z+1)+b ≡ a [MOD 2*u*M] := by
    refine ((hb.add_left _).trans ?_).trans ha.symm
    rw [show 2*u*(z+1)+poly112 z u v 2=poly112 z u v 0 by norm_num [poly112];ring]
  rcases le_total b a with hba|hab
  · have hh : 2*u*(z+1) ≡ a-b [MOD 2*u*M] := by
      apply Nat.ModEq.add_right_cancel' b
      rwa [Nat.sub_add_cancel hba]
    have hd := (hh.dvd_iff (dvd_mul_right _ _)).mp (dvd_mul_right _ _)
    refine ⟨(a-b)/(2*u),(Nat.div_le_self _ _).trans (by omega),Or.inl ?_⟩
    apply Nat.ModEq.mul_left_cancel' ht
    rwa [Nat.mul_div_cancel' hd]
  · have hh : 2*u*(z+1)+(b-a) ≡ 0 [MOD 2*u*M] := by
      apply Nat.ModEq.add_right_cancel' a
      rwa [add_assoc,Nat.sub_add_cancel hab,zero_add]
    have hd : 2*u∣b-a := by
      have hh' := (hh.dvd_iff (dvd_mul_right _ _)).mpr (dvd_zero _)
      exact (Nat.dvd_add_iff_right (dvd_mul_right (2*u) (z+1))).mpr hh'
    refine ⟨(b-a)/(2*u),(Nat.div_le_self _ _).trans (by omega),Or.inr ?_⟩
    apply Nat.ModEq.mul_left_cancel' ht
    rwa [mul_add,Nat.mul_div_cancel' hd,mul_zero]

end Stage116
