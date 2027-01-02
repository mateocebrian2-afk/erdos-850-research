import ImageProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

/-- Certifying the internal layer once suffices for all zero patterns and
all coprimality conditions, provided the three screens hold. -/
theorem rebuildProfile118 {u v M z : ℕ} (hm : 0<M) (hd : pool114 u v∣M)
    (hl : layer114 u v (pool114 u v) z)
    (hs : ∀ i : Fin 3, screen114 (base114 u v i.val) M (target114 z u v i.val)) :
    layer114 u v M z := by
  let P := pool114 u v
  have hv : v∣P := by
    unfold P pool114
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have g (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime)
      (hg : p∣(target114 z u v i).gcd M) : p∣P :=
    ((hs ⟨i,by omega⟩).1.2 p hp hg).trans (baseDvd114 _ _ _)
  refine ⟨hl.1,?_,?_⟩
  · intro i hi
    have hdiv : (target114 z u v i).gcd P ∣ (target114 z u v i).gcd M :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hd)
    refine ⟨hs ⟨i,by omega⟩,(hl.2.1 i hi).2.1.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm) hdiv),?_⟩
    intro p hp hpm
    by_cases h : p∣P
    · exact (hl.2.1 i hi).2.2 p hp h
    have hpv := (hp.coprime_iff_not_dvd.mpr h).of_dvd_right hv
    have hpt : p.Coprime (target114 z u v i) :=
      hp.coprime_iff_not_dvd.mpr (fun hh => h (g i hi p hp (Nat.dvd_gcd hh hpm)))
    have hpc : p.Coprime (poly112 z u v i) := by
      have hh := (hpv.of_dvd_right (Nat.gcd_dvd_right (poly112 z u v i) v)).mul_right hpt
      unfold target114 at hh
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
    have he : v*(z+u*block95 z/v+i)=(z+i)*poly112 z u v i := by
      rw [mul_add,mul_add,Nat.mul_div_cancel' (dvd_mul_of_dvd_right hl.1 _)]
      interval_cases i <;> norm_num [poly112,block95] <;> ring
    exact ⟨fun h => hpv.dvd_of_dvd_mul_left (by rw [he];exact dvd_mul_of_dvd_left h _),
      fun h => hpc.dvd_of_dvd_mul_right (by rw [←he];exact dvd_mul_of_dvd_right h _)⟩
  intro i j hi hj hij
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have h := g i hi p hp hpi
  have hh := Nat.dvd_gcd (Nat.dvd_gcd (hpi.trans (Nat.gcd_dvd_left _ _)) h)
    (Nat.dvd_gcd (hpj.trans (Nat.gcd_dvd_left _ _)) h)
  rw [(hl.2.2 i j hi hj hij).gcd_eq_one] at hh
  exact hp.not_dvd_one hh

end Stage118
