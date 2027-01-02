import ExactRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- The arithmetic gluing step at a new exterior prime. The local point x
must be common to all rows. Representatives may already have been adjusted
by powers that preserve the internal congruences. -/
theorem attachRank117 {z x u v M p : ℕ} (hv : 0<v) (hM : 0<M)
    (hd : pool114 u v∣M) (hp : p.Prime) (hpM : ¬p∣M) (hl : layer114 u v M z)
    (hx : ∀ i : ℕ, i≤2 → ∃ n : ℕ, supported114 (base114 u v i) n ∧
      n ≡ target114 z u v i [MOD M] ∧ value116 z u v i n ≡ poly112 x u v i [MOD p]) :
    ∃ w : ℕ, w ≡ z [MOD v*M] ∧ w ≡ x [MOD p] ∧ layer114 u v (M*p) w := by
  have hvM : v∣M := by
    refine dvd_trans ?_ hd
    unfold pool114
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hcp := hp.coprime_iff_not_dvd.mpr hpM
  have hpv := hcp.of_dvd_right hvM
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder (hpv.mul_right hcp).symm z x
  have hwM := direct116 hM hd hv hw.symm hl
  have hh (i : ℕ) (hi : i≤2) :
      screen114 (base114 u v i) (M*p) (target114 w u v i) ∧
      p.Coprime (poly112 w u v i) ∧
      (target114 w u v i).gcd (M*p)=(target114 w u v i).gcd M := by
    obtain ⟨n,hs,hn,he⟩ := hx i hi
    have hc : p.Coprime n := hp.coprime_iff_not_dvd.mpr
      (fun h => hpM ((hs.2 _ hp h).trans ((baseDvd114 _ _ i).trans hd)))
    have modpoly {a b d : ℕ} (h : a ≡ b [MOD d]) :
        poly112 a u v i ≡ poly112 b u v i [MOD d] := by
      unfold poly112
      split_ifs
      · exact (((h.add_right 1).mul (h.add_right 2)).mul_left _).add_right _
      · exact ((h.mul (h.add_right 2)).mul_left _).add_right _
      exact ((h.mul (h.add_right 1)).mul_left _).add_right _
    have hg := (modpoly (hw.of_dvd (dvd_mul_right _ _))).gcd_eq
    have hpz := he.trans (modpoly hw').symm
    have hvg := hpv.of_dvd_right (Nat.gcd_dvd_right (poly112 z u v i) v)
    have hcp' : p.Coprime (poly112 w u v i) :=
      Nat.Coprime.symm (hpz.gcd_eq.symm.trans (hvg.mul_right hc).symm.gcd_eq_one)
    have hn' : n ≡ target114 w u v i [MOD p] := by
      apply Nat.ModEq.cancel_left_of_coprime hvg.gcd_eq_one
      rw [←hg]
      unfold target114
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      unfold value116 at hpz
      rwa [hg]
    have ht : p.Coprime (target114 w u v i) := hcp'.of_dvd_right (Nat.div_dvd_of_dvd
      (Nat.gcd_dvd_left (poly112 w u v i) v))
    refine ⟨(exactScreen114 (Nat.mul_pos hM hp.pos) (fun _ _ h =>
      (h.trans ((baseDvd114 _ _ i).trans hd)).trans (dvd_mul_right _ _))).mpr
      ⟨n,hs,(Nat.modEq_and_modEq_iff_modEq_mul hcp.symm).mp
        ⟨hn.trans (project114 hv hw).2.symm,hn'⟩⟩,hcp',?_⟩
    rw [Nat.gcd_comm,Nat.gcd_comm (target114 w u v i) M,ht.gcd_mul_right_cancel]
  refine ⟨w,hw,hw',hwM.1,?_,?_⟩
  · intro i hi
    obtain ⟨hs,hcp',hg⟩ := hh i hi
    refine ⟨hs,hg.symm ▸ (hwM.2.1 i hi).2.1,?_⟩
    intro q hq hqM
    rcases hq.dvd_mul.mp hqM with h|h
    · exact (hwM.2.1 i hi).2.2 q hq h
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
    have he : v*(w+u*block95 w/v+i)=(w+i)*poly112 w u v i := by
      rw [mul_add,mul_add,Nat.mul_div_cancel' (dvd_mul_of_dvd_right hwM.1 _)]
      interval_cases i <;> norm_num [poly112,block95] <;> ring
    exact ⟨fun h => hpv.dvd_of_dvd_mul_left (by rw [he];exact dvd_mul_of_dvd_left h _),
      fun h => hcp'.dvd_of_dvd_mul_right (by rw [←he];exact dvd_mul_of_dvd_right h _)⟩
  intro i j hi hj hij
  rw [(hh i hi).2.2,(hh j hj).2.2]
  exact hwM.2.2 i j hi hj hij

end Stage117

