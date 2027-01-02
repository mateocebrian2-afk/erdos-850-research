import ConcreteMix114

/-! Gluing prime-power lifts in the exponent rather than in the value. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113

set_option maxHeartbeats 800000

def fullMix114 (a m : ℕ) :=
  a ≡ 1 [MOD m] ∧ ∀ n t : ℕ, t ≡ 1 [MOD m] → ∃ j : ℕ, a^j ≡ t [MOD m^n]

private theorem shiftMix114 {a m i j n : ℕ} (h : a ≡ 1 [MOD m]) (he : i ≡ j [MOD m^n]) :
    a^i ≡ a^j [MOD m^n] := by
  have aux {x y : ℕ} (he : x ≡ y [MOD m^n]) (hle : x ≤ y) : a^x ≡ a^y [MOD m^n] := by
    have hh := neutralProbe113 h ((Nat.modEq_iff_dvd' hle).mp he)
    have h1 := hh.mul_left (a^x)
    rw [←pow_add,Nat.add_sub_of_le hle,mul_one] at h1
    exact h1.symm
  rcases le_total i j with h|h
  · exact aux he h
  exact (aux he.symm h).symm

theorem glueMix114 {a m w : ℕ} (hc : m.Coprime w)
    (hm : fullMix114 a m) (hw : fullMix114 a w) : fullMix114 a (m*w) := by
  refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm.1,hw.1⟩,?_⟩
  intro n t ht
  obtain ⟨i,hi⟩ := hm.2 n t (ht.of_dvd (dvd_mul_right _ _))
  obtain ⟨j,hj⟩ := hw.2 n t (ht.of_dvd (dvd_mul_left _ _))
  have hc' := (hc.pow_left n).pow_right n
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hc' i j
  refine ⟨k,?_⟩
  rw [mul_pow]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc').mp
    ⟨(shiftMix114 hm.1 hk).trans hi,(shiftMix114 hw.1 hk').trans hj⟩

theorem primeMix114 {p a w : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : 0<a)
    (he : a ≡ w [MOD p^2]) (hw : w ≡ 1 [MOD p]) (hh : ¬ w ≡ 1 [MOD p^2]) :
    fullMix114 a p := by
  have h1 := (he.of_dvd (show p∣p^2 by exact dvd_pow_self _ (by decide))).trans hw
  have h2 : ¬p∣a := fun h => hp.not_dvd_one ((h1.dvd_iff (dvd_refl _)).mp h)
  have h3 : p^1∣a-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' ha).mp h1.symm
  have h4 : ¬p^(1+1)∣a-1 := fun h => hh (he.symm.trans ((Nat.modEq_iff_dvd' ha).mpr h).symm)
  refine ⟨h1,?_⟩
  intro n t ht
  obtain ⟨i,_,hi⟩ := digitProbe113 (b:=1) (S:=1) (c:=1) (w:=0) (d:=t)
    hp ha (by decide) (fun h => False.elim (hp2 h)) h2 h3 h4 hp.not_dvd_one hp.not_dvd_one
    (by simpa only [add_zero,pow_one] using ht.symm) n 0
  exact ⟨i,by simpa only [one_mul,add_zero] using hi⟩

end Stage114
