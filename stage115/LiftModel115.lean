import Main114

/-! Generating the whole principal-unit product while leaving an
arbitrary lower bound on the exponent of the omitted prime. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096

theorem twoModel115 {a b w : ℕ} (ha : 0<a) (hb : 2≤b)
    (he : a ≡ w [MOD 2^(b+1)]) (hw : w ≡ 1 [MOD 2^b])
    (hh : ¬ w ≡ 1 [MOD 2^(b+1)]) : fullMix114 a (2^b) := by
  have h1 := (he.of_dvd (pow_dvd_pow 2 (show b≤b+1 by omega))).trans hw
  have h2 : ¬2∣a := fun h =>
    Nat.prime_two.not_dvd_one ((h1.dvd_iff (dvd_pow_self _ (by omega))).mp h)
  have h3 := (Nat.modEq_iff_dvd' ha).mp h1.symm
  have h4 : ¬2^(b+1)∣a-1 := fun h => hh (he.symm.trans ((Nat.modEq_iff_dvd' ha).mpr h).symm)
  refine ⟨h1,?_⟩
  intro n t ht
  obtain ⟨i,_,hi⟩ := digitProbe113 (b:=b) (S:=1) (c:=1) (w:=0) (d:=t)
    Nat.prime_two ha (by omega) (fun _ => hb) h2 h3 h4 Nat.prime_two.not_dvd_one
    Nat.prime_two.not_dvd_one (by simpa only [add_zero] using ht.symm) (b*n) 0
  exact ⟨i,by rw [←pow_mul];simpa only [one_mul,add_zero] using hi⟩

theorem matchModel115 {a k m t : ℕ} (hk : 0<k) (hm : 0<m)
    (h : fullMix114 (a^k) m) (ht : t ≡ 1 [MOD m]) (n B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧ a^i ≡ t [MOD m^n] := by
  obtain ⟨j,hj⟩ := h.2 n t ht
  let i := j+m^n*B
  have hi : B ≤ i := (Nat.le_mul_of_pos_left B (pow_pos hm n)).trans (Nat.le_add_left _ _)
  have hh := neutralProbe113 h.1 (dvd_mul_right (m^n) B)
  refine ⟨k*i,hi.trans (Nat.le_mul_of_pos_left _ hk),?_⟩
  rw [pow_mul]
  unfold i
  rw [pow_add]
  simpa only [mul_one] using hj.mul hh

end Stage115
