import ShadowFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096


theorem powerFamily117 {a e t m : ℕ} (hm : 0<m) (ha : fullMix114 (a^2208) m)
    (ht : a^e ≡ t [MOD m]) (n B : ℕ) :
    ∃ i : ℕ, B ≤ i ∧ a^i ≡ t [MOD m^n] := by
  let k := (m^(n+1)).totient
  have hk : 0<k := Nat.totient_pos.mpr (pow_pos hm _)
  have hc : (a^2208).Coprime m := ha.1.gcd_eq.trans (Nat.gcd_one_left _)
  have hc' : a.Coprime m := hc.of_dvd_left (dvd_pow_self _ (by decide : 2208≠0))
  have hi : (a^e)^(k-1)*a^e ≡ 1 [MOD m^(n+1)] := by
    rw [←pow_succ,Nat.sub_add_cancel hk]
    exact Nat.ModEq.pow_totient ((hc'.pow_left e).pow_right _)
  have hh : (a^e)^(k-1)*t ≡ 1 [MOD m] :=
    (ht.symm.mul_left _).trans (hi.of_dvd (dvd_pow_self _ (by omega)))
  obtain ⟨i,hiB,he⟩ := matchModel115 (by decide : 0<2208) hm ha hh n B
  refine ⟨i+e,by omega,?_⟩
  rw [pow_add]
  apply (he.mul_right _).trans
  rw [mul_right_comm]
  simpa only [one_mul] using ((hi.of_dvd (pow_dvd_pow m (show n≤n+1 by omega))).mul_right t)

theorem baseFamily117 {p a : ℕ} (hp : p=47 ∨ p=139)
    (ha : a=2 ∨ a=5 ∨ a=6710887) :
    fullMix114 (a^2208) (97*p) := by
  apply glueMix114 (by rcases hp with rfl|rfl <;> decide)
  · apply primeMix114 (w:=a^2208) (by decide) (by decide)
      (by rcases ha with rfl|rfl|rfl <;> positivity) Nat.ModEq.rfl
    · rcases ha with rfl|rfl|rfl <;> decide
    rcases ha with rfl|rfl|rfl <;> decide
  apply primeMix114 (w:=a^2208) (by rcases hp with rfl|rfl <;> decide)
    (by omega) (by rcases ha with rfl|rfl|rfl <;> positivity) Nat.ModEq.rfl
  · rcases hp with rfl|rfl <;> rcases ha with rfl|rfl|rfl <;> decide
  rcases hp with rfl|rfl <;> rcases ha with rfl|rfl|rfl <;> decide

theorem actualFamily117 {p r : ℕ} (hp : p=47 ∨ p=139) (hr : 0<r)
    (he : r ≡ 6710887 [MOD modulusFamily117^2]) : fullMix114 (r^2208) (97*p) := by
  have w := he.pow 2208
  apply glueMix114 (by rcases hp with rfl|rfl <;> decide)
  · exact primeMix114 (w:=6710887^2208) (by decide) (by decide) (pow_pos hr _)
      (w.of_dvd (by decide)) (by decide) (by decide)
  exact primeMix114 (w:=6710887^2208) (by rcases hp with rfl|rfl <;> decide)
    (by omega) (pow_pos hr _) (w.of_dvd (by rcases hp with rfl|rfl <;> decide))
    (by rcases hp with rfl|rfl <;> decide) (by rcases hp with rfl|rfl <;> decide)

end Stage117
