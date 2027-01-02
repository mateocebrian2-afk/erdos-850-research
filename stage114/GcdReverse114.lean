import Contrast113

/-! A congruence with signed constant b-a determines a full gcd. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

theorem gcdReverse114 {u F a b n m : ℕ} (hu : u.Coprime m) (hn : n.Coprime m)
    (h : u*F+a*n ≡ b*n [MOD m]) :
    F.gcd m=(b-a+(a-b)).gcd m := by
  have hh (k : ℕ) (hk : k∣m) : k∣u*F ↔ k∣(b-a+(a-b))*n := by
    rcases le_total a b with hab|hab
    · have h1 : u*F ≡ (b-a+(a-b))*n [MOD m] := by
        apply Nat.ModEq.add_right_cancel' (a*n)
        rw [←add_mul,show b-a+(a-b)+a=b by omega]
        exact h
      exact h1.dvd_iff hk
    have h1 : u*F+(b-a+(a-b))*n ≡ 0 [MOD m] := by
      apply Nat.ModEq.add_right_cancel' (b*n)
      rw [add_assoc,←add_mul,show b-a+(a-b)+b=a by omega,zero_add]
      exact h
    have h2 := hk.trans (Nat.modEq_zero_iff_dvd.mp h1)
    exact ⟨fun h3 => (Nat.dvd_add_right h3).mp h2,fun h3 => (Nat.dvd_add_left h3).mp h2⟩
  rw [←hu.gcd_mul_left_cancel F,←hn.gcd_mul_right_cancel (b-a+(a-b))]
  apply Nat.dvd_antisymm
  · have hk := Nat.gcd_dvd_right (u*F) m
    exact Nat.dvd_gcd ((hh _ hk).mp (Nat.gcd_dvd_left _ _)) hk
  have hk := Nat.gcd_dvd_right ((b-a+(a-b))*n) m
  exact Nat.dvd_gcd ((hh _ hk).mpr (Nat.gcd_dvd_left _ _)) hk

end Stage114
