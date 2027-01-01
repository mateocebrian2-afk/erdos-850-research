import Pairs87

namespace Stage88

/-- Dividing both entries by their gcd preserves the open cone and the product bound. -/
theorem primitive88 {m d u : ℕ} (h : d < 6*m) (hd : Odd d)
    (hu : 3 < u) (ho : Odd u) (h3 : 3 ∣ u) (hbu : 6*m*u < 1890) :
    let B := m / Nat.gcd m d
    let D := d / Nat.gcd m d
    (6*B,u) ∈ Stage87.pairs87 ∧ D < 6*B ∧ Odd D ∧ B.Coprime D ∧ D ∣ d := by
  have hm : 0 < m := by omega
  have hg := Nat.gcd_pos_of_pos_left d hm
  have hD := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m d)
  have hB := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m d)) hg
  refine ⟨Stage87.member87 (dvd_mul_right _ _) (by omega) hu ho h3 ?_,?_,
    hd.of_dvd_nat hD, Nat.coprime_div_gcd_div_gcd hg,hD⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right u
      (Nat.mul_le_mul_left 6 (Nat.div_le_self _ _))) hbu
  · apply (Nat.mul_lt_mul_left hg).mp
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m d), mul_left_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)]
    exact h

end Stage88
#print axioms Stage88.primitive88
