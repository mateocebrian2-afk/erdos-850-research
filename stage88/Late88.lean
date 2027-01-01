import Cubic87

namespace Stage88
set_option exponentiation.threshold 22000

/-- A late shift provides the full precision required by the second
    cubic interpolation range. The integer comparison absorbs the +1. -/
theorem lateProduct88 {p q b c d t u : ℕ} (hp : 0 < p) (hbu : 23*d ≤ b*u)
    (hu : 0 < u) (h3 : 3 ∣ u) (ht : 14000 ≤ t) (hcop : t.Coprime 3)
    (hpq : p^b < q) (hy : 2^c*p^d+1=3^t*q^u) : False := by
  have hl : 3^t*p^(b*u) < 3^t*q^u := by
    rw [pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq hu.ne') (by positivity)
  rw [←hy] at hl
  have h : 3^t*p^(b*u-d) ≤ 2^c := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp d)
    rw [mul_assoc, ←pow_add, Nat.sub_add_cancel (by omega : d ≤ b*u)]
    omega
  have hc : 21000 ≤ c := by
    have h23 (i : ℕ) : (2:ℕ)^(3*i) ≤ 3^(2*i) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide : (2:ℕ)^3 ≤ 3^2) _
    have h2 : (2:ℕ)^(3*7000) ≤ 2^c := by
      calc
        _ ≤ 3^(2*7000) := h23 _
        _ ≤ 3^t := Nat.pow_le_pow_right (by decide) ht
        _ ≤ 3^t*p^(b*u-d) := Nat.le_mul_of_pos_right _ (pow_pos hp _)
        _ ≤ 2^c := h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have hm : (p^d)^22 ≤ 2^c := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hp (by omega : d*22 ≤ b*u-d)).trans
      ((Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 3) t)).trans h)
  obtain ⟨m,hm'⟩ := h3
  have he : 2^c*p^d+1=3^t*(q^m)^3 := by
    rw [hy,←pow_mul,hm',mul_comm m 3]
  exact Stage87.cubic87 (by omega) (Or.inr ⟨hc,hm⟩) hcop
    (pow_pos (by omega : 0 < q) m) he

theorem late88 {p q b c d t u : ℕ} (h5 : 5 ≤ p) (hdb : d < b)
    (hu : 23 ≤ u) (h3 : 3 ∣ u) (ht : 21000 ≤ t) (hcop : t.Coprime 3)
    (hpq : p^b < q) (hy : 2^c*p^d+1=3^t*q^u) : False := by
  have hbu : 23*d ≤ b*u := by
    rw [mul_comm 23 d]
    exact Nat.mul_le_mul hdb.le hu
  exact lateProduct88 (by omega) hbu (by omega) h3 (by omega) hcop hpq hy

end Stage88
#print axioms Stage88.lateProduct88
#print axioms Stage88.late88
