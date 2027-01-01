import Pairs87

namespace Stage88
open Cubic850
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 400

/-- On the opposite side the smaller exponent in the half-exponent inequality is b.
    This also handles t<u without any truncation of the absolute difference. -/
theorem shortGap88 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hbd : b ≤ d) (hs : t ≤ 2*u) : 29*b < 10*u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho hx hy
  rw [min_eq_left hbd] at hhalf
  have hv : (3:ℕ)^(29*b) < 3^(10*u) := by
    calc
      _ ≤ (p^20)^b := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left ((by decide : (3:ℕ)^29 ≤ 5^20).trans
          (Nat.pow_le_pow_left h5 _)) _
      _ = (p^b)^20 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 20 b]
      _ < (3^((t-u+(u-t))/2))^20 := Nat.pow_lt_pow_left hhalf (by decide)
      _ ≤ 3^(10*u) := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hv

/-- The second Padé range applies to a large product even without a large t. -/
theorem product88 {p q b c d t u : ℕ} (h5 : 5 ≤ p) (h3 : 3 ∣ u)
    (ht : t.Coprime 3) (hpq : p^b < q) (hy : 2^c*p^d+1=3^t*q^u)
    (hbu : 9500 ≤ b*u) : b*u < 23*d := by
  by_contra! h
  obtain ⟨m,hm⟩ := h3
  have hm0 : 0 < m := by
    by_contra! hm'
    rw [hm,show m=0 by omega] at hbu
    simp at hbu
  have hB : 3*(b*m) = b*u := by rw [hm,mul_left_comm]
  have hQ : p^(b*m) < q^m := by rw [pow_mul]; exact Nat.pow_lt_pow_left hpq hm0.ne'
  have he : 2^c*p^d+1=3^t*(q^m)^3 := by rw [hy,←pow_mul,hm,mul_comm m 3]
  have hg := Stage87.growth87 (by omega : 0<p) (by omega : d ≤ 3*(b*m)) hQ he
  rw [hB] at hg
  have hc : 21000 ≤ c := by
    have hc' : (2:ℕ)^(58*363) ≤ 2^c := by
      rw [pow_mul]
      have h0 := Nat.pow_le_pow_left ((by decide : (2:ℕ)^58 ≤ 5^25).trans
        (Nat.pow_le_pow_left h5 _)) 363
      rw [←pow_mul p] at h0
      exact h0.trans ((Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 25*363 ≤ b*u-d)).trans hg)
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hc'
    omega
  have h22 : (p^d)^22 ≤ 2^c := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by omega : d*22 ≤ b*u-d)).trans hg
  exact Stage87.cubic87 (by omega) (Or.inr ⟨hc,h22⟩) ht (pow_pos (by omega) _) he

theorem short88 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hbd : b ≤ d) (hs : t ≤ 2*u) (hb60 : 60 ≤ b) :
    29*b < 10*u ∧ b*u < 23*d ∧ 29*b^2 < 230*d := by
  have hgap := shortGap88 hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho hx hy hbd hs
  obtain ⟨_,_,_,htc,_,_,_,_,hpq,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho hx hy
  have hbu := (by decide : 9500 ≤ 60*175).trans (Nat.mul_le_mul hb60 (by omega : 175 ≤ u))
  have hl := product88 h5 h3 (htc.coprime_dvd_right h3) hpq hy hbu
  have hg := Nat.mul_lt_mul_of_pos_left hgap hb0
  rw [mul_left_comm b 29, mul_left_comm b 10, ←sq] at hg
  exact ⟨hgap,hl,by omega⟩

end Stage88
#print axioms Stage88.short88
