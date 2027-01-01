import Index79
import Moments79

namespace Stage79
open Finset
set_option maxHeartbeats 1500000

theorem sumCong79 (s : Finset ℕ) {n : ℤ} {f g : ℕ → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  apply Int.modEq_iff_dvd.mpr
  rw [← sum_sub_distrib]
  exact dvd_sum (fun i hi => (h i hi).dvd)

/-- Each row has the same reduction after multiplication by x^(um).
    No restriction on the size of the degree or the coefficients. -/
theorem liftRow79 {x y n : ℤ} {u m j : ℕ} (hj : j≤m)
    (h : x^u*y ≡ 1 [ZMOD n]) (c : ℤ) (i : ℕ) :
    x^(u*m)*(c*x^i*y^(m-j)) ≡ c*x^(u*j+i) [ZMOD n] := by
  have H := (h.pow (m-j)).mul_left (c*x^(u*j+i))
  rw [one_pow,mul_one,mul_pow,←pow_mul,pow_add] at H
  have he : x^(u*m) = x^(u*j)*x^(u*(m-j)) := by
    rw [←pow_add,← Nat.mul_add,Nat.add_sub_of_le hj]
  rw [he,pow_add]
  convert H using 1
  ring

/-- Rectangular interpolation in the shifted equation x^u*y=1 modulo p^d.
    Integer divisibility is obtained at every depth d≤b(r(m+1)−1). -/
theorem rectDiv79 (p b d u m r : ℕ) (x y : ℤ)
    (hp : p.Prime) (hb : 0<b) (hr : 0<r) (hru : r<u)
    (hd : d≤(r*(m+1)-1)*b)
    (hx : (p:ℤ)^b ∣ x-1) (he : x^u*y ≡ 1 [ZMOD (p:ℤ)^d]) :
    (p:ℤ)^d ∣ rect79 u m r x y := by
  have H := moments79 (u*m+r-1) (holes79 u m r) x
  rw [support79 u m r hr hru,retain79 u m r hr hru (fun i => x^i)] at H
  have hpow := pow_dvd_pow (p:ℤ) hd
  rw [Nat.mul_comm (r*(m+1)-1),pow_mul] at hpow
  have hn := hpow.trans ((pow_dvd_pow_of_dvd hx (r*(m+1)-1)).trans H)
  have hc : x^(u*m)*rect79 u m r x y ≡
      ∑ j ∈ range (m+1), ∑ i ∈ range r,
        coeff79 (u*m+r-1) (holes79 u m r) (u*j+i)*x^(u*j+i) [ZMOD (p:ℤ)^d] := by
    unfold rect79
    rw [mul_sum]
    apply sumCong79
    intro j hj
    rw [mul_sum]
    apply sumCong79
    intro i _
    exact liftRow79 (Nat.le_of_lt_succ (mem_range.mp hj)) he _ _
  have hpI := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ (p:ℤ) ∣ x^(u*m) := by
    intro H'
    have h1 := hpI.dvd_of_dvd_pow H'
    have h2 := (dvd_pow_self _ hb.ne').trans hx
    apply hpI.not_dvd_one
    simpa using dvd_sub h1 h2
  exact hpI.pow_dvd_of_dvd_mul_left _ hnot
    (Int.modEq_zero_iff_dvd.mp (hc.trans (Int.modEq_zero_iff_dvd.mpr hn)))

end Stage79
#print axioms Stage79.rectDiv79
