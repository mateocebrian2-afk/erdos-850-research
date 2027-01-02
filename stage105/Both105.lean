import AllCost104

/-! If the lower endpoints both divide to order two, the upper
start is larger than the fourth power of the lower one. -/
namespace Stage105
open Stage98
set_option maxHeartbeats 1300000

theorem fourth105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (h0 : x^2∣y) (h2 : (x+2)^2∣y+2) :
    x^4<y := by
  have ho : Odd x := by
    rw [Nat.odd_iff]
    by_contra! h
    have hu := (pow_dvd_pow_of_dvd (by omega : 2∣x) 2).trans h0
    have hv := (pow_dvd_pow_of_dvd (by omega : 2∣x+2) 2).trans h2
    omega
  have hc : x.Coprime (x+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
  have ha : x∣y-x := Nat.dvd_sub ((dvd_pow_self _ (by decide : 2≠0)).trans h0) (dvd_refl _)
  have hb : x+2∣y-x := by
    rw [show y-x=y+2-(x+2) by omega]
    exact Nat.dvd_sub ((dvd_pow_self _ (by decide : 2≠0)).trans h2) (dvd_refl _)
  obtain ⟨w,hw⟩ := hc.mul_dvd_of_dvd_of_dvd ha hb
  have hy : y=x+x*(x+2)*w := by omega
  have h1 : x∣1+(x+2)*w := by
    apply Nat.dvd_of_mul_dvd_mul_left hx
    rw [←pow_two,show x*(1+(x+2)*w)=y by rw [hy]; ring]
    exact h0
  have h3 : x+2∣1+x*w := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+2)
    rw [←pow_two,show (x+2)*(1+x*w)=y+2 by rw [hy]; ring]
    exact h2
  have hu : x∣2*w+(x+1) := by
    apply (Nat.dvd_add_right (dvd_mul_right x w)).mp
    rw [show x*w+(2*w+(x+1))=1+(x+2)*w+x by ring]
    exact dvd_add h1 (dvd_refl _)
  have hv : x+2∣2*w+(x+1) := by
    apply (Nat.dvd_add_right h3).mp
    rw [show 1+x*w+(2*w+(x+1))=(x+2)*(w+1) by ring]
    exact dvd_mul_right _ _
  have hf : 2∣2*w+(x+1) := by rw [Nat.odd_iff] at ho; omega
  have hh : (2:ℕ).Coprime (x*(x+2)) := by
    apply Nat.Coprime.symm
    refine (Nat.coprime_two_right.mpr ho).mul_left (Nat.coprime_two_right.mpr ?_)
    rw [Nat.odd_iff] at ho ⊢
    omega
  have hh' := Nat.le_of_dvd (by omega : 0<2*w+(x+1))
    (hh.mul_dvd_of_dvd_of_dvd hf (hc.mul_dvd_of_dvd_of_dvd hu hv))
  have hl : x^2≤w := by nlinarith
  calc
    _ = x*x*x^2 := by ring
    _ ≤ x*(x+2)*w := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hl
    _ < y := by omega

theorem both105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (_hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x^2∣y)
    (h2 : (x+2)^2∣y+2) (hu : y∣x^4) : False := by
  exact (fourth105 hx hxy h0 h2).not_ge (Nat.le_of_dvd (by positivity) hu)

end Stage105
