import Check104
import SideCost104
import Strict104

/-! If all increases are at most ten thirds, an endpoint with no
loss beyond two forces all cubic excesses together to be at most two. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103
set_option maxHeartbeats 2300000

private theorem peak104 {m b c w z : ℕ} (hm : 0<m) (hb : 0<b) (hc : 0<c)
    (hbm : b≤m) (hcb : c≤b) (hw : 0<w) (h1 : m^10∣w) (h2 : b^10∣z)
    (hne : z≠w) (hl : z≤w+2) (hu : w≤z+2) (hv : w≤756*(m*b)*(m*b*c)^2) :
    m*b*c≤2 := by
  obtain ⟨k,hk⟩ := h1
  have hp : 0<k := Nat.pos_of_mul_pos_left (a:=m^10) (by rwa [←hk])
  have ht : k*m^7≤756*b^5 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<m^3 by positivity)
    calc
      _ = w := by rw [hk]; ring
      _ ≤ _ := hv
      _ ≤ 756*(m*b)*(m*b*b)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcb) _)
      _ = _ := by ring
  have hm' : m≤27 := by
    have hu' : m^2≤756 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<m^5 by positivity)
      calc
        _ = m^7 := by ring
        _ ≤ k*m^7 := Nat.le_mul_of_pos_left _ hp
        _ ≤ _ := ht
        _ ≤ 756*m^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbm _)
    nlinarith
  by_cases hb' : 2≤b
  · rw [mul_comm] at hk
    subst w
    exact (twoTenth104 hm' hb' hbm hp ht h2 hne hl hu).elim
  rw [show b=1 by omega,one_pow,mul_one] at ht
  have hm2 : m≤2 := by
    by_contra! h
    have := (Nat.pow_le_pow_left h 7).trans ((Nat.le_mul_of_pos_left _ hp).trans ht)
    exact (by decide : ¬3^7≤756) this
  rw [show b=1 by omega,show c=1 by omega]
  omega

private theorem order104 {a b c y E : ℕ} (hy : 0<y) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h0 : a^10 ∣ y) (h1 : b^10 ∣ y+1) (h2 : c^10 ∣ y+2)
    (hs : y+1 < 756*E*(a*b*c)^2) (he : E=a*b ∨ E=b*c) :
    a*b*c ≤ 2 := by
  have hm : (b≤a ∧ c≤b) ∨ (c≤a ∧ b≤c) ∨ (a≤b ∧ c≤a) ∨
      (c≤b ∧ a≤c) ∨ (a≤c ∧ b≤a) ∨ (b≤c ∧ a≤b) := by omega
  rcases hm with hm|hm|hm|hm|hm|hm
  · have hh : E≤a*b := by
      rcases he with rfl|rfl
      · exact Nat.mul_le_mul le_rfl le_rfl
      rw [mul_comm b c]; exact Nat.mul_le_mul (hm.2.trans hm.1) le_rfl
    have ht : y ≤ 756*(a*b)*(a*b*c)^2 := by
      exact (show y ≤ 756*E*(a*b*c)^2 by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
    exact peak104 ha hb hc hm.1 hm.2 (by omega) h0 h1 (by omega) (by omega) (by omega) ht
  · have hh : E≤a*c := by
      rcases he with rfl|rfl
      · exact Nat.mul_le_mul le_rfl hm.2
      exact Nat.mul_le_mul (hm.2.trans hm.1) le_rfl
    have ht : y ≤ 756*(a*c)*(a*c*b)^2 := by
      rw [show a*c*b=a*b*c by ring]
      exact (show y ≤ 756*E*(a*b*c)^2 by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
    rw [show a*b*c=a*c*b by ring]
    exact peak104 ha hc hb hm.1 hm.2 (by omega) h0 h2 (by omega) (by omega) (by omega) ht
  · have hh : E≤b*a := by
      rcases he with rfl|rfl
      · rw [mul_comm a b]
      exact Nat.mul_le_mul le_rfl hm.2
    have ht : y+1 ≤ 756*(b*a)*(b*a*c)^2 := by
      rw [show b*a*c=a*b*c by ring]
      exact (show y+1 ≤ 756*E*(a*b*c)^2 by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
    rw [show a*b*c=b*a*c by ring]
    exact peak104 hb ha hc hm.1 hm.2 (by omega) h1 h0 (by omega) (by omega) (by omega) ht
  · have hh : E≤b*c := by
      rcases he with rfl|rfl
      · rw [mul_comm a b]; exact Nat.mul_le_mul le_rfl hm.2
      exact Nat.mul_le_mul le_rfl le_rfl
    have ht : y+1 ≤ 756*(b*c)*(b*c*a)^2 := by
      rw [show b*c*a=a*b*c by ring]
      exact (show y+1 ≤ 756*E*(a*b*c)^2 by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
    rw [show a*b*c=b*c*a by ring]
    exact peak104 hb hc ha hm.1 hm.2 (by omega) h1 h2 (by omega) (by omega) (by omega) ht
  · have hh : E≤c*a := by
      rcases he with rfl|rfl
      · rw [mul_comm a b]; exact Nat.mul_le_mul (hm.2.trans hm.1) le_rfl
      rw [mul_comm b c]; exact Nat.mul_le_mul le_rfl hm.2
    have ht : y+2 ≤ 756*(c*a)*(c*a*b)^2 := by
      rw [show c*a*b=a*b*c by ring]
      exact (show y+2 ≤ 756*E*(a*b*c)^2 by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
    rw [show a*b*c=c*a*b by ring]
    exact peak104 hc ha hb hm.1 hm.2 (by omega) h2 h0 (by omega) (by omega) (by omega) ht
  · have hh : E≤c*b := by
      rcases he with rfl|rfl
      · exact Nat.mul_le_mul (hm.2.trans hm.1) le_rfl
      rw [mul_comm b c]
    have ht : y+2 ≤ 756*(c*b)*(c*b*a)^2 := by
      rw [show c*b*a=a*b*c by ring]
      exact (show y+2 ≤ 756*E*(a*b*c)^2 by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
    rw [show a*b*c=c*b*a by ring]
    exact peak104 hc hb ha hm.1 hm.2 (by omega) h2 h1 (by omega) (by omega) (by omega) ht


def cap104 (x y : ℕ) :=
  ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
    3*(y+i).factorization p ≤ 10*(x+i).factorization p

theorem sideTenth104 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) (hu : cap104 x y) : tail95 y x 3 ≤ 2 := by
  let e (j : ℕ) := part95 (y+j) (x+j) 3
  have hp (j : ℕ) : 0<e j := partPos95 (by omega) _ _
  have ht (j : ℕ) (hj : j≤2) : (e j)^10∣y+j := by
    apply decTen104 (by omega) (by omega)
    intro p hpr
    by_cases h : p∣y+j
    · exact hu j hj p hpr h
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    omega
  have hl {E : ℕ} (he : 0<E) (hmul : E=e 0*e 1 ∨ E=e 1*e 2)
      (hs : ∀ j : ℕ, j≤2 → j≠i → e j∣E) : tail95 y x 3 ≤ 2 := by
    have hh := sideHeight104 hx hxy hm hi hd he (by
      intro j hj hji
      have hh := mul_dvd_mul (hs j hj hji) (Nat.gcd_dvd_right (y+j) ((x+j)^3))
      unfold e at hh; rwa [part95,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hh)
    exact order104 (hx.trans hxy) (hp 0) (hp 1) (hp 2)
      (ht 0 (by decide)) (ht 1 (by decide)) (ht 2 (by decide)) hh hmul
  rcases hi with rfl|rfl
  · apply hl (Nat.mul_pos (hp 1) (hp 2)) (Or.inr rfl)
    intro j hj hj'
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · exact dvd_mul_right _ _
    exact dvd_mul_left _ _
  apply hl (Nat.mul_pos (hp 0) (hp 1)) (Or.inl rfl)
  intro j hj hj'
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact dvd_mul_right _ _
  exact dvd_mul_left _ _
end Stage104
