import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

namespace Stage96

/-- Write a pair whose product is a square as coprime squares times its gcd.
The reduced fraction here is the square root of the ratio. -/
theorem splitSquares96 {A B : ℕ} (ha : 0<A) (hb : 0<B) (hs : IsSquare (A*B)) :
    ∃ a b : ℕ, A = Nat.gcd A B * a^2 ∧ B = Nat.gcd A B * b^2 ∧ Nat.Coprime a b := by
  obtain ⟨W,hw⟩ := hs
  have hwpos : 0 < W := Nat.pos_of_mul_pos_right (hw ▸ Nat.mul_pos ha hb)
  let g := Nat.gcd A W
  let a := A / g
  let b := W / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right A hwpos
  have ha' : g*a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb' : g*b = W := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcp : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have h : a*B = g*b^2 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←mul_assoc,ha',hw,←hb']
    ring
  have hd : a ∣ g := (hcp.pow_right 2).dvd_of_dvd_mul_right (by rw [← h]; exact dvd_mul_right _ _)
  obtain ⟨D,hD⟩ := hd
  have h1 : A = D*a^2 := by rw [←ha',hD]; ring
  have h2 : B = D*b^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<a from Nat.pos_of_mul_pos_left (ha'.symm ▸ ha))
    rw [h,hD,mul_assoc]
  have h3 : Nat.gcd A B = D := by
    rw [h1,h2,Nat.gcd_mul_left,((hcp.pow_left 2).pow_right 2).gcd_eq_one,mul_one]
  exact ⟨a,b,h3.symm ▸ h1,h3.symm ▸ h2,hcp⟩

end Stage96
