import LocalEven94
import Boundary93
open private Stage93.eliminate Stage93.screen from Box93

namespace Stage94
open Stage90 Stage91 Stage93
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/- If y+i=4^16 k and 3^10 divides y+j then 4^16 k ≡ i-j (mod 3^10).
   The inverse of 4^16 modulo 3^10 is 18268. -/
private def rem4 (i j : ℕ) := (18268*(3^10+i-j))%3^10

private def table4 : Bool :=
  (List.range 3).all fun i => (List.range 3).all fun j =>
    (List.range 927).all fun n => Stage93.screen 4 4 (4^3) (rem4 i j+3^10*n)

private theorem checked4 : table4 = true := by native_decide

private theorem recover4 {y i j : ℕ} (hi : i≤2) (hj : j≤2)
    (hu : y+1 < 7573500^2*4^6) (hd : 4^16∣y+i) (ht : 3^10∣y+j) :
    Stage93.screen 4 4 (4^3) ((y+i)/4^16) = true := by
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.mul_div_cancel_left _ (by decide : 0<4^16)]
  have he : 4^16*k ≡ 3^10+i-j [MOD 3^10] := by
    apply Nat.ModEq.add_right_cancel' j
    rw [←hk,show y+i+j=y+j+i by omega, Nat.sub_add_cancel (by omega : j≤3^10+i)]
    exact ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm).add_right i
  have inv : 1 ≡ 18268*4^16 [MOD 3^10] := by decide
  have hrem : k%3^10 = rem4 i j := by
    have r := inv.mul_right k
    rw [one_mul,mul_assoc] at r
    exact r.trans (he.mul_left 18268)
  have ht := List.all_eq_true.mp checked4 i (List.mem_range.mpr (by omega))
  have hc := List.all_eq_true.mp ht j (List.mem_range.mpr (by omega))
  have hn : k/3^10 < 927 := by omega
  have h := List.all_eq_true.mp hc (k/3^10) (List.mem_range.mpr hn)
  rw [←hrem,Nat.mod_add_div] at h
  exact h

private theorem slot4 {x y : ℕ} (he : excess90 x y = 4) :
    ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i) = 4 := by
  by_contra hn
  have small (i : ℕ) (hi : i≤2) (hd : upperPart90 (x+i) (y+i) ∣ excess90 x y) :
      upperPart90 (x+i) (y+i) ∣ 2 := by
    have ne : upperPart90 (x+i) (y+i) ≠ 4 := fun h => hn ⟨i,hi,h⟩
    rw [he] at hd
    let a := upperPart90 (x+i) (y+i)
    have ha : a≤4 := Nat.le_of_dvd (by decide : 0<4) hd
    have ha0 : 0<a := Nat.pos_of_dvd_of_pos hd (by decide : 0<4)
    have ha3 : a≠3 := by
      intro h
      change a∣4 at hd
      rw [h] at hd
      exact (by decide : ¬ (3:ℕ)∣4) hd
    change a≠4 at ne
    change a∣2
    rcases (show a=1 ∨ a=2 by omega) with h|h
    · rw [h]; decide
    rw [h]
  have h : excess90 x y ∣ 2 := by
    unfold excess90
    apply Nat.lcm_dvd
    · exact small 0 (by decide) (Nat.dvd_lcm_left _ _)
    apply Nat.lcm_dvd
    · exact small 1 (by decide) ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
    exact small 2 (by decide) ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  rw [he] at h
  exact (by decide : ¬ (4:ℕ)∣2) h

/-- Eliminate E=4 by imposing the additional congruence modulo 3^10
    on the entry divisible by 2^32, then testing its possible cofactors. -/
theorem four94 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p)
    (he : excess90 x y = 4) : False := by
  have hx0 : 0 < x := by omega
  have hy : 0 < y := hx0.trans hxy
  have h2 : 2∣y → 2∣x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have h3 (j : ℕ) (hj : j≤2) : 3∣y+j → 3∣x+j := (hs j hj 3 Nat.prime_three).mpr
  obtain ⟨i,hi,hei⟩ := slot4 he
  have hu := upperSquare91 hx0 hxy hY h2
  have hc := (common91 (x:=x) hy).2
  rw [he] at hu hc
  have hd := sixteen93 (by omega : 0<x+i) (by omega : 0<y+i) (H i hi)
  rw [hei] at hd
  have hx4 : 4∣x+i := by
    apply (Nat.pow_dvd_pow_iff (by decide : 5≠0)).mp
    have h : 4*4^5 ∣ 4*(x+i)^5 := (by decide : (4:ℕ)*4^5∣4^16).trans (hd.trans (hc i hi))
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) h
  have hy4 : 4∣y+i := (by decide : (4:ℕ)∣4^16).trans hd
  obtain ⟨j,hj,ht⟩ := liftFour94 hx hY hc h2 h3 hi hx4 hy4
  exact Stage93.eliminate (recover4 hi hj hu hd ht) hx hxy hY hs he hi hei (by decide) hd

end Stage94
#print axioms Stage94.four94
