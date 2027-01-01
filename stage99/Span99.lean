import GapCommon98

/-! The two consecutive determinants give one modulus for the center. -/
namespace Stage99
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

def span99 (x y : ℕ) := Nat.lcm (Nat.gcd x y) (Nat.gcd (x+2) (y+2))

theorem spanDet99 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (reducedStep96 x y m)^2 * span99 x y =
      edge96 x * adjacent98 x y * adjacent98 (x+1) (y+1) := by
  let e := edge96 x
  have he : 0<e := Nat.gcd_pos_of_pos_left _ hx
  have h2 : 2∣y-x := by
    have := upperRadMod96 (hx.trans hxy)
    rw [hm]
    exact dvd_mul_of_dvd_right (by omega) _
  have heg : (x.gcd y).gcd ((x+2).gcd (y+2))=e := by
    have hd : e∣x := Nat.gcd_dvd_left _ _
    have ht : e∣2 := Nat.gcd_dvd_right _ _
    have hf : e∣y := by
      rw [show y=x+(y-x) by omega]
      exact dvd_add hd (ht.trans h2)
    apply Nat.dvd_antisymm
    · have h := (Nat.gcd_dvd_left (x.gcd y) ((x+2).gcd (y+2))).trans (Nat.gcd_dvd_left _ _)
      have k := (Nat.gcd_dvd_right (x.gcd y) ((x+2).gcd (y+2))).trans (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_gcd h ((Nat.dvd_add_right h).mp k)
    exact Nat.dvd_gcd (Nat.dvd_gcd hd hf) (Nat.dvd_gcd (dvd_add hd ht) (dvd_add hf ht))
  have hl : e*span99 x y = x.gcd y * (x+2).gcd (y+2) := by
    rw [←heg,span99,Nat.gcd_mul_lcm]
  obtain ⟨hc,hd⟩ := detEnds98 hx hxy hm
  apply Nat.mul_left_cancel he
  rw [mul_left_comm e,hl,pow_two,mul_mul_mul_comm (reducedStep96 x y m),←hd,←hc]
  unfold e
  ring

theorem spanRows99 {x y : ℕ} (hxy : x<y) :
    (x+1)^2 ≡ 1 [MOD span99 x y] ∧ (x+1)*(y+1) ≡ 1 [MOD span99 x y] ∧
    (x+1).Coprime (span99 x y) := by
  have hd : span99 x y ∣ x*(x+2) :=
    Nat.lcm_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have he : (x+1)^2 ≡ 1 [MOD span99 x y] := by
    rw [show (x+1)^2=x*(x+2)+1 by ring]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  have hm : x ≡ y [MOD span99 x y] := by
    rw [Nat.modEq_iff_dvd' hxy.le]
    apply Nat.lcm_dvd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    rw [show y-x=y+2-(x+2) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  refine ⟨he,((hm.add_right 1).mul_left (x+1)).symm.trans (by rwa [←pow_two]),?_⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.eq_one_of_dvd_one
  exact (he.dvd_iff (Nat.gcd_dvd_right _ _)).mp (dvd_pow (Nat.gcd_dvd_left _ _) (by decide : 2≠0))

end Stage99
