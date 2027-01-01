import RiseMultiplier96
import Collapse95
import Exact95

/-! Simultaneous divisibility from the multiplier and the three changes.
    No height assumption and no enumeration are used. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

def sep97 (a b : ℕ) := (a-b)+(b-a)

def riseFactors97 (s t : ℕ) := (s+2*t)*sep97 s t

theorem sepDvd97 {d a b : ℕ} : d ∣ sep97 a b ↔ a ≡ b [MOD d] := by
  unfold sep97
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.modEq_iff_dvd' h]
  rw [Nat.sub_eq_zero_of_le h,add_zero,←Nat.modEq_iff_dvd' h]
  exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

private theorem flip (x y : ℕ) : mass95 y x = mass95 x y := by
  unfold mass95
  rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]

/-- Reprove the needed part of the Stage 95 balance identity directly
from the two local identities to keep the import graph elementary. -/
theorem massBalance97 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hp : 2∣x ↔ 2∣y) :
    mass95 x y = quiet95 x y * Nat.gcd (tail95 x y 1) (y-x) *
      Nat.gcd (tail95 y x 1) (y-x) := by
  have hy := hx.trans hxy
  have hg : 0 < mass95 x y := by
    unfold mass95
    exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (Nat.gcd_pos_of_pos_left _ (by omega))) (Nat.gcd_pos_of_pos_left _ (by omega))
  have hd := collapse95 (δ:=y-x) hx hy (Or.inl (by omega)) hp 1
  have hn := collapse95 (δ:=y-x) hy hx (Or.inr (by omega)) hp.symm 1
  rw [pow_one] at hd hn
  have he := exactGap95 hx hy
  rw [←splitGap95 x y,←splitGap95 y x,flip x y,←hd,←hn] at he
  have hu := tailPos95 hx y 2
  have hv := tailPos95 hy x 2
  apply Nat.mul_left_cancel (show 0<mass95 x y^2 * tail95 x y 2 * tail95 y x 2 by positivity)
  convert he.symm using 1 <;> ring

/-- All the changes on the rising side that fit into one power of the
difference are contained in the two linear forms. -/
theorem riseFactorsDvd97 {x y s t : ℕ} (hx : 0<x) (hxy : x<y)
    (he : s*(y-x) = t*block95 x) :
    Nat.gcd (tail95 y x 1) (y-x) ∣ riseFactors97 s t := by
  obtain ⟨he',hc⟩ := riseCongruences96 hx hxy he
  have hc' : risePart96 x y 1 1 ∣ sep97 s t :=
    dvd_trans (Nat.gcd_dvd_gcd_of_dvd_right _ (pow_dvd_pow _ (by decide : 1≤2))) (sepDvd97.mpr hc)
  apply dvd_trans _ (mul_dvd_mul he' hc')
  unfold tail95 risePart96
  simp only [pow_one,add_zero]
  rw [Nat.gcd_comm _ (y-x), Nat.gcd_comm (part95 y x 1),
    Nat.gcd_comm (part95 (y+2) (x+2) 1), Nat.gcd_comm (part95 (y+1) (x+1) 1),
    mul_right_comm (Nat.gcd (y-x) (part95 y x 1))]
  exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
    (mul_dvd_mul (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (dvd_refl _))

/-- The factor containing all neutral or partially changed multiplicities
is kept explicit. This implication also holds without support equality. -/
theorem blockDvd97 {x y s t : ℕ} (hx : 0<x) (hxy : x<y) (hp : 2∣x ↔ 2∣y)
    (he : s*(y-x) = t*block95 x) :
    block95 x ∣ tail95 x y 1 * (quiet95 x y * Nat.gcd (tail95 x y 1) (y-x) *
      riseFactors97 s t) := by
  rw [←splitGap95 x y,massBalance97 hx hxy hp]
  exact mul_dvd_mul (dvd_refl _) (mul_dvd_mul (dvd_refl _) (riseFactorsDvd97 hx hxy he))

theorem reducedCoprime97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (tail95 x y 1).Coprime (reducedStep96 x y m) := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have ha : 0 < residual96 x y := Nat.pos_of_mul_pos_left
    (by rw [residualEq96 hx hxy hr]; unfold block95; positivity)
  have hg := Nat.gcd_pos_of_pos_left m ha
  have hd : residual96 x y / Nat.gcd (residual96 x y) m = tail95 x y 1 := by
    exact Nat.div_eq_of_eq_mul_left hg (multiplier96 hx hxy hm).symm
  have hc := Nat.coprime_div_gcd_div_gcd hg
  rw [hd] at hc
  exact hc

/-- The scale of *all* changes is bounded by the two forms and the
small part of the decreases. -/
theorem gapDvd97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hp : 2∣x ↔ 2∣y) :
    edge96 x * (y-x) ∣ reducedStep96 x y m *
      (quiet95 x y * Nat.gcd (tail95 x y 1) (y-x) *
      riseFactors97 (scale96 x y) (reducedStep96 x y m)) := by
  have he := scaleEq96 hx hxy hm
  have hd := mul_dvd_mul (dvd_refl (reducedStep96 x y m)) (blockDvd97 hx hxy hp he)
  rw [←he,show scale96 x y * (y-x) = tail95 x y 1 * (edge96 x * (y-x)) by unfold scale96; ring,mul_left_comm (reducedStep96 x y m)] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (tailPos95 hx y 1) hd

end Stage97
