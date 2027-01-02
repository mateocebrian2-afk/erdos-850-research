import Rows105
import Small105

/-! The two rows away from the largest rise have a shifted range.
Their combined common factors are too large. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage103 Stage104
set_option maxHeartbeats 1800000

noncomputable def logG105 (x y i : ℕ) := Real.log ((x+i).gcd (y+i))

private theorem logRow105 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : same98 (x+i) (y+i)) {l u : ℝ} (hl : 0≤l) (hl1 : l≤1) (hu : 0≤u)
    (h : interval105 x y i l u) :
    (1-l)*Real.log y + l*(2+u)*Real.log x ≤ (3+u-l)*logG105 x y i := by
  have hh := chord105 (by omega) (by omega) hs hl hl1 hu h
  have hy : 0<y := by omega
  apply le_trans _ hh
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (by omega))) (by linarith))
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (by omega))) (by positivity))

private theorem logMass105 {x y : ℕ} (hx : 0<x) (hxy : x<y) :
    logG105 x y 0+logG105 x y 1+logG105 x y 2 ≤ Real.log y+Real.log 2 := by
  have hp := Nat.gcd_pos_of_pos_left y hx
  have hq := Nat.gcd_pos_of_pos_left (y+1) (show 0<x+1 by omega)
  have hr := Nat.gcd_pos_of_pos_left (y+2) (show 0<x+2 by omega)
  have hh := Nat.le_of_dvd (show 0<2*(y-x) by omega) (massGap95 hxy)
  have hh' : (mass95 x y:ℝ) ≤ (y:ℝ)*2 := by exact_mod_cast (show mass95 x y≤y*2 by omega)
  have hy := hx.trans hxy
  unfold mass95 at hh'
  have H := Real.log_le_log (by positivity) hh'
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at H
  exact H


theorem exclude105 {x y m i : ℕ} (hx : 7573500≤x) (hxy : x<y)
    (ht : y+1<(x+1)^2) (hm : y-x=m*upperRad95 y)
    (hs : ∀ j : ℕ, j≤2 → same98 (x+j) (y+j)) (hi : i≤2)
    {l u : ℝ} (hl : 0≤l) (hu : l≤u) (hu1 : u≤1)
    (ha : interval105 x y i l u)
    (hb : ∀ j : ℕ, j≤2 → j≠i → interval105 x y j u l) : False := by
  have hx0 : 0<x := by omega
  have hy : 0<y := by omega
  let G := logG105 x y
  let B := G 0 + G 1 + G 2 - G i
  have hL : 22*Real.log 2≤Real.log x := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^22)
      (by exact_mod_cast (show 2^22≤x by omega) : (2:ℝ)^22≤x)
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    exact hh
  have hT : Real.log y≤2*Real.log x+Real.log 2 := by
    have h1 : y≤x^2*2 := by nlinarith
    have hh : (y:ℝ)≤(x:ℝ)^2*2 := by exact_mod_cast h1
    apply (Real.log_le_log (by positivity) hh).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  have hG : G i+B≤Real.log y+Real.log 2 := by
    unfold B
    rw [add_sub_cancel]
    exact logMass105 hx0 hxy
  have hA := logRow105 hx0 hxy (hs i hi) hl (hu.trans hu1) (hl.trans hu) ha
  have hB (j : ℕ) (hj : j≤2) (hn : j≠i) :=
    logRow105 hx0 hxy (hs j hj) (hl.trans hu) hu1 hl (hb j hj hn)
  apply convex105 hl hu hu1 (Real.log_pos (by norm_num)) hL hT hG hA
  · unfold B G
    interval_cases i
    · linarith only [hB 1 (by decide) (by decide),hB 2 (by decide) (by decide)]
    · linarith only [hB 0 (by decide) (by decide),hB 2 (by decide) (by decide)]
    linarith only [hB 0 (by decide) (by decide),hB 1 (by decide) (by decide)]
  intro h3
  apply small105 hx hxy hm hs (hl.trans hu) h3
  intro j q hj hq hd
  by_cases hn : j=i
  · subst j; exact (ha q hq hd).2
  exact (hb j hj hn q hq hd).2.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
end Stage105
