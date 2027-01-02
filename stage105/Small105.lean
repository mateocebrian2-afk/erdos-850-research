import Chord105
import AllCost104
import ThreeDrop104

/-! Under the uniform cap 3+u with 3u ≤ 1, the three decreases force
a lower bound on u while the cubic excess controls the upper height. -/
namespace Stage105
open Stage95 Stage96 Stage98 Stage104
set_option maxHeartbeats 1500000

private theorem logSmall105 {L T S c u : ℝ} (hc : 0 ≤ c) (hu : 0≤u) (h3 : 3*u≤1)
    (hl : 22*c ≤ L) (hs : 6*c ≤ S) (ht0 : 0≤T) (ht : T≤3*c+S+L)
    (he : (3+u)*S ≤ 3*u*T) : 3*T ≤ 5*L ∧ 18*c ≤ 5*u*L := by
  have hs0 : 0≤S := by linarith
  have hu' : S≤u*T := by linarith only [he,mul_nonneg hu hs0]
  have hh : 0 ≤ 3*T-S := by linarith only [ht0, hu',mul_le_mul_of_nonneg_right h3 ht0]
  have he' : 10*S≤3*T := by linarith only [he,mul_le_mul_of_nonneg_right h3 hh]
  have hg : 3*T ≤ 5*L := by linarith
  exact ⟨hg,by linarith only [hu',hs,mul_le_mul_of_nonneg_left hg hu]⟩

private theorem logTwoLower105 {n k : ℕ} (h : 2^k≤n) :
    (k:ℝ)*Real.log 2 ≤ Real.log n := by
  rw [←Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h


theorem small105 {x y m : ℕ} (hx : 7573500≤x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {u : ℝ} (hu : 0≤u) (h3 : 3*u≤1)
    (hc : ∀ i p : ℕ, i≤2 → p.Prime → p∣x+i →
      ((y+i).factorization p:ℝ) ≤ (3+u)*((x+i).factorization p:ℝ)) :
    3*Real.log y ≤ 5*Real.log x ∧ 18*Real.log 2 ≤ 5*u*Real.log x := by
  have hx0 : 0<x := by omega
  have hy0 : 0<y := by omega
  let S := tail95 y x 3
  have hS0 : 0<S := tailPos95 hy0 x 3
  have hcap : cap104 x y := by
    intro i hi p hp hd
    have hu' := hc i p hi hp ((hs i hi p hp).mpr hd)
    have h : 3*((y+i).factorization p:ℝ) ≤ 10*((x+i).factorization p:ℝ) := by
      linarith only [hu',mul_le_mul_of_nonneg_right h3 (show 0≤((x+i).factorization p:ℝ) by positivity)]
    exact_mod_cast h
  have hS : 2^6 ≤ S := by
    have h1 := allCost104 hx0 hxy hm
    have h2 := Nat.pow_le_pow_left (threeDrop104 hx0 hxy hs hcap) 2
    unfold S
    omega
  have hyx : y+1<6*S*(x+1) := by
    have hh := (centerCost104 hx0 hxy hm 1).2
    have he : edge96 x ≤ 2 := Nat.gcd_le_right _ (by decide)
    apply lt_of_le_of_lt (Nat.le_mul_of_pos_left (y+1) (Nat.succ_pos _)) hh |>.trans_le
    exact Nat.mul_le_mul_right _ (by
      change 3*(edge96 x*S) ≤ 6*S
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega))
  have ht : Real.log (↑(y+2:ℕ)) ≤ 3*Real.log 2 + Real.log S + Real.log x := by
    have h : y+2 ≤ 2^3*S*x := by
      nlinarith only [hyx,Nat.mul_le_mul_left S (show 3≤x by omega)]
    have hh : (↑(y+2:ℕ):ℝ) ≤ 2^3*(S:ℝ)*x := by exact_mod_cast h
    apply (Real.log_le_log (by positivity) hh).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Nat.cast_ofNat]
  have he (i : ℕ) (hi : i≤2) :
      (3+u)*Real.log (part95 (y+i) (x+i) 3) ≤ u*Real.log (↑(y+2:ℕ)) := by
    apply (excess105 (by omega) (by omega) (hs i hi) hu (fun p hp hd => hc i p hi hp hd)).trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (by omega))) hu
  have he' : (3+u)*Real.log S ≤ 3*u*Real.log (↑(y+2:ℕ)) := by
    have h0 := partPos95 hy0 x 3
    have h1 := partPos95 (show 0<y+1 by omega) (x+1) 3
    have h2 := partPos95 (show 0<y+2 by omega) (x+2) 3
    unfold S tail95
    rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have h := he 0 (by decide)
    simp only [Nat.add_zero] at h
    linarith only [h,he 1 (by decide),he 2 (by decide)]
  have hl := logTwoLower105 (show 2^22 ≤ x by omega)
  have hl' := logTwoLower105 hS
  norm_num only [Nat.cast_ofNat] at hl hl'
  obtain ⟨hl1,hl2⟩ := logSmall105 (Real.log_nonneg (by norm_num)) hu h3 hl hl'
    (Real.log_natCast_nonneg _) ht he'
  have hy : Real.log y ≤ Real.log (↑(y+2:ℕ)) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
  exact ⟨by linarith only [hy,hl1],hl2⟩

end Stage105
