import Windows77
import Plans77
import Parametros21

namespace Stage77
open Real Cubic850
set_option maxHeartbeats 4000000

/-- All logarithmic windows with w ≥ 84 admit a plan. -/
theorem planAbove77 (t : ℕ) (w : ℝ) (hw : 84≤w) (htw : 31*w≤t) :
    ∃ L : ℝ, multiplier77 w ≤ L ∧ (Stage76.feasible76 t w L ∨ feasible21 t w L) := by
  rcases le_total w 6000 with h|h
  · obtain ⟨L,hL,P⟩ := plans77 t w hw h htw
    exact ⟨L,hL,Or.inl P⟩
  · refine ⟨1+11*w^2,?_,Or.inr (grande21 h (by linarith only [htw,hw]))⟩
    rw [multiplier77,if_pos (show 780≤w by linarith only [h])]

theorem multiplierMin77 {w : ℝ} (_hw : 84≤w) : 1 ≤ multiplier77 w := by
  unfold multiplier77
  split_ifs <;> linarith [sq_nonneg w]

/-- Every solution in the high-b range forces q^u to exceed the
    logarithmic growth threshold corresponding to its actual w. -/
theorem growth77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : 42≤b) :
    ∃ w : ℝ, 2*(b:ℝ) ≤ w ∧ (multiplier77 w - 1)*w*Real.log p < (u:ℝ)*Real.log q := by
  obtain ⟨w,hw,htw,he,hl,hy,_⟩ := window77 h hpmin hca
  have hw84 : 84≤w := by linarith only [hw, show (42:ℝ)≤b by exact_mod_cast hb]
  obtain ⟨L,hL,P⟩ := planAbove77 t w hw84 htw
  have H := noPlan77 h (by linarith only [hw84]) he hl ((multiplierMin77 hw84).trans hL) P
  rw [mul_assoc, ←he] at H
  have hp0 : 0 < log p := log_pos (by exact_mod_cast (show 1<p by omega))
  have hw0 : 0 ≤ w := by linarith only [hw84]
  have H' := mul_le_mul_of_nonneg_right hL (mul_nonneg hw0 hp0.le)
  exact ⟨w,hw,by linarith only [H',H,hy]⟩

/-- Evaluate the lower threshold at the smallest admissible w = 2b. -/
def scale77 (b : ℕ) : ℕ :=
  if 390≤b then 88*b^3 else if 132≤b then 4*b^2 else if 84≤b then 66*b
  else if 72≤b then 40*b else if 60≤b then 18*b else if 54≤b then 12*b
  else if 48≤b then 6*b else 4*b

theorem scaleEq77 (b : ℕ) :
    (scale77 b : ℝ) = (multiplier77 (2*b)-1)*(2*b) := by
  have h780 : (780:ℝ)≤2*b ↔ 390≤b := by exact_mod_cast (show 780≤2*b ↔ 390≤b by omega)
  have h264 : (264:ℝ)≤2*b ↔ 132≤b := by exact_mod_cast (show 264≤2*b ↔ 132≤b by omega)
  have h168 : (168:ℝ)≤2*b ↔ 84≤b := by exact_mod_cast (show 168≤2*b ↔ 84≤b by omega)
  have h144 : (144:ℝ)≤2*b ↔ 72≤b := by exact_mod_cast (show 144≤2*b ↔ 72≤b by omega)
  have h120 : (120:ℝ)≤2*b ↔ 60≤b := by exact_mod_cast (show 120≤2*b ↔ 60≤b by omega)
  have h108 : (108:ℝ)≤2*b ↔ 54≤b := by exact_mod_cast (show 108≤2*b ↔ 54≤b by omega)
  have h96 : (96:ℝ)≤2*b ↔ 48≤b := by exact_mod_cast (show 96≤2*b ↔ 48≤b by omega)
  simp only [scale77,multiplier77,h780,h264,h168,h144,h120,h108,h96]
  split_ifs <;> push_cast <;> ring

theorem multiplierMono77 {x y : ℝ} (hx : 84≤x) (hxy : x≤y) :
    multiplier77 x ≤ multiplier77 y := by
  have hs : x^2 ≤ y^2 := pow_le_pow_left₀ (by linarith only [hx]) hxy _
  have hy : y ≤ 11*y^2 := by nlinarith only [sq_nonneg (y-1),hx,hxy]
  unfold multiplier77
  split_ifs <;> first | (norm_num; done) | linarith

theorem scaleLe77 {b : ℕ} {w : ℝ} (hb : 42≤b) (hw : 2*(b:ℝ)≤w) :
    (scale77 b : ℝ) ≤ (multiplier77 w-1)*w := by
  have h84 : (84:ℝ) ≤ 2*b := by exact_mod_cast (show 84≤2*b by omega)
  rw [scaleEq77]
  exact mul_le_mul (sub_le_sub (multiplierMono77 h84 hw) (le_refl 1)) hw
    (by positivity) (sub_nonneg.mpr (multiplierMin77 (h84.trans hw)))

theorem high77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : 42≤b) :
    p^(scale77 b) < (2^a)^u * p^(b*u) := by
  obtain ⟨w,hw,hwq⟩ := growth77 h hpmin hca hb
  obtain ⟨_,_,_,_,_,_,hq⟩ := window77 h hpmin hca
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have H := (mul_le_mul_of_nonneg_right (scaleLe77 hb hw) (log_pos hp1).le).trans_lt
    (hwq.trans hq)
  have H' : (p:ℝ)^(scale77 b)<((2:ℝ)^a)^u * (p:ℝ)^(b*u) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [H]
  exact_mod_cast H'

theorem highBinary77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) (hb : 72≤b) :
    p^b<2^a := by
  have hhi := high77 h hpmin hca (by omega)
  have hs : 40*b ≤ scale77 b := by
    unfold scale77
    split_ifs
    · have h1 : b≤b^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤3)
      omega
    · rw [pow_two]
      nlinarith
    all_goals omega
  by_contra! hsmall
  have H := Nat.mul_le_mul_right (p^(b*u)) (Nat.pow_le_pow_left hsmall u)
  rw [←pow_mul p b,←pow_add] at H
  have hb15 := Nat.mul_le_mul_left b hu15
  have hx : b*u+b*u≤scale77 b := by rw [Nat.mul_comm b 15] at hb15; omega
  exact hhi.not_ge (H.trans (Nat.pow_le_pow_right (by omega) hx))

end Stage77
#print axioms Stage77.growth77
#print axioms Stage77.high77
#print axioms Stage77.highBinary77
