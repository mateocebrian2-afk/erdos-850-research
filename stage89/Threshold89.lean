import Power89
import Product79
import Infinite80

namespace Stage89
open Real Cubic850 Stage77 Stage78 Stage79 Stage80
set_option maxHeartbeats 2400000

theorem width89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    {w : ℝ} (he : w*log p=(t:ℝ)*log 3) :
    w < 1296 ∨ w < (log d+4)^2 := by
  rcases lt_or_ge w 1296 with hw|hw
  · exact Or.inl hw
  have hg := (growth80 H hpmin hca he hw).2
  unfold target80 at hg
  have hex : exp (√w-4)<d := by linarith only [hg,hw]
  have hl := log_lt_log (exp_pos _) hex
  rw [log_exp] at hl
  have hh := pow_lt_pow_left₀ (show √w < log d + 4 by linarith only [hl])
    (sqrt_nonneg w) (by decide : (2:ℕ)≠0)
  rw [sq_sqrt (by linarith only [hw])] at hh
  exact Or.inr hh

theorem limits89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hl : 46 ≤ log d) :
    (u:ℝ) ≤ (log d+4)^2 ∧ (b:ℝ)*u < 5.48*(log d+4)^2 ∧
    (t:ℝ) ≤ (log d+4)^2*log p := by
  obtain ⟨w,hw,_,he,_⟩ := window77 H hpmin hca
  have hw' : w < (log d+4)^2 := by
    rcases width89 H hpmin hca he with h|h
    · exact h.trans_le (by nlinarith only [hl])
    · exact h
  have hp := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hp]
  have hprod := product79 H hpmin hca
  have hbu : (b:ℝ)*u < 5.48*w := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [hprod,he]
  obtain ⟨_,_,_,_,_,_,h6,hb,_⟩ := H
  have hb6 : (6:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb h6
  have hug := mul_le_mul_of_nonneg_right hb6 (Nat.cast_nonneg (α:=ℝ) u)
  have hlo : 1 < log 3 := by rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith only [exp_one_lt_d9]
  refine ⟨by linarith only [hug,hw,hw',hb6,hbu],by linarith only [hbu,hw'],?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right hw'.le hp0.le,
    mul_le_mul_of_nonneg_left hlo.le (Nat.cast_nonneg (α:=ℝ) t)]

/-- The window requiring interpolation automatically has a very large prime. -/
theorem prime89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hl : 46 ≤ log d) : 30000000 < log p := by
  by_contra! hP
  obtain ⟨hu,_,ht⟩ := limits89 H hpmin hca hl
  have hpL := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hpL]
  have hh := variableAll79 H hca hpL
  have hlog : log (log p) ≤ 18 := by
    apply (Real.log_le_iff_le_exp hp0).mpr
    have hu' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
      (by linarith only [exp_one_gt_d9] : (2.71828:ℝ) ≤ exp 1) 18
    rw [←Real.exp_nat_mul] at hu'
    norm_num at hu'
    linarith only [hu',hP]
  have hd0 : 0 < (d:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,_,hd,_⟩ := H
    exact_mod_cast (show 0<d by omega)
  have hmax : max 29 (log ((d:ℝ)*log p)) ≤ log d + 18 := by
    rw [Real.log_mul hd0.ne' hp0.ne']
    exact max_le (by linarith) (by linarith)
  have hmax0 : 0 ≤ max 29 (log ((d:ℝ)*log p)) :=
    le_trans (by norm_num) (le_max_left _ _)
  have hc : (log d+4)^2 ≤ (log d+18)^2 := by
    exact pow_le_pow_left₀ (by linarith only [hl]) (by linarith) _
  have he := power89 (n:=46) (k:=6) (C:=18) (A:=750000000) (L:=log d)
    (by simpa using hl) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [Real.exp_log hd0] at he
  apply (lt_irrefl (d:ℝ))
  have ht' := ht.trans (mul_le_mul hc hP hp0.le (sq_nonneg _))
  have hu' := hu.trans hc
  calc
    _ < _ := hh
    _ ≤ 25*(log d+18)^2*(log d+18)^2*((log d+18)^2*30000000) := by gcongr
    _ = 750000000*(log d+18)^6 := by ring
    _ < _ := he

end Stage89
#print axioms Stage89.prime89
