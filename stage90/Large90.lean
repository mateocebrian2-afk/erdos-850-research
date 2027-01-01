import Large89
import SmRect90
import Plans80
import Shift80
namespace Stage90
open Cubic850 Real Stage77 Stage79 Stage80 Stage89
set_option maxHeartbeats 2400000
variable {p q a b c d t u r : ℕ} {w : ℝ}

theorem depth90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000 < p) (hca : c < a)
    (he : w * log p = (t:ℝ)*log 3) (hu : 5400 ≤ b*u) :
    900*(b:ℝ)*u ≤ d := by
  have hp0 : 0 < log p := by linarith only [primeLog79 hpmin]
  have hw : 450 ≤ w := by
    have hg := product79 H hpmin hca
    rw [←he] at hg
    have hb' : (5400:ℝ) ≤ (b:ℝ)*u := by exact_mod_cast hu
    have hk : (b:ℝ)*u < 5.48*w := by
      apply lt_of_mul_lt_mul_right _ hp0.le
      linarith only [hg]
    linarith only [hk,hb']
  have hh : (b:ℝ)*u < 18435 := by exact_mod_cast (largeBox89 H hpmin hca).2.2.1
  obtain ⟨z,_,ht,hz,_⟩ := window77 H hpmin hca
  have hev := mul_right_cancel₀ hp0.ne' (hz.trans he.symm)
  subst z
  rcases le_or_gt w 1642 with hs|hs
  · obtain ⟨L,hL,hf,hP⟩ := plan450v31 t w hw hs ht
    have hd := (forced80 H hpmin hca (by linarith only [hw]) he hL hP).2
    linarith only [hd,hf,hw,hh]
  · have hd := (growth80 H hpmin hca he (by linarith only [hs])).2
    have he32 : (17000000:ℝ) < target80 (√w) := by
      have hw' : 36 ≤ √w := Real.le_sqrt_of_sq_le (by linarith only [hs])
      have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith only [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 32
      rw [←exp_nat_mul] at hh'
      norm_num at hh'
      exact lt_of_lt_of_le (by linarith only [hh'] : (17000000:ℝ) < exp 32)
        (Real.exp_le_exp.mpr (by linarith only [hw']))
    linarith only [hd,he32,hs,hh]


private theorem widthTiny90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000 < p) (hca : c < a)
    (he : w * log p = (t:ℝ)*log 3) (hP : log p < 120) : w < 1400 := by
  have hp := primeLog79 hpmin
  have hp' : 0<log p := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ log p)
  have he5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 5
  rw [←exp_nat_mul] at he5
  norm_num at he5
  have hl' : log (log p) < 5 := (Real.log_lt_iff_lt_exp hp').mpr (by linarith only [he5,hP])
  apply (shiftW80 H hpmin hca he).trans_le
  exact max_le (by norm_num) ((pow_le_pow_left₀ (by linarith only [hl])
    (show 20+3.45*log (log p) ≤ 37.25 by linarith only [hl']) 2).trans (by norm_num))


/-- Three ranges in the logarithms. A large degree forces a large base,
    which suppresses the logarithmic terms in the interpolation cost. -/
theorem cut90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000 < p) (hca : c < a)
    {L : ℝ} (hL : 46 ≤ L) (hl : log d < L) :
    (b:ℝ)*u < max 6000 (2.003*(L+4)^2) := by
  by_contra! h
  obtain ⟨hlow,hh⟩ := max_le_iff.mp h
  have hp := primeLog79 hpmin
  have hp0 : 0 < log p := by linarith only [hp]
  have hb : (6:ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd H.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.1
  obtain ⟨w,_,_,he,_⟩ := window77 H hpmin hca
  have hdep := depth90 H hpmin hca he
    (by exact_mod_cast (show (5400:ℝ) ≤ (b:ℝ)*u by linarith only [hlow]))
  have hshift : ((t:ℝ)-u)*log 3 ≤ w*log p := by
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) (log_nonneg (by norm_num : (1:ℝ)≤3))]
  have test (f : ℝ) (hw : w ≤ 2*f*((b:ℝ)*u)) :
      ((t:ℝ)-u)*log 3 ≤ 2*(f*b)*u*log p := by
    linarith only [hshift,mul_le_mul_of_nonneg_right hw hp0.le]
  rcases lt_or_ge (log p) 120 with hP|hP
  · have hw := widthTiny90 H hpmin hca he hP
    apply smRect90 H hca 0.57 b 0.021 0.83 (0.12*b) 900
      (by norm_num) (by norm_num) le_rfl (by linarith only [hb]) (by norm_num)
      hdep (by linarith only [hp]) (gap79 H hpmin hca).le
      (test _ (by linarith only [hw,hlow]))
    all_goals linarith only [hb]
  rcases lt_or_ge (log d) 46 with hd|hd
  · have hw := cap89 H hpmin hca he (le_refl 46) hd
    apply smRect90 H hca 0.53 b 0.006 0.384 (0.209*b) 900
      (by norm_num) (by norm_num) le_rfl (by linarith only [hb]) (by norm_num)
      hdep (by linarith only [hP]) (by linarith only [hd,hP])
      (test _ (by linarith only [hw,hlow]))
    all_goals linarith only [hb]
  have hw := cap89 H hpmin hca he hL hl
  have hp' := prime89 H hpmin hca hd
  have hd' := large89 H hpmin hca
  apply smRect90 H hca 0.5 b 0.0000001 0.000002 ((1/4.006)*b) 900
    (by norm_num) (by norm_num) le_rfl (by linarith only [hb]) (by norm_num)
    hdep (by linarith only [hp']) (by linarith only [hd',hp'])
    (test _ (by linarith only [hw,hh]))
  all_goals linarith only [hb]


/-- Bootstrap once through the absolute degree cap. -/
theorem large90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000 < p) (hca : c < a) :
    b*u < 6508 ∧ u ≤ 1084 ∧ log d < 53 := by
  have hb : 6 ≤ b := Nat.le_of_dvd H.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.1
  have hu := Nat.mul_le_mul_right u hb
  have h1 := cut90 H hpmin hca (by norm_num) (large89 H hpmin hca)
  have h2 : b*u < 6750 := by
    exact_mod_cast h1.trans_le (by norm_num : max 6000 (2.003*((54:ℝ)+4)^2) ≤ 6750)
  have h3 := fixed89 H hpmin hca (by omega : u ≤ 1125) (by decide : 46 ≤ 53) (by norm_num)
  norm_num at h3
  have h4 := cut90 H hpmin hca (by norm_num) h3
  have h5 : b*u < 6508 := by
    exact_mod_cast h4.trans_le (by norm_num : max 6000 (2.003*((53:ℝ)+4)^2) ≤ 6508)
  exact ⟨h5,by omega,h3⟩

end Stage90
#print axioms Stage90.large90

