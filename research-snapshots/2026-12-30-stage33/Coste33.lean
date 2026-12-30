import Factorial33
namespace Cubic850.Momentos26.Cert11
open Real Finset
theorem factorialTermSave (M : ℕ) {K a F0 R0 : ℝ}
    (hMmin : 4096 ≤ M) (hK : 0 < K) (ha : 0 < a) (hm : (M:ℝ)=a*K)
    (hF : 1 ≤ F0/a) (hR : log (F0/a) ≤ R0*log 2) (hR0 : 0 ≤ R0) :
    (M:ℝ)*((M:ℝ)-1)/2*(log (2*F0*K)-log 2-log (ρ:ℝ))-
      (M:ℝ)*log (1-(ρ:ℝ))-∑ f : Fin M, log (f.val.factorial:ℝ) ≤
      K^2*log 2*(a^2/2*(R0+3/(2*(L:ℝ)))+a^2*(1/(ρ:ℝ)-1)/(2*(L:ℝ)))+
      8*a*K*log 2 := by
  have h2 : (L:ℝ) ≤ log 2 := by norm_num [L];linarith only [log_two_gt_d9]
  have hL : 0 < (L:ℝ) := by norm_num [L]
  have hρ : 0 < (ρ:ℝ) := by norm_num [ρ]
  have hρ' : (ρ:ℝ) < 1 := by norm_num [ρ]
  have hF0 : 0 < F0 := by
    have := (le_div_iff₀ ha).mp hF
    linarith
  have hr : -log (ρ:ℝ) ≤ 1/(ρ:ℝ)-1 := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hρ)
    rw [log_inv] at h
    rw [one_div]
    exact h
  have hdiag : -log (1-(ρ:ℝ)) ≤ 14*log 2 := by
    rw [←log_inv]
    have he : log ((2:ℝ)^14) = 14*log 2 := by rw [log_pow];norm_num
    rw [←he]
    apply log_le_log <;> norm_num [ρ]
  have hM : 0 < M := by exact_mod_cast (show 0 < (M:ℝ) by rw [hm];positivity)
  have hprod : 0 ≤ (M:ℝ)*((M:ℝ)-1)/2 := by
    have : (1:ℝ) ≤ M := by exact_mod_cast hM
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr this)) (by norm_num)
  have hf := Cubic850.N33.factorialProductSave M hMmin
  have he : log (2*F0*K)-log 2-log (ρ:ℝ)-log M =
      log (F0/a)-log (ρ:ℝ) := by
    rw [hm,log_mul (by positivity : 2*F0 ≠ 0) hK.ne',
      log_mul ha.ne' hK.ne',log_div hF0.ne' ha.ne',
      log_mul (by norm_num : (2:ℝ) ≠ 0) hF0.ne']
    ring
  have hQ : 0 ≤ R0*log 2+(1/(ρ:ℝ)-1) := by
    have h : (1:ℝ) ≤ 1/(ρ:ℝ) := (le_div_iff₀ hρ).mpr (by simpa using hρ'.le)
    linarith only [mul_nonneg hR0 (log_nonneg (by norm_num : (1:ℝ)≤2)),h]
  have hbnd : (M:ℝ)*((M:ℝ)-1)/2*(log (2*F0*K)-log 2-log (ρ:ℝ)-log M) ≤
      (M:ℝ)^2/2*(R0*log 2+1/(ρ:ℝ)-1) := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (show log (F0/a)-log (ρ:ℝ) ≤ R0*log 2+1/(ρ:ℝ)-1 by linarith) hprod).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by linarith only [hQ])
    nlinarith only [Nat.cast_nonneg (α:=ℝ) M]
  have hdiag' := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg (α:=ℝ) M)
  have hsub : (3/2+(1/(ρ:ℝ)-1)) ≤ log 2*(3/2+(1/(ρ:ℝ)-1))/(L:ℝ) := by
    apply (le_div_iff₀ hL).mpr
    have hR : 0 ≤ 3/2+(1/(ρ:ℝ)-1) := by norm_num [ρ]
    exact (mul_le_mul_of_nonneg_left h2 hR).trans_eq (by ring)
  have hsub' := mul_le_mul_of_nonneg_left hsub (show 0 ≤ (M:ℝ)^2/2 by positivity)
  rw [hm] at hf hbnd hdiag' hsub'
  rw [hm]
  norm_num [L,ρ] at hf hbnd hdiag' hsub' ⊢
  linarith! only [hf,hbnd,hdiag',hsub']


end Cubic850.Momentos26.Cert11
#print axioms Cubic850.Momentos26.Cert11.factorialTermSave
