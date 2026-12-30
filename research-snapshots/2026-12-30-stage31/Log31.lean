import Adaptada31
import Conjunta31
namespace Cubic850.N31
open Real N30 Momentos26
set_option maxHeartbeats 1500000

theorem log3Sharp : 1.5849624*log 2 ≤ log 3 := by
  have H : (2:ℕ)^1054 ≤ 3^665  := by native_decide
  have H' : (2:ℝ)^1054 ≤ 3^665 := by exact_mod_cast H
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^1054) H'
  rw [log_pow,log_pow] at hh
  norm_num at hh
  linarith only [hh,log_nonneg (by norm_num : (1:ℝ)≤2)]

theorem log5Sharp : 2.321926*log 2 ≤ log 5 := by
  have H : (2:ℕ)^1832 ≤ 5^789  := by native_decide
  have H' : (2:ℝ)^1832 ≤ 5^789 := by exact_mod_cast H
  have hh := log_le_log (by positivity : 0 < (2:ℝ)^1832) H'
  rw [log_pow,log_pow] at hh
  norm_num at hh
  linarith only [hh,log_nonneg (by norm_num : (1:ℝ)≤2)]

theorem sharpCombined :
    70.4395*log 2 ≤ 43.952*log 2+16.284*log 3+0.292*log 5 := by
  linarith only [log3Sharp,log5Sharp,log_nonneg (by norm_num : (1:ℝ)≤2)]

/-- Concrete target for the remaining analytic upper bound, valid for
every hypothetical descending u=15 solution, including the actual
rounding in c/(100n). -/
theorem preparedSharp15 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) :
    let n := c/1152
    ∃ (B : ℤ) (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
      (τ : Equiv.Perm (Id7 n)),
      339 ≤ n ∧ 1152*n ≤ c ∧
      (B=(q:ℤ) ∨ B=-(q:ℤ)) ∧ (∀ j,m j < heights n (l j)) ∧
      Function.Injective (fun j => ((l j).val,m j)) ∧
      (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0 ∧
      (∀ σ,dotAny e (fun j => (l j).val) σ ≤ dotAny e (fun j => (l j).val) τ) ∧
      (70.4395*(100*n:ℝ)^2+1.245*(100*n:ℝ)*((c:ℝ)-1152*n))*log 2 <
        log |(inter e (fun j => t*(l j).val+15*(shifts n (l j)+m j))
          (fun j => (B:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j))).det| +
          (dotAny e (fun j => (l j).val) τ:ℝ)*log q := by
  intro n
  obtain ⟨B,e,l,m,τ,hn,hc,hB,hm,hi,hd,hmax,H⟩ := preparedVariable15 s
  change 339 ≤ n at hn
  have hh := mul_le_mul_of_nonneg_left sharpCombined (sq_nonneg (100*n:ℝ))
  refine ⟨B,e,l,m,τ,hn,hc,hB,hm,hi,hd,hmax,?_⟩
  change (100*n:ℝ)^2*(43.952*log 2+16.284*log 3+0.292*log 5)+
    1.245*(100*n:ℝ)*((c:ℝ)-1152*n)*log 2 < _ at H
  linarith only [hh,H]

end Cubic850.N31
#print axioms Cubic850.N31.preparedSharp15
