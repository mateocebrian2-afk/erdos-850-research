import Adaptada32
namespace Cubic850.N32
open Real N30 Momentos26
open N31 (log3Sharp log5Sharp)
set_option maxHeartbeats 1500000
theorem sharpCombined :
    71.1041*log 2 ≤ 44.2284*log 2+16.5257*log 3+0.2942*log 5 := by
  linarith only [log3Sharp,log5Sharp,log_nonneg (by norm_num : (1:ℝ)≤2)]

/-- Concrete target for the remaining analytic upper bound, valid for
every hypothetical descending u=15 solution, including the actual
rounding in c/(100n). -/
theorem preparedSharp15 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) :
    let n := c/1169
    ∃ (B : ℤ) (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
      (τ : Equiv.Perm (Id7 n)),
      334 ≤ n ∧ 1169*n ≤ c ∧
      (B=(q:ℤ) ∨ B=-(q:ℤ)) ∧ (∀ j,m j < heights n (l j)) ∧
      Function.Injective (fun j => ((l j).val,m j)) ∧
      (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0 ∧
      (∀ σ,dotAny e (fun j => (l j).val) σ ≤ dotAny e (fun j => (l j).val) τ) ∧
      (71.1041*(100*n:ℝ)^2+1.209*(100*n:ℝ)*((c:ℝ)-1169*n))*log 2 <
        log |(inter e (fun j => t*(l j).val+15*(shifts n (l j)+m j))
          (fun j => (B:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j))).det| +
          (dotAny e (fun j => (l j).val) τ:ℝ)*log q := by
  intro n
  obtain ⟨B,e,l,m,τ,hn,hc,hB,hm,hi,hd,hmax,H⟩ := preparedVariable15 s
  change 334 ≤ n at hn
  have hh := mul_le_mul_of_nonneg_left sharpCombined (sq_nonneg (100*n:ℝ))
  refine ⟨B,e,l,m,τ,hn,hc,hB,hm,hi,hd,hmax,?_⟩
  change (100*n:ℝ)^2*(44.2284*log 2+16.5257*log 3+0.2942*log 5)+
    1.209*(100*n:ℝ)*((c:ℝ)-1169*n)*log 2 < _ at H
  linarith only [hh,H]

end Cubic850.N32
#print axioms Cubic850.N32.preparedSharp15
