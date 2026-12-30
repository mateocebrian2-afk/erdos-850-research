import Assignment32
import Coste11_28
namespace Cubic850.N32.Slabs
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
theorem factorialSum {n : ℕ} (i : Fin 26) (hn : 334 ≤ n)
    (hP : ∀ k : Fin 7,1 ≤ (F i:ℝ)/(aq k:ℝ) ∧
        ((F i:ℝ)/(aq k:ℝ))^1000 ≤ (2:ℝ)^(logpowers i k)) :
    let K : ℝ := 100*n
    (∑ k : Fin 7, ((sizes n k:ℝ)*((sizes n k:ℝ)-1)/2*
        (log (2*(F i:ℝ)*K)-log 2-log (ρ:ℝ)) -
      (sizes n k:ℝ)*log (1-(ρ:ℝ)) - ∑ f : Fin (sizes n k), log (f.val.factorial:ℝ))) ≤
        K^2*log 2*((fac i:ℝ)+(par:ℝ)+98/33400) := by
  dsimp only
  let K : ℝ := 100*n
  have hK : 33400 ≤ K := by
    have HN : 334≤(n:ℝ) := by exact_mod_cast hn
    dsimp [K]
    linarith
  have hK0 : 0 < K := by linarith
  have hα (k : Fin 7) : 0 < (aq k:ℝ) := by fin_cases k <;> norm_num [aq]
  have hF (k : Fin 7) : 0 < (F i:ℝ)/(aq k:ℝ) := lt_of_lt_of_le zero_lt_one (hP k).1
  have H := sum_le_sum (s:=(univ : Finset (Fin 7))) (fun k _ =>
    Momentos26.Cert11.factorialTerm (sizes n k) hK0 (hα k) (sizesAlpha n k) (hP k).1
      (Momentos26.Cert11.log_ratio (hF k) (hP k).2) (by positivity : 0 ≤ (logpowers i k:ℝ)/1000))
  simp only [sum_add_distrib,←mul_sum] at H 
  have hsum : (∑ k : Fin 7, (aq k:ℝ)) = 7 := by norm_num [Fin.sum_univ_succ,aq]
  have H' : (∑ k : Fin 7,14*(aq k:ℝ)*K*log 2) = 98*K*log 2 := by
    simp_rw [show ∀ x : ℝ,14*x*K*log 2=(14*K*log 2)*x from fun _ => by ring,←mul_sum,hsum]
    ring
  have hf : (fac i:ℝ) = ∑ k : Fin 7, (aq k:ℝ)^2/2*((logpowers i k:ℝ)/1000+3/(2*(Lg:ℝ))) := by
    unfold fac;push_cast;rfl
  have hp : (par:ℝ) = ∑ k : Fin 7,(aq k:ℝ)^2*(1/(ρ:ℝ)-1)/(2*(Lg:ℝ)) := by
    unfold par;push_cast;rw [sum_mul,sum_div]
  have hd : 98*K*log 2 ≤ K^2*log 2*(98/33400) := by
    have H := mul_le_mul_of_nonneg_right hK (show 0 ≤ K*log 2 by positivity)
    linarith only [H]
  rw [H'] at H
  rw [show Momentos26.Cert11.ρ = ρ by rfl,show Momentos26.Cert11.L = Lg by rfl] at H
  rw [←hf,←hp] at H
  change _ ≤ K^2*log 2*((fac i:ℝ)+(par:ℝ)+98/33400)
  linarith only [H,hd]


theorem slabExists {T : ℝ} (h0 : 0.22 ≤ T) (h1 : T ≤ 0.48) :
    ∃ i : Fin 26,T ∈ Icc (low i:ℝ) (high i:ℝ) := by
  by_contra! H
  have H' (i : Fin 26) : T < (low i:ℝ) ∨ (high i:ℝ) < T := by
    have := H i
    simp only [Set.mem_Icc,not_and_or,not_le] at this
    tauto
  have hstep (i : ℕ) (hi : i < 26) : (23+(i:ℝ))/100 < T := by
    induction i with
    | zero =>
      have h := H' ⟨0,by decide⟩
      norm_num [low,high] at h ⊢
      rcases h with h|h <;> linarith
    | succ i ih =>
      have h := H' ⟨i+1,hi⟩
      have hh := ih (by omega)
      norm_num [low,high] at h ⊢
      rcases h with h|h <;> linarith
  have h := hstep 25 (by decide)
  norm_num at h
  linarith

theorem parameterHigh {n t q c : ℕ} (hn : 334 ≤ n) (hcU : c < 1169*(n+1))
    (ht : (t:ℝ)*log 3 < log q)
    (hbudget : 15*log q+((t:ℝ)+15)/2*log 3 ≤ (c:ℝ)*log 2)
    (hT : 0.22 ≤ (t:ℝ)/(100*n:ℝ)) :
    ∃ i : Fin 26,(t:ℝ)/(100*n:ℝ) ∈ Icc (low i:ℝ) (high i:ℝ) ∧
        log q ≤ (A i:ℝ)*(100*n:ℝ)*log 2 := by
  let K : ℝ := 100*n
  have hK : 0 < K := by dsimp [K];positivity
  have hn' : 334≤(n:ℝ) := by exact_mod_cast hn
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hc : (c:ℝ) ≤ 11.725*K := by
    have hh : (c:ℝ) < 1169*((n:ℝ)+1) := by exact_mod_cast hcU
    dsimp [K]
    linarith
  have hbudget' : 15*log q+(t:ℝ)/2*log 3 ≤ 11.725*K*log 2 := by
    have H := mul_le_mul_of_nonneg_right hc h2.le
    linarith only [H,hbudget,log_nonneg (by norm_num : (1:ℝ)≤3)]
  have HT := mul_le_mul_of_nonneg_left N31.log3Sharp (Nat.cast_nonneg (α:=ℝ) t)
  have H₁ : (15+1/2)*1.5849624*(t:ℝ)*log 2 ≤ 11.725*K*log 2 := by
    linarith only [ht,hbudget',HT]
  have H₂ := le_of_mul_le_mul_right H₁ h2
  have H₃ : (t:ℝ)/K ≤ 0.48 := by apply (div_le_iff₀ hK).mpr;linarith
  obtain ⟨i,hi⟩ := slabExists hT H₃
  have hlow := (le_div_iff₀ hK).mp hi.1
  have hb : (low i:ℝ)*K*1.5849624*log 2 ≤ (t:ℝ)*log 3 := by
    have H := mul_le_mul_of_nonneg_right hlow (show 0≤1.5849624*log 2 by positivity)
    linarith only [H,HT]
  refine ⟨i,hi,?_⟩
  have E : (A i:ℝ)= (11.725-(low i:ℝ)*1.5849624/2)/15 := by unfold A;push_cast;norm_num
  rw [E]
  change log q ≤ _*K*log 2
  linarith only [hbudget',hb]

end Cubic850.N32.Slabs
