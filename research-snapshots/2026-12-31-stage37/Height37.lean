import Product37
import General37
namespace Cubic850.N37
open Real
set_option maxHeartbeats 600000

/-- Only the cited explicit Chebyshev inequalities are external inputs
here. Every rational constant in the height saving is checked in Lean. -/
theorem primeLogSaving {n : ℕ} (hn : 5583≤n) (θ : ℝ → ℝ)
    (hu : ∀ x : ℝ, 0<x → θ x ≤ 1.01624*x)
    (hl1 : ∀ x : ℝ, 7481≤x → 0.980*x ≤ θ x)
    (hl2 : ∀ x : ℝ, 2657≤x → 0.965*x ≤ θ x)
    (hG : log (gcdScale n) = θ (3*(n:ℝ)/2)-θ n+θ (3*(n:ℝ)/5)-θ ((n:ℝ)/2)) :
    (3/4:ℝ)*(n:ℝ)*log 2 ≤ log (gcdScale n) := by
  have hn' : (5583:ℝ)≤n := by exact_mod_cast hn
  have ha := hl1 (3*(n:ℝ)/2) (by linarith)
  have hb := hl2 (3*(n:ℝ)/5) (by linarith)
  have hc := hu n (by linarith)
  have hd := hu ((n:ℝ)/2) (by linarith)
  have hnum : (3/4:ℝ)*log 2 ≤ 0.52464 := by linarith only [log_two_lt_d9]
  have hm := mul_le_mul_of_nonneg_right hnum (show 0≤(n:ℝ) by positivity)
  linarith only [ha,hb,hc,hd,hG,hm]

theorem overhead37 {n : ℕ} (hn : 5583≤n) :
    log (5*((n:ℝ)+1)) ≤ (n:ℝ)/100*log 2 := by
  have hbase (j : ℕ) (hj : 55≤j) : 500*(j+1)≤2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have h : 5*(n+1)≤2^(n/100) := by
    have H := hbase (n/100) (by omega)
    omega
  have H := log_le_log (by positivity : 0<5*((n:ℝ)+1))
    (by exact_mod_cast h : 5*((n:ℝ)+1) ≤ (2:ℝ)^(n/100))
  rw [log_pow] at H
  have H' : (100:ℝ)*((n/100:ℕ):ℝ) ≤ n := by exact_mod_cast (show 100*(n/100)≤n by omega)
  exact H.trans (mul_le_mul_of_nonneg_right (by linarith : ((n/100:ℕ):ℝ)≤(n:ℝ)/100) (log_nonneg (by norm_num)))

theorem denominatorLog {n : ℕ} (v : ℕ) (hv : 2*v≤n) :
    log ((3:ℝ)^(n+v)) ≤ 2.38*(n:ℝ)*log 2 := by
  have h := log_le_log (by positivity : 0 < (3:ℝ)^75)
    (by norm_num : (3:ℝ)^75 ≤ (2:ℝ)^119)
  rw [log_pow,log_pow] at h
  norm_num at h
  have hh : (3/2:ℝ)*log 3 ≤ 2.38*log 2 := by linarith
  have hv' : (2:ℝ)*(v:ℝ) ≤ n := by exact_mod_cast hv
  have hm := mul_le_mul_of_nonneg_right hv' (log_nonneg (by norm_num : (1:ℝ)≤3))
  have hm' := mul_le_mul_of_nonneg_right hh (show 0≤(n:ℝ) by positivity)
  rw [log_pow,Nat.cast_add]
  linarith only [hm,hm']

/-- Height composition from the exact scale and the Jacobi height bound.
The uniform Jacobi theorem is retained as an explicit input. -/
theorem combinedHeight {n v : ℕ} (hn : 5583≤n) (hv : 2*v≤n)
    {G A : ℝ} (hG : 0<G) (hA : 0<A)
    (hs : 3/4*(n:ℝ)*log 2 ≤ log G)
    (hJ : A ≤ 5*((n:ℝ)+1)*(128:ℝ)^n) :
    log ((3:ℝ)^(n+v)*A/G) ≤ (216/25)*(n:ℝ)*log 2 := by
  have hD := denominatorLog v hv
  have hO := overhead37 hn
  have h := log_le_log hA hJ
  rw [log_mul (by positivity) (by positivity),log_pow,show (128:ℝ)=2^7 by norm_num,log_pow] at h
  norm_num at h
  rw [log_div (by positivity) (ne_of_gt hG),log_mul (by positivity) (ne_of_gt hA)]
  linarith only [h,hD,hO,hs]

end Cubic850.N37
#print axioms Cubic850.N37.primeLogSaving
#print axioms Cubic850.N37.overhead37
#print axioms Cubic850.N37.denominatorLog
#print axioms Cubic850.N37.combinedHeight
