import Growth78
import Caps78
import Upper78
namespace Stage78
open Real Cubic850 Stage77
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1500

private theorem floorExp78 {w : ℝ} (hw : 1600 ≤ w) :
    5950200000000 ≤ target78 (√w) := by
  have hs : 40 ≤ √w := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : (2:ℝ)^43 ≤ target78 (√w) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    linarith only [hs,log_two_lt_d9]
  exact le_trans (by norm_num) he

/-- Only the degree bound is needed here, irrespective of how it is obtained. -/
theorem boxFromDegree78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu : u≤15)
    (hd : d < 396680000000*u) :
    2*b < cutoff78 u ∧ 3^t < p^(cutoff78 u) := by
  obtain ⟨w,hw,htw,he,_⟩ := window77 h hpmin hca
  have hw' : w < cutoff78 u := by
    by_contra! hcut
    have H : (d:ℝ)<396680000000*u := by exact_mod_cast hd
    have hw0 : 0<w := by
      have hb : 0<cutoff78 u := by unfold cutoff78; split_ifs <;> omega
      exact lt_of_lt_of_le (by exact_mod_cast hb) hcut
    rcases le_total w 1600 with h'|h'
    · obtain ⟨L,hL,hcost,P⟩ := capPlans78 t u w hu hcut h' htw
      have hforce := (forced78 h hpmin hca hw0 he hL P).2
      linarith only [H,hforce,hcost,hw0]
    · have hforce := (growth78 h hpmin hca he (by linarith only [h'])).2
      linarith only [H,hforce,floorExp78 h',hw0,show (u:ℝ)≤15 by exact_mod_cast hu]
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  have H : (3:ℝ)^t < (p:ℝ)^(cutoff78 u) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,←he]
    exact mul_lt_mul_of_pos_right hw' hpl
  exact ⟨by exact_mod_cast hw.trans_lt hw',by exact_mod_cast H⟩

/-- The Matveev input is explicit and confined to the conditional application. -/
theorem box78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu : u≤15)
    (hm : MatveevQThree78) :
    2*b < cutoff78 u ∧ 3^t < p^(cutoff78 u) :=
  boxFromDegree78 h hpmin hca hu (degreeUpper78 h hpmin hca hu hm)

theorem bounded78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu : u≤15)
    (hm : MatveevQThree78) :
    b ≤ 618 ∧ (u=3 → b ≤ 558) ∧ 3^t < p^1248 := by
  obtain ⟨hb,ht⟩ := box78 h hpmin hca hu hm
  obtain ⟨_,_,_,_,_,_,h6,_⟩ := h
  have hcu : cutoff78 u ≤ 1248 := by unfold cutoff78; split_ifs <;> omega
  refine ⟨by omega,?_,ht.trans_le (Nat.pow_le_pow_right (by omega) hcu)⟩
  intro hu'
  rw [hu', show cutoff78 3 = 1128 by decide] at hb
  omega

end Stage78
#print axioms Stage78.boxFromDegree78
#print axioms Stage78.box78
#print axioms Stage78.bounded78
