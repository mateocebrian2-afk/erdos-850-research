import SmEstimate90
import SmBudget90

namespace Stage90
open Cubic850 Real
set_option maxHeartbeats 2400000

/-- Rectangular interpolation with signed square root and a variable savings
    factor G. The width is floor(A u)+1, and m is the least integer strictly
    exceeding d divided by b times the width. -/
theorem smRectGain90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a)
    (A B C E F M G : ℝ)
    (ha : 0 < A) (ha' : A < 1) (hb : B ≤ b) (hb0 : 0 < B) (hm : 1 ≤ M)
    (hd : M*b*u ≤ d) (hc : 0.694 ≤ C*log p) (he : log d ≤ E*log p+log G)
    (hf : ((t:ℝ)-u)*log 3 ≤ 2*F*u*log p) (hg : 1 ≤ G)
    (hK : G*(1+2*A/M)*(1+1/M) ≤ B*A)
    (hcost : ((1+2*A/M)*C + (1-A+2*A/M)*E + F)*(1+1/M) < B*A*(1-A)) : False := by
  have hp := H.1
  have hu : 3≤u := H.2.2.2.2.2.2.2.2.2.2.1
  have hu0 : 0<u := by omega
  have hU : 0<(u:ℝ) := by positivity
  have hb' : 0<b := by exact_mod_cast hb0.trans_le hb
  let n := ⌊A*u⌋₊
  let m := d/((n+1)*b)+1
  let K := u*m+2*n
  have hn : (n:ℝ) ≤ A*u := Nat.floor_le (by positivity)
  have hn' : A*u ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hnu : n<u := by
    exact_mod_cast (show (n:ℝ)<u by linarith only [hn,mul_lt_mul_of_pos_right ha' hU])
  have hm0 : 0<m := by unfold m; positivity
  have hl : d ≤ (n+1)*m*b := by
    have hh := Nat.lt_mul_div_succ d (show 0<(n+1)*b by positivity)
    unfold m
    linarith only [hh]
  have hr : (n+1)*m*b ≤ d+(n+1)*b := by
    have hh := Nat.mul_div_le d ((n+1)*b)
    unfold m
    linarith only [hh]
  have hM : M ≤ (m:ℝ) := by
    have h' : (d:ℝ) ≤ (u:ℝ)*m*b := by
      exact_mod_cast hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnu))
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<b*u by positivity)
    linarith only [h',hd]
  have hP := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hk : 1 ≤ K := Nat.succ_le_of_lt (by unfold K; positivity)
  have hcrit := smBudget90 (K:=K) ha ha' hb hb0 hm hd hc he hf hg hK hcost hP hU hM hn hn'
    (by exact_mod_cast hnu) (by exact_mod_cast hr) (by unfold K; push_cast; rfl)
    (by exact_mod_cast hk)
  exact (not_lt.mpr (smEstimate90 H hca hnu hm0 hl)) hcrit

/-- User-facing criterion when log d is sufficiently small directly. -/
theorem smRect90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a)
    (A B C E F M : ℝ)
    (ha : 0 < A) (ha' : A < 1) (hb : B ≤ b) (hb0 : 0 < B) (hm : 1 ≤ M)
    (hd : M*b*u ≤ d) (hc : 0.694 ≤ C*log p) (he : log d ≤ E*log p)
    (hf : ((t:ℝ)-u)*log 3 ≤ 2*F*u*log p)
    (hK : (1+2*A/M)*(1+1/M) ≤ B*A)
    (hcost : ((1+2*A/M)*C + (1-A+2*A/M)*E + F)*(1+1/M) < B*A*(1-A)) : False :=
  smRectGain90 H hca A B C E F M 1 ha ha' hb hb0 hm hd hc (by simpa) hf le_rfl
    (by simpa using hK) hcost

end Stage90
#print axioms Stage90.smRect90
#print axioms Stage90.smRectGain90
