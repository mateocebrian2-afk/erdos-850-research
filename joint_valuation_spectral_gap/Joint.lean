import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace JointValuation850

-- A prime occurring at both endpoints is 2. At least one of the
-- two valuations in each block is 1. This is the exact excess budget.
theorem two_adic_excess {e0 e1 f0 f1 d : ℕ}
    (he0 : 1≤e0) (he1 : 1≤e1) (hf0 : 1≤f0) (hf1 : 1≤f1)
    (he : e0=1 ∨ e1=1) (hf : f0=1 ∨ f1=1)
    (hd0 : min e0 f0≤d) (hd1 : min e1 f1≤d) :
    (min e0 f0-1)+(min e1 f1-1)≤d-1 := by omega

-- Cross-determinant gcd valuation for a repeated prime.
theorem two_adic_cross_min {e0 e1 f0 f1 : ℕ}
    (he0 : 1≤e0) (he1 : 1≤e1) (hf0 : 1≤f0) (hf1 : 1≤f1)
    (he : e0=1 ∨ e1=1) (hf : f0=1 ∨ f1=1) :
    min (e0+f1) (e1+f0)=min e0 f0+min e1 f1 := by omega

theorem single_position_cross_min {e0 e1 f0 f1 : ℕ}
    (h : (e0=0 ∧ f0=0) ∨ (e1=0 ∧ f1=0)) :
    min (e0+f1) (e1+f0)=min e0 f0+min e1 f1 := by omega

-- Removing the common exponent transfers the original high-power excess
-- to the change in exponent itself, with one unit lost in the threshold.
theorem pointwise_rise {e f r : ℝ} (he : 1≤e) (hf : 1≤f) (hr : 1≤r) :
    max 0 (e-r) ≤ min e f-1 + max 0 (e-f-(r-1)) := by
  apply max_le
  · have hm : 1≤min e f := le_min he hf
    have hz : 0≤max 0 (e-f-(r-1)) := le_max_left _ _
    linarith
  · by_cases h : e≤f
    · rw [min_eq_left h]
      linarith [le_max_left (0:ℝ) (e-f-(r-1))]
    · rw [min_eq_right (le_of_not_ge h)]
      linarith [le_max_right (0:ℝ) (e-f-(r-1))]

-- Preserve the actual log radical L and log gap d until after cancelling
-- the exact shared excess. T can describe either of the centers.
theorem rise_transfer {T L d D shared rise beta lam C : ℝ}
    (hL : L≤d) (hlam : 1≤lam)
    (hD : beta*T+lam*(T-L)-C≤D)
    (hshared : shared≤d-L) (hrise : D-shared≤rise) :
    beta*T+lam*(T-d)-C≤rise := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr hL)]

theorem rise3_cut {T d X : ℝ} (hT : 100000≤T) (hd : d≤T)
    (h : (45517/50000:ℝ)*T+(62603/10000:ℝ)*(T-d)-620≤X) :
    (9/10:ℝ)*T<X := by linarith

theorem rise6_cut {T d X : ℝ} (hT : 100000≤T) (hd : d≤T)
    (h : (41679/50000:ℝ)*T+(86087/10000:ℝ)*(T-d)-869≤X) :
    (82/100:ℝ)*T<X := by linarith

theorem rise9_cut {T d X : ℝ} (hT : 100000≤T) (hd : d≤T)
    (h : (24629/50000:ℝ)*T+(101239/10000:ℝ)*(T-d)-1078≤X) :
    (48/100:ℝ)*T<X := by linarith

theorem rise13_cut {T d X : ℝ} (hT : 100000≤T) (hd : d≤T)
    (h : (2241/50000:ℝ)*T+(134363/10000:ℝ)*(T-d)-1420≤X) :
    (3/100:ℝ)*T<X := by linarith

-- Monotonicity shifts the endpoint price certificate from absolute
-- exponent <= 8 to rising exponent <= 7, charging only shared excess.
theorem endpoint_price_transfer {e f q q8 theta : ℝ}
    (he : 8<e) (hf : 1≤f) (hcap : e-f≤7)
    (ht : 0≤theta) (hmono : q≤q8)
    (hprice : q8+theta*8≤1) :
    q+theta*e≤1+theta*(min e f-1) := by
  have hm : e-8≤min e f-1 := by
    rcases le_total e f with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hp := mul_le_mul_of_nonneg_left hm ht
  linarith

theorem endpoint_rise_cut {T d : ℝ} (hT : 20000≤T) (hd : d≤T)
    (h : (1007272/1000000:ℝ)*T≤d+128) : False := by linarith

-- Absolute radical floor, applying rows 7,8,9 of PR 263.
theorem radical_floor {T L : ℝ} (hT : 20000≤T)
    (h : (160104/100000:ℝ)*T≤210+(1893/1000:ℝ)*L) :
    (84/100:ℝ)*T<L := by linarith

-- Six cross rows (both orientations of three determinants).
theorem cross_price_transfer {T U G L d C : ℝ} (hGL : L≤G)
    (h : (11436/100000:ℝ)*(T+U)-(7624/100000:ℝ)*G
      ≤31+(938/10000:ℝ)*L+(1884/10000:ℝ)*C+
        (2814/10000:ℝ)*(d-G)) :
    (11436/100000:ℝ)*(T+U)+(11136/100000:ℝ)*L-
      (2814/10000:ℝ)*d-31≤(1884/10000:ℝ)*C := by linarith

theorem cross_comparable {T U L d C : ℝ}
    (hT : 100000≤T) (hU : (9/10:ℝ)*T≤U)
    (hL : (84/100:ℝ)*T≤L) (hd : d≤T)
    (h : (11436/100000:ℝ)*(T+U)+(11136/100000:ℝ)*L-
        (2814/10000:ℝ)*d-31≤(1884/10000:ℝ)*C) :
    (15/100:ℝ)*T<C := by linarith

theorem cross_three_quarters {T U L d C : ℝ}
    (hT : 100000≤T) (hU : (3/4:ℝ)*T≤U)
    (hL : (84/100:ℝ)*T≤L) (hd : d≤T)
    (h : (11436/100000:ℝ)*(T+U)+(11136/100000:ℝ)*L-
        (2814/10000:ℝ)*d-31≤(1884/10000:ℝ)*C) :
    (6/100:ℝ)*T<C := by linarith

theorem cross_low_changes {T U L d CS CH : ℝ}
    (hT : 100000≤T) (hU : (9/10:ℝ)*T≤U) (hUT : U≤T)
    (hL : (84/100:ℝ)*T≤L) (hd : d≤T)
    (hhigh : 13*CH≤3*(T+U)-2*L)
    (h : (11436/100000:ℝ)*(T+U)+(11136/100000:ℝ)*L-
        (2814/10000:ℝ)*d-31≤(1884/10000:ℝ)*CS+(258/10000:ℝ)*CH) :
    (1/10:ℝ)*T<CS := by linarith

#print axioms two_adic_excess
#print axioms two_adic_cross_min
#print axioms single_position_cross_min
#print axioms pointwise_rise
#print axioms rise_transfer
#print axioms rise3_cut
#print axioms rise6_cut
#print axioms rise9_cut
#print axioms rise13_cut
#print axioms endpoint_price_transfer
#print axioms endpoint_rise_cut
#print axioms radical_floor
#print axioms cross_price_transfer
#print axioms cross_comparable
#print axioms cross_three_quarters
#print axioms cross_low_changes
end JointValuation850
