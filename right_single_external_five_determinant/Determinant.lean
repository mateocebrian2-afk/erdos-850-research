import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveDeterminant

-- A first-order binomial expansion used for unequal valuations.
theorem binomial_first (p x : ℤ) (n : ℕ) :
    ∃ z : ℤ, (1+p*x)^n=1+(n:ℤ)*p*x+p^2*z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+(n:ℤ)*x^2+p*x*z, ?_⟩
    rw [pow_succ,hz,Nat.cast_succ]
    ring

-- The parity table for the two possible center allocations.
theorem determinant_odd : ∀ (i j k l : Fin 2),
    ((i.val=1 ∧ k.val=0 ∧ l.val=1) ∨
     (i.val+j.val=1 ∧ k.val=1 ∧ l.val=1)) →
    (i.val*l.val+j.val*k.val)%2=1 := by decide

theorem cyclotomic_mod8 : ∀ C : Fin 8,
    (C.val=5 ∨ C.val=7) →
    C.val%8≠1 ∧ (3*C.val)%8≠1 := by decide

theorem rectangle_pairs (k l : ℕ) (hk : 1≤k) (hl : 1≤l)
    (hcop : Nat.Coprime k l) (h : (k+1)*(l+1)≤10) :
    (k=1 ∧ l≤4) ∨ (l=1 ∧ k≤4) := by
  have h1 : (k+1)*2 ≤ (k+1)*(l+1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (l+1)*2 ≤ (k+1)*(l+1) := by
    rw [mul_comm (k+1) (l+1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hk4 : k≤4 := by omega
  have hl4 : l≤4 := by omega
  interval_cases k <;> interval_cases l <;> norm_num [Nat.Coprime] at *

theorem small_divisor_zero {n z : ℤ} (hn : 0<n) (h : n∣z)
    (hlt : |z|<n) : z=0 := by
  obtain ⟨a,rfl⟩ := h
  by_cases ha : a=0
  · simp [ha]
  · have ha1 : 1≤|a| := by
      by_cases hp : 0≤a
      · rw [abs_of_nonneg hp]; omega
      · rw [abs_of_neg (by omega : a<0)]; omega
    rw [abs_mul,abs_of_pos hn] at hlt
    have hm := mul_le_mul_of_nonneg_left ha1 hn.le
    linarith

theorem k4_transfer {s t M eps : ℤ}
    (h : 2*s^5-2*eps*t=M*(s^4*t+1)) :
    s^4*(2*s-M*t)=M+2*eps*t := by
  nlinarith

theorem k4_no_nonzero_rhs {s z : ℤ} (hs : 7≤s)
    (hd : s^4∣z) (hz : |z|<9*s+1) : z=0 := by
  have hs0 : 0< s^4 := by positivity
  have hbound : 9*s+1<s^4 := by
    have h1 : s^2≥49 := by nlinarith
    have h2 : s^4≥49*s^2 := by
      have hh := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
      nlinarith
    nlinarith
  exact small_divisor_zero hs0 hd (lt_trans hz hbound)

theorem k3_transfer {S t M eps : ℤ}
    (h : 2*(t^2+eps*t+1)=M*(S*t+1)) :
    t∣M-2 := by
  refine ⟨2*t+2*eps-M*S, ?_⟩
  nlinarith

theorem k3_multiplier {t M : ℤ} (ht : 7≤t)
    (hm1 : 1≤M) (hm8 : M≤8) (hd : t∣M-2) : M=2 := by
  have hlt : |M-2|<t := by
    rw [abs_lt]
    constructor <;> omega
  have heq := small_divisor_zero (show 0<t by omega) hd hlt
  omega

theorem k3_parity {S t eps : ℤ}
    (hs : S%2=1) (ht : t%2=1) (he : eps=1 ∨ eps= -1)
    (h : t=S-eps) : False := by
  rcases he with rfl | rfl <;> omega

theorem k2_eliminate {s t M q eps : ℤ} (ht : t≠0)
    (h1 : 2*(s^2+eps*s*t+t^2)=M*(s^2*t+1))
    (h2 : q*t=2*s^2-M) :
    (M*q-4)*s^2-2*eps*q*s+2*M-q^2=0 := by
  have hfact : t*(M*s^2-2*eps*s-2*t-q)=0 := by nlinarith
  have h3 := (mul_eq_zero.mp hfact).resolve_left ht
  have h4 := congrArg (fun z : ℤ => q*z) h3
  nlinarith

theorem k2_bound {s : ℤ} (hs : 7≤s) (h : s^2≤18*s+101) :
    s≤22 := by
  by_contra hn
  have h23 : 23≤s := by omega
  nlinarith [mul_nonneg (show 0≤s-23 by omega) (show 0≤s+5 by omega)]

theorem k2_factor_pairs (M q : ℕ)
    (hm1 : 1≤M) (hm10 : M≤10) (hq1 : 1≤q) (hq9 : q≤9)
    (hmq : M*q=4) :
    (M=1 ∧ q=4) ∨ (M=2 ∧ q=2) ∨ (M=4 ∧ q=1) := by
  interval_cases M <;> interval_cases q <;> norm_num at *

theorem k2_r_bound (s : ℕ) (hs : s≤22) :
    5*s^4+1 < 1200000 := by
  have h4 : s^4≤22^4 := by gcongr
  omega

theorem cutoff_fourth_complement {H h y : ℝ} (hy : 1≤y) (hh : 0<h)
    (heq : H=(10:ℝ)^34*y^4)
    (hlog : h<84+4*(y-1))
    (hH : H<48000000000000000000000000*h^4) : False := by
  have hw : h≤84*y := by linarith
  have hpow : h^4≤(84*y)^4 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hpow
    (show (0:ℝ)≤48000000000000000000000000 by norm_num)
  have hy4 : 0<y^4 := by positivity
  norm_num at heq hm
  nlinarith

theorem fourth_constant : (48000000000000000000000000:ℕ)*84^4<10^34 := by norm_num
theorem C_constant : (4:ℕ)*10^34*4*10^11*168*84<3*10^50 := by norm_num

#print axioms binomial_first
#print axioms determinant_odd
#print axioms cyclotomic_mod8
#print axioms rectangle_pairs
#print axioms small_divisor_zero
#print axioms k4_transfer
#print axioms k4_no_nonzero_rhs
#print axioms k3_transfer
#print axioms k3_multiplier
#print axioms k3_parity
#print axioms k2_eliminate
#print axioms k2_bound
#print axioms k2_factor_pairs
#print axioms k2_r_bound
#print axioms cutoff_fourth_complement
#print axioms fourth_constant
#print axioms C_constant
end ExternalFiveDeterminant
