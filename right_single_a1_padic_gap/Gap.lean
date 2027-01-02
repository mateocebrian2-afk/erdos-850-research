import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveA1PadicGap

theorem sector_factorization (x : ℤ) :
    x^6-1=(x-1)*(x+1)*(x^2+x+1)*(x^2-x+1) := by ring

theorem sector_root {K : Type*} [Field K] (x : K)
    (h3 : x^3= -1) (hx : x≠ -1) : x^2-x+1=0 := by
  have h : (x+1)*(x^2-x+1)=0 := calc
    _ = x^3+1 := by ring
    _ = 0 := by rw [h3]; ring
  rcases mul_eq_zero.mp h with h | h
  · exfalso
    apply hx
    linear_combination h
  · exact h

theorem sector_size (x : ℝ) (hx : 1<x) :
    0<x^2-x+1 ∧ x^2-x+1<x^2 := by
  constructor <;> nlinarith

theorem ratio_gt_four {d f lc v l u e c l3 : ℝ}
    (hc : 0<lc) (hl : 0<l) (hu : 0<u)
    (hce : c≤e) (h3 : 0<l3)
    (hsector : 3*f*lc<v*l)
    (hreal : (v+u)*l<(d-f)*lc+(c-e)*l3) :
    4*f<d := by
  have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hce) h3.le
  have h1 := mul_pos hu hl
  have h2 : (4*f)*lc<d*lc := by nlinarith
  exact (mul_lt_mul_right hc).mp h2

theorem normalized_lift (z x : ℤ) :
    (1+3*z*x)^3-1 = 9*z*(x+3*z*x^2+3*z^2*x^3) := by ring

-- For w_b=(4^(3^(b-1))-1)/3^b, put z=3^(b-1).
-- The correction to w_b is divisible by 3^b.
theorem normalized_correction (z x : ℤ) :
    (x+3*z*x^2+3*z^2*x^3)-x = (3*z)*(x^2+z*x^3) := by ring

theorem normalized_power {z x : ℤ} (k : ℕ) :
    ∃ a : ℤ, (1+z*x)^k-1=z*(k:ℤ)*x+z^2*a := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a+(k:ℤ)*x^2+z*x*a,?_⟩
    have hp : (1+z*x)^k=1+z*(k:ℤ)*x+z^2*a := by linarith
    rw [pow_succ,hp,Nat.cast_succ]
    ring

theorem parity_k (v b k : ℕ) (hv : v%16=4)
    (hb : b%2=1) (heq : v=2*3^(b-1)*k)
    (h3 : 3^(b-1)%8=1) : k%8=2 := by
  have h : (3^(b-1)*k)%8=2 := by
    rw [mul_assoc] at heq
    omega
  rw [Nat.mul_mod,h3] at h
  simpa using h

theorem mod5_power_four (k : ℕ) : (2 : ZMod 5)^(4*k)=1 := by
  rw [pow_mul]
  have h : (2 : ZMod 5)^4=1 := by decide
  simp [h]

theorem gaudron_constant {x : ℝ} (hx : 0≤x) :
    12*(10:ℝ)^59*(27/5+x)<(10:ℝ)^61*(1+x) := by
  norm_num
  nlinarith

theorem large_gap_cutoff {b y gamma L : ℝ}
    (hy : 1≤y) (hb : b=(10:ℝ)^65*y)
    (hL : L<156+(y-1))
    (hgamma : gamma<(10:ℝ)^61*(180+5*L))
    (hdef : b-gamma<181+5*L) : False := by
  have h1 : b<((10:ℝ)^61+1)*(181+5*L) := by nlinarith
  have h2 : 181+5*L≤961*y := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤(10:ℝ)^61+1 by positivity)
  have hc : ((10:ℝ)^61+1)*961<(10:ℝ)^65 := by norm_num
  have hh := mul_lt_mul_of_pos_right hc (show 0<y by linarith)
  nlinarith

theorem finite_gamma_start_400 :
    (3:ℕ)^399>13*10^63*3^207*(120+13*400)^5 := by
  have h : 13*(10:ℕ)^63*(120+13*400)^5<3^192 := by norm_num
  have hm := Nat.mul_lt_mul_of_pos_right h (show 0<(3:ℕ)^207 by positivity)
  calc
    13*(10:ℕ)^63*3^207*(120+13*400)^5 =
      (13*10^63*(120+13*400)^5)*3^207 := by ring
    _ < 3^192*3^207 := hm
    _ = 3^399 := by rw [←pow_add]

theorem finite_gamma_start_1100 :
    (3:ℕ)^1099>13*10^63*3^899*(120+13*1100)^5 := by
  have h : 13*(10:ℕ)^63*(120+13*1100)^5<3^200 := by norm_num
  have hm := Nat.mul_lt_mul_of_pos_right h (show 0<(3:ℕ)^899 by positivity)
  calc
    13*(10:ℕ)^63*3^899*(120+13*1100)^5 =
      (13*10^63*(120+13*1100)^5)*3^899 := by ring
    _ < 3^200*3^899 := hm
    _ = 3^1099 := by rw [←pow_add]

theorem gamma_growth_constant : (6:ℕ)^5<3*5^5 := by norm_num

#print axioms sector_factorization
#print axioms sector_root
#print axioms sector_size
#print axioms ratio_gt_four
#print axioms normalized_lift
#print axioms normalized_correction
#print axioms normalized_power
#print axioms parity_k
#print axioms mod5_power_four
#print axioms gaudron_constant
#print axioms large_gap_cutoff
#print axioms finite_gamma_start_400
#print axioms finite_gamma_start_1100
#print axioms gamma_growth_constant
end ExternalFiveA1PadicGap
