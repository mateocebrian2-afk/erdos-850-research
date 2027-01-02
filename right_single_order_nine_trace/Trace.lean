import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OrderNineTrace

theorem cube_difference (s t r : ℤ) (h : s*t=2*r-1) :
    t^3-s^3=(t-s)^3-3*(t-s)+6*r*(t-s) := by
  have hh := congrArg (fun x : ℤ => 3*(t-s)*x) h
  nlinarith

theorem trace_polynomial (z : ℤ) :
    z^3-3*z-2=(z-2)*(z+1)^2 := by ring

theorem trace_polynomial_zero (z : ℤ) :
    z^3-3*z=z*(z^2-3) := by ring

theorem odd_square_mod8 : ∀ x : Fin 8, x.val%2=1 → (3*x.val^2)%8=3 := by decide

-- Encode eta=-1 by sig=0, eta=+1 by sig=1.
def traceRes (a n sig : ℕ) : ℕ :=
  ((216-72*n+(if sig=0 then 1 else 215)) *
    (if a=0 then 1 else 109))%216

theorem trace_bound_table : ∀ (a : Fin 2) (n : Fin 3) (sig : Fin 2),
    (a.val=0 ∧ traceRes a.val n.val sig.val=1) ∨
    (if a.val=0 then 71 else 35) ≤ traceRes a.val n.val sig.val := by decide

theorem phi9_expansion (w : ℤ) :
    (1+9*w)^2+(1+9*w)+1=3*(1+9*w+27*w^2) := by ring

theorem phi18_expansion (w : ℤ) :
    (1+9*w)^2-(1+9*w)+1=1+9*w+81*w^2 := by ring

-- Exact auxiliary divisor identity in the r=1+3V² case.
theorem auxiliary_divisor {s t r V q eta eps : ℤ}
    (hprod : s*t=2*r-1) (hr : r=1+3*V^2)
    (hroot : 2*s^3+eta=q*r+3*eps*V)
    (he : eps=1 ∨ eps= -1) :
    s∣(q-2*eta)^2+6 := by
  have h4 : q-2*eta+6*eps*V=s*(4*s^2-q*t) := by
    have hh := congrArg (fun x : ℤ => q*x) hprod
    nlinarith
  have h5 : 36*V^2+6=6*s*t := by nlinarith
  have he2 : eps^2=1 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨(4*s^2-q*t)*(q-2*eta-6*eps*V)+6*t,?_⟩
  calc
    (q-2*eta)^2+6 =
        (q-2*eta+6*eps*V)*(q-2*eta-6*eps*V)+(36*V^2+6) := by
      have hh := congrArg (fun x : ℤ => 36*V^2*x) he2
      nlinarith
    _ = _ := by rw [h4,h5]; ring

theorem quotient_lower {s q y : ℝ} (hs : 100≤s)
    (hy : 0≤y) (hy2 : y^2=s) (hq : 0≤q)
    (h : s≤(q+2)^2+6) : y/2≤q := by
  have hy10 : 10≤y := by nlinarith
  by_contra hn
  have hlt : q<y/2 := by linarith
  have hsq : (q+2)^2 < (y/2+2)^2 := by
    have hp := mul_pos (show 0<y/2+2-(q+2) by linarith)
      (show 0<y/2+2+(q+2) by linarith)
    nlinarith
  have hsmall : (y/2+2)^2+6<s := by
    nlinarith [mul_nonneg (show 0≤y-10 by linarith) (show 0≤y by linarith)]
  linarith

theorem prime_balance {s r q y : ℝ}
    (hs : 0<s) (hr : 0<r) (hq : y/2≤q)
    (hy : 0<y) (hy2 : y^2=s) (h : q*r<3*s^3) :
    r^2<36*s^5 := by
  have hmul := mul_le_mul_of_nonneg_right hq hr.le
  have hp : r*y<6*s^3 := by nlinarith
  have hsq : (r*y)^2<(6*s^3)^2 := by
    have hp2 := mul_pos (sub_pos.mpr hp)
      (show 0<6*s^3+r*y by positivity)
    nlinarith
  rw [mul_pow,hy2] at hsq
  have hgoal : s*r^2<s*(36*s^5) := by nlinarith
  exact (mul_lt_mul_left hs).mp hgoal

theorem center_balance {s t r : ℝ} (hs : 0<s)
    (h : s*t=2*r-1) (hr : 0<r) (ht : 0<t)
    (hb : r^2<36*s^5) : t^2<144*s^3 := by
  have hp : s*t<2*r := by linarith
  have hsq : (s*t)^2<(2*r)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hp) (show 0<2*r+s*t by positivity)]
  have hgoal : s^2*t^2<s^2*(144*s^3) := by nlinarith
  exact (mul_lt_mul_left (show 0<s^2 by positivity)).mp hgoal

#print axioms cube_difference
#print axioms trace_polynomial
#print axioms trace_polynomial_zero
#print axioms odd_square_mod8
#print axioms trace_bound_table
#print axioms phi9_expansion
#print axioms phi18_expansion
#print axioms auxiliary_divisor
#print axioms quotient_lower
#print axioms prime_balance
#print axioms center_balance
end OrderNineTrace
