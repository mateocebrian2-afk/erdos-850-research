import Mathlib.Tactic
namespace FiniteLocal850

theorem error_coeff (d : ℤ) :
    3*(d-1)*(d-2)+(d-1)*(d-2)+
      2*((d-1)^3-(d-1)*(d-2)) =
    2*(d-1)*(d^2-d-1) := by ring

theorem error_constant (d : ℤ) :
    3+6*(d-1)+6*(d-1)+3*(d-1)*(d-2)+(d-1)*(d-2)
      =4*d^2-1 := by ring

theorem positive_count {q K C t : ℝ} (hC : 0≤C) (ht : 0≤t)
    (ht2 : t^2=q) (hq : K<q) (hs : C^2*q < (q-K)^2) :
    C*t < q-K := by
  by_contra! h
  have hh : (q-K)^2 ≤ (C*t)^2 := by gcongr <;> linarith
  have he : (C*t)^2=C^2*q := by rw [←ht2]; ring
  linarith

def coeff (d : ℤ) := 2*(d-1)*(d^2-d-1)
def constant (d : ℤ) := 4*d^2-1
def safe (d q : ℤ) : Prop :=
  constant d < q ∧ (coeff d)^2*q < (q-constant d)^2 ∧
  (coeff d)^2 ≤ 2*(q-constant d)

theorem safe_monotone {d q r : ℤ} (h : safe d q) (hr : q≤r) :
    safe d r := by
  unfold safe at *
  obtain ⟨ha,hb,hc⟩:=h
  have hh : 0≤(r-q)*(r+q-2*constant d-(coeff d)^2) :=
    mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith,?_,by linarith⟩
  nlinarith

theorem cutoff_values :
    safe 2 26 ∧ safe 3 468 ∧ safe 4 4482 ∧ safe 5 23302 ∧
    safe 7 242454 ∧ safe 8 593410 ∧ safe 9 1291142 ∧ safe 16 51410946 := by
  norm_num [safe,coeff,constant]

theorem single_small_valuation {b t : ℕ} (ht : t<b) :
    b≤(2*b-1)-t := by omega

theorem double_small_valuation {b t : ℕ} (ht : t≤b) :
    b≤2*b-t := by omega

theorem kernel_lift {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H) (n : ℕ)
    (hk : ∀ z : G, f z=1 → ∃ w : G, w^n=z)
    (a x : G) (hx : f x=(f a)^n) :
    ∃ w : G, w^n=x := by
  have hz : f (x/(a^n))=1 := by simp [hx]
  obtain ⟨w,hw⟩:=hk _ hz
  refine ⟨a*w,?_⟩
  rw [mul_pow, hw]
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

#print axioms error_coeff
#print axioms error_constant
#print axioms positive_count
#print axioms safe_monotone
#print axioms cutoff_values
#print axioms single_small_valuation
#print axioms double_small_valuation
#print axioms kernel_lift
end FiniteLocal850
