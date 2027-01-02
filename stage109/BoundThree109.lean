import Large108

/-! A logarithmic exponent bound combined with the fifth-order height certificate. -/
namespace Stage109
set_option maxHeartbeats 1200000

private theorem growthThree109 {n : ℕ} (h : 120≤n) :
    64*3538^3*n^10<2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have hh := Nat.pow_le_pow_left (show 20*(n+1)≤21*n by omega) 10
    rw [mul_pow,mul_pow] at hh
    have hg : (n+1)^10≤2*n^10 := by linarith only [hh,show 0≤n^10 by positivity]
    rw [pow_succ 2 n]
    linarith only [ih,hg]

theorem boundThree109 {X M n : ℕ} (hn : 0<n)
    (hu : X≤2*M*n^2) (he : 2^n≤8*X^3)
    (hf : 3538≤M → M^5<27*X^2) :
    n<120 ∧ M<3538 ∧ X<102000000 := by
  have hbig (h : 3538≤M) : M^3<108*n^4 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=M^2)
    linarith only [hf h,Nat.pow_le_pow_left hu 2]
  have hcub : M^3≤3538^3*n^4 := by
    by_cases h : 3538≤M
    · linarith only [hbig h,show 0≤n^4 by positivity]
    exact (Nat.pow_le_pow_left (le_of_not_ge h) 3).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have h120 : n<120 := by
    by_contra! h
    linarith only [growthThree109 h, he, Nat.pow_le_pow_left hu 3,
      Nat.mul_le_mul_right (n^6) hcub]
  have h3538 : M<3538 := by
    by_contra! h
    linarith only [hbig h,Nat.pow_le_pow_left h 3,Nat.pow_le_pow_left h120.le 4]
  refine ⟨h120,h3538,?_⟩
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h3538.le) (Nat.pow_le_pow_left h120.le 2)
  omega

end Stage109
