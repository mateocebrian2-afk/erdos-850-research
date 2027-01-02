import OrderSymbol107

/-! A common exponent at least five forces the multiplier to exceed
the product limit for the two prime powers in T+1. -/
namespace Stage107
set_option maxHeartbeats 2200000

private theorem spacingSymbol107 {c a d : ℕ} (h : c<a) (hd : 5≤d) :
    ∃ w : ℕ, (c^d)^4≤w^5 ∧ c^d + 5*w≤a^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨c^(4+k),?_,?_⟩
  · rw [←pow_mul,←pow_mul]
    by_cases hc : c=0
    · simp [hc]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ = (c^5 + 5*c^4)*c^k := by rw [pow_add,pow_add]; ring
    _ ≤ (c+1)^5*c^k := by
      apply Nat.mul_le_mul_right
      linarith only [show 0≤c^3 by positivity, show 0≤c^2 by positivity,
        show 0≤c by omega]
    _ ≤ a^5*a^k := Nat.mul_le_mul (Nat.pow_le_pow_left h 5) (Nat.pow_le_pow_left h.le k)
    _ = _ := (pow_add _ _ _).symm

theorem fifthSymbol107 {x t a c d : ℕ} (hx : 6≤x) (ht : 2<t) (ht' : t≤x*(x+2)*(x+3))
    (ha : 2*a^d=2+t*(x+1)*(x+2)) (hc : 2*c^d=2+t*(x+1)*x) (hd : 5≤d) : False := by
  have he : a^d=c^d+t*(x+1) := by linarith only [ha,hc]
  have hca : c<a := by
    by_contra! h
    have := Nat.pow_le_pow_left h d
    have := show 0<t*(x+1) by positivity
    omega
  obtain ⟨w,hw,hw'⟩ := spacingSymbol107 hca hd
  have h1 : t*(x+1)*x ≤ 2*c^d := by omega
  have h2 : 5*w ≤ t*(x+1) := by omega
  have h3 : 5^5*(t*(x+1)*x)^4 ≤ 2^4*(t*(x+1))^5 := by
    calc
      _ ≤ 5^5*(2*c^d)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = 5^5*2^4*(c^d)^4 := by ring
      _ ≤ 5^5*2^4*w^5 := Nat.mul_le_mul_left _ hw
      _ = 2^4*(5*w)^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
  have h4 : 5^5*x^4 ≤ 2^4*t*(x+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(t*(x+1))^4 by positivity)
    linarith only [h3]
  have hh : t*(x+1)≤x*(2*x)*(2*x)*(2*x) :=
    Nat.mul_le_mul (ht'.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (by omega)) (by omega))) (by omega)
  linarith only [h4,hh,show 0<x^4 by positivity]

end Stage107
