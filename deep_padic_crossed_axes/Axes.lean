import Mathlib.Tactic
namespace DeepAxes850

theorem deep_constant :
    (361:ℚ)/10*((3:ℚ)/2)^4 < 200 := by norm_num

theorem deep_product_constant :
    (200:ℕ)*12^2=28800 ∧ 4*28800<120000 := by norm_num

theorem weighted_log_constants :
    (8:ℕ)^30>4*10^12*3^30 ∧ 8^5>70*3^5 ∧ 8^3>15*3^3 := by norm_num

theorem increasing_coordinate (T H k : ℝ)
    (hH : 2*T≤H) (hcoord : H≤T+2*k) : H/4≤k := by linarith

theorem deep_two_regimes (E B C : ℝ)
    (hE : 0<E) (hC : 0≤C)
    (h : E^3≤C*(max B E)^2) :
    E≤C ∨ E^3≤C*B^2 := by
  by_cases he : E≤B
  · rw [max_eq_left he] at h
    exact Or.inr h
  · rw [max_eq_right (le_of_not_ge he)] at h
    left
    by_contra hne
    have hh := mul_lt_mul_of_pos_right (lt_of_not_ge hne) (show 0<E^2 by positivity)
    nlinarith

theorem squared_endpoint (Y : ℤ) :
    (Y-1)^2-1=Y*(Y-2) := by ring

-- The overlap modulus is a common factor of L and W/L on the
-- decreasing-prime coordinate.
theorem decreasing_modulus (ell T eta M : ℝ)
    (hL : 2*ell<T+2)
    (h1 : min (ell-eta) (T-ell-eta)≤M) :
    ell-eta-2<M := by
  have h2 : ell-eta-2<min (ell-eta) (T-ell-eta) := by
    apply lt_min <;> linarith
  exact lt_of_lt_of_le h2 h1

theorem square_threshold (ell T eta M logdiff : ℝ)
    (hM : ell-eta-2<M) (hdiff : logdiff<T-2*ell+1)
    (hlarge : T+eta+4<3*ell) :
    logdiff<M := by linarith

theorem cubic_threshold (ell T eta M logdiff : ℝ)
    (hM : ell-eta-2<M) (hdiff : logdiff<T-3*ell+3)
    (hlarge : T+eta+6<4*ell) :
    logdiff<M := by linarith

theorem divisible_small_zero (m z : ℤ)
    (hm : 0<m) (hd : m∣z) (hs : |z|<m) : z=0 := by
  obtain ⟨k,hk⟩ := hd
  by_contra hn
  have hk0 : k≠0 := by
    intro h
    rw [h,mul_zero] at hk
    exact hn hk
  have hpos : 0 < |k| := abs_pos.mpr hk0
  have hge : 1 ≤ |k| := by omega
  rw [hk,abs_mul,abs_of_pos hm] at hs
  have hh := mul_le_mul_of_nonneg_left hge (le_of_lt hm)
  linarith

theorem signed_square (L x y : ℤ) :
    (L*x+1)*(L*y-1)+1=L*(L*x*y+y-x) := by ring

theorem square_cancellation (z : ℤ) :
    1-(1+z)*(1-z)=z^2 := by ring

theorem signed_cubic (L x y : ℤ) :
    1-(1+L*x)*(1+L*y)^2 =
    -L*(x+2*y)-L^2*(2*x*y+y^2)-L^3*x*y^2 := by ring

theorem cubic_cancellation (z : ℤ) :
    1-(1-2*z)*(1+z)^2=z^2*(3+2*z) := by ring

theorem three_mod16_table (r : Fin 4) :
    (3:ℕ)^r.val%16 = ([1,3,9,11]:List ℕ)[r.val]! := by
  fin_cases r <;> decide

theorem three_mod5_table (r : Fin 4) :
    (3:ℕ)^r.val%5 = ([1,3,4,2]:List ℕ)[r.val]! := by
  fin_cases r <;> decide

theorem two_mod5_table (r : Fin 4) :
    (2:ℕ)^r.val%5 = ([1,2,4,3]:List ℕ)[r.val]! := by
  fin_cases r <;> decide

theorem overlap_transfer (g ell T eta J : ℝ)
    (hG : g≤ell+J) (hL : 3*ell≤T+eta+4) :
    3*g≤T+eta+4+3*J := by linarith

#print axioms deep_constant
#print axioms deep_product_constant
#print axioms weighted_log_constants
#print axioms increasing_coordinate
#print axioms deep_two_regimes
#print axioms squared_endpoint
#print axioms decreasing_modulus
#print axioms square_threshold
#print axioms cubic_threshold
#print axioms divisible_small_zero
#print axioms signed_square
#print axioms square_cancellation
#print axioms signed_cubic
#print axioms cubic_cancellation
#print axioms three_mod16_table
#print axioms three_mod5_table
#print axioms two_mod5_table
#print axioms overlap_transfer
end DeepAxes850
