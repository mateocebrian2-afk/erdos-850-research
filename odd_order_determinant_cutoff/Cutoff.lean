import Mathlib.Tactic
namespace OddOrderCutoff850

theorem determinant_parity (u v c d : ℕ)
    (huv : u%2≠v%2) (hc : c%2=1) (hd : d%2=1) :
    (u*d)%2≠(v*c)%2 := by
  rw [Nat.mul_mod u d 2,Nat.mul_mod v c 2,hc,hd,mul_one,mul_one,Nat.mod_mod,Nat.mod_mod]
  exact huv

theorem odd_order_from_divisor (o n : ℕ) (hn : n%2=1) (h : o∣n) :
    o%2=1 := by
  obtain ⟨k,hk⟩ := h
  by_contra ho
  have h0 : o%2=0 := by omega
  rw [hk,Nat.mul_mod,h0,zero_mul] at hn
  omega

theorem signed_congruence_lower (p L : ℕ) (hp : p>1)
    (h : L∣p+1 ∨ L∣p-1) : L-1≤p := by
  rcases h with h|h
  · have hl := Nat.le_of_dvd (by omega : 0<p+1) h
    omega
  · have hl := Nat.le_of_dvd (by omega : 0<p-1) h
    omega

theorem product_lower (A B U L : ℕ)
    (ha : L-1≤A) (hb : L-1≤B) (h : A*B≤U) :
    (L-1)^2≤U := by
  rw [pow_two]
  exact le_trans (Nat.mul_le_mul ha hb) h

theorem no_mutual_predecessor_dvd (A B : ℕ)
    (ha : A>1) (hb : B>1) (h1 : A∣B-1) (h2 : B∣A-1) : False := by
  have hAB := Nat.le_of_dvd (by omega : 0<B-1) h1
  have hBA := Nat.le_of_dvd (by omega : 0<A-1) h2
  omega

-- Numerical coefficients of the explicit Matveev transfer, not the
-- external logarithmic-form theorem itself.
theorem matveev_constant :
    (14:ℕ)*30^7*4^4*2 < 10^15 := by norm_num
theorem log_self_cut (T z : ℝ) (hT : 1≤T) (hz : 1≤z) :
    (2*10^14:ℝ)*T^2*(42+3*T+z) < (10^17:ℝ)*T^3*z := by
  have htz : T*z≥T+z-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hz)]
  have hs : 1≤T*z := by linarith
  have hst : T≤T*z := by linarith
  have hsz : z≤T*z := by linarith
  have hsmall : 42+3*T+z≤46*(T*z) := by linarith
  have hp : 0<T^3*z := by positivity
  calc
    (2*10^14:ℝ)*T^2*(42+3*T+z) ≤ (2*10^14:ℝ)*T^2*(46*(T*z)) := by gcongr
    _ = (2*10^14*46:ℝ)*(T^3*z) := by ring
    _ < (10^17:ℝ)*(T^3*z) := mul_lt_mul_of_pos_right (by norm_num) hp
    _ = (10^17:ℝ)*T^3*z := by ring

theorem cutoff_constant :
    (8:ℕ)^64 > 8*10^17*128^4*3^64 := by norm_num

-- The determinant inequality is an elementary product chain. Here S
-- represents sqrt(X), G the common overlap, and P=3^s.
theorem overlap_bound (G L P J S T H : ℝ)
    (hG : G≤L*P) (hL : L≤2*S) (hP : P≤J)
    (hJ : J≤4*T*H) (hH : H≤(10^17:ℝ)*T^3)
    (hS : 0≤S) (hT : 0≤T) (hLp : 0≤L) (hPp : 0≤P) (hHp : 0≤H) :
    G≤(8*10^17:ℝ)*S*T^4 := by
  calc
    G ≤ L*P := hG
    _ ≤ (2*S)*P := mul_le_mul_of_nonneg_right hL hPp
    _ ≤ (2*S)*J := mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (2*S)*(4*T*H) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ (2*S)*(4*T*((10^17:ℝ)*T^3)) := by gcongr
    _ = (8*10^17:ℝ)*S*T^4 := by ring

#print axioms determinant_parity
#print axioms odd_order_from_divisor
#print axioms signed_congruence_lower
#print axioms product_lower
#print axioms no_mutual_predecessor_dvd
#print axioms matveev_constant
#print axioms log_self_cut
#print axioms cutoff_constant
#print axioms overlap_bound
end OddOrderCutoff850
