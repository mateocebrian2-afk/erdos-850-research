import Mathlib.Tactic
namespace EliminatedBase850

theorem elimination_identity (u v c d b bp : ℤ) :
    (u*bp-v*b)*c-(c*bp-d*b)*u=b*(u*d-v*c) := by ring

theorem nonzero_remaining_coefficients (u v c d b bp : ℤ)
    (hb : b>0) (hdet : u*d-v*c≠0) :
    u*bp-v*b≠0 ∨ c*bp-d*b≠0 := by
  by_contra hn
  push_neg at hn
  have he := elimination_identity u v c d b bp
  rw [hn.1,hn.2,zero_mul,zero_mul,sub_zero] at he
  exact (mul_ne_zero (ne_of_gt hb) hdet) he.symm

theorem matveev_three_constant :
    (14:ℕ)*30^6*3^4*2 < 2*10^12 := by norm_num

theorem log_coefficient_constant :
    (8:ℕ)^43 > 16*10^17*3^43 := by norm_num

theorem local_error_cutoff :
    (8:ℕ)^64 > 32*10^17*128^3*3^64 := by norm_num

theorem large_prime_threshold :
    (10:ℕ)^18 > 6*10^12*(43*54+4*54^2) := by norm_num

-- If all four masses have small common minimum, the smaller contributions
-- must be on opposite coordinates, not on the same row.
theorem crossed_mass (x y z w e : ℝ)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w)
    (hm : min x z+min y w≤e) (h1 : e<x+y) (h2 : e<z+w) :
    (z≤e ∧ y≤e) ∨ (x≤e ∧ w≤e) := by
  by_cases h : x≤z
  · rw [min_eq_left h] at hm
    by_cases h' : y≤w
    · rw [min_eq_left h'] at hm
      linarith
    · rw [min_eq_right (le_of_not_ge h')] at hm
      exact Or.inr ⟨by linarith, by linarith⟩
  · rw [min_eq_right (le_of_not_ge h)] at hm
    by_cases h' : y≤w
    · rw [min_eq_left h'] at hm
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [min_eq_right (le_of_not_ge h')] at hm
      linarith

theorem exponent_cap (a P T C L : ℝ)
    (ha : 0≤a) (hP : 0<P) (hT : T≤C*L*P) (h : a*P≤2*T) :
    a≤2*C*L := by
  by_contra hn
  have ht := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hP
  linarith

theorem determinant_cap (a b c d X Y : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (ha' : a≤X) (hb' : b≤X) (hc' : c≤Y) (hd' : d≤Y) :
    |a*d-b*c|≤X*Y := by
  have hX : 0≤X := le_trans ha ha'
  have hY : 0≤Y := le_trans hc hc'
  have h1 := mul_le_mul ha' hd' hd hX
  have h2 := mul_le_mul hb' hc' hc hX
  have h3 := mul_nonneg ha hd
  have h4 := mul_nonneg hb hc
  rw [abs_le]
  constructor <;> linarith

theorem improved_gap (G gap J K Q : ℝ)
    (hgap0 : 0≤gap) (hJ0 : 0≤J) (hK0 : 0≤K)
    (hJ : J≤Q) (hK : K≤Q)
    (h : G^5≤4*gap*J^2*K^2) :
    G^5≤4*gap*Q^4 := by
  have hQ : 0≤Q := le_trans hJ0 hJ
  calc
    G^5≤4*gap*J^2*K^2 := h
    _ ≤ 4*gap*Q^2*Q^2 := by gcongr
    _ = 4*gap*Q^4 := by ring

theorem local_cap_nonwieferich (e v w : ℕ)
    (he : e≤v+w) (hv : v=0) (hw : w≤1) (he0 : 1≤e) :
    e=1 := by omega

-- Weak abc consequence from a radical with arbitrarily small log fraction.
theorem radical_contradiction (H R C k : ℝ)
    (hH : 0<H) (hC : C≤H/4) (hk : 0≤k)
    (hR : k*R≤H/4) (habc : H≤C+k*R) : False := by linarith

-- Weighted coefficient budget: x and y are already weighted by log 2,
-- log 3, or log P. The last-base weighting removes the entire height scale.
theorem weighted_coefficient (x y b bp t h Q : ℝ)
    (hx : 0≤x) (hy : 0≤y) (hb : 0≤b) (hbp : 0≤bp)
    (hQ : 0≤Q) (hxt : x≤t) (hyh : y≤h)
    (hbQ : b*Q≤t) (hbpQ : bp*Q≤h) :
    |x*bp-y*b| * Q≤t*h := by
  have ht : 0≤t := le_trans hx hxt
  have hh : 0≤h := le_trans hy hyh
  have hp : x*bp*Q≤t*h := by
    calc
      x*bp*Q = x*(bp*Q) := by ring
      _ ≤ t*h := mul_le_mul hxt hbpQ (mul_nonneg hbp hQ) ht
  have hn : y*b*Q≤t*h := by
    calc
      y*b*Q = (b*Q)*y := by ring
      _ ≤ t*h := mul_le_mul hbQ hyh hy ht
  have hp0 : 0≤x*bp*Q := by positivity
  have hn0 : 0≤y*b*Q := by positivity
  calc
    |x*bp-y*b| * Q = |(x*bp-y*b)*Q| := by rw [abs_mul,abs_of_nonneg hQ]
    _ ≤ t*h := by
      rw [sub_mul,abs_le]
      constructor <;> linarith

theorem weighted_constant :
    (3:ℕ)*27*9*5*16^4*5*30<10^12 := by norm_num

-- Scaled tangent inequality log r <= r/(8C) + log(8C) - 1
-- is supplied as htan. This is the exact final self-cutoff algebra.
theorem weighted_self_cut (r C L lr k : ℝ)
    (hr : r≤2*C*(L+2*lr))
    (htan : 4*C*lr≤r/2+4*C*k) :
    r≤4*C*(L+2*k) := by nlinarith

theorem bounded_ratio_conflict (T H P C R eps : ℝ)
    (hT : 0<T) (hH : H≤R*T) (heps : 0≤eps)
    (hC : 0≤C) (hR : 0≤R) (hp : T≤C*P)
    (hsmall : P≤eps*H) (hcoeff : C*eps*R<1) : False := by
  have h1 : C*P≤C*(eps*H) := mul_le_mul_of_nonneg_left hsmall hC
  have h2 : C*(eps*H)≤C*(eps*(R*T)) := by gcongr
  have h3 : C*(eps*(R*T))<T := by
    calc
      C*(eps*(R*T)) = (C*eps*R)*T := by ring
      _ < 1*T := mul_lt_mul_of_pos_right hcoeff hT
      _ = T := by ring
  linarith

#print axioms weighted_coefficient
#print axioms weighted_constant
#print axioms weighted_self_cut
#print axioms bounded_ratio_conflict
#print axioms elimination_identity
#print axioms nonzero_remaining_coefficients
#print axioms matveev_three_constant
#print axioms log_coefficient_constant
#print axioms local_error_cutoff
#print axioms large_prime_threshold
#print axioms crossed_mass
#print axioms exponent_cap
#print axioms determinant_cap
#print axioms improved_gap
#print axioms local_cap_nonwieferich
#print axioms radical_contradiction
end EliminatedBase850
