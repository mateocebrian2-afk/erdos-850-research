import Mathlib.Tactic
namespace CrossedGap850

-- Elementary part of the central proportional-exponent obstruction.
theorem power_lower (z j : ℕ) (hz : 3≤z) (hj : 1≤j) :
    2*j+1 ≤ z^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j=0
    · subst j
      simpa using hz
    · have hp := ih (by omega)
      rw [pow_succ]
      calc
        2*(j+1)+1 ≤ (2*j+1)*3 := by omega
        _ ≤ z^j*z := Nat.mul_le_mul hp hz

theorem quotient_gt_exponent (z k : ℕ) (hz : 3≤z) (hk : 2≤k) :
    (k+1)*(z+1) < z^(k+1)+1 := by
  have hp := power_lower z k hz (by omega)
  have hm := Nat.mul_le_mul_right z hp
  have hmk := Nat.mul_le_mul_left k hz
  rw [pow_succ]
  nlinarith

theorem small_quotient_impossible (z k q : ℕ) (hz : 3≤z) (hk : 2≤k)
    (hq : q≤k+1) (he : z^(k+1)+1=(z+1)*q) : False := by
  have ht := quotient_gt_exponent z k hz hk
  have hm := Nat.mul_le_mul_left (z+1) hq
  rw [he,mul_comm (k+1) (z+1)] at ht
  omega

-- Weighted determinant bound for positive exponent vectors.
theorem determinant_budget (a b c d T H : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hT : a+b≤T) (hH : c+d≤H) :
    |a*d-b*c| ≤ T*H := by
  have hT0 : 0≤T := by linarith
  have hH0 : 0≤H := by linarith
  have had : a*d≤T*H := mul_le_mul (by linarith) (by linarith) hd hT0
  have hbc : b*c≤T*H := mul_le_mul (by linarith) (by linarith) hc hT0
  have had0 : 0≤a*d := mul_nonneg ha hd
  have hbc0 : 0≤b*c := mul_nonneg hb hc
  rw [abs_le]
  constructor <;> linarith

-- Joint lifted congruence bounds for all four primes of the two pairs.
theorem joint_gap (G L C J K A B D E gap : ℝ)
    (hG0 : 0≤G) (hA0 : 0≤A) (hB0 : 0≤B)
    (hD0 : 0≤D) (hE0 : 0≤E) (hJ0 : 0≤J) (hK0 : 0≤K)
    (hL : G≤L*J) (hC : 2*G≤C*K)
    (hA : L≤2*A) (hB : L≤2*B) (hD : C≤2*D) (hE : C≤2*E)
    (hgap : G*A*B*D*E≤gap) :
    G^5 ≤ 4*gap*J^2*K^2 := by
  have ha : G≤2*A*J := le_trans hL (mul_le_mul_of_nonneg_right hA hJ0)
  have hb : G≤2*B*J := le_trans hL (mul_le_mul_of_nonneg_right hB hJ0)
  have hd' : 2*G≤2*D*K := le_trans hC (mul_le_mul_of_nonneg_right hD hK0)
  have he' : 2*G≤2*E*K := le_trans hC (mul_le_mul_of_nonneg_right hE hK0)
  have hd : G≤D*K := by linarith
  have he : G≤E*K := by linarith
  calc
    G^5 = G*G*G*G*G := by ring
    _ ≤ G*(2*A*J)*(2*B*J)*(D*K)*(E*K) := by gcongr
    _ = 4*(G*A*B*D*E)*J^2*K^2 := by ring
    _ ≤ 4*gap*J^2*K^2 := by gcongr

theorem joint_height (G gap J K T H : ℝ)
    (hgap0 : 0≤gap) (hJ0 : 0≤J) (hK0 : 0≤K)
    (hT0 : 0≤T) (hH0 : 0≤H)
    (hgap : G^5≤4*gap*J^2*K^2) (hJ : J≤T*H) (hK : K≤T*H) :
    G^5≤4*gap*T^4*H^4 := by
  calc
    G^5≤4*gap*J^2*K^2 := hgap
    _ ≤ 4*gap*(T*H)^2*(T*H)^2 := by gcongr
    _ = 4*gap*T^4*H^4 := by ring

theorem bounded_drop_cutoff_constant :
    (8:ℕ)^72 > 81*8*10^17*144^4*3^72 := by norm_num

theorem close_height_loss_constant :
    (8:ℕ)^44 > 64*128^8*3^44 := by norm_num

theorem small_three_increase (a b : ℕ) (hb : b≤4)
    (h : (2:ℕ)^a < 3^b) : a<7 := by
  by_contra hn
  have ha : 7≤a := by omega
  have h1 : (2:ℕ)^7≤2^a := Nat.pow_le_pow_right (by decide) ha
  have h2 : (3:ℕ)^b≤3^4 := Nat.pow_le_pow_right (by decide) hb
  norm_num at h1 h2
  omega

theorem small_two_increase (a b : ℕ) (ha : a≤5)
    (h : (3:ℕ)^b < 2^a) : b<6 := by
  by_contra hn
  have hb : 6≤b := by omega
  have h1 : (3:ℕ)^6≤3^b := Nat.pow_le_pow_right (by decide) hb
  have h2 : (2:ℕ)^a≤2^5 := Nat.pow_le_pow_right (by decide) ha
  norm_num at h1 h2
  omega

#print axioms power_lower
#print axioms quotient_gt_exponent
#print axioms small_quotient_impossible
#print axioms determinant_budget
#print axioms joint_gap
#print axioms joint_height
#print axioms bounded_drop_cutoff_constant
#print axioms close_height_loss_constant
#print axioms small_three_increase
#print axioms small_two_increase
end CrossedGap850
