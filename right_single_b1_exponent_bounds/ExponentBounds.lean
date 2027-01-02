import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightBOne

theorem divisor_difference (z A N : ℤ)
    (hz : N ∣ z - 1) (hA : N ∣ A*z - 1) :
    N ∣ A - 1 := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨l,hl⟩ := hA
  refine ⟨l-A*k, ?_⟩
  linear_combination hl - A*hk

theorem divisor_difference_reverse (z A N : ℤ)
    (hz : N ∣ z - 1) (hA : N ∣ z - A) :
    N ∣ A - 1 := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨l,hl⟩ := hA
  refine ⟨k-l, ?_⟩
  linear_combination hk - hl

theorem power_minus_one (z N : ℤ) (h : N ∣ z-1) (a : ℕ) :
    N ∣ z^a-1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨k,hk⟩ := h
    obtain ⟨l,hl⟩ := ih
    refine ⟨z^a*k+l, ?_⟩
    rw [pow_succ]
    linear_combination z^a*hk + hl

theorem scaled_multiplier (m pq st R A B : ℤ)
    (hm : 0 < m) (hpq : 0 < pq) (hst : 0 < st)
    (hR : 4*pq ≤ R) (hS : st ≤ B-1)
    (hAB : B < A) (hB : 1 < B)
    (heq : m*pq*st = A-1) : 4*A < m*R*B := by
  have hRp : 0 < R := by omega
  have h1 := mul_le_mul_of_nonneg_left hR
    (show 0 ≤ m*st by positivity)
  have h2 := mul_le_mul_of_nonneg_left hS
    (show 0 ≤ m*R by positivity)
  have hb : 4*(A-1) ≤ m*R*(B-1) := by
    nlinarith only [h1,h2,heq]
  have h3 := mul_le_mul_of_nonneg_right hb (show 0 ≤ B by omega)
  have h4 : 4*A*(B-1) < 4*(A-1)*B := by nlinarith only [hAB]
  by_contra! hh
  have h5 := mul_le_mul_of_nonneg_right hh (show 0 ≤ B-1 by omega)
  nlinarith only [h3,h4,h5]

theorem center_left_products (r : ℤ) (hr : 1 ≤ r) :
    (r-1)*(2*r-1) < 2*r^2 := by nlinarith

theorem factor_identity (L B k S W : ℤ)
    (h : (L*B-2*k)*S=2*W*B+1) :
    (L*B-2*k)*(L*S-2*W)=4*W*k+L := by
  linear_combination L*h

theorem multiplier_identity (m W k B H r : ℤ)
    (hr : r=W*B+1) (hm : m*B=2*r*k+H) :
    (m-2*W*k)*B-2*k=H := by
  linear_combination hm + 2*k*hr

theorem factor_positive (H J m L : ℤ)
    (hH : 0 < H) (hP : H*J=2*m-L) (hR : 0 < 2*m-L) :
    0 < J := by
  by_contra! hJ
  have hp := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hH) hJ
  linarith

theorem factor_bound (H J m L : ℤ)
    (hH : 1 ≤ H) (hJ : 1 ≤ J) (hL : 0 < L)
    (h : H*J=2*m-L) : H<2*m ∧ J<2*m := by
  have h1 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ H by omega)
  have h2 := mul_le_mul_of_nonneg_right hH (show 0 ≤ J by omega)
  constructor <;> nlinarith only [h1,h2,h,hL]

theorem bound_B (H k L B m : ℤ)
    (hL : 1 ≤ L) (hp : 0 < B) (hH : H<2*m) (hk : 8*k<m)
    (heq : L*B=H+2*k) :
    4*B<9*m := by
  have hh := mul_le_mul_of_nonneg_right hL (le_of_lt hp)
  nlinarith only [hh,hH,hk,heq]

theorem bound_y (W B m Y : ℤ)
    (hm : 0 < m) (hBp : 0 < B) (hW : 2*W<m)
    (hB : 4*B<9*m) (hy : Y=2*W*B+1) :
    4*Y<9*m^2+4 := by
  have h1 := mul_lt_mul_of_pos_right hW (show 0<4*B by positivity)
  have h2 := mul_lt_mul_of_pos_right hB hm
  nlinarith only [h1,h2,hy]

theorem bound_power (W k J S L m A : ℤ)
    (hm : 0 < m) (hkpos : 0 < k) (hSpos : 0 < S)
    (hL : 1 ≤ L) (hk : 8*k<m) (hJ : J<2*m)
    (hW : 2*W*k<m) (hLS : L*S=J+2*W)
    (hA : A=1+k*S) :
    4*(A-1)<m^2+4*m := by
  have h1 := mul_le_mul_of_nonneg_right hL
    (show 0 ≤ S*k by positivity)
  have h2 := mul_lt_mul_of_pos_right hJ hkpos
  have h3 := mul_lt_mul_of_pos_right hk hm
  have h4 : L*S*k=(J+2*W)*k := by rw [hLS]
  nlinarith only [h1,h2,h3,h4,hW,hA]

theorem first_order (p z : ℤ) (n : ℕ) :
    p^2 ∣ (1+p*z)^n-1-(n:ℤ)*p*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(1+p*z)*k+(n:ℤ)*z^2, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination (1+p*z)*hk

theorem cancel_coprime_linear (p x h A B : ℤ)
    (hp : p ≠ 0) (hdiv : p^2 ∣ h*p*x)
    (hbez : A*h+B*p=1) :
    p ∣ x := by
  obtain ⟨k,hk⟩ := hdiv
  have hz : p*(h*x-p*k)=0 := by linear_combination hk
  have hcan := (mul_eq_zero.mp hz).resolve_left hp
  have hcan' : h*x=p*k := by linarith
  refine ⟨A*k+B*x,?_⟩
  linear_combination -x*hbez + A*hcan'

theorem power_bound_57 :
    (2^57 : ℕ)<1+10^18/4+10^9 ∧
    1+10^18/4+10^9 ≤ 2^58 := by decide

theorem power_bound_26 :
    (2^26 : ℕ)<1+10^9/8 ∧
    1+10^9/8 ≤ 2^27 := by decide

theorem a_bound_7 :
    (32*61^5 : ℕ)<10^9*2^5 ∧
    10^9*2^6 ≤ 32*61^6 := by decide

theorem order_1093_checks :
    (2^364 : ℕ)%1093=1 ∧
    (2^182 : ℕ)%1093≠1 ∧
    (2^52 : ℕ)%1093≠1 ∧
    (2^28 : ℕ)%1093≠1 := by decide

theorem residue_3511 : (3511 : ℕ)%8=7 := by decide

theorem order_budget (w j n : ℕ) (hw : 2 ≤ w)
    (hj : 1 ≤ j) (hn : 1 ≤ n) (h : (w+1)*j*n ≤ 3) :
    w=2 ∧ j=1 ∧ n=1 := by
  have hjn : 1 ≤ j*n := by
    simpa using Nat.mul_le_mul hj hn
  have hwle : w+1 ≤ (w+1)*j*n := by
    calc
      w+1 = (w+1)*1 := by simp
      _ ≤ (w+1)*(j*n) := Nat.mul_le_mul_left (w+1) hjn
      _ = (w+1)*j*n := by ring
  have hw' : w=2 := by omega
  subst w
  have h5 : (2+1)*j*n = 3*(j*n) := by ring
  have h6 : j*n ≤ 1 := by omega
  have hj' : j ≤ j*n := by simpa using Nat.mul_le_mul_left j hn
  have hn' : n ≤ j*n := by simpa using Nat.mul_le_mul_right n hj
  omega

#print axioms divisor_difference
#print axioms divisor_difference_reverse
#print axioms power_minus_one
#print axioms scaled_multiplier
#print axioms center_left_products
#print axioms factor_identity
#print axioms multiplier_identity
#print axioms factor_positive
#print axioms factor_bound
#print axioms bound_B
#print axioms bound_y
#print axioms bound_power
#print axioms first_order
#print axioms cancel_coprime_linear
#print axioms power_bound_57
#print axioms power_bound_26
#print axioms a_bound_7
#print axioms order_1093_checks
#print axioms residue_3511
#print axioms order_budget

theorem mersenne24 : (2^24-1 : ℕ)=3^2*5*7*13*17*241 := by decide

theorem mersenne20 : (2^20-1 : ℕ)=3*5^2*11*31*41 := by decide

theorem v20_35_table : ∀ a : Fin 5,
    (a.val = 2 ∨ a.val=3) →
    (2^20*a.val+13981 : ℕ)%5≠0 := by decide

theorem v20_11 : (2^20+3813 : ℕ)%5≠0 := by decide

theorem v20_31 : (2^20+1353 : ℕ)%5≠0 := by decide

theorem v20_reduction_constants :
    (2^20-1 : ℕ)=75*13981 ∧
    (2^20-1 : ℕ)=275*3813 ∧
    (2^20-1 : ℕ)=775*1353 := by decide

theorem v20_31_41_mod3 : (31%3 : ℕ)=1 ∧ 41%3=2 := by decide

#print axioms mersenne24
#print axioms mersenne20
#print axioms v20_35_table
#print axioms v20_11
#print axioms v20_31
#print axioms v20_reduction_constants
#print axioms v20_31_41_mod3

end RightBOne
