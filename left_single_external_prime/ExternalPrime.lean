import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace ExternalPrimeNecessary

theorem avoid_five (x : Fin 5) :
    x≠0 → x+1≠0 → x+2≠0 → x=1 ∨ x=2 := by
  fin_cases x <;> decide

theorem square_mask (x : Fin 5) : x≠0 → x*x=1 ∨ x*x=4 := by
  fin_cases x <;> decide

-- X and Y have the same square class, while the two allowed starting
-- residues have opposite square classes.
theorem no_mixed_class_five : ∀ c A B : Fin 5,
    (A=1 ∨ A=4) → (B=1 ∨ B=4) →
    (1:Fin 5)=c*A → (2:Fin 5)=c*B → False := by decide

theorem equal_allowed_same_class (x y c A B : Fin 5)
    (hx : x=1 ∨ x=2) (hy : y=1 ∨ y=2)
    (hA : A=1 ∨ A=4) (hB : B=1 ∨ B=4)
    (hX : x=c*A) (hY : y=c*B) : x=y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [hx,hy]
  · rw [hx] at hX
    rw [hy] at hY
    exact (no_mixed_class_five c A B hA hB hX hY).elim
  · rw [hx] at hX
    rw [hy] at hY
    exact (no_mixed_class_five c B A hB hA hY hX).elim
  · rw [hx,hy]

theorem mod_five_obstruction (x y c U V : Fin 5)
    (hx0 : x≠0) (hx1 : x+1≠0) (hx2 : x+2≠0)
    (hy0 : y≠0) (hy1 : y+1≠0) (hy2 : y+2≠0)
    (hU : U≠0) (hV : V≠0)
    (hX : x=c*(U*U)) (hY : y=c*(V*V)) : x=y := by
  exact equal_allowed_same_class x y c (U*U) (V*V)
    (avoid_five x hx0 hx1 hx2) (avoid_five y hy0 hy1 hy2)
    (square_mask U hU) (square_mask V hV) hX hY

-- The prime-order congruences make the right part equal to one, so
-- the singleton base has zero residue at the order prime.
theorem right_part_order_obstruction {F : Type*} [Field F]
    (T r P Q : F) (e f b : ℕ) (hT : T≠0)
    (hP : P=1) (hQ : Q=1)
    (h : T*r^b+1=P^e*Q^f) : r=0 := by
  rw [hP,hQ,one_pow,one_pow,mul_one] at h
  by_contra hn
  have H : T*r^b=0 := by linear_combination h
  exact (mul_ne_zero hT (pow_ne_zero b hn)) H

theorem order_five_impossible (a k : ℕ) (ha : 3≤a)
    (hk : 0<k) (h : 2*a*k=4) : False := by
  have H := Nat.mul_le_mul_left (2*a) (show 1≤k by omega)
  omega

theorem base_three_a3 : ((3:ℕ)^3+1)/4=7 := by decide
theorem base_three_a9 : ((3:ℕ)^9+1)/4=7*19*37 := by decide
theorem p7 : Nat.Prime 7 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p37 : Nat.Prime 37 := by norm_num
theorem mersenne12 : (2:ℕ)^12-1=3^2*5*7*13 := by decide
theorem p13 : Nat.Prime 13 := by norm_num
theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num

-- e is the exponent of 2, f the exponent of 3; t is the
-- product of (exponent+1) over other odd primes.
set_option maxHeartbeats 1000000 in
theorem divisor_budget (e f t : ℕ) (he : 2≤e) (ht : 1≤t)
    (h : (e+1)*(f+1)*t ≤ if f=0 then 6 else 7) :
    (f=0 ∧ t=1 ∧ e≤5) ∨ (f=0 ∧ e=2 ∧ t=2) ∨
    (f=1 ∧ e=2 ∧ t=1) := by
  have H : (e+1)*(f+1)*t ≤ 7 := by
    split at h <;> omega
  have H1 : e+1 ≤ (e+1)*(f+1) := by
    simpa using Nat.mul_le_mul_left (e+1) (show 1≤f+1 by omega)
  have H2 : (e+1)*(f+1) ≤ (e+1)*(f+1)*t := by
    simpa using Nat.mul_le_mul_left ((e+1)*(f+1)) ht
  have H3 : f+1 ≤ (e+1)*(f+1) := by
    simpa using Nat.mul_le_mul_right (f+1) (show 1≤e+1 by omega)
  have H4 : t ≤ (e+1)*(f+1)*t := by
    simpa using Nat.mul_le_mul_right t (show 1≤(e+1)*(f+1) by
      have hp := Nat.mul_pos (show 0<e+1 by omega) (show 0<f+1 by omega)
      omega)
  have he' : e≤6 := by omega
  have hf' : f≤6 := by omega
  have ht' : t≤7 := by omega
  interval_cases e <;> interval_cases f <;> interval_cases t <;> norm_num at *

-- The final mixed-order chart gives r congruent both zero and one.
theorem mixed_order_chart {F : Type*} [Field F]
    (r s t : F) (i j : ℕ) (h2 : (2:F)≠0)
    (hs : s=1) (ht : t=1) (hr : r=1)
    (h : 2*r+1=s^i*t^j) : False := by
  rw [hs,ht,hr,one_pow,one_pow,mul_one] at h
  apply h2
  linear_combination h

-- The additional nonsquare-right-part obstruction in Section 3.
theorem right_square_low_factor (z U R : ℤ)
    (h : (z-1=2*U ∧ z+1=2*R) ∨ (z-1=2*R ∧ z+1=2*U)) :
    R=U+1 ∨ R=U-1 := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · left; omega
  · right; omega

theorem right_square_wrong_assignment (z W R : ℤ)
    (hz : 1<z) (hW : 4≤W) (hR : 3≤R)
    (h : (z-1=2 ∧ z+1=W*R) ∨ (z+1=2 ∧ z-1=W*R)) : False := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hh := mul_nonneg (show 0≤W-4 by omega) (show 0≤R-3 by omega)
    nlinarith
  · omega

theorem even_power_two_mod3 (k : ℕ) : (2:Fin 3)^(2*k)=1 := by
  rw [pow_mul]
  have H : (2:Fin 3)^2=1 := by decide
  rw [H,one_pow]

theorem minus_one_divisible_three (k : ℕ) (r : Fin 3)
    (h : r+1=(2:Fin 3)^(2*k)) : r=0 := by
  rw [even_power_two_mod3 k] at h
  fin_cases r <;> first | decide | contradiction

theorem right_residue_non_square (C : Fin 8) :
    (C=1 ∨ (3:Fin 8)*C=1) → C=1 ∨ C=3 := by
  fin_cases C <;> decide

#print axioms right_square_low_factor
#print axioms right_square_wrong_assignment
#print axioms even_power_two_mod3
#print axioms minus_one_divisible_three
#print axioms right_residue_non_square
#print axioms avoid_five
#print axioms square_mask
#print axioms no_mixed_class_five
#print axioms equal_allowed_same_class
#print axioms mod_five_obstruction
#print axioms right_part_order_obstruction
#print axioms order_five_impossible
#print axioms base_three_a3
#print axioms base_three_a9
#print axioms p7
#print axioms p19
#print axioms p37
#print axioms mersenne12
#print axioms p13
#print axioms p3
#print axioms p5
#print axioms divisor_budget
#print axioms mixed_order_chart

end ExternalPrimeNecessary
