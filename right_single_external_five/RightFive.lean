import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightExternalFive

theorem right_avoid_five (x : Fin 5) :
    x≠0 → x+4≠0 → x+3≠0 → x=3 ∨ x=4 := by
  fin_cases x <;> decide

theorem square_mask (x : Fin 5) : x≠0 → x*x=1 ∨ x*x=4 := by
  fin_cases x <;> decide

theorem right_same_class_table : ∀ c A B : Fin 5,
    (A=1 ∨ A=4) → (B=1 ∨ B=4) →
    (3:Fin 5)=c*A → (4:Fin 5)=c*B → False := by decide

theorem right_same_class (x y c A B : Fin 5)
    (hx : x=3 ∨ x=4) (hy : y=3 ∨ y=4)
    (hA : A=1 ∨ A=4) (hB : B=1 ∨ B=4)
    (hX : x=c*A) (hY : y=c*B) : x=y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [hx,hy]
  · rw [hx] at hX
    rw [hy] at hY
    exact (right_same_class_table c A B hA hB hX hY).elim
  · rw [hx] at hX
    rw [hy] at hY
    exact (right_same_class_table c B A hB hA hY hX).elim
  · rw [hx,hy]

theorem right_even_residue : ∀ r : Fin 5,
    r≠0 → (2*r*r=3 ∨ 2*r*r=4) →
    (2*r*r=3 ∧ (r=2 ∨ r=3)) := by decide

theorem nonzero_square5 : ∀ q : Fin 5, q≠0 → q*q≠2 := by decide
theorem nonzero_square11 : ∀ q : Fin 11, q≠0 → 2*q*q≠1 := by decide
theorem odd_two_times_square11 : ∀ A B : Fin 11,
    B≠0 → (2*A*A)*(B*B)≠1 := by decide
theorem even_two_times_square5 : ∀ A B : Fin 5,
    (A*A)*(B*B)≠2 := by decide
theorem r3_b2 : (3:ℕ)^2-1=8 := by decide
theorem r3_b4 : (3:ℕ)^4-1=80 := by decide
theorem r3_b8_center : Nat.Prime (2*(3:ℕ)^8-1) := by norm_num
theorem r3_b10_left : ((3:ℕ)^5-1)/2=11^2 ∧ ((3:ℕ)^5+1)/4=61 := by decide
theorem right_b4_5_center : Nat.Prime (2*(5:ℕ)^4-1) := by norm_num
theorem right_b4_17 : ((17:ℕ)^2+1)/2=5*29 := by decide
theorem r49 : ¬ Nat.Prime 49 := by norm_num

theorem odd_d_case : ∀ c d : Fin 6,
    c.val%2=1 → d.val%2=1 →
    (5:Fin 7)^d.val=(3:Fin 7)^c.val+2 →
    (5:Fin 9)^d.val≠2 := by decide

theorem odd_power_not_minus_one {F : Type*} [Field F] (C : F) (d k : ℕ)
    (hC : C^(2*k+1)=1) (hm : (-1:F)≠1) : C^d≠ -1 := by
  intro h
  have E : (C^d)^(2*k+1) = (C^(2*k+1))^d := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm d (2*k+1)]
  rw [h,hC,one_pow,pow_succ,pow_mul] at E
  have H : (-1:F)^2=1 := by ring
  rw [H,one_pow,one_mul] at E
  exact hm E

theorem pell_trace_identity (T U W V : ℤ)
    (h : T^2-3*U^2=1) (hW : W=2*T+3*U)
    (hV : V=T^2+3*U^2+4*T*U) :
    V-1=2*U*W := by
  rw [hV,hW]
  nlinarith

theorem pell_r_minus_one (r V U W : ℤ)
    (hr : 2*r+1=3*V) (hV : V-1=2*U*W) :
    r-1=3*U*W := by nlinarith

theorem T_mod3 (T : ℕ → Fin 3)
    (h0 : T 0=1) (h1 : T 1=2)
    (hrec : ∀ n : ℕ, T (n+2)=T (n+1)+2*T n) (n : ℕ) :
    (T n=1 ∧ T (n+1)=2) ∨ (T n=2 ∧ T (n+1)=1) := by
  induction n with
  | zero => exact Or.inl ⟨h0,h1⟩
  | succ n ih =>
    change (T (n+1)=1 ∧ T (n+2)=2) ∨
      (T (n+1)=2 ∧ T (n+2)=1)
    rw [hrec n]
    rcases ih with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]; decide
    · rw [ha,hb]; decide

theorem nonzero_triple4 : ∀ x : Fin 4, x≠0 → 3*x≠0 := by decide

theorem T_mod4 (T : ℕ → Fin 4)
    (h0 : T 0=1) (h1 : T 1=2)
    (hrec : ∀ n : ℕ, T (n+2)=3*T n) (n : ℕ) :
    T n≠0 ∧ T (n+1)≠0 := by
  induction n with
  | zero => rw [h0,h1]; decide
  | succ n ih =>
    change T (n+1)≠0 ∧ T (n+2)≠0
    rw [hrec n]
    exact ⟨ih.2,nonzero_triple4 (T n) ih.1⟩

theorem right_product_mod8 : ∀ A B : Fin 8,
    A=1 → B=A+2 → A*B=3 := by decide

theorem minus_one_from_odd_exponent {F : Type*} [Field F]
    (x : F) (c k : ℕ) (h1 : x^(2*k+1)=1) (h2 : x^c= -1)
    (hm : (-1:F)≠1) : False := by
  exact odd_power_not_minus_one x c k h1 hm h2

#print axioms right_avoid_five
#print axioms square_mask
#print axioms right_same_class_table
#print axioms right_same_class
#print axioms right_even_residue
#print axioms nonzero_square5
#print axioms nonzero_square11
#print axioms odd_two_times_square11
#print axioms even_two_times_square5
#print axioms r3_b2
#print axioms r3_b4
#print axioms r3_b8_center
#print axioms r3_b10_left
#print axioms right_b4_5_center
#print axioms right_b4_17
#print axioms r49
#print axioms odd_d_case
#print axioms odd_power_not_minus_one
#print axioms pell_trace_identity
#print axioms pell_r_minus_one
#print axioms T_mod3
#print axioms nonzero_triple4
#print axioms T_mod4
#print axioms right_product_mod8
#print axioms minus_one_from_odd_exponent

end RightExternalFive
