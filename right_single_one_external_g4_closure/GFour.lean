import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightGFour

-- A prime factor of order 4 is supported in the third factor;
-- the remaining base pair is constrained by residue and nonsquareness.
theorem grouped_three_plus : ∀ S : Fin 8, ∀ a b : Fin 2,
    (S.val=3 ∨ S.val=7) →
    (3^a.val*S.val^b.val)%8=1 →
    (a.val=1 ∨ b.val=1) →
    S.val=3 ∧ a.val=1 ∧ b.val=1 := by decide

theorem grouped_three_minus : ∀ S : Fin 8, ∀ a b : Fin 2,
    (S.val=3 ∨ S.val=7) →
    (3^a.val*S.val^b.val)%8=7 →
    S.val=7 ∧ a.val=0 ∧ b.val=1 := by decide

theorem grouped_three_plus_w2 : ∀ P : Fin 8, ∀ a b : Fin 2,
    (P.val=3 ∨ P.val=7) →
    (P.val^a.val*3^b.val)%8=5 →
    P.val=7 ∧ a.val=1 ∧ b.val=1 := by decide

theorem five_seven_minus : ∀ a b : Fin 2,
    (5^a.val*7^b.val)%8=7 → a.val=0 ∧ b.val=1 := by decide

theorem three_seven_w2_minus : ∀ a b : Fin 2,
    (3^a.val*7^b.val)%8=3 → a.val=1 ∧ b.val=0 := by decide

theorem center_three_companion : ∀ T : Fin 8, ∀ i j k l : Fin 2,
    (T.val=1 ∨ T.val=5) →
    (3^i.val*T.val^j.val)%8=7 →
    (3^k.val*T.val^l.val)%8=1 →
    T.val=5 ∧ i.val=1 ∧ j.val=1 ∧ k.val=0 ∧ l.val=0 := by decide

theorem center_s_odd : ∀ S T : Fin 8, ∀ i j k l : Fin 2,
    (S.val=3 ∨ S.val=7) → (T.val=1 ∨ T.val=5) →
    (S.val^i.val*T.val^j.val)%8=7 →
    (S.val^k.val*T.val^l.val)%8=1 →
    i.val=1 ∧ k.val=0 := by decide

theorem third_factor_even_five : ∀ Q : Fin 8, ∀ a b : Fin 2,
    (Q.val=1 ∨ Q.val=5) → b.val=0 →
    (Q.val^a.val*5^b.val)%8=1 →
    (a.val=1 ∨ b.val=1) → Q.val=1 ∧ a.val=1 := by decide

theorem third_factor_two_fives : ∀ a b : Fin 2,
    b.val=0 → (5^a.val*5^b.val)%8=1 → a.val=0 := by decide

theorem left_three_one_impossible : ∀ a b : Fin 2,
    (3^a.val*1^b.val)%8≠7 := by decide

theorem left_five_one_impossible : ∀ a b : Fin 2,
    (5^a.val*1^b.val)%8≠7 := by decide

theorem split_minus_center : ∀ P : Fin 8, ∀ a b : Fin 2,
    (P.val=1 ∨ P.val=7) →
    (3^b.val*P.val^a.val)%8=7 →
    P.val=7 ∧ a.val=1 ∧ b.val=0 := by decide

theorem split_plus_center : ∀ Q : Fin 8, ∀ a b : Fin 2,
    (Q.val=1 ∨ Q.val=3) →
    (5^b.val*Q.val^a.val)%8=1 →
    (a.val=1 ∨ b.val=1) →
    Q.val=1 ∧ a.val=1 ∧ b.val=0 := by
  intro Q a b
  fin_cases Q <;> fin_cases a <;> fin_cases b <;> decide

theorem powers_three_five_not_seven : ∀ a b : Fin 2,
    (3^a.val*5^b.val)%8=1 → a.val=0 ∧ b.val=0 := by decide

-- w=2, g=4: a=4η+1, the equations mod 9 imply u even.
theorem w2_u_even : ∀ A H U : Fin 3,
    (3+6*A.val)%9=6 →
    (3+6*H.val)%9=0 →
    A.val=(4*H.val+U.val)%3 → U.val=1 := by decide

-- w=1, g=4: same conclusion from the plus factor mod 9.
theorem w1_u_even : ∀ a eta U : Fin 3,
    a.val=(4*eta.val+1)%3 →
    (6+6*((a.val*U.val)%3))%9=6 →
    (3+3*((eta.val*U.val)%3))%9=0 →
    (U.val=1 ∨ U.val=2) → U.val=1 := by decide

theorem even_power_2_mod3 : ∀ u : Fin 2, (2^u.val)%3=1 → u.val=0 := by decide

theorem exceptional_power_residues :
    (3^5+1:ℕ)/4=61 ∧ (2*61-1:ℕ)=121 ∧
    (3^17+1:ℕ)/4%5=1 ∧ (3^3-1:ℕ)/2=13 ∧
    (3^5-1:ℕ)/2=121 ∧ (5^5-1:ℕ)/4=11*71 := by decide

theorem third_factor_w1_w2 :
    (2^2+1:ℕ)=5 ∧ (2^4+1:ℕ)=17 ∧ 17%8=1 := by decide

theorem v8_three_five :
    (2^8-1:ℕ)=3*5*17 ∧ (2^4-1:ℕ)=3*5 := by decide

theorem cubic_dominates (r : ℤ) (hr:1<r) :
    (r-1)*(2*r-1)<2*r^3-1 := by
  have hrp : 0<r := by omega
  have hrm : 0<r-1 := by omega
  have hp : 0<2*r^2*(r-1) := by positivity
  nlinarith only [hp,hr]

theorem quartic_base_dominates (r : ℤ) (hr:1<r) :
    (r-1)*(2*r-1)<4*r^3+1 := by
  have h := cubic_dominates r hr
  have hp : 0<r^3 := by positivity
  nlinarith only [h,hp]

theorem square_factor_dominates (r : ℤ) (hr:1<r) :
    (r-1)*(2*r-1)<4*r^2+1 := by
  have h : 0<r^2 := by positivity
  nlinarith only [h,hr]

theorem eta_one_minus (A W : ℤ) (hA:1≤A) (hW:1<W) :
    A^2*(W+1)<(A^2+1)*(W^2+1)-1 := by
  have hWp : 0<W := by omega
  have hWm : 0<W-1 := by omega
  have hp : 0<W*(W-1) := by positivity
  have hm := mul_nonneg (show 0≤A^2 by positivity) (le_of_lt hp)
  have hpos : 0<W^2 := by positivity
  nlinarith only [hm,hpos]

theorem eta_one_plus (B W : ℤ) (hB:2≤B) (hW:2≤W) :
    B^2*(W+1)<(B^2-1)*(W^2+1)+1 := by
  have hB2 : 4≤B^2 := by nlinarith [mul_nonneg (show 0≤B-2 by omega) (show 0≤B+2 by omega)]
  have hp : 0≤(B^2-1)*(W-2) := mul_nonneg (by omega) (by omega)
  have hb : 0<(B^2-1)*W-B^2 := by nlinarith only [hp,hB2]
  have hm := mul_pos (show 0<W by omega) hb
  nlinarith only [hm]

theorem two_power_odd_power (M : Type*) [Monoid M] (x : M) (w k : ℕ)
    (h2:x^(2^w)=1) (hk:x^(2*k+1)=1) : x=1 := by
  induction w with
  | zero => simpa using h2
  | succ w ih =>
    let y := x^(2^w)
    have hy2 : y^2=1 := by
      dsimp[y]
      rw[←pow_mul,←pow_succ]
      exact h2
    have hyodd : y^(2*k+1)=1 := by
      dsimp[y]
      rw[←pow_mul,Nat.mul_comm (2^w) (2*k+1),pow_mul,hk,one_pow]
    have hyone : y=1 := by
      rw[pow_succ,pow_mul,hy2,one_pow,one_mul] at hyodd
      exact hyodd
    exact ih hyone

#print axioms grouped_three_plus
#print axioms grouped_three_minus
#print axioms grouped_three_plus_w2
#print axioms five_seven_minus
#print axioms three_seven_w2_minus
#print axioms center_three_companion
#print axioms center_s_odd
#print axioms third_factor_even_five
#print axioms third_factor_two_fives
#print axioms left_three_one_impossible
#print axioms left_five_one_impossible
#print axioms split_minus_center
#print axioms split_plus_center
#print axioms powers_three_five_not_seven
#print axioms w2_u_even
#print axioms w1_u_even
#print axioms even_power_2_mod3
#print axioms exceptional_power_residues
#print axioms third_factor_w1_w2
#print axioms v8_three_five
#print axioms cubic_dominates
#print axioms quartic_base_dominates
#print axioms square_factor_dominates
#print axioms eta_one_minus
#print axioms eta_one_plus
#print axioms two_power_odd_power

end RightGFour
