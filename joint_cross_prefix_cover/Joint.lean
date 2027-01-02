import Mathlib.Tactic
namespace JointPrefix850

theorem fourth_rise_block (e f : ℕ) (hf : 1 ≤ f) :
    e - f - 2 ≤ 4 * ((e - f + 1) / 4) ∧
    4 * ((e - f + 1) / 4) ≤ e := by omega

theorem seventh_rise_block (e f : ℕ) (hf : 1 ≤ f) :
    e - f - 5 ≤ 7 * ((e - f + 1) / 7) ∧
    7 * ((e - f + 1) / 7) ≤ e := by omega

theorem opposite_fourth_exclusion (e f : ℕ) :
    ¬ (0 < (e-f+1)/4 ∧ 0 < (f-e+1)/4) := by omega

theorem opposite_seventh_fourth_exclusion (e f : ℕ) :
    ¬ (0 < (e-f+1)/7 ∧ 0 < (f-e+1)/4) := by omega

theorem same_position_gap {p N M i : ℤ} (hN : p ∣ N+i) (hM : p ∣ M+i) :
    p ∣ N-M := by
  convert dvd_sub hN hM using 1 <;> ring

theorem spectral_upper_margins {T A B : ℝ} (hT : 100000 ≤ T)
    (hA : (91034/100000 : ℝ)*T-620 ≤ A)
    (hB : (83358/100000 : ℝ)*T-869 ≤ B) :
    (113/125 : ℝ)*T < A ∧ (103/125 : ℝ)*T < B := by constructor <;> linarith

theorem spectral_lower_fourth {T U d H : ℝ} (hT : 100000 ≤ T) (hd : d ≤ T)
    (hH : (91034/100000 : ℝ)*U+(62603/10000 : ℝ)*(U-d)-620 ≤ H) :
    ((7/8 : ℝ)*T ≤ U → (7/1000 : ℝ)*T < H) ∧
    ((22/25 : ℝ)*T ≤ U → (43/1000 : ℝ)*T < H) ∧
    ((9/10 : ℝ)*T ≤ U → (187/1000 : ℝ)*T < H) ∧
    ((19/20 : ℝ)*T ≤ U → (545/1000 : ℝ)*T < H) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> linarith

theorem spectral_lower_seventh {T U d H : ℝ} (hT : 100000 ≤ T) (hd : d ≤ T)
    (hH : (83358/100000 : ℝ)*U+(86087/10000 : ℝ)*(U-d)-869 ≤ H) :
    ((99/100 : ℝ)*T ≤ U → (73/100 : ℝ)*T < H) ∧
    ((249/250 : ℝ)*T ≤ U → (7/9 : ℝ)*T < H) := by
  constructor <;> intro h <;> linarith

def pairCost (a b g h t : ℚ) : ℚ :=
  max (max (2*a/g) (1/g) + max (2*b/h) (t/h))
    (max (1-(g-1)*a/g) (max (t-(h-1)*b/h) (1+t-a-b)))

theorem separated_cost :
    max (2*(113/125:ℚ)/4) (max (1-3*(113/125:ℚ)/4)
      (max (7/8:ℚ) (1+7/8-113/125))) = 971/1000 := by norm_num

theorem all_pair_costs :
    pairCost (113/125) (7/1000) 4 4 (22/25) = 969/1000 ∧
    pairCost (113/125) (43/1000) 4 4 (9/10) = 953/1000 ∧
    pairCost (113/125) (187/1000) 4 4 (19/20) = 859/1000 ∧
    pairCost (103/125) (545/1000) 7 4 (99/100) = 621/1000 ∧
    pairCost (103/125) (73/100) 7 7 (249/250) = 111/250 ∧
    pairCost (7/9) (7/9) 7 7 1 = 4/9 := by norm_num [pairCost]

#print axioms fourth_rise_block
#print axioms seventh_rise_block
#print axioms opposite_fourth_exclusion
#print axioms opposite_seventh_fourth_exclusion
#print axioms same_position_gap
#print axioms spectral_upper_margins
#print axioms spectral_lower_fourth
#print axioms spectral_lower_seventh
#print axioms separated_cost
#print axioms all_pair_costs
end JointPrefix850
