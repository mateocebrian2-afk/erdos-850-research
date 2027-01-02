import Mathlib.Tactic
namespace WideCrossed850

theorem medium_cutoff :
    (8:ℕ)^86 > 3^20*8*10^17*172^4*3^86 := by norm_num

theorem wide_cutoff :
    (8:ℕ)^109 > 3^40*8*10^17*218^4*3^109 := by norm_num

theorem medium_loss_interval :
    (2:ℕ)^31 ≤ 3^20 ∧ 3^20 < 2^33 ∧ 2^31 < 3^22 := by norm_num

theorem wide_loss_interval :
    (2:ℕ)^63 ≤ 3^40 ∧ 3^40 < 2^65 ∧ 2^63 < 3^42 := by norm_num

-- Preserve the actual common multiplicities, rather than only the radical.
theorem common_multiplicity_budget (G R A B D E gap : ℝ)
    (i j k l : ℕ) (hG : 0≤G) (hR : 0≤R)
    (hA : R≤A) (hB : R≤B) (hD : R≤D) (hE : R≤E)
    (hgap : G*A^i*B^j*D^k*E^l≤gap) :
    G*R^(i+j+k+l)≤gap := by
  have hA0 : 0≤A := le_trans hR hA
  have hB0 : 0≤B := le_trans hR hB
  have hD0 : 0≤D := le_trans hR hD
  have hE0 : 0≤E := le_trans hR hE
  calc
    G*R^(i+j+k+l) = G*R^i*R^j*R^k*R^l := by
      rw [pow_add,pow_add,pow_add]
      ring
    _ ≤ G*A^i*B^j*D^k*E^l := by gcongr <;> positivity
    _ ≤ gap := hgap

-- Table of possible logarithmic mass ratios for exponent pairs 2..4.
theorem pattern_min (a b : ℕ) (ha : 2≤a) (ha' : a≤4)
    (hb : 2≤b) (hb' : b≤4) :
    2*(a*b-1)≤5*(a+b-2) := by
  interval_cases a <;> interval_cases b <;> decide

theorem nonfour_pattern (a b : ℕ) (ha : 2≤a) (ha' : a≤4)
    (hb : 2≤b) (hb' : b≤4) (hne : a≠4 ∨ b≠4) :
    5*(a*b-1)≤11*(a+b-2) := by
  interval_cases a <;> interval_cases b <;> omega

theorem pattern_gap_arithmetic : (2:ℚ)/5+5/11>5/6 := by norm_num

-- Integer cross-product separation in the forced fourth-power pattern.
theorem fourth_power_gap (A B D E gap : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (hE : 0≤E)
    (hED : E≤D) (hcross : 1≤A*E-B*D)
    (hgap : gap=A*B*D*E*((A*E)^3-(B*D)^3)) :
    A*B^4*D*E^4≤gap*B*E := by
  have hbe : B*E≤B*D := mul_le_mul_of_nonneg_left hED hB
  have hsq : (B*E)^2≤(B*D)^2 := by gcongr
  have hpos : 0≤(A*E)^2+(A*E)*(B*D) := by positivity
  have hs : (B*E)^2≤(A*E)^2+(A*E)*(B*D)+(B*D)^2 := by linarith
  have hc : (B*E)^2≤(A*E)^3-(B*D)^3 := by
    calc
      (B*E)^2 = 1*(B*E)^2 := by ring
      _ ≤ (A*E-B*D)*((A*E)^2+(A*E)*(B*D)+(B*D)^2) := by gcongr
      _ = (A*E)^3-(B*D)^3 := by ring
  calc
    A*B^4*D*E^4 = (A*B*D*E*B*E)*(B*E)^2 := by ring
    _ ≤ (A*B*D*E*B*E)*((A*E)^3-(B*D)^3) := by gcongr
    _ = gap*B*E := by rw [hgap]; ring

#print axioms pattern_min
#print axioms nonfour_pattern
#print axioms pattern_gap_arithmetic
#print axioms fourth_power_gap
#print axioms medium_cutoff
#print axioms wide_cutoff
#print axioms medium_loss_interval
#print axioms wide_loss_interval
#print axioms common_multiplicity_budget
end WideCrossed850
