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
  calc
    G*R^(i+j+k+l) = G*R^i*R^j*R^k*R^l := by
      rw [pow_add,pow_add,pow_add]
      ring
    _ ≤ G*A^i*B^j*D^k*E^l := by gcongr
    _ ≤ gap := hgap

#print axioms medium_cutoff
#print axioms wide_cutoff
#print axioms medium_loss_interval
#print axioms wide_loss_interval
#print axioms common_multiplicity_budget
end WideCrossed850
