import Exclude83

namespace Stage83
open Cubic850

/-- The shift 6 modulo 8 is impossible throughout Family850.
    When a ≤ c, the dyadic divisibility forces the shift to vanish modulo 8. -/
theorem noSixFull83 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) : (t-u)%8 ≠ 6 := by
  rcases lt_or_ge c a with hca | hac
  · exact noSix83 H hca
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
  obtain ⟨_,_,_,_,_,_,ha5,_,htwo,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  rw [min_eq_left hac] at htwo
  have h8 : 8 ∣ t-u := (Nat.pow_dvd_pow 2 (show 3 ≤ a-2 by omega)).trans htwo
  rw [Nat.mod_eq_zero_of_dvd h8]
  decide

end Stage83

#print axioms Stage83.noSixFull83
