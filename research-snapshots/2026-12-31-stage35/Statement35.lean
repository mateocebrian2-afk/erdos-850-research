import Final35
namespace Cubic850.N35
/-- Expanded statement of the exclusion, without the Baja23 wrapper. -/
theorem no_descending15 {p q a b c d t : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hq11 : 11 ≤ q) (ha : 3 ≤ a) (hc : 3 ≤ c)
    (hb6 : 6 ∣ b) (hb : 0 < b) (hd : 5 ≤ d) (hdb : d < b) (ht : 30 < t)
    (left : 2^a*p^b+1=3*q)
    (right : 2^c*p^d+1=3^t*q^15) : False := by
  apply exclusion15
  exact ⟨hp,hq,hp5,hq11,ha,hc,hb6,hb,hd,hdb,by decide,by decide,by omega,left,right⟩
end Cubic850.N35
#print axioms Cubic850.N35.no_descending15
