import Long86
import Short86
import BuildLine86

namespace Stage86
open Stage85 Real

/-- Both branches produce the two structures for the same integer matrix. -/
theorem construction86 : Construction85 := by
  intro p d M E T H
  by_cases hs : Short86 M E T ⌈log d⌉₊
  · obtain ⟨B⟩ := bases86 H hs
    exact buildLine86 H rfl B
  · exact long86 H hs

/-- A standalone exclusion of the narrow positive three-logarithm form. -/
theorem noNarrow86 {p d M E T : ℕ} (H : Narrow85 p d M E T) : False := by
  obtain ⟨_,_,F,⟨G⟩⟩ := construction86 H
  exact incompatible85 H.hp F G

/-- The inverse orientation of the cubic system is impossible.
    No hypothesis on the construction, linear forms, or prime sizes
    beyond the two displayed lower bounds remains. -/
theorem cubic86 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3) :
    a ≤ c :=
  inverseOfConstruction85 construction86 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy

end Stage86
#print axioms Stage86.construction86
#print axioms Stage86.noNarrow86
#print axioms Stage86.cubic86
