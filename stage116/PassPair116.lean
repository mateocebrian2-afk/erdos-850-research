import GluePair116
import NeutralPair116

/-! Each of the two exterior primes separately passes at arbitrary depths.
The lower representative is independent of the exterior depth. -/
namespace Stage116
open Stage114

theorem passPair116 {p : ℕ} (hp : p=47 ∨ p=139) (h : ℕ) (hh : 0<h) :
    ∃ z : ℕ, ∀ d : ℕ, layer114 16777217 1 ((pool114 16777217 1)^h*p^d) z := by
  refine (singlePair116 hp).mp ?_ h hh
  intro n hn
  apply gluePair116 hp n hn
  exact fun hi hb hbig j => neutralPair116 hn hi hb hbig j

end Stage116
