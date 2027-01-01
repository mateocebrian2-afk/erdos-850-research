import Blocks85
import Matrix85
import Gap85

namespace Stage85
open Matrix Finset Real Cubic850 Stage84
set_option maxHeartbeats 1600000

/-- The diagonal blocks must interpolate modulo p. The block number
    runs opposite to the index l of the exponential. -/
structure Layers85 {n : ℕ} (p : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) where
  R : ℕ
  H : ℕ
  u : Fin n → ℕ
  v : Fin n → ℕ
  A : Matrix (Fin n) (Fin n) ℤ
  top : ∀ i, u i ≤ R
  lo : ∀ j, H*u j ≤ v j
  hi : ∀ j, v j < H*(u j+1)
  shape : ∀ i j, C i j = (p:ℤ)^((R-u i)*v j) * A i j
  diag : ∀ k ∈ univ.image u, ((A.map (fun x => (x:ZMod p))).toSquareBlock u k).det ≠ 0

/-- The formal part of the last contradiction. -/
theorem incompatible85 {n J p : ℕ} (hp : p.Prime) (F : Interpolation85 n J)
    (G : Layers85 p F.C) : False :=
  blocks85 hp G.R G.H G.u G.v G.top G.lo G.hi F.C G.A G.shape G.diag (singular85 F)

/-- The remaining paper-to-Lean interface. TWO85.md and THREE85.md
    construct these data. This proposition is an explicit hypothesis. -/
def Construction85 : Prop :=
  ∀ {p d M E T : ℕ}, Narrow85 p d M E T →
    ∃ (n J : ℕ) (F : Interpolation85 n J), Nonempty (Layers85 p F.C)

theorem inverseOfConstruction85 (build : Construction85) {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0<b)
    (hd : 0<d) (hr : 0<r) (ht : 0<t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3) :
    a≤c := by
  by_contra! hca
  obtain ⟨_,_,F,⟨G⟩⟩ := build (positive85 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy hca)
  exact incompatible85 hp F G

/-- A separate conclusion using the older published-theorem premise
    alone, now without a lower bound assumption on p. -/
theorem inverseOfMatveev85 (hm : Stage78.MatveevQThree78)
    {p q a b c d t r : ℕ} (h : (p,q,a,b,c,d,t,3,r) ∈ Family850) :
    a≤c := by
  by_contra! hca
  exact noScoped84 h (small85 h hca) hca (Or.inr hm)

/-- The archived height hypotheses alone restrict the cubic system
    to the strict lower orientation. -/
theorem lowOfHeights85 (inp : HeightsInputs850)
    {p q a b c d t r : ℕ} (h : (p,q,a,b,c,d,t,3,r) ∈ Family850) :
    d<b ∧ a<c := by
  have hs : a ≤ c ∨ 970000000000000 < p :=
    (le_or_gt a c).imp_right (small85 h)
  have hdb := (heights84 h inp hs).1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,himp,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  exact ⟨hdb,himp hdb⟩

end Stage85
#print axioms Stage85.incompatible85
#print axioms Stage85.inverseOfConstruction85
#print axioms Stage85.inverseOfMatveev85
#print axioms Stage85.lowOfHeights85
