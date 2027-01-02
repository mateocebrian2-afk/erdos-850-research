import Common118
import Escape118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- The arithmetic conditions on an exponential family come from the three
bases of the fixed step. Both external inputs appear as hypotheses. -/
def family118 (u v : ℕ) (S : primes118) (a : values118) :=
  disjoint118 S ∧ ∃ (f : triple116 u v) (c d : values118),
    anchors116 u v f ∧ apartProfile118 S d ∧ a=(fun i => c i*d i) ∧
    ∀ i, frameProfile118 u v i.val (f i).val (S i) (c i) (d i)

def finiteness118 (u v : ℕ) :=
  ∀ S a, family118 u v S a → finiteTerms118 u S a

def exception118 (u v : ℕ) :=
  ∃ (S : primes118) (a : values118) (E : ℕ → exps118),
    family118 u v S a ∧ (∀ i p, compatibleProfile118 (fun L => E L i p)) ∧
    allShifts118 u S a E ∧
      ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ L : ℕ, 0<L → failsHasse118 u S a E L k

theorem dichotomy118 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hfin : finiteness118 u v) :
    (∃ W, obstruction118 u v W) ∨ exception118 u v := by
  classical
  by_cases h : ∀ f : triple116 u v, anchors116 u v f → ¬survives118 f
  · exact Or.inl ((common118 hu hv hc hne).mp h)
  push Not at h
  obtain ⟨f,hf,H⟩ := h
  have hp := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  obtain ⟨S,c,d,E,h1,h2,h3,h4,h5,h6⟩ := escape118 hv hp hf H
  have ha : family118 u v S (fun i => c i*d i) := ⟨h3,f,c,d,hf,h2,rfl,h1⟩
  exact Or.inr ⟨S,_,E,ha,h4,h5,h6 (hfin _ _ ha)⟩

/-- Only one suitable stride and shift beyond each lower bound is required. -/
def sparseHasse118 (u v : ℕ) :=
  ∀ S a, family118 u v S a → ∀ E : ℕ → exps118,
    (∀ i p, compatibleProfile118 (fun L => E L i p)) →
    ∀ K : ℕ, ∃ k L : ℕ, K≤k ∧ 0<L ∧ ¬failsHasse118 u S a E L k

theorem conditional118 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hfin : finiteness118 u v) (hhasse : sparseHasse118 u v) :
    ∃ W, obstruction118 u v W ∧
      (match113 u v ↔ boundedMatch117 u v
        ((pool114 u v)^(4*depth117 u v (pool114 u v*W)))) := by
  rcases dichotomy118 hu hv hc hne hfin with ⟨W,hW⟩|⟨S,a,E,ha,hE,_,K,hK⟩
  · exact ⟨W,hW,bounded118 hu hv hc hne hW⟩
  obtain ⟨k,L,hk,hL,h⟩ := hhasse S a ha E hE K
  exact (h (hK k hk L hL)).elim

end Stage118
