import Dichotomy118
import MainProfile118
import Irrational118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- The same exponents determine the curve, the irrationality constraints
and all shifted congruences. Finiteness is needed only for the last implication. -/
def alternative118 {u v : ℕ} (f : triple116 u v) :=
  ∃ (S : primes118) (c d : values118) (E : ℕ → exps118) (z : ℕ),
    seedProfile118 f S c d E z ∧
    (∀ p k : ℕ, p.Prime → curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k))) ∧
    (∀ i j : Fin 3, j.val≠1 → i≠j → ∀ p ∈ S j,
      ∃ r ∈ S i, irrational118 p (fun L => E L i r)) ∧
    let a := fun i => c i*d i
    family118 u v S a ∧ allShifts118 u S a E ∧
      (finiteTerms118 u S a → ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ L : ℕ, 0<L →
        failsHasse118 u S a E L k)

theorem survivor118 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hf : anchors116 u v f) :
    survives118 f ↔ alternative118 f := by
  have hp := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  constructor
  · intro H
    obtain ⟨S,c,d,X,E,hs,h,he⟩ := (globalProfile118 hv hp hf).mp H
    obtain ⟨z,hz⟩ := seedSelectProfile118 hu hv hp h he
    have ha (i : Fin 3) : 0<c i*d i := Nat.mul_pos (h.1 i).1 (h.1 i).2.2.1.1
    have hd : disjoint118 S := by
      refine ⟨fun i => ⟨⟨_,(h.1 i).2.2.2.1⟩,fun p h' => ((h.1 i).2.2.2.2 p h').1⟩,?_⟩
      exact fun i j p hi hj => hs i j p ((h.1 i).2.2.2.2 p hi).1 (Or.inl hi) (Or.inl hj)
    have hall : allShifts118 u S (fun i => c i*d i) E :=
      fun _ hL k M hM => shiftLocal118 hp he hL k M hM
    refine ⟨S,c,d,E,z,hz,fun p k hp' =>
      forwardProfile118 (imageProfile118 hp he _ (pow_pos hp'.pos k)),?_,
      ⟨hd,f,c,d,hf,hs,rfl,h.1⟩,hall,?_⟩
    · exact fun i j hj hij p hpj => irrationalRow118 hv hc hne hp he hs
        ((hd.1 j).2 p hpj) hpj hj hij
    intro ht
    obtain ⟨K,hK⟩ := noExact118 hd ha ht
    exact ⟨K,fun k hk L hl => ⟨hall L hl k,hK k hk L hl (E L)⟩⟩
  rintro ⟨S,c,d,E,z,hz,he,_⟩
  exact (mainProfile118 hu hv hp hf).mpr ⟨S,c,d,E,z,hz,he⟩

theorem main118 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∃ W, obstruction118 u v W) ↔
      ¬∃ f : triple116 u v, anchors116 u v f ∧ alternative118 f := by
  rw [←common118 hu hv hc hne]
  exact ⟨fun H ⟨f,hf,ha⟩ => H f hf ((survivor118 hu hv hc hne hf).mpr ha),
    fun H f hf hs => H ⟨f,hf,(survivor118 hu hv hc hne hf).mp hs⟩⟩

end Stage118
