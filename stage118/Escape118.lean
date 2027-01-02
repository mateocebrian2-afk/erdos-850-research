import Finiteness118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- Local solubility for every shift k and every common exponent step L. -/
def allShifts118 (u : ℕ) (S : primes118) (a : values118) (E : ℕ → exps118) :=
  ∀ L : ℕ, 0<L → ∀ k M : ℕ, 0<M →
    ∃ y : exps118, eq118 u M (term118 S a (shift118 (E L) y L k))

def failsHasse118 (u : ℕ) (S : primes118) (a : values118) (E : ℕ → exps118)
    (L k : ℕ) :=
  (∀ M : ℕ, 0<M → ∃ y : exps118, eq118 u M (term118 S a (shift118 (E L) y L k))) ∧
  ∀ y : exps118, ¬eq118 u 0 (term118 S a (shift118 (E L) y L k))

theorem escape118 {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ (S : primes118) (c d : values118) (E : ℕ → exps118),
      (∀ i : Fin 3, frameProfile118 u v i.val (f i).val (S i) (c i) (d i)) ∧
      apartProfile118 S d ∧ disjoint118 S ∧ (∀ i p, compatibleProfile118 (fun L => E L i p)) ∧
      let a := fun i => c i*d i
      allShifts118 u S a E ∧
      (finiteTerms118 u S a → ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ L : ℕ, 0<L →
        failsHasse118 u S a E L k) := by
  obtain ⟨S,c,d,X,E,hs,h,he⟩ := (globalProfile118 hv hP hf).mp H
  have ha (i : Fin 3) : 0<c i*d i := Nat.mul_pos (h.1 i).1 (h.1 i).2.2.1.1
  have hd : disjoint118 S := by
    refine ⟨fun i => ⟨⟨_,(h.1 i).2.2.2.1⟩,fun p hp => ((h.1 i).2.2.2.2 p hp).1⟩,?_⟩
    exact fun i j p hi hj => hs i j p ((h.1 i).2.2.2.2 p hi).1 (Or.inl hi) (Or.inl hj)
  have hall : allShifts118 u S (fun i => c i*d i) E :=
    fun _ hL k M hM => shiftLocal118 hP he hL k M hM
  refine ⟨S,c,d,E,h.1,hs,hd,he.2.1,hall,?_⟩
  intro hfin
  obtain ⟨K,hK⟩ := noExact118 hd ha hfin
  exact ⟨K,fun k hk L hl => ⟨hall L hl k,hK k hk L hl (E L)⟩⟩

end Stage118
