import LocalProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

/-- The survivor problem is equivalent to finding coherent exponent
residues for disjoint supports. A single finite seed enforces the lower
residue conditions. At all prime powers only two polynomial tests remain. -/
theorem mainProfile118 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f) :
    (∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) ↔
      ∃ (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ) (z : ℕ),
      seedProfile118 f S c d E z ∧ ∀ p k : ℕ, p.Prime →
        curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)) := by
  constructor
  · intro H
    obtain ⟨S,c,d,X,E,_,h,he⟩ := (globalProfile118 hv hP hf).mp H
    obtain ⟨z,hz⟩ := seedSelectProfile118 hu hv hP h he
    exact ⟨S,c,d,E,z,hz,fun p k hp =>
      forwardProfile118 (imageProfile118 hP he _ (pow_pos hp.pos k))⟩
  rintro ⟨S,c,d,E,z,hz,he⟩ M hm hd
  exact sufficientProfile118 hu hv hP hm hd hz (localCurveProfile118 hz he _
    (Nat.mul_pos (Nat.mul_pos (by decide) hu) (Nat.mul_pos hv hm)))

theorem obstructionProfile118 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f) :
    (∃ M : ℕ, 0<M ∧ pool114 u v∣M ∧ ¬rooted116 u v f M) ↔
      ∀ (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ) (z : ℕ),
      seedProfile118 f S c d E z → ∃ p k : ℕ, p.Prime ∧
        ¬curveProfile118 u v (p^k) (valueProfile118 S c d E (p^k)) := by
  classical
  have hh := not_congr (mainProfile118 hu hv hP hf)
  push Not at hh
  exact hh

end Stage118
