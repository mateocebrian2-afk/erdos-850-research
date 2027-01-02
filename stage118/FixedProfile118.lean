import JointProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

/-- The same finite factors and the same unbounded prime sets work
simultaneously for all moduli and all lower bounds on their valuations. -/
theorem fixedProfile118 {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ S : Fin 3 → Finset ℕ, ∃ c d : Fin 3 → ℕ,
      apartProfile118 S d ∧ jointProfile118 f S c d := by
  obtain ⟨S,c,d,h⟩ := jointSelectProfile118 hv hP hf H
  exact ⟨S,c,d,apartSelectProfile118 hP h,h⟩

theorem returnProfile118 {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (h : jointProfile118 f S c d) (M : ℕ) (hm : 0<M) (hd : pool114 u v∣M) :
    rooted116 u v f M := by
  obtain ⟨z,_,hl,hr⟩ := h.2 M 1 hm hd
  refine ⟨z,hl,?_⟩
  intro i
  obtain ⟨_,_,_,_,_,_,hs,_⟩ := hr i
  exact hs _ (h.1 i).2.2.2.1

theorem exteriorProfile118 {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (hP : 0<pool114 u v) (h : jointProfile118 f S c d)
    (M k : ℕ) (hm : 0<M) :
    ∃ z : ℕ, ∃ n : Fin 3 → ℕ, ∀ i : Fin 3,
      0<n i ∧ (n i).primeFactors=S i ∧ (∀ p ∈ S i, p^k∣n i) ∧
      c i*d i*n i ≡ poly112 z u v i.val [MOD M] := by
  obtain ⟨z,n,_,hr⟩ := h.2 _ k (Nat.mul_pos hP hm) (dvd_mul_right _ _)
  refine ⟨z,n,?_⟩
  intro i
  obtain ⟨_,hn,hs,hk,_,he,_⟩ := hr i
  exact ⟨hn,hs,hk,he.of_dvd (dvd_mul_left _ _)⟩

end Stage118
