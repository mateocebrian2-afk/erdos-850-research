import Rad91

namespace Stage92
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

private def smallPrimes92 : Finset ℕ := (Finset.range 108).filter Nat.Prime

private theorem first28 :
    smallPrimes92.card = 28 ∧ 7573500^6 < ∏ p ∈ smallPrimes92, p := by
  decide +kernel

/-- Replacing missing primes up to 107 by at least as many larger
    primes can only increase the product. -/
private theorem primorial92 (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (hc : smallPrimes92.card ≤ s.card) :
    (∏ p ∈ smallPrimes92, p) ≤ ∏ p ∈ s, p := by
  have ha : (∏ p ∈ smallPrimes92 \ s, p) ≤ 107^(smallPrimes92 \ s).card := by
    apply Finset.prod_le_pow_card
    intro p hp
    have hu := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
    omega
  have hb : 107^(s \ smallPrimes92).card ≤ ∏ p ∈ s \ smallPrimes92, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    obtain ⟨hp',hn⟩ := Finset.mem_sdiff.mp hp
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs p hp'⟩)
  have he := Nat.pow_le_pow_right (by decide : 0 < 107) (Finset.card_sdiff_le_card_sdiff_iff.mpr hc)
  rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁:=smallPrimes92) (s₂:=s)),
    ← Finset.prod_sdiff (Finset.inter_subset_right (s₁:=smallPrimes92) (s₂:=s)),
    Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right]
  exact Nat.mul_le_mul_right _ (ha.trans (he.trans hb))

/-- The support of any positive K below the height cutoff contains at
    most 27 primes. This transfers to every N supported on those primes. -/
theorem count92 {N K : ℕ} (hK : 0 < K) (h : K < 7573500^6)
    (hd : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ K) :
    N.primeFactors.card ≤ 27 := by
  have hsub : N.primeFactors ⊆ K.primeFactors := by
    intro p hp
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp',hd p hp' hd',hK.ne'⟩
  apply (Finset.card_le_card hsub).trans
  by_contra! hn
  have hc : smallPrimes92.card ≤ K.primeFactors.card := by rw [first28.1]; omega
  have hu := primorial92 K.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) hc
  exact h.not_ge ((first28.2.le.trans hu).trans (Nat.le_of_dvd hK (Nat.prod_primeFactors_dvd K)))

end Stage92
#print axioms Stage92.count92
