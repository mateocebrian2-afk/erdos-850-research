import PrimeRank117
import MainRank117
import CountRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- Distinct exterior primes congruent to 1 modulo the common period
provide independent character coordinates before imposing the row tests. -/
theorem jointRank117 {s ℓ : ℕ} {J : Type*} [Fintype J] {p : J → ℕ}
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hd : ∀ i, ℓ∣p i-1) (hs : ∀ i, ¬p i∣s) :
    ∃ χ : ℕ → J → ZMod ℓ, charRank117 s (∏ i, p i) χ ∧
      (∀ i a b, a ≡ b [MOD p i] → χ a i=χ b i) ∧
      ∀ a : J → ZMod ℓ, ∃ n : ℕ, n.Coprime (∏ i, p i) ∧ χ n=a := by
  have H (i : J) := primeRank117 (hp i) (hd i) (hs i)
  choose f hf hg using H
  refine ⟨fun n i => f i n,⟨?_,?_,?_⟩,fun i a b => (hf i).2.2 a b,?_⟩
  · exact funext (fun i => (hf i).1)
  · intro a b ha hb
    exact funext (fun i => (hf i).2.1 a b ha hb)
  · intro a b he
    exact funext (fun i => (hf i).2.2 a b (he.of_dvd (Finset.dvd_prod_of_mem p
      (Finset.mem_univ _))))
  intro a
  choose b hc hb using fun i => hg i (a i)
  obtain ⟨n,hn⟩ := crtRank117 hp hi b Finset.univ
  refine ⟨n,Nat.coprime_prod_right_iff.mpr ?_,?_⟩
  · intro i h
    exact (hn i h).gcd_eq.trans (hc i).gcd_eq_one
  exact funext (fun i => ((hf i).2.2 _ _ (hn i (Finset.mem_univ _))).trans (hb i))

end Stage117

