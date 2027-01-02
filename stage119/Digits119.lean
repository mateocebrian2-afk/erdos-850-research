import Skolem118

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem gather119 {a b R : ℕ} (hs : Squarefree R)
    (h : ∀ q ∈ R.primeFactors, a ≡ b [MOD q]) : a ≡ b [MOD R] := by
  have H (S : Finset ℕ) (ht : S ⊆ R.primeFactors) : a ≡ b [MOD ∏ p ∈ S, p] := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq,Nat.mod_one]
    | @insert p S hp ih =>
      have hsub : S ⊆ R.primeFactors := Finset.Subset.trans (Finset.subset_insert p S) ht
      have hpr := ht (Finset.mem_insert_self p S)
      have hc : p.Coprime (∏ q ∈ S, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpr)
          (Nat.prime_of_mem_primeFactors (hsub hq))).mpr (fun he => hp (he ▸ hq))
      rw [Finset.prod_insert hp]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h p hpr,ih hsub⟩
  simpa only [Nat.prod_primeFactors_of_squarefree hs] using H R.primeFactors (by rfl)

theorem euler119 {s r a b : ℕ} (hr : r.Prime) (hs : s.Coprime r)
    (h : a ≡ b [MOD r-1]) : s^a ≡ s^b [MOD r] := by
  have H (i j : ℕ) (hl : i≤j) (he : i ≡ j [MOD r-1]) : s^i ≡ s^j [MOD r] := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hl).mp he
    have hh := ((Nat.ModEq.pow_totient hs).pow k).mul_left (s^i)
    rw [Nat.totient_prime hr,←pow_mul,←hk,←pow_add,Nat.add_sub_of_le hl,one_pow,mul_one] at hh
    exact hh.symm
  exact (le_total a b).elim (fun h' => H _ _ h' h) (fun h' => (H _ _ h' h.symm).symm)

theorem digit119 {D a b K R r : ℕ} {e : ℕ → ℕ} (he : compatibleProfile118 e)
    (hr : r.Prime) (hs : Squarefree R) (hd : R∣r-1) (hm : r-1∣K*R)
    (h : ∀ q ∈ R.primeFactors, D*e q+b ≡ a [MOD q]) :
    K*(D*e (r-1)+b) ≡ K*a [MOD r-1] := by
  apply Nat.ModEq.of_dvd hm
  apply Nat.ModEq.mul_left'
  apply gather119 hs
  intro q hq
  have hh := he.2 q (r-1) (Nat.prime_of_mem_primeFactors hq).pos
    (Nat.sub_pos_of_lt hr.one_lt) ((Nat.dvd_of_mem_primeFactors hq).trans hd)
  exact ((hh.mul_left D).add_right b).trans (h q hq)

end Stage119
