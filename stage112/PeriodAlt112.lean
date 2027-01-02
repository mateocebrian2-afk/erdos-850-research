import DualAlt112

/-! A finite representative for a numerator supported on a prescribed
integer. The original numerator need not have bounded height. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem periodAlt112 {D M n : ℕ} (hD : 0<D) (hM : 0<M) (hn : 0<n)
    (hc : n.Coprime M) (hs : ∀ p : ℕ, p.Prime → p∣n → p∣D) :
    ∃ t : ℕ, 0<t ∧ t∣D^M.totient ∧ t ≡ n [MOD M] := by
  let e (p : ℕ) := n.factorization p % M.totient
  have ht := Nat.totient_pos.mpr hM
  have aux (s : Finset ℕ) (h : s⊆n.primeFactors) :
      (∏ p ∈ s, p^e p)∣(∏ p ∈ s, p)^M.totient ∧
      (∏ p ∈ s, p^e p) ≡ (∏ p ∈ s, p^(n.factorization p)) [MOD M] := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert p s hps ih =>
      have hpn := Nat.dvd_of_mem_primeFactors (h (Finset.mem_insert_self p s))
      have hc' := Nat.Coprime.of_dvd_left hpn hc
      have hpow : p^e p ≡ p^(n.factorization p) [MOD M] := by
        have h1 := (Nat.ModEq.pow_totient hc').pow (n.factorization p / M.totient)
        have h2 := h1.mul_left (p^e p)
        rw [one_pow,mul_one,←pow_mul,←pow_add] at h2
        unfold e at h2
        rw [Nat.mod_add_div] at h2
        exact h2.symm
      obtain ⟨hd,hc''⟩ := ih (fun x hx => h (Finset.mem_insert_of_mem hx))
      rw [Finset.prod_insert hps,Finset.prod_insert hps,Finset.prod_insert hps,mul_pow]
      exact ⟨Nat.mul_dvd_mul (pow_dvd_pow p (Nat.mod_lt _ ht).le) hd,hpow.mul hc''⟩
  have hrad : (∏ p ∈ n.primeFactors, p)∣D := by
    refine dvd_trans (Finset.prod_dvd_prod_of_subset n.primeFactors D.primeFactors id ?_)
      (Nat.prod_primeFactors_dvd D)
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hp',hs p hp' (Nat.dvd_of_mem_primeFactors hp),hD.ne'⟩
  obtain ⟨hd,he⟩ := aux n.primeFactors (by exact fun _ h => h)
  have he' := Nat.factorization_prod_pow_eq_self hn.ne'
  unfold Finsupp.prod at he'
  rw [Nat.support_factorization] at he'
  rw [he'] at he
  have hdiv := hd.trans (pow_dvd_pow_of_dvd hrad M.totient)
  exact ⟨_,Nat.pos_of_dvd_of_pos hdiv (by positivity),hdiv,he⟩

end Stage112
