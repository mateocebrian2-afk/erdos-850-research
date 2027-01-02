import FixedProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem powerProfile118 {p M i j : ℕ} (hp : p.Prime) (hm : 0<M)
    (hi : M ≤ i) (hj : M ≤ j) (he : i ≡ j [MOD M.totient]) :
    p^i ≡ p^j [MOD M] := by
  let d := M.factorization p
  let m := outside116 M p
  have hd : p^d∣M := Nat.ordProj_dvd M p
  have hd' : d ≤ M := ((Nat.lt_two_pow_self (n:=d)).le.trans
    (Nat.pow_le_pow_left hp.two_le d)).trans (Nat.le_of_dvd hm hd)
  have hc : p.Coprime m := Nat.coprime_ordCompl hp hm.ne'
  have r (x y : ℕ) (hx : M ≤ x) (hxy : x ≤ y) (h : x ≡ y [MOD M.totient]) :
      p^x ≡ p^y [MOD M] := by
    obtain ⟨k,hk⟩ := (Nat.totient_dvd_of_dvd (show m∣M from Nat.ordCompl_dvd M p)).trans
      ((Nat.modEq_iff_dvd' hxy).mp h)
    have h1 := (Nat.ModEq.pow_totient hc).pow k
    rw [←pow_mul,←hk,one_pow] at h1
    have h2 := h1.mul_left' (p^d)
    unfold m outside116 at h2
    rw [Nat.mul_div_cancel' hd,mul_one] at h2
    have h3 := h2.mul_left (p^(x-d))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (hd'.trans hx),
      ←pow_add,Nat.add_sub_of_le hxy] at h3
    exact h3.symm
  rcases le_total i j with hij|hji
  · exact r _ _ hi hij he
  exact (r _ _ hj hji he.symm).symm

def evalProfile118 (S : Finset ℕ) (M : ℕ) (e : ℕ → ℕ) :=
  ∏ p ∈ S, p^(e p + M*M.totient)

theorem productProfile118 {S : Finset ℕ} {n M : ℕ} {e : ℕ → ℕ}
    (hm : 0<M) (hn : 0<n) (hs : n.primeFactors=S) (hd : ∀ p ∈ S, p^M∣n)
    (he : ∀ p ∈ S, n.factorization p ≡ e p [MOD M.totient]) :
    evalProfile118 S M e ≡ n [MOD M] := by
  have h (s : Finset ℕ) (hsub : s⊆S) :
      evalProfile118 s M e ≡ ∏ p ∈ s, p^(n.factorization p) [MOD M] := by
    unfold evalProfile118
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty];exact Nat.ModEq.rfl
    | @insert p s hps ih =>
      have hp := hsub (Finset.mem_insert_self p s)
      have hpp := Nat.prime_of_mem_primeFactors (show p∈n.primeFactors by rwa [hs])
      have hh := (Nat.le_mul_of_pos_right M (Nat.totient_pos.mpr hm)).trans
        (Nat.le_add_left (M*M.totient) (e p))
      have ht : e p + M*M.totient ≡ e p [MOD M.totient] := by
        simpa only [add_zero] using ((dvd_mul_left M.totient M).modEq_zero_nat.add_left (e p))
      rw [Finset.prod_insert hps,Finset.prod_insert hps]
      exact (powerProfile118 hpp hm hh ((hpp.pow_dvd_iff_le_factorization hn.ne').mp (hd p hp))
        (ht.trans (he p hp).symm)).mul (ih fun q hq => hsub (Finset.mem_insert_of_mem hq))
  have hh := h S (Finset.Subset.refl _)
  have hn' := Nat.factorization_prod_pow_eq_self hn.ne'
  unfold Finsupp.prod at hn'
  rw [Nat.support_factorization,hs] at hn'
  rwa [hn'] at hh

end Stage118
