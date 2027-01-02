import SelectProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem stableProfile118 {l : Ultrafilter ℕ} {a : ℕ → ℕ} {B : ℕ}
    (hB : 0<B) (ha : ∀ n : ℕ, supported114 B (a n)) :
    ∃ S : Finset ℕ, ∃ d : ℕ,
      (∀ p : ℕ, p ∈ S ↔ p ∈ B.primeFactors ∧ risesProfile118 l a p) ∧
      supported114 B d ∧ (∀ p ∈ S, ¬p∣d) ∧
      ∀ᶠ n in (l : Filter ℕ), ∀ p : ℕ, p ∉ S → (a n).factorization p=d.factorization p := by
  classical
  let S := B.primeFactors.filter (risesProfile118 l a)
  have he (p : ℕ) : p ∈ S ↔ p ∈ B.primeFactors ∧ risesProfile118 l a p := Finset.mem_filter
  obtain ⟨e,_,h⟩ := factProfile118 (l:=l) a B
  obtain ⟨m,hm⟩ := h.exists
  let f := (a m).factorization.filter (fun p => p ∉ S)
  have hs : ∀ p ∈ f.support, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (n:=a m) (Finset.mem_filter.mp hp).1
  let d := f.prod (· ^ ·)
  have hd : d.factorization = f := Nat.prod_pow_factorization_eq_self hs
  have hd0 : 0<d := (Nat.factorizationEquiv.invFun ⟨f,hs⟩).2
  have hdiv : d∣a m := by
    apply (Nat.factorization_le_iff_dvd hd0.ne' (ha m).1.ne').mp
    rw [hd]
    intro p
    unfold f
    rw [Finsupp.filter_apply]
    split <;> omega
  refine ⟨S,d,he,⟨hd0,fun p hp hpd => (ha m).2 p hp (hpd.trans hdiv)⟩,?_,?_⟩
  · intro p hp hpd
    have hpp := (Nat.mem_primeFactors.mp ((he p).mp hp).1).1
    have hh := (hpp.dvd_iff_one_le_factorization hd0.ne').mp hpd
    rw [hd] at hh
    unfold f at hh
    rw [Finsupp.filter_apply,if_neg (not_not.mpr hp)] at hh
    omega
  filter_upwards [h] with n hn
  intro p hp
  rw [hd]
  unfold f
  rw [Finsupp.filter_apply,if_pos hp]
  by_cases hb : p ∈ B.primeFactors
  · have hnot : ¬risesProfile118 l a p := fun hh => hp ((he p).mpr ⟨hb,hh⟩)
    exact (hn p hb hnot).trans (hm p hb hnot).symm
  have hz (t : ℕ) : (a t).factorization p=0 := by
    by_cases hpp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd
        (fun hpt => hb (Nat.mem_primeFactors.mpr ⟨hpp,(ha t).2 p hpp hpt,hB.ne'⟩))
    exact Nat.factorization_eq_zero_of_non_prime _ hpp
  rw [hz,hz]

theorem splitProfile118 {a d k : ℕ} {S : Finset ℕ} (ha : 0<a) (hd : 0<d)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ ¬p∣d ∧ k+1≤a.factorization p)
    (he : ∀ p : ℕ, p ∉ S → a.factorization p=d.factorization p) :
    ∃ n : ℕ, 0<n ∧ d*n=a ∧ n.primeFactors=S ∧ ∀ p ∈ S, p^k∣n := by
  have hdiv : d∣a := by
    apply (Nat.factorization_le_iff_dvd hd.ne' ha.ne').mp
    intro p
    by_cases h : p ∈ S
    · rw [Nat.factorization_eq_zero_of_not_dvd (hs p h).2.1]
      omega
    rw [he p h]
  have hn := Nat.div_pos (Nat.le_of_dvd ha hdiv) hd
  have H (p : ℕ) (h : p ∈ S) : k+1≤(a/d).factorization p := by
    rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,
      Nat.factorization_eq_zero_of_not_dvd (hs p h).2.1,tsub_zero]
    exact (hs p h).2.2
  refine ⟨_,hn,Nat.mul_div_cancel' hdiv,?_,fun p hp =>
    ((hs p hp).1.pow_dvd_iff_le_factorization hn.ne').mpr ((Nat.le_succ k).trans (H p hp))⟩
  ext p
  constructor
  · intro hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hh := (hpp.dvd_iff_one_le_factorization hn.ne').mp hpd
    by_contra h
    rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,he p h,tsub_self] at hh
    omega
  intro hp
  exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1,
    ((hs p hp).1.dvd_iff_one_le_factorization hn.ne').mpr
      ((Nat.succ_pos k).trans_le (H p hp)),hn.ne'⟩

end Stage118
