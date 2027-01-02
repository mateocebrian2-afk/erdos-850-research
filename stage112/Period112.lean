import Joint112

/-! Positive representatives for the three numerator exponent vectors.
They work even at an auxiliary prime dividing the base. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

def cap112 (t h : ℕ) := (h-1)%t+1

def rep112 (n t : ℕ) :=
  ∏ p ∈ n.primeFactors, p^cap112 t (n.factorization p)

theorem residue112 {n t m f : ℕ} (hn : 0<n) (_ht : 0<t) (hf : 0<f)
    (hm : m.Prime ∨ n.Coprime m) (hd : m.totient ∣ t*f) :
    (rep112 n t)^f ≡ n^f [MOD m] := by
  have aux (s : Finset ℕ) (hs : s⊆n.primeFactors) :
      (∏ p ∈ s, p^cap112 t (n.factorization p))^f ≡
      (∏ p ∈ s, p^n.factorization p)^f [MOD m] := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert p s hps ih =>
      have hpn := hs (Finset.mem_insert_self p s)
      have hp := Nat.prime_of_mem_primeFactors hpn
      have hp' := Nat.dvd_of_mem_primeFactors hpn
      have hpos := hp.factorization_pos_of_dvd hn.ne' hp'
      specialize ih (fun a h => hs (Finset.mem_insert_of_mem h))
      rw [Finset.prod_insert hps,Finset.prod_insert hps,mul_pow,mul_pow]
      apply Nat.ModEq.mul _ ih
      rw [←pow_mul,←pow_mul]
      by_cases hc : p.Coprime m
      · obtain ⟨k,hk⟩ := hd
        have h1 : n.factorization p=cap112 t (n.factorization p)+t*((n.factorization p-1)/t) := by
          unfold cap112
          have := Nat.mod_add_div (n.factorization p-1) t
          omega
        have h2 : n.factorization p*f=cap112 t (n.factorization p)*f+
            m.totient*(k*((n.factorization p-1)/t)) := by
          conv => lhs;rw [h1,add_mul,mul_right_comm t _ f,hk,mul_assoc]
        rw [h2,pow_add,pow_mul p m.totient]
        have hh := (Nat.ModEq.pow_totient hc).pow (k*((n.factorization p-1)/t))
        simpa only [one_pow,mul_one] using hh.symm.mul_left (p^(cap112 t (n.factorization p)*f))
      have hmp : m=p := by
        rcases hm with hm|hm
        · by_contra h; exact hc ((Nat.coprime_primes hm hp).mpr h).symm
        · exact False.elim (hc (Nat.Coprime.of_dvd_left hp' hm))
      subst m
      have he : 0<cap112 t (n.factorization p) := Nat.succ_pos _
      exact (dvd_pow_self p (Nat.mul_pos he hf).ne').modEq_zero_nat.trans
        (dvd_pow_self p (Nat.mul_pos hpos hf).ne').modEq_zero_nat.symm
  have h := aux n.primeFactors fun _ h => h
  have hN := Nat.factorization_prod_pow_eq_self hn.ne'
  unfold Finsupp.prod at hN
  rw [Nat.support_factorization] at hN
  rw [hN] at h
  exact h

theorem finiteRows112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {t p : ℕ} (ht : 0<t) (hp : p.Prime) (hd : p-1∣t) :
    ∀ i : ℕ, i≤2 →
      let d := den112 x y i
      let r := rep112 (num112 x y i) t
      (v/d)*r ≡ poly112 x u v i [MOD p] ∧
      (x+i)*r ≡ (y+i)*d [MOD p] ∧ (p∣x+i ↔ p∣y+i) := by
  intro i hi d r
  obtain ⟨hd0,hdn,_,_,_,_,he1,he2,_⟩ := row112 hx hxy hs hu hv hc he hi
  have hr : r ≡ num112 x y i [MOD p] := by
    have := residue112 (hd0.trans hdn) ht (show 0<1 by decide) (Or.inl hp)
      (by rwa [Nat.totient_prime hp,mul_one])
    simpa only [pow_one] using this
  exact ⟨he2 ▸ hr.mul_left (v/den112 x y i),he1 ▸ hr.mul_left (x+i),hs i hi p hp⟩

end Stage112
