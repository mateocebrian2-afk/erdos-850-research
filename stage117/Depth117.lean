import Main116

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def stride117 (A p : ℕ) := 2*((p-1)*(outside116 A p).totient)

def rate117 (A p q : ℕ) := (q^(stride117 A p)-1).factorization p

def valid117 (u v A b : ℕ) :=
  v+4*u*(u+v)<2^b ∧ 0<b ∧
  ∀ p : ℕ, p.Prime → p∣A → ∀ q : ℕ, q.Prime → q∣pool114 u v → p≠q →
    rate117 A p q ≤ b

def depth117 (u v A : ℕ) :=
  max ((Nat.log 2 (v+4*u*(u+v)))+1)
    (A.primeFactors.sup fun p => (pool114 u v).primeFactors.sup (rate117 A p))

theorem depthSpec117 {u v A : ℕ} (hA : 0<A) (hd : pool114 u v∣A) :
    valid117 u v A (depth117 u v A) := by
  let k := Nat.log 2 (v+4*u*(u+v))+1
  have hk : k≤depth117 u v A := le_max_left _ _
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le
    (Nat.pow_le_pow_right (by decide) hk),(Nat.succ_pos _).trans_le hk,?_⟩
  intro p hp hpa q hq hqd _
  have hP := Nat.pos_of_dvd_of_pos hd hA
  apply le_max_of_le_right
  exact (Finset.le_sup (f:=rate117 A p) (Nat.mem_primeFactors.mpr ⟨hq,hqd,hP.ne'⟩)).trans
    (Finset.le_sup (f:=fun r => (pool114 u v).primeFactors.sup (rate117 A r))
      (Nat.mem_primeFactors.mpr ⟨hp,hpa,hA.ne'⟩))

theorem rateSpec117 {A p q : ℕ} (hA : 0<A) (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) :
    let a := q^(stride117 A p)
    let e := rate117 A p q
    0<a ∧ 0<e ∧ (p=2 → 2≤e) ∧ (¬p∣a) ∧ p^e∣a-1 ∧ ¬p^(e+1)∣a-1 := by
  intro a e
  have ht := Nat.totient_pos.mpr (Nat.ordCompl_pos p hA.ne')
  have hk : 0<(p-1)*(outside116 A p).totient := Nat.mul_pos
    (Nat.sub_pos_of_lt hp.one_lt) ht
  have ha : 1<a := Nat.one_lt_pow (Nat.mul_pos (by decide : 0<2) hk).ne' hq.one_lt
  have hn : a-1≠0 := by omega
  have hq' := (Nat.coprime_primes hp hq).mpr hne
  have hqp : ¬p∣q := hp.coprime_iff_not_dvd.mp hq'
  have h1 : q^(p-1) ≡ 1 [MOD p] := by
    rw [←Nat.totient_prime hp]
    exact Nat.ModEq.pow_totient hq'.symm
  have h2 : a ≡ 1 [MOD p] := by
    unfold a stride117
    rw [mul_comm 2,pow_mul,pow_mul]
    simpa only [one_pow] using (h1.pow (outside116 A p).totient).pow 2
  refine ⟨by omega,hp.factorization_pos_of_dvd hn ((Nat.modEq_iff_dvd' ha.le).mp h2.symm),
    ?_,fun h => hqp (hp.dvd_of_dvd_pow h),Nat.ordProj_dvd (a-1) p,
    Nat.pow_succ_factorization_not_dvd hn hp⟩
  intro he
  subst p
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp
  apply (Nat.modEq_iff_dvd' ha.le).mp
  symm
  have h4 : q^2 ≡ 1 [MOD 4] := by
    have hh : q%4=1 ∨ q%4=3 := by omega
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases hh with h|h <;> rw [h]
  unfold a stride117
  rw [pow_mul]
  simpa only [one_pow] using h4.pow ((2-1)*(outside116 A 2).totient)

end Stage117
