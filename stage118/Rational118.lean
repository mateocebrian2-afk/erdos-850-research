import PeriodicProfile118
import JointRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def mon118 (S : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ S, p^(e p)

theorem congrPow118 {r p n i j : ℕ} (hp : p.Prime) (hr : r.Coprime p)
    (he : i ≡ j [MOD p^n]) :
    (r^i)^(p-1) ≡ (r^j)^(p-1) [MOD p^(n+1)] := by
  have H (a b : ℕ) (hab : a ≤ b) (h : a ≡ b [MOD p^n]) :
      (r^a)^(p-1) ≡ (r^b)^(p-1) [MOD p^(n+1)] := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hab).mp h
    have hh := (Nat.ModEq.pow_totient (hr.pow_right (n+1))).pow k
    rw [Nat.totient_prime_pow_succ hp,←pow_mul,mul_right_comm,←hk,one_pow] at hh
    have ht := hh.mul_left (r^(a*(p-1)))
    rw [←pow_add,←add_mul,Nat.add_sub_of_le hab,mul_one] at ht
    rw [←pow_mul,←pow_mul]
    exact ht.symm
  exact (le_total i j).elim (fun h => H i j h he) (fun h => (H j i h he.symm).symm)

theorem congrMon118 {S : Finset ℕ} {n p w N : ℕ} {a b : ℕ → ℕ}
    (hp : p.Prime) (hw : 0<w) (hs : w.primeFactors=S)
    (hco : ∀ r ∈ S, Nat.Coprime r p)
    (he : ∀ r ∈ S, N*w.factorization r+b r ≡ a r [MOD p^n]) :
    (mon118 S a)^(p-1) ≡ (mon118 S b*w^N)^(p-1) [MOD p^(n+1)] := by
  have hf := Nat.factorization_prod_pow_eq_self hw.ne'
  unfold Finsupp.prod at hf
  rw [Nat.support_factorization,hs] at hf
  have h (s : Finset ℕ) (ht : s⊆S) :
      (mon118 s a)^(p-1) ≡ (mon118 s b*(∏ r ∈ s, r^(w.factorization r))^N)^(p-1)
        [MOD p^(n+1)] := by
    induction s using Finset.induction_on with
    | empty => simp only [mon118,Finset.prod_empty,one_pow,one_mul];exact Nat.ModEq.rfl
    | @insert r s hrs ih =>
      have hr := ht (Finset.mem_insert_self r s)
      have hh := (congrPow118 hp (hco r hr) (he r hr)).symm
      rw [mul_comm N,add_comm _ (b r),pow_add r,pow_mul r] at hh
      unfold mon118 at *
      rw [Finset.prod_insert hrs,Finset.prod_insert hrs,Finset.prod_insert hrs,
        mul_pow _ _ N,mul_mul_mul_comm (r^(b r)),mul_pow _ _ (p-1),mul_pow _ _ (p-1)]
      exact hh.mul (ih fun q hq => ht (Finset.mem_insert_of_mem hq))
  have hh := h S (Finset.Subset.refl _)
  rwa [hf] at hh

end Stage118
