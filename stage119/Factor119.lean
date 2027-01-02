import Digits119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- Specializing a compatible row modulo r and removing its Nth powers
leaves exactly the first exponent vector modulo N. -/
theorem cosetFactor119 {S : Finset ℕ} {a r N : ℕ} {e : ℕ → ℕ → ℕ}
    (hr : r.Prime) (hn : 0<N) (hd : N∣r-1)
    (hc : ∀ s ∈ S, compatibleProfile118 (fun m => e m s)) :
    ∃ k : ℕ, a*mon118 S (e (r-1)) = a*mon118 S (e N)*k^N := by
  have H (s : ℕ) : ∃ t : ℕ, s∈S → e (r-1) s = e N s + t*N := by
    by_cases h : s∈S
    · have h1 := (hc s h).2 N (r-1) hn (Nat.sub_pos_of_lt hr.one_lt) hd
      have h2 : e (r-1) s % N = e N s :=
        (show e (r-1) s % N = e N s % N from h1).trans (Nat.mod_eq_of_lt ((hc s h).1 _ hn))
      exact ⟨e (r-1) s / N,fun _ => by rw [←h2,mul_comm, Nat.mod_add_div]⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose t ht using H
  refine ⟨mon118 S t,?_⟩
  unfold mon118
  rw [mul_assoc, ←Finset.prod_pow, ←Finset.prod_mul_distrib]
  exact congrArg (a*·) (Finset.prod_congr rfl fun s hs => by
    rw [ht s hs, pow_add, pow_mul])

/-- K absorbs the prescribed prime powers in r-1. The squarefree
remainder R needs only first digits of the exponent vector. -/
theorem favorable119 {S : Finset ℕ} {c D K R r : ℕ} {a b : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    (hr : r.Prime) (hs : Squarefree R) (hd : R∣r-1) (hm : r-1∣K*R)
    (hu : ∀ s ∈ S, s.Coprime r) (hc : ∀ s ∈ S, compatibleProfile118 (fun m => e m s))
    (h : ∀ s ∈ S, ∀ q ∈ R.primeFactors, D*e q s+b s ≡ a s [MOD q]) :
    ((c*mon118 S (e (r-1)))^D*mon118 S b)^K ≡ (c^D*mon118 S a)^K [MOD r] := by
  have H (T : Finset ℕ) (ht : T ⊆ S) :
      (mon118 T (e (r-1))^D*mon118 T b)^K ≡ mon118 T a^K [MOD r] := by
    induction T using Finset.induction_on with
    | empty => simp only [mon118,Finset.prod_empty,one_pow,mul_one];exact Nat.ModEq.rfl
    | @insert s T hst ih =>
      have h1 := ht (Finset.mem_insert_self s T)
      have hdig := digit119 (hc s h1) hr hs hd hm (h s h1)
      have hp := euler119 hr (hu s h1) hdig
      rw [mul_comm D, mul_comm K, mul_comm K, pow_mul, pow_add, pow_mul, pow_mul] at hp
      have hh := hp.mul (ih (Finset.Subset.trans (Finset.subset_insert s T) ht))
      unfold mon118 at *
      rw [Finset.prod_insert hst,Finset.prod_insert hst,Finset.prod_insert hst,mul_pow (s^e (r-1) s),
        mul_mul_mul_comm,mul_pow,mul_pow (s^a s)]
      exact hh
  rw [mul_pow c,mul_assoc,mul_pow,mul_pow (c^D)]
  exact (H S (by rfl)).mul_left _

end Stage119
