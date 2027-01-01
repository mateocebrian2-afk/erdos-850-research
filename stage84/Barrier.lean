import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace Stage84
set_option maxHeartbeats 800000

/-- Choose a shift for any common period divisible by 24. -/
theorem chooseShift84 {M : ℕ} (hm : 0 < M) (h24 : 24 ∣ M) :
    ∃ U : ℕ, 0 < U ∧ U < M ∧ U%8 = 2 ∧ U%3 = 1 ∧ (U+3).Coprime M := by
  obtain ⟨z,rfl⟩ := h24
  obtain ⟨k,n,hn,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show z ≠ 0 by omega)
  have ho := Nat.odd_iff.mp hn
  have hn' : 0<n := by omega
  have hb : n ≤ 2^k*n := Nat.le_mul_of_pos_left n (by positivity)
  refine ⟨12*n-2, by omega, by omega, by omega, by omega, ?_⟩
  rw [show 12*n-2+3=12*n+1 by omega,
      show 24*(2^k*n)=(12*n)*2^(k+1) by rw [pow_succ]; ring]
  have hcop : (12*n+1).Coprime (12*n) := by
    simp
  exact hcop.mul_right ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right _)

private theorem powerOne {M l : ℕ} [Fact l.Prime] (hl : l-1 ∣ M)
    {x : ZMod l} (hx : x≠0) : x^M=1 := by
  obtain ⟨j,hj⟩ := hl
  rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]

/-- At each auxiliary prime the residues x,y model p,q only. The
    exponents a=M+1, b=M, c=3, d=Mn+1, t=Mk+U+3 are shared. -/
theorem localWitness84 {M U l : ℕ} [Fact l.Prime] (hc : (U+3).Coprime M)
    (h5 : 5≤l) (hl : l-1∣M) (n k : ℕ) :
    ∃ x y : ZMod l, x≠0 ∧ y≠0 ∧ 2^(M+1)*x^M+1=3*y ∧
      2^3*x^(M*n+1)+1=3^(M*k+(U+3))*y^3 := by
  have unit (v : ℕ) (hv : 0<v) (hv' : v<l) : (v:ZMod l)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hv hv'
  have h2 : (2:ZMod l)≠0 := by exact_mod_cast unit 2 (by decide) (by omega)
  have h3 : (3:ZMod l)≠0 := by exact_mod_cast unit 3 (by decide) (by omega)
  have hdiff : (3:ZMod l)^(U+3)-1≠0 := by
    intro hz
    have H := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp hz))
      (orderOf_dvd_of_pow_eq_one (powerOne hl h3))
    rw [show Nat.gcd (U+3) M = 1 from hc,Nat.dvd_one,orderOf_eq_one_iff] at H
    exact h2 (by linear_combination H)
  let x := ((3:ZMod l)^(U+3)-1)/2^3
  have hx : x≠0 := div_ne_zero hdiff (pow_ne_zero _ h2)
  refine ⟨x,1,hx,one_ne_zero,?_,?_⟩
  · rw [pow_succ,powerOne hl h2,powerOne hl hx]
    norm_num
  have h8 : (2:ZMod l)^3*x = 3^(U+3)-1 := mul_div_cancel₀ _ (pow_ne_zero _ h2)
  rw [one_pow,mul_one,pow_succ x,pow_mul,powerOne hl hx,one_pow,one_mul,
      h8,sub_add_cancel,pow_add (3:ZMod l) (M*k),pow_mul,powerOne hl h3,one_pow,one_mul]

/-- This obstruction applies to every fixed finite set of auxiliary
    primes at least 5, by taking a common period divisible by 24. -/
theorem barrier84 {M : ℕ} (hm : 0<M) (h24 : 24∣M) :
    ∃ U : ℕ, 0<U ∧ U<M ∧ U%8=2 ∧ U%3=1 ∧ (U+3).Coprime M ∧
      ∀ n k l : ℕ, l.Prime → 5≤l → l-1∣M →
        ∃ x y : ZMod l, x≠0 ∧ y≠0 ∧ 2^(M+1)*x^M+1=3*y ∧
          2^3*x^(M*n+1)+1=3^(M*k+(U+3))*y^3 := by
  obtain ⟨u,h1,h2,h3,h4,h5⟩ := chooseShift84 hm h24
  refine ⟨u,h1,h2,h3,h4,h5,?_⟩
  intro n k l hp hl hd
  letI : Fact l.Prime := ⟨hp⟩
  exact localWitness84 h5 hl hd n k

end Stage84
#print axioms Stage84.chooseShift84
#print axioms Stage84.localWitness84
#print axioms Stage84.barrier84

