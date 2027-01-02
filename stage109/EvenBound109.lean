import Square109

/-! LTE at 3 and an elementary exponential bound. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem growth109 {q n : ℕ} (hq : 5≤q) (hn : 5≤n) :
    (3*((q+1)*n)+1)*((q+1)*n)<q^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hq
    linarith only [show 0 ≤ i by omega,show 0 ≤ i^2 by positivity,
      show 0 ≤ i^3 by positivity,show 0 ≤ i^4 by positivity,show 0 ≤ i^5 by positivity]
  | succ n hn ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (q+1) (show n+1≤2*n by omega)
    rw [mul_left_comm] at h
    have hu := Nat.mul_le_mul (show 3*((q+1)*(n+1))+1≤2*(3*((q+1)*n)+1) by omega) h
    linarith only [hu,ih,Nat.mul_le_mul_left (q^n) hq,show 0 ≤ q^n by positivity]

theorem lte109 {q n k : ℕ} (h3 : ¬3∣q) (hn : Odd n) (hq : 3∣q+1)
    (hdiv : 3^k∣q^n+1) : 3^k≤(q+1)*n := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht := padicValNat.pow_add_pow (by decide : Odd 3) hq h3 hn
  rw [one_pow,←Nat.factorization_def _ Nat.prime_three,←Nat.factorization_def _ Nat.prime_three,
    ←Nat.factorization_def _ Nat.prime_three] at ht
  have hn' := hn.pos
  have hh : 3^k∣(q+1)*n := by
    apply (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr
    rw [Nat.factorization_mul (by positivity) hn'.ne',Finsupp.add_apply,←ht]
    exact (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp hdiv
  exact Nat.le_of_dvd (by positivity) hh

theorem size109 {q a n U Z : ℕ} (hq : 1<q) (h3 : ¬3∣q)
    (ha : 0<a) (han : 3*a<2*n) (hqa : q^a%3=1) (hU : U=3*Z^2)
    (he : q^n+1=(3*q^a+1)*U) :
    5≤q ∧ 5≤n ∧ Odd n ∧ 3∣q+1 := by
  have hd : 3∣q^n+1 := by rw [he];exact dvd_mul_of_dvd_right (by omega) _
  have hn3 : q^n%3=2 := by omega
  have hq3 : 3∣q+1 := by
    by_contra h
    have hm : q ≡ 1 [MOD 3] := by unfold Nat.ModEq;omega
    have := hm.pow n
    rw [one_pow] at this
    unfold Nat.ModEq at this
    omega
  have ho : Odd n := by
    rcases Nat.even_or_odd n with ⟨k,hk⟩|h
    · have hq2 : q^2 ≡ 1 [MOD 3] := by
        unfold Nat.ModEq
        rw [pow_two,Nat.mul_mod,show q%3=2 by omega]
      have hh := hq2.pow k
      rw [←pow_mul,two_mul,←hk,one_pow] at hh
      unfold Nat.ModEq at hh
      omega
    exact h
  have ha2 : 2≤a := by
    by_contra! h
    rw [show a=1 by omega,pow_one] at hqa
    omega
  have hn5 : 5≤n := by have := Nat.odd_iff.mp ho;omega
  have hodd : ¬2∣q := by
    intro h
    have ha4 : 4∣q^a := (pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow q ha2)
    have hn4 : 4∣q^n := (pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow q (show 2≤n by omega))
    have hu4 : U%4=1 := by
      have hh : (3*q^a+1)*U%4=1 := by rw [←he];omega
      rw [Nat.mul_mod,show (3*q^a+1)%4=1 by omega,one_mul,Nat.mod_mod] at hh
      exact hh
    have hz : Z^2%4=0 ∨ Z^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases (show Z%4=0 ∨ Z%4=1 ∨ Z%4=2 ∨ Z%4=3 by omega) with hh|hh|hh|hh <;> rw [hh] <;> decide
    omega
  exact ⟨by omega,hn5,ho,hq3⟩
end Stage109
