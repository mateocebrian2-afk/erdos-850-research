import Step106
import Inter96

/-! A common divisor of the two exponents via reciprocal residues modulo T.
If T+1 is split into two coprime powers of the same two bases, this divisor cannot be 1 or 3. -/
namespace Stage107
set_option maxHeartbeats 1500000

private theorem residueSymbol107 {P Q u v t : ℕ} (hp : 1<P)
    (ht : P*Q=t+1) (ha : P^u ≡ 1 [MOD t]) (hc : Q^v ≡ 1 [MOD t]) :
    P^(u.gcd v) ≡ 1 [MOD t] := by
  have he : P*Q ≡ 1 [MOD t] := by
    rw [ht]
    simp
  have he' : P^v ≡ 1 [MOD t] := by
    have hh := he.pow v
    rw [mul_pow,one_pow] at hh
    simpa using (hc.symm.mul_left (P^v)).trans hh
  have h1 (n : ℕ) : 1≤P^n := by
    have hp' : 0<P := by omega
    exact Nat.succ_le_of_lt (by positivity)
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (h1 _)).mpr
  rw [←Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.dvd_gcd ((Nat.modEq_iff_dvd' (h1 _)).mp ha.symm)
    ((Nat.modEq_iff_dvd' (h1 _)).mp he'.symm)

private theorem smallSymbol107 {P Q d t : ℕ} (hp : 1<P) (hpq : P<Q) (hc : P.Coprime Q)
    (ht : P*Q=t+1) (ha : P^d ≡ 1 [MOD t]) (hd : d=1 ∨ d=3) : False := by
  have h1 : P^2<t := by nlinarith
  have h2 : Q<t := by nlinarith
  rcases hd with rfl|rfl
  · rw [pow_one] at ha
    unfold Nat.ModEq at ha
    rw [Nat.mod_eq_of_lt (by omega : P<t),Nat.mod_eq_of_lt (by omega : 1<t)] at ha
    omega
  have hh : P^2 ≡ Q [MOD t] := by
    have he : P*Q ≡ 1 [MOD t] := by
      rw [ht]
      simp
    calc
      _ = P^2*1 := by rw [mul_one]
      _ ≡ P^2*(P*Q) [MOD t] := he.symm.mul_left _
      _ = P^3*Q := by ring
      _ ≡ 1*Q [MOD t] := ha.mul_right _
      _ = _ := by rw [one_mul]
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at hh
  have hh' : P∣1 := by
    rw [←hc.gcd_eq_one]
    exact Nat.dvd_gcd (dvd_refl _) (by rw [←hh]; exact dvd_pow_self _ (by decide : 2≠0))
  have := Nat.le_of_dvd (by decide : 0<1) hh'
  omega

theorem orderSymbol107 {p q a b u v t : ℕ} (hp : 1<p) (hq : 1<q)
    (hne : p.Coprime q) (ha : 0<a) (hb : 0<b) (ht : p^a*q^b=t+1)
    (hu : p^u ≡ 1 [MOD t]) (hv : q^v ≡ 1 [MOD t])
    (hd : u.gcd v=1 ∨ u.gcd v=3) : False := by
  have hP : 1<p^a := Nat.one_lt_pow ha.ne' hp
  have hQ : 1<q^b := Nat.one_lt_pow hb.ne' hq
  have hc := hne.pow a b
  have h1 : (p^a)^u ≡ 1 [MOD t] := by
    rw [←pow_mul,mul_comm,pow_mul]
    simpa using hu.pow a
  have h2 : (q^b)^v ≡ 1 [MOD t] := by
    rw [←pow_mul,mul_comm,pow_mul]
    simpa using hv.pow b
  rcases lt_trichotomy (p^a) (q^b) with h|h|h
  · exact smallSymbol107 hP h hc ht (residueSymbol107 hP ht h1 h2) hd
  · have hh := hc.gcd_eq_one
    rw [h,Nat.gcd_self] at hh
    omega
  rw [mul_comm] at ht
  rw [Nat.gcd_comm] at hd
  exact smallSymbol107 hQ h hc.symm ht (residueSymbol107 hQ ht h2 h1) hd

end Stage107
