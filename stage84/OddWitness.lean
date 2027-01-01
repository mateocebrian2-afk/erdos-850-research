import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient

namespace Stage84

private theorem unitPowerOdd84 {o M x : ℕ} (hf : Nat.totient o ∣ M)
    (hx : Nat.Coprime x o) : x^M ≡ 1 [MOD o] := by
  obtain ⟨k,rfl⟩ := hf
  rw [pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hx).pow k

/-- If 8x+1 = 3^t modulo o, take g = gcd(x,o). Then 3^t = 1 modulo g.
    For t > 0 its order divides both t and M, forcing g to divide 2. -/
private theorem oddUnit84 {o M t x : ℕ} (ho : Odd o) (hf : Nat.totient o ∣ M)
    (hc : Nat.Coprime t M) (he : 2^3*x+1 ≡ 3^t [MOD o]) : Nat.Coprime x o := by
  let g := Nat.gcd x o
  have hgo : g ∣ o := Nat.gcd_dvd_right _ _
  have hgx : g ∣ x := Nat.gcd_dvd_left _ _
  cases t with
  | zero =>
    have hM : M = 1 := by simpa using hc.gcd_eq_one
    rw [hM] at hf
    have := Nat.totient_eq_one_iff.mp (Nat.dvd_one.mp hf)
    have h1 := Nat.odd_iff.mp ho
    have : o = 1 := by omega
    simp [this]
  | succ t =>
    have ht : 3^(t+1) ≡ 1 [MOD g] := by
      apply (he.symm.of_dvd hgo).trans
      simpa only [mul_zero,zero_add] using (hgx.modEq_zero_nat.mul_left (2^3)).add_right 1
    have h3 : Nat.Coprime 3 g := Nat.coprime_of_mul_modEq_one (3^t) (by
      rw [mul_comm,←pow_succ]; exact ht)
    have hm := unitPowerOdd84 ((Nat.totient_dvd_of_dvd hgo).trans hf) h3
    have hp : ∀ i : ℕ, 3^i ≡ 1 [MOD g] → orderOf (3:ZMod g) ∣ i := by
      intro i hi
      apply orderOf_dvd_of_pow_eq_one
      simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi
    have hd := Nat.dvd_gcd (hp _ ht) (hp _ hm)
    rw [hc.gcd_eq_one] at hd
    have h31 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
    have h13 : 1 ≡ 3 [MOD g] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simpa only [Nat.cast_one,Nat.cast_ofNat] using h31.symm)
    have hg2 : g ∣ 2 := (Nat.modEq_iff_dvd' (by decide : 1≤3)).mp h13
    have hg1 := Nat.dvd_gcd hg2 hgo
    rw [ho.coprime_two_left.gcd_eq_one] at hg1
    exact Nat.dvd_one.mp hg1

/-- For any odd modulus whose totient divides M, take y=1 and
    x=(3^t−1)/8 in the residue ring. This exhibits local units only. -/
theorem oddWitness84 {o M t : ℕ} (ho : Odd o) (hf : Nat.totient o ∣ M)
    (hc : Nat.Coprime t M) (n : ℕ) :
    ∃ x y : ℕ, Nat.Coprime x o ∧ Nat.Coprime y o ∧ 2^(M+1)*x^M+1 ≡ 3*y [MOD o] ∧
      2^3*x^(M*n+1)+1 ≡ 3^t*y^3 [MOD o] := by
  let x := (2^3)^(Nat.totient o-1) * (3^t-1)
  have he : 2^3*x+1 ≡ 3^t [MOD o] := by
    have hpos := Nat.totient_pos.mpr ho.pos
    have hpow : 1 ≤ 3^t := Nat.one_le_pow t 3 (by decide)
    unfold x
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel hpos]
    have h := Nat.ModEq.pow_totient (ho.coprime_two_left.pow_left 3)
    simpa only [one_mul,Nat.sub_add_cancel hpow] using (h.mul_right (3^t-1)).add_right 1
  have hx := oddUnit84 ho hf hc he
  have hxm := unitPowerOdd84 hf hx
  refine ⟨x,1,hx,by simp,?_,?_⟩
  · rw [pow_succ]
    have h2 := unitPowerOdd84 hf ho.coprime_two_left
    simpa only [one_mul,mul_one] using ((h2.mul_right 2).mul hxm).add_right 1
  · rw [one_pow,mul_one,pow_succ x,pow_mul]
    apply Nat.ModEq.trans _ he
    simpa only [one_pow,one_mul] using (((hxm.pow n).mul_right x).mul_left (2^3)).add_right 1

end Stage84
#print axioms Stage84.oddWitness84
