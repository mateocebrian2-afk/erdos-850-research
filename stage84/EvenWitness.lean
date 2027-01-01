import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity

namespace Stage84

/-- At each prescribed power of two, the local equations for a = M+1,
    b = M, c = 3, d = Mn+1 and t = T+3 admit odd unit witnesses. -/
theorem evenWitness84 {h M T : ℕ} (hm : h ≤ M) (hf : Nat.totient (2^h) ∣ M)
    (hu : T%8=2) (n : ℕ) :
    ∃ x y : ℕ, Nat.Coprime x (2^h) ∧ Nat.Coprime y (2^h) ∧
      2^(M+1)*x^M+1 ≡ 3*y [MOD 2^h] ∧
      2^3*x^(M*n+1)+1 ≡ 3^(T+3)*y^3 [MOD 2^h] := by
  let x := (3^T-1)/8
  let y := 3^(Nat.totient (2^h)-1)
  have h9 : 3^T ≡ 9 [MOD 16] := by
    have H := (show 3^8 ≡ 1 [MOD 16] by decide).pow (T/8)
    rw [show T=8*(T/8)+2 by omega, pow_add, pow_mul]
    simpa using H.mul_right (3^2)
  change 3^T % 16 = 9 at h9
  have hnon := Nat.zero_le (3^T / 16)
  have hx : x.Coprime (2^h) :=
    (Nat.coprime_two_right.mpr (show Odd x by rw [Nat.odd_iff]; unfold x; omega)).pow_right h
  have hxe : 2^3*x+1 = 3^T := by unfold x; omega
  have h3 : Nat.Coprime 3 (2^h) := (show Nat.Coprime 3 2 by decide).pow_right h
  have hy : 3*y ≡ 1 [MOD 2^h] := by
    have hf0 : 0 < Nat.totient (2^h) := Nat.totient_pos.mpr (by positivity)
    unfold y
    rw [←pow_succ',Nat.sub_add_cancel hf0]
    exact Nat.ModEq.pow_totient h3
  refine ⟨x,y,hx,h3.pow_left _,?_,?_⟩
  · have hz : 2^(M+1)*x^M ≡ 0 [MOD 2^h] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _)
    exact (hz.add_right 1).trans hy.symm
  · obtain ⟨k,hk⟩ := hf
    have hM : x^M ≡ 1 [MOD 2^h] := by
      rw [hk,pow_mul]
      simpa using (Nat.ModEq.pow_totient hx).pow k
    have hd : x^(M*n+1) ≡ x [MOD 2^h] := by
      rw [pow_succ,pow_mul]
      simpa using (hM.pow n).mul_right x
    have hl := (hd.mul_left (2^3)).add_right 1
    rw [hxe] at hl
    have hr := (hy.pow 3).mul_left (3^T)
    rw [mul_pow,←mul_assoc,←pow_add,one_pow,mul_one] at hr
    exact hl.trans hr.symm

end Stage84
#print axioms Stage84.evenWitness84
