import Cap41
namespace Erdos850.N41
open Nat
set_option maxHeartbeats 600000

/-- The inverse parameter used in all exact valuation criteria always exists
    for distinct primes. It is not an extra hypothesis on the exponent. -/
theorem inversePrime {m p : ℕ} (hm : m.Prime) (hp : p.Prime) (hne : p≠m) :
    ∃ z, 0<z ∧ z<p ∧ m*z ≡ 1 [MOD p] := by
  have hc : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hm).mp h))).symm
  obtain ⟨w,hw⟩ := Nat.exists_mul_emod_eq_one_of_coprime hc hp.one_lt
  let z := w%p
  have hz : z<p := Nat.mod_lt _ hp.pos
  have H : m*z%p=1 := by
    unfold z
    rwa [Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod]
  have hz0 : 0<z := by
    by_contra h
    have hh : z=0 := by omega
    simp [hh] at H
  exact ⟨z,hz0,hz,by unfold Nat.ModEq; rw [H,Nat.mod_eq_of_lt hp.one_lt]⟩

end Erdos850.N41
#print axioms Erdos850.N41.inversePrime
