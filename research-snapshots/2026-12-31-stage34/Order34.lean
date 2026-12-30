import SmallT33
import Mathlib.FieldTheory.Finite.Basic
namespace Cubic850.N34
open Nat
set_option maxHeartbeats 1500000
def remPow (m a : ℕ) : ℕ → ℕ
 | 0 => 1 % m
 | n+1 =>
   let z := remPow m a ((n+1)/2)
   let r := z*z % m
   if (n+1)%2=0 then r else (a*r)%m
termination_by n => n

theorem remPow_correct (m a n : ℕ) : remPow m a n = a^n % m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [remPow,pow_zero]
    | succ n =>
      rw [remPow,ih _ (by omega)]
      simp only [Nat.mod_mul_mod,Nat.mul_mod_mod,←pow_add]
      split
      · congr 2
        omega
      · rw [←pow_succ']
        congr 2
        omega

theorem prime_dvd_prod {p : ℕ} (hp : p.Prime) (l : List ℕ) :
    p ∣ l.prod ↔ ∃ x ∈ l, p ∣ x := by
  induction l with
  | nil => simp [hp.ne_one]
  | cons a l ih => simp [List.prod_cons,hp.dvd_mul,ih]

theorem cast_rem {p Q a n : ℕ} (hpQ : p∣Q) :
    (remPow Q a n:ZMod p) = (a:ZMod p)^n := by
  rw [remPow_correct,←Nat.cast_pow]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  apply Nat.ModEq.of_dvd hpQ
  exact Nat.mod_modEq _ _

/-- A certified residue of order F modulo every prime divisor p of Q
forces F | p-1. Thus Q < F^5 rules out every fifth power of a prime
dividing Q, without assuming that Q is prime. -/
theorem orderNoFifth {Q F g : ℕ} (fs : List ℕ)
    (hF : 0 < F) (hQpos : 0 < Q) (hQ : Q < F^5)
    (hprod : fs.prod=F) (hpr : ∀ r∈fs,r.Prime)
    (hpow : remPow Q g F=1)
    (hres : ∀ r∈fs,0<remPow Q g (F/r) ∧ Nat.gcd (remPow Q g (F/r)-1) Q=1)
    {p : ℕ} (hp : p.Prime) : ¬ p^5 ∣ Q := by
  intro hd
  letI : Fact p.Prime := ⟨hp⟩
  have hpQ : p∣Q := (dvd_pow_self p (by decide : 5≠0)).trans hd
  have hg : (g:ZMod p)^F=1 := by rw [←cast_rem hpQ,hpow,Nat.cast_one]
  have hne (r : ℕ) (hr : r.Prime) (hrF : r∣F) :
      (g:ZMod p)^(F/r)≠1 := by
    obtain ⟨x,hx,hdiv⟩ := (prime_dvd_prod hr fs).mp (by rwa [hprod])
    have he : r=x := (Nat.prime_dvd_prime_iff_eq hr (hpr x hx)).mp hdiv
    subst x
    have hh := hres r hx
    intro hz
    rw [←cast_rem hpQ] at hz
    have hm : 1 ≡ remPow Q g (F/r) [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hz.symm)
    have H := (Nat.modEq_iff_dvd' (by omega : 1≤remPow Q g (F/r))).mp hm
    have HH := Nat.dvd_gcd H hpQ
    rw [hh.2] at HH
    exact hp.ne_one (Nat.dvd_one.mp HH)
  have ho := orderOf_eq_of_pow_and_pow_div_prime hF hg hne
  have hg0 : (g:ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hF.ne'] at hg
    exact zero_ne_one hg
  have HH := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hg0)
  rw [ho] at HH
  have hFp : F < p := by
    have := Nat.le_of_dvd (by have := hp.one_lt;omega : 0<p-1) HH
    omega
  have hbig := Nat.pow_lt_pow_left hFp (by decide : 5≠0)
  have hsmall := Nat.le_of_dvd hQpos hd
  omega

end Cubic850.N34
#print axioms Cubic850.N34.orderNoFifth
