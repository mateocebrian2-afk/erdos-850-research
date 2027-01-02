import FinalFamily117
import Mathlib.NumberTheory.LucasPrimality

/-! A concrete member of the family. Certificates use the Lucas primality
criterion with all powers computed by kernel reduction. -/
namespace Stage117
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open Stage113

private def residueFamily117 (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | h+1, a, n => (a^(n%2) * residueFamily117 m h (a^2%m) (n/2))%m

private theorem residueCorrectFamily117 (m h a n : ℕ) (hn : n<2^h) :
    (residueFamily117 m h a n : ZMod m) = (a : ZMod m)^n := by
  induction h generalizing a n with
  | zero =>
    have h : n=0 := by rw [pow_zero] at hn;omega
    simp [residueFamily117,h]
  | succ h ih =>
    rw [pow_succ] at hn
    rw [residueFamily117,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,
      ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_pow,←pow_mul,←pow_add,Nat.mod_add_div]

private theorem primalityFamily117 {p a : ℕ} (h : p-1<2^72)
    (ht : residueFamily117 p 72 a (p-1) ≡ 1 [MOD p])
    (hf : ∀ q : ℕ, q.Prime → q∣p-1 → ¬residueFamily117 p 72 a ((p-1)/q) ≡ 1 [MOD p]) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [←residueCorrectFamily117 p 72 a _ h,←Nat.cast_one (R:=ZMod p)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  intro q hq hqd he
  apply hf q hq hqd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [residueCorrectFamily117 _ _ _ _ ((Nat.div_le_self _ _).trans_lt h),Nat.cast_one,he]


private theorem cert54614466206537 : Nat.Prime 54614466206537 := by
  apply primalityFamily117 (a:=3) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 54614466206537-1=2^3*17^1*47^2*97^2*139^2 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem cert7315125856016617 : Nat.Prime 7315125856016617 := by
  apply primalityFamily117 (a:=5) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 7315125856016617-1=2^3*3^2*11^1*23^1*47^2*97^2*139^2 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem cert218974584911 : Nat.Prime 218974584911 := by
  apply primalityFamily117 (a:=11) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 218974584911-1=2^1*5^1*127^1*12899^1*13367^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=12899 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=13367 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem cert302184927177181 : Nat.Prime 302184927177181 := by
  apply primalityFamily117 (a:=18) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 302184927177181-1=2^2*3^1*5^1*23^1*218974584911^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=218974584911 := (Nat.prime_dvd_prime_iff_eq hq cert218974584911).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem cert366515867584222354367 : Nat.Prime 366515867584222354367 := by
  apply primalityFamily117 (a:=5) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 366515867584222354367-1=2^1*606443^1*302184927177181^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=606443 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=302184927177181 := (Nat.prime_dvd_prime_iff_eq hq cert302184927177181).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

theorem exampleFamily117 : ¬match113 916286011397627877609 7315125856016617 := by
  exact (progressionFamily117 (a:=150) (b:=5) rfl rfl rfl rfl
    cert54614466206537 cert7315125856016617 cert366515867584222354367).2.2.2.2.2.2.2

end Stage117
