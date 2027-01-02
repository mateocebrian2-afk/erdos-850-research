import MainLock117
import Mathlib.NumberTheory.LucasPrimality

/-! A concrete member of the family. Certificates use the Lucas primality
criterion with all powers computed by kernel reduction. -/
namespace Stage117
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Stage113 Stage114

private def residueLock117 (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | h+1, a, n => (a^(n%2) * residueLock117 m h (a^2%m) (n/2))%m

private theorem residueCorrectLock117 (m h a n : ℕ) (hn : n<2^h) :
    (residueLock117 m h a n : ZMod m) = (a : ZMod m)^n := by
  induction h generalizing a n with
  | zero =>
    have h : n=0 := by rw [pow_zero] at hn;omega
    simp [residueLock117,h]
  | succ h ih =>
    rw [pow_succ] at hn
    rw [residueLock117,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,
      ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_pow,←pow_mul,←pow_add,Nat.mod_add_div]

private theorem primalityLock117 {p a : ℕ} (h : p-1<2^200)
    (ht : residueLock117 p 200 a (p-1) ≡ 1 [MOD p])
    (hf : ∀ q : ℕ, q.Prime → q∣p-1 → ¬residueLock117 p 200 a ((p-1)/q) ≡ 1 [MOD p]) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [←residueCorrectLock117 p 200 a _ h,←Nat.cast_one (R:=ZMod p)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  intro q hq hqd he
  apply hf q hq hqd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [residueCorrectLock117 _ _ _ _ ((Nat.div_le_self _ _).trans_lt h),Nat.cast_one,he]


private theorem certL229717 : Nat.Prime 229717 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 229717-1=2^2*3^4*709^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=709 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL288823 : Nat.Prime 288823 := by
  apply primalityLock117 (a:=3) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 288823-1=2^1*3^1*37^1*1301^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=1301 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL846437 : Nat.Prime 846437 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 846437-1=2^2*61^1*3469^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=61 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3469 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL1724059 : Nat.Prime 1724059 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 1724059-1=2^1*3^3*7^1*4561^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=4561 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL3128533 : Nat.Prime 3128533 := by
  apply primalityLock117 (a:=5) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 3128533-1=2^2*3^1*11^1*137^1*173^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=137 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=173 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL3675473 : Nat.Prime 3675473 := by
  apply primalityLock117 (a:=3) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 3675473-1=2^4*229717^1 by decide] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=229717 := (Nat.prime_dvd_prime_iff_eq hq certL229717).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL51456623 : Nat.Prime 51456623 := by
  apply primalityLock117 (a:=5) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 51456623-1=2^1*7^1*3675473^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3675473 := (Nat.prime_dvd_prime_iff_eq hq certL3675473).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL1852438429 : Nat.Prime 1852438429 := by
  apply primalityLock117 (a:=6) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 1852438429-1=2^2*3^2*51456623^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=51456623 := (Nat.prime_dvd_prime_iff_eq hq certL51456623).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL2095855771469 : Nat.Prime 2095855771469 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 2095855771469-1=2^2*79^1*3847^1*1724059^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=79 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3847 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=1724059 := (Nat.prime_dvd_prime_iff_eq hq certL1724059).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL4191711542939 : Nat.Prime 4191711542939 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 4191711542939-1=2^1*2095855771469^1 by decide] at hqd
  simp only [hq.dvd_mul] at hqd
  rcases hqd with h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=2095855771469 := (Nat.prime_dvd_prime_iff_eq hq certL2095855771469).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL25196100095377 : Nat.Prime 25196100095377 := by
  apply primalityLock117 (a:=5) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 25196100095377-1=2^4*3^2*7^1*29531^1*846437^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=29531 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=846437 := (Nat.prime_dvd_prime_iff_eq hq certL846437).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL48968172505094761 : Nat.Prime 48968172505094761 := by
  apply primalityLock117 (a:=11) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 48968172505094761-1=2^3*3^2*5^1*97^1*757^1*1852438429^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=757 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=1852438429 := (Nat.prime_dvd_prime_iff_eq hq certL1852438429).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL864353247199058045521 : Nat.Prime 864353247199058045521 := by
  apply primalityLock117 (a:=31) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 864353247199058045521-1=2^4*3^2*5^1*7^2*13^2*19^2*47^2*97^2*139^2 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL2160916432822031100761 : Nat.Prime 2160916432822031100761 := by
  apply primalityLock117 (a:=6) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 2160916432822031100761-1=2^3*5^1*43^1*47^2*97^2*139^2*3128533^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3128533 := (Nat.prime_dvd_prime_iff_eq hq certL3128533).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL2333765303940288938833 : Nat.Prime 2333765303940288938833 := by
  apply primalityLock117 (a:=15) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 2333765303940288938833-1=2^4*3^3*7^1*19^1*41^1*47^2*97^2*139^2*2467^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=2467 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL4235338092786995479723 : Nat.Prime 4235338092786995479723 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 4235338092786995479723-1=2^1*3^1*97^1*288823^1*25196100095377^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=288823 := (Nat.prime_dvd_prime_iff_eq hq certL288823).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=25196100095377 := (Nat.prime_dvd_prime_iff_eq hq certL25196100095377).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL9298822633770417942361 : Nat.Prime 9298822633770417942361 := by
  apply primalityLock117 (a:=7) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 9298822633770417942361-1=2^3*3^1*5^1*1049^1*17623^1*4191711542939^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=1049 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=17623 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=4191711542939 := (Nat.prime_dvd_prime_iff_eq hq certL4191711542939).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL92988226337704179423611 : Nat.Prime 92988226337704179423611 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 92988226337704179423611-1=2^1*5^1*9298822633770417942361^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=9298822633770417942361 := (Nat.prime_dvd_prime_iff_eq hq certL9298822633770417942361).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL53189265465166790630305493 : Nat.Prime 53189265465166790630305493 := by
  apply primalityLock117 (a:=3) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 53189265465166790630305493-1=2^2*11^1*13^1*92988226337704179423611^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=92988226337704179423611 := (Nat.prime_dvd_prime_iff_eq hq certL92988226337704179423611).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL152222358834760838104871290416701 : Nat.Prime 152222358834760838104871290416701 := by
  apply primalityLock117 (a:=2) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 152222358834760838104871290416701-1=2^2*5^2*28619^1*53189265465166790630305493^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=28619 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=53189265465166790630305493 := (Nat.prime_dvd_prime_iff_eq hq certL53189265465166790630305493).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem certL161338459127560673855637127640319328369863982514457453870769 : Nat.Prime 161338459127560673855637127640319328369863982514457453870769 := by
  apply primalityLock117 (a:=11) (by decide) (by decide +kernel)
  intro q hq hqd
  rw [show 161338459127560673855637127640319328369863982514457453870769-1=2^4*3^1*7^4*13^1*19^1*47^2*97^2*139^2*6089^1*15227^1*152222358834760838104871290416701^1 by decide] at hqd
  simp only [hq.dvd_mul,or_assoc] at hqd
  rcases hqd with h|h|h|h|h|h|h|h|h|h|h
  · have hq' : q=2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=6089 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=15227 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel
  · have hq' : q=152222358834760838104871290416701 := (Nat.prime_dvd_prime_iff_eq hq certL152222358834760838104871290416701).mp (hq.dvd_of_dvd_pow h)
    subst q;decide +kernel

private theorem divE {p : ℕ} (h : p.Prime) (hp : p∣2*161338459158897076289943674088965927683607787942321440767665+161338459127560673855637127640319328369863982514457453870769) :
    p=48968172505094761 ∨ p=2333765303940288938833 ∨ p=4235338092786995479723 := by
  rw [show 2*161338459158897076289943674088965927683607787942321440767665+161338459127560673855637127640319328369863982514457453870769=48968172505094761*2333765303940288938833*4235338092786995479723 by decide] at hp
  simpa only [h.dvd_mul,(Nat.prime_dvd_prime_iff_eq h certL48968172505094761),
    (Nat.prime_dvd_prime_iff_eq h certL2333765303940288938833),(Nat.prime_dvd_prime_iff_eq h certL4235338092786995479723),or_assoc] using hp

private theorem cubicL {s g i : ℕ} (h3 : g^3 ≡ 1 [MOD s]) (h1 : ¬g ≡ 1 [MOD s])
    (h2 : ¬g^2 ≡ 1 [MOD s]) (h : g^i ≡ 1 [MOD s]) : 3∣i := by
  have hh := (h3.pow (i/3)).mul_left (g^(i%3))
  rw [←pow_mul g 3,←pow_add,Nat.mod_add_div,one_pow,mul_one] at hh
  have h' := hh.symm.trans h
  rcases (by omega : i%3=0 ∨ i%3=1 ∨ i%3=2) with e|e|e
  · exact Nat.dvd_of_mod_eq_zero e
  · rw [e,pow_one] at h'
    exact (h1 h').elim
  · rw [e] at h'
    exact (h2 h').elim

theorem exampleLock117 : ¬match113 161338459158897076289943674088965927683607787942321440767665 161338459127560673855637127640319328369863982514457453870769 := by
  apply excludeLock117 (by decide) (by decide) (by decide)
  refine ⟨by decide,by decide,?_,?_⟩
  · intro p hp h
    rcases h with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hp certL161338459127560673855637127640319328369863982514457453870769).mp h
      subst p;exact ⟨0,by decide⟩
    rw [show 161338459158897076289943674088965927683607787942321440767665-161338459127560673855637127640319328369863982514457453870769+(161338459127560673855637127640319328369863982514457453870769-161338459158897076289943674088965927683607787942321440767665)=2^24*864353247199058045521*2160916432822031100761 by decide] at h
    simp only [hp.dvd_mul,or_assoc] at h
    rcases h with h|h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      subst p;exact ⟨1,by decide⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hp certL864353247199058045521).mp h
      subst p;exact ⟨0,by decide⟩
    have he := (Nat.prime_dvd_prime_iff_eq hp certL2160916432822031100761).mp h
    subst p;exact ⟨0,by decide⟩
  intro l hl hle
  rcases divE hl hle with rfl|rfl|rfl
  · refine ⟨7,2,by decide,by decide,fun _ => cubicL (by decide) (by decide) (by decide),?_⟩
    intro p hp hd
    rcases hd with h|⟨h,hn⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hp certL161338459127560673855637127640319328369863982514457453870769).mp h
      subst p;exact ⟨0,by decide,by decide⟩
    rcases divE hp h with rfl|rfl|rfl
    · exact (hn rfl).elim
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨137,by decide,by decide⟩
  · refine ⟨13,3,by decide,by decide,fun _ => cubicL (by decide) (by decide) (by decide),?_⟩
    intro p hp hd
    rcases hd with h|⟨h,hn⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hp certL161338459127560673855637127640319328369863982514457453870769).mp h
      subst p;exact ⟨0,by decide,by decide⟩
    rcases divE hp h with rfl|rfl|rfl
    · exact ⟨2,by decide,by decide⟩
    · exact (hn rfl).elim
    · exact ⟨137,by decide,by decide⟩
  · refine ⟨19,7,by decide,by decide,fun _ => cubicL (by decide) (by decide) (by decide),?_⟩
    intro p hp hd
    rcases hd with h|⟨h,hn⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hp certL161338459127560673855637127640319328369863982514457453870769).mp h
      subst p;exact ⟨0,by decide,by decide⟩
    rcases divE hp h with rfl|rfl|rfl
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
    · exact (hn rfl).elim

end Stage117
