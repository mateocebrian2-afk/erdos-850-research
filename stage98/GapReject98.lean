import GapPower98
import GapExact98

namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

theorem pureSupport98 {a p : ℕ} (ha : 1<a)
    (hs : ∀ q : ℕ, q.Prime → q∣a → q=p) : ∃ k : ℕ, 0<k ∧ a=p^k := by
  have he : a.factorization = Finsupp.single p (a.factorization p) := by
    ext q
    by_cases h : q=p
    · simp [h]
    rw [Finsupp.single_apply,if_neg (Ne.symm h)]
    by_contra hn
    have hm : q∈a.primeFactors :=
      (show q∈a.factorization.support from Finsupp.mem_support_iff.mpr hn)
    exact h (hs q (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm))
  have hk := Nat.eq_pow_of_factorization_eq_single (show a≠0 by omega) he
  refine ⟨_,?_,hk⟩
  by_contra! h
  have ht := show a.factorization p=0 by omega
  rw [ht,pow_zero] at hk
  omega

theorem squareEnd98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (h0 : same98 x y) (h1 : same98 (x+1) (y+1))
    (h : y+2=(x+2)^2) : False := by
  have hx1 : x≠1 := by
    intro he
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
    exact hp.not_dvd_one (he ▸ (h0 p hp).mpr hp')
  have hy : y=x*(x+4)+2 := by nlinarith
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx1
  have hpy := (h0 p hp).mp hpx
  rw [hy] at hpy
  have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpx _)).mp hpy)
  subst p
  have he : y+1=(x+1)*(x+3) := by nlinarith
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show x+3≠1 by omega)
  have hq1 := (h1 q hq).mpr (by rw [he]; exact dvd_mul_of_dvd_right hq' _)
  have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    ((Nat.dvd_add_right hq1).mp hq')
  subst q
  omega

theorem twoRight98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (h0 : same98 x y) (h1 : same98 (x+1) (y+1)) (h2 : same98 (x+2) (y+2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+2 ∧ q∣x+2 := by
  obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd (show x+2≠1 by omega)
  by_contra! hn
  have hu (q : ℕ) (hq : q.Prime) (hd : q∣x+2) : q=p := by
    by_contra h
    exact hn p q hp hq (Ne.symm h) hpx hd
  obtain ⟨a,ha,ea⟩ := pureSupport98 (show 1<x+2 by omega) hu
  obtain ⟨b,_,eb⟩ := pureSupport98 (show 1<y+2 by omega)
    (fun q hq hd => hu q hq ((h2 q hq).mpr hd))
  have hab := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (show p^a<p^b by omega)
  have hs : contained98 (p^b-1) (p^a-1) := by
    rw [←ea,←eb,show x+2-1=x+1 by omega,show y+2-1=y+1 by omega]
    exact fun q hq => (h1 q hq).mpr
  have hk := squareIndex98 hp.one_lt ha hab hs
  rw [hk,mul_comm 2 a,pow_mul,←ea] at eb
  exact squareEnd98 hx hxy h0 h1 eb

/-- Two distinct primes are required in 2C, and both are required in C
when the lower start is odd. The theorem does not impose a height cap. -/
theorem detPrimes98 {n d u v : ℕ} (hd : 0<d) (hn : d<n)
    (hu : v<u) (h1 : Nat.Coprime d n) (h2 : Nat.Coprime v u)
    (test : ratioTest98 n d u v) :
    let C := det98 n d u v
    let x := (u-v)/C*d
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+2 ∧ q∣x+2 ∧
      p∣2*C ∧ q∣2*C ∧ (¬2∣x → p∣C ∧ q∣C) := by
  let C := det98 n d u v
  let x := (u-v)/C*d
  let y := (u-v)/C*n
  have hs : realized98 x y n d u v := sufficient98 hd hn hu h1 h2 test
  obtain ⟨hx,hxy,h0,h1',h2',en,ed,eu,ev⟩ := hs
  have he : adjacent98 x y=C := by unfold adjacent98; rw [en,ed,eu,ev]
  have hc := oppositeSupport98 hxy h2'
  rw [he] at hc
  obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := twoRight98 hx hxy h0 h1' h2'
  have hpC := hc p hp (dvd_mul_of_dvd_left hp' _)
  have hqC := hc q hq (dvd_mul_of_dvd_left hq' _)
  refine ⟨p,q,hp,hq,hne,hp',hq',hpC,hqC,?_⟩
  intro ho
  change ¬2∣x at ho
  have h (r : ℕ) (hr : r.Prime) (hr' : r∣x+2) (hrC : r∣2*C) : r∣C := by
    rcases hr.dvd_mul.mp hrC with he'|he'
    · have h2r := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp he'
      subst r
      omega
    exact he'
  exact ⟨h p hp hp' hpC,h q hq hq' hqC⟩

end Stage98
