import GapPower98

/-! Exact period constraints for the two odd bases of a rank-five pair. -/
namespace Stage100
open Stage98
set_option maxHeartbeats 1500000

private theorem split100 {z : ℕ} (hz : 1 ≤ z) :
    z^2 - 1 = (z-1)*(z+1) := by
  nlinarith only [Nat.sub_add_cancel hz, congrArg (· * (z+1)) (Nat.sub_add_cancel hz),
    Nat.sub_add_cancel (show 1 ≤ z^2 from Nat.pow_pos hz)]

private theorem minusAux100 {B d r : ℕ} (hB : 1 < B) (h4 : B % 4 = 1)
    (hd : 0 < d) (hs : contained98 (B^d-1) (B^r-1)) :
    d ∣ r := by
  let g := Nat.gcd d r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d r
  have hgr : g ∣ r := Nat.gcd_dvd_right d r
  have hsg : contained98 (B^d-1) (B^g-1) := by
    intro p hp h
    rw [show B^g-1 = Nat.gcd (B^d-1) (B^r-1) from (Nat.pow_sub_one_gcd_pow_sub_one B d r).symm]
    exact Nat.dvd_gcd h (hs p hp h)
  rcases (Nat.le_of_dvd hd hgd).eq_or_lt with he|hl
  · exact he ▸ hgr
  have he := squareIndex98 hB hg hl hsg
  let z := B^g
  have hz : 1 < z := Nat.one_lt_pow hg.ne' hB
  have hz4 : z % 4 = 1 := by rw [show z = B^g from rfl, Nat.pow_mod, h4, one_pow]; decide
  have hzo : Odd ((z+1)/2) := Nat.odd_iff.mpr (by omega)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show (z+1)/2 ≠ 1 by omega)
  have hplus : p ∣ z+1 := hpd.trans (Nat.div_dvd_of_dvd (by omega))
  have hminus : p ∣ z-1 := by
    apply hsg p hp
    rw [he,mul_comm 2 g,pow_mul,split100 hz.le]
    exact dvd_mul_of_dvd_right hplus _
  have hp2 := Nat.dvd_sub hplus hminus
  rw [show z+1-(z-1)=2 by omega] at hp2
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  exact (Nat.not_even_iff_odd.mpr hzo (even_iff_two_dvd.mpr hpd)).elim

theorem minusPeriod100 {A B d u b r : ℕ} (hB : 1 < B) (h4 : B % 4 = 1)
    (hd : 0 < d) (he : B^d = 2^u*A^b+1) (_hr : 0 < r) (ht : A ∣ B^r - 1) :
    d ∣ r := by
  apply minusAux100 hB h4 hd
  intro p hp h
  rw [he,Nat.add_sub_cancel] at h
  rcases hp.dvd_mul.mp h with h2|hA
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    exact dvd_trans (show 2 ∣ B-1 by omega) (by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one B (one_dvd r))
  exact (hp.dvd_of_dvd_pow hA).trans ht

private theorem plusAux100 {z k : ℕ} (hz : 1 < z) (ho : Odd z) (hk : 0 < k)
    (hs : contained98 (z^k+1) (z^2-1)) :
    z^k+1 ∣ (z^2-1)*k := by
  have hz2 := Nat.one_lt_pow (by decide : 2 ≠ 0) hz
  have hz2p : 0 < z^2-1 := by omega
  have hzk := Nat.one_lt_pow hk.ne' hz
  have hz2k := Nat.one_lt_pow (by omega : 2*k ≠ 0) hz
  have hd : z^k+1 ∣ z^(2*k)-1 := by
    rw [mul_comm 2 k,pow_mul,split100 hzk.le]
    exact dvd_mul_left _ _
  apply (Nat.factorization_prime_le_iff_dvd (by omega) (by positivity)).mp
  intro p hp
  by_cases h : p ∣ z^k+1
  · have hh := hs p hp h
    have hu : ¬ p ∣ z^2 := fun hu =>
      hp.not_dvd_one ((Nat.dvd_sub_iff_right hz2.le hu).mp hh)
    have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hd p
    rw [Nat.factorization_mul hz2p.ne' hk.ne', Finsupp.add_apply]
    rcases hp.eq_two_or_odd with rfl|hp'
    · have h2 := Nat.odd_iff.mp ho
      have hq := padicValNat.pow_two_sub_pow hz (by omega) (by omega) (by omega : 2*k≠0)
        (even_two_mul k)
      rw [one_pow,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
        ←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
        Nat.factorization_mul (by decide : 2≠0) hk.ne',Finsupp.add_apply,
        hp.factorization_self] at hq
      rw [split100 hz.le,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
      omega
    letI : Fact p.Prime := ⟨hp⟩
    have hq := padicValNat.pow_sub_pow (Nat.odd_iff.mpr hp') hz2 hh hu hk.ne'
    rw [one_pow,←pow_mul,←Nat.factorization_def _ hp,
      ←Nat.factorization_def _ hp,←Nat.factorization_def _ hp] at hq
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  exact Nat.zero_le _

private theorem plusGrowth100 {z k : ℕ} (hz : 3 ≤ z) (hk : 3 ≤ k) :
    (z^2-1)*k < z^k+1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul_right (z^2) hz
    nlinarith only [h, Nat.sub_le (z^2) 1]
  | succ k hk ih =>
    rw [pow_succ z k]
    have hm := Nat.mul_le_mul_left (z^2-1) (show 1≤k by omega)
    rw [mul_one] at hm
    nlinarith only [ih,hm,Nat.mul_le_mul_left (z^k) hz,Nat.zero_le (z^k)]


theorem plusPeriod100 {A B a v c r : ℕ} (hA : 1 < A) (ho : Odd A) (ha : Odd a)
    (he : A^a + 1 = 2^v*B^c) (_hr : 0 < r) (hr2 : Even r) (ht : B ∣ A^r - 1) :
    2*a ∣ r := by
  obtain ⟨s,rfl⟩ := even_iff_two_dvd.mp hr2
  let g := Nat.gcd a s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha.pos
  have hgs : g ∣ s := Nat.gcd_dvd_right a s
  obtain ⟨k,hk⟩ := (show g ∣ a from Nat.gcd_dvd_left a s)
  have hko : Odd k := Nat.Odd.of_mul_right (hk ▸ ha : Odd (g*k))
  let z := A^g
  have hzo : Odd z := ho.pow
  have hz : 1 < z := Nat.one_lt_pow hg.ne' hA
  have heq : z^k=A^a := by rw [hk,pow_mul]
  have hs : contained98 (z^k+1) (z^2-1) := by
    intro p hp h
    rw [heq] at h
    have hh : p ∣ A^(2*a)-1 := by
      rw [mul_comm 2 a,pow_mul,split100 (Nat.one_lt_pow ha.pos.ne' hA).le]
      exact dvd_mul_of_dvd_right h _
    have ht' : p ∣ A^(2*s)-1 := by
      rw [he] at h
      rcases hp.dvd_mul.mp h with h2|hB
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        have := Nat.odd_iff.mp (show Odd (A^(2*s)) from ho.pow)
        omega
      exact (hp.dvd_of_dvd_pow hB).trans ht
    have hm := Nat.dvd_gcd hh ht'
    rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,mul_comm 2 _,pow_mul] at hm
    exact hm
  have h1 : k = 1 := by
    by_contra hn
    have hz3 : 3 ≤ z := by have := Nat.odd_iff.mp hzo; omega
    have hk3 : 3 ≤ k := by have := Nat.odd_iff.mp hko; omega
    have ht2 : 0 < z^2-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide : 2 ≠ 0) hz)
    have hl := Nat.le_of_dvd (by positivity : 0 < (z^2-1)*k) (plusAux100 hz hzo hko.pos hs)
    exact (not_lt.mpr hl) (plusGrowth100 hz3 hk3)
  rw [hk,h1,mul_one]
  exact Nat.mul_dvd_mul_left 2 hgs

theorem minusIndex100 {A B d u b : ℕ} (hA : 1 < A) (hB : 1 < B)
    (hAB : Nat.Coprime A B) (_ho : Odd A) (h4 : B % 4 = 1) (hd : 0 < d)
    (he : B^d = 2^u*A^b+1) : d ∣ Nat.totient A := by
  apply minusPeriod100 hB h4 hd he (Nat.totient_pos.mpr (by omega))
  exact (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0 < B))).mp
    (Nat.ModEq.pow_totient hAB.symm).symm

theorem plusIndex100 {A B a v c : ℕ} (hA : 1 < A) (hB : 1 < B)
    (hAB : Nat.Coprime A B) (ho : Odd A) (hoB : Odd B) (ha : Odd a)
    (he : A^a + 1 = 2^v*B^c) : 2*a ∣ Nat.totient B := by
  have hB2 : 2 < B := by have := Nat.odd_iff.mp hoB; omega
  apply plusPeriod100 hA ho ha he (Nat.totient_pos.mpr (by omega)) (Nat.totient_even hB2)
  exact (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0 < A))).mp
    (Nat.ModEq.pow_totient hAB).symm

theorem minusLift100 {A B d u b : ℕ} (hA : 1 < A) (hB : 1 < B)
    (hAB : Nat.Coprime A B) (ho : Odd A) (h4 : B % 4 = 1) (hd : 0 < d)
    (he : B^d = 2^u*A^b+1) : B^d - 1 ∣ d * (B^Nat.totient A - 1) :=
  dvd_mul_of_dvd_right
    (Nat.pow_sub_one_dvd_pow_sub_one B (minusIndex100 hA hB hAB ho h4 hd he)) _

theorem plusLift100 {A B a v c : ℕ} (hA : 1 < A) (hB : 1 < B)
    (hAB : Nat.Coprime A B) (ho : Odd A) (hoB : Odd B) (ha : Odd a)
    (he : A^a + 1 = 2^v*B^c) : A^a+1 ∣ a * (A^Nat.totient B - 1) := by
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one A (plusIndex100 hA hB hAB ho hoB ha he))
  rw [mul_comm 2 a,pow_mul,split100 (Nat.one_lt_pow ha.pos.ne' hA).le]
  exact dvd_mul_left _ _

end Stage100
