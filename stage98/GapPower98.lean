import GapRatio98
import Mathlib.NumberTheory.Multiplicity

/-! A right endpoint with a single prime is impossible.
The only neighbors required on the left are those of the given block. -/
namespace Stage98
set_option maxHeartbeats 1500000

private theorem lift {z k : ℕ} (hz : 1<z) (hk : 0<k)
    (hs : contained98 (z^k-1) (z-1)) :
    z^k-1 ∣ (z-1)*(z+1)*k := by
  have ht := Nat.one_lt_pow hk.ne' hz
  have hpos : 0<z-1 := by omega
  have h2 : 0<z+1 := by omega
  apply (Nat.factorization_prime_le_iff_dvd (by omega) (by positivity)).mp
  intro p hp
  by_cases hd : p ∣ z^k-1
  · have hh := hs p hp hd
    have hu : ¬p∣z := fun h =>
      hp.not_dvd_one ((Nat.dvd_sub_iff_right hz.le h).mp hh)
    rw [Nat.factorization_mul (by positivity) hk.ne',Nat.factorization_mul hpos.ne' h2.ne',
      Finsupp.add_apply,Finsupp.add_apply]
    rcases hp.eq_two_or_odd with rfl|ho
    · have hq := padicValNat.pow_two_sub_pow hz hh hu (by omega : 2*k≠0) (even_two_mul k)
      rw [one_pow] at hq
      have h2k := Nat.one_lt_pow (by omega : 2*k≠0) hz
      have hm := Nat.pow_sub_one_dvd_pow_sub_one z (dvd_mul_left k 2)
      have hd' := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hm 2
      rw [←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
        ←Nat.factorization_def _ hp,Nat.factorization_mul (by decide : 2≠0) hk.ne',
        Finsupp.add_apply,hp.factorization_self] at hq
      omega
    letI : Fact p.Prime := ⟨hp⟩
    have hq := padicValNat.pow_sub_pow (Nat.odd_iff.mpr ho) hz hh hu hk.ne'
    rw [one_pow,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
      ←Nat.factorization_def _ hp] at hq
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  exact Nat.zero_le _

private theorem growth {z k : ℕ} (hz : 3≤z) (hk : 3≤k) :
    (z-1)*(z+1)*k+1 < z^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have he : (z-1)*(z+1)+1=z^2 := by
      nlinarith only [congrArg (· * (z+1)) (Nat.sub_add_cancel (by omega : 1≤z))]
    nlinarith only [he, Nat.mul_le_mul_right (z^2) hz]
  | succ k hk ih =>
    rw [pow_succ]
    have hm := Nat.mul_le_mul_left ((z-1)*(z+1)) (show 1≤k by omega)
    rw [mul_one] at hm
    nlinarith only [ih,hm,Nat.mul_le_mul_left (z^k) hz]

theorem squareIndex98 {a b p : ℕ} (hp : 1<p) (ha : 0<a) (hab : a<b)
    (hs : contained98 (p^b-1) (p^a-1)) :
    b=2*a := by
  let g := Nat.gcd a b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨k,hk⟩ := (show g∣b from Nat.gcd_dvd_right a b)
  have he : g≤a := Nat.gcd_le_left _ ha
  have hkp : 1<k := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left g h
    omega
  let z := p^g
  have hz : 1<z := Nat.one_lt_pow hg.ne' hp
  have hsg : contained98 (z^k-1) (z-1) := by
    intro q hq hd
    change q∣p^g-1
    rw [show p^g-1 = Nat.gcd (p^a-1) (p^b-1) from (Nat.pow_sub_one_gcd_pow_sub_one p a b).symm]
    have hu : p^b=z^k := by rw [hk,pow_mul]
    rw [←hu] at hd
    exact Nat.dvd_gcd (hs q hq hd) hd
  have hz3 : 3≤z := by
    by_contra! h
    have he : z=2 := by omega
    have h4 := Nat.pow_le_pow_right (by omega : z>0) (by omega : 2≤k)
    rw [he] at h4 hsg
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (by omega : 2^k-1≠1)
    exact hq.not_dvd_one (hsg q hq hq')
  have hk2 : k=2 := by
    by_contra hn
    have hm : 0<z-1 := by omega
    have hk0 : 0<k := by omega
    have h := Nat.le_of_dvd (by positivity : 0<(z-1)*(z+1)*k)
      (lift hz (by omega) hsg)
    have h' := growth hz3 (by omega : 3≤k)
    omega
  obtain ⟨l,hl⟩ := (show g∣a from Nat.gcd_dvd_left a b)
  subst k
  have hl1 : l=1 := by
    by_contra hn
    rcases (show l=0 ∨ 2≤l by omega) with hz'|hz'
    · rw [hz',mul_zero] at hl
      omega
    have := Nat.mul_le_mul_left g hz'
    omega
  rw [hk,hl,hl1,mul_one,mul_comm]

end Stage98
