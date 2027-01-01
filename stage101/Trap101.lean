import EvenUpper101
import Direction100
import Mathlib.Algebra.Ring.GeomSum

/-! A prime of the odd part of A+1 transfers large multiplicity
to the difference 2^u-1 when the right-hand exponent decreases. -/
namespace Stage101
open Stage100
set_option maxHeartbeats 1500000

theorem smallOddFactor101 {A B a c v : ℕ} (hA : 1<A) (hA4 : A%4=3)
    (oB : Odd B) (oa : Odd a) (ht : 2^v<A) (he : A^a+1=2^v*B^c) :
    ∃ p : ℕ, p.Prime ∧ 3≤p ∧ p∣A+1 ∧ p∣B ∧
      c ≤ (A+1).factorization p + a.factorization p := by
  have hval := valPlus100 hA hA4 oB oa he
  have ht' : 2^v ∣ A+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hval.ge
  obtain ⟨S,hS⟩ := ht'
  have hs : S≠1 := by intro h; rw [h,mul_one] at hS; omega
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd hs
  have h2 : p≠2 := by
    rintro rfl
    have hh : 2^(v+1)∣A+1 := by rw [hS,pow_succ]; exact Nat.mul_dvd_mul_left _ hps
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hh
    omega
  have hpd : p∣A+1 := by rw [hS]; exact dvd_mul_of_dvd_right hps _
  have hpa : p∣A^a+1 := hpd.trans (by simpa using oa.nat_add_dvd_pow_add_pow A 1)
  have hpb : p∣B := by
    rw [he] at hpa
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpa).resolve_left (fun h =>
      h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))))
  refine ⟨p,hp,by have := hp.two_le; omega,hpd,hpb,?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hx : ¬p∣A := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hpd)
  have hl := padicValNat.pow_add_pow (hp.odd_of_ne_two h2) hpd hx oa
  rw [one_pow,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
    ←Nat.factorization_def _ hp] at hl
  rw [←hl]
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mp
    (by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpb _) _)

theorem transfer101 {A B a b c d u v : ℕ} (hA : 1<A) (hA4 : A%4=3) (oB : Odd B)
    (oa : Odd a) (ob : Odd b) (hu : 2≤u) (ht : 2^v<A)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    3^d < 2^u ∨ 3^c < a*2^u := by
  obtain ⟨p,hp,hp3,_,hpb,hl⟩ := smallOddFactor101 hA hA4 oB oa ht he
  let z := (A+1).factorization p
  have hq : p^z∣A+1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hq' := hq.trans (show A+1∣A^b+1 by simpa using ob.nat_add_dvd_pow_add_pow A 1)
  have hr : p^(min d z) ∣ 2^u-1 := by
    have h1 := (pow_dvd_pow p (min_le_right d z)).trans hq'
    have h2 := (pow_dvd_pow p (min_le_left d z)).trans (pow_dvd_pow_of_dvd hpb d)
    rw [hf] at h2
    have h3 := Nat.dvd_sub (dvd_mul_of_dvd_right h1 (2^u)) h2
    rwa [mul_add,mul_one,Nat.add_sub_add_left] at h3
  have hu' := Nat.one_lt_pow (by omega : u≠0) (by decide : 1<2)
  have hlt : p^(min d z)<2^u := by have := Nat.le_of_dvd (by omega) hr; omega
  rcases le_total d z with h|h
  · rw [min_eq_left h] at hlt
    exact Or.inl ((Nat.pow_le_pow_left hp3 d).trans_lt hlt)
  rw [min_eq_right h] at hlt
  have ha := oa.pos
  have hk : p^(a.factorization p) ≤ a := Nat.le_of_dvd ha
    ((hp.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl)
  right
  calc
    _ ≤ p^c := Nat.pow_le_pow_left hp3 _
    _ ≤ p^(z+a.factorization p) := Nat.pow_le_pow_right hp.pos hl
    _ = p^(a.factorization p)*p^z := by rw [pow_add,mul_comm]
    _ ≤ a*p^z := Nat.mul_le_mul_right _ hk
    _ < _ := Nat.mul_lt_mul_of_pos_left hlt ha

theorem growth101 {d : ℕ} (hd : 4≤d) :
    2*d^2 ≤ 3^d ∧ (d+1)*(2*d^2) ≤ 3^(d+1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 3 (d+1),pow_succ 3 d] at *
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2, Nat.mul_le_mul_left (d^2) hd, Nat.mul_le_mul_left d hd]

theorem wide101 {c d : ℕ} (hd : 4≤d) (hcd : d<c) : c*(2*d^2) ≤ 3^c := by
  induction c, hcd using Nat.le_induction with
  | base => exact (growth101 hd).2
  | succ c hc ih =>
    rw [pow_succ 3 c]
    nlinarith [Nat.mul_le_mul_right (2*d^2) (by omega : 1≤c)]


theorem rightDecrease101 {A B a b c d u v : ℕ} (hA : 1<A) (hB : 1<B)
    (hA4 : A%4=3) (hB4 : B%4=1) (oa : Odd a) (ob : Odd b)
    (hba : b<a) (hdc : d<c) (hd : b+1<d) (hdA : d<A) (ed : Even d)
    (hu : 2≤u) (hv : 2≤v) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) (ht : 2^v<A) : False := by
  have hb := ob.pos
  have hd4 : 4≤d := by rw [Nat.even_iff] at ed; omega
  have oc : Odd c := by
    rcases Nat.even_or_odd c with ec|oc
    · have h := Nat.dvd_gcd (even_iff_two_dvd.mp ec) (even_iff_two_dvd.mp ed)
      rw [hcd.gcd_eq_one] at h
      omega
    exact oc
  have hub := upperEven101 hA hB hA4 hB4 oa ob hba.le oc (by omega) ed (by omega) hcd he hf ht
  have oA := Nat.odd_iff.mpr (by omega : A%2=1)
  have oB := Nat.odd_iff.mpr (by omega : B%2=1)
  have hl := (smallBase100 oA hB hB4 (by omega) hf).2.1
  have hBA : B<A := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_right hdA (Nat.pow_pos (by omega : 0<A) (n:=b))
    rw [←pow_succ'] at hh
    exact (hl.trans_lt hh).not_ge ((Nat.pow_le_pow_right (by omega : 0<A)
      (by omega : b+1≤d-1)).trans (Nat.pow_le_pow_left h _))
  have hac : a≤c := by
    by_contra! h
    have hh := (Nat.mul_le_mul_right (B^c) ht.le).trans (Nat.mul_le_mul_left A
      (Nat.pow_le_pow_left hBA.le c))
    rw [←pow_succ'] at hh
    have := hh.trans (Nat.pow_le_pow_right (by omega : 0<A) (by omega : c+1≤a))
    omega
  rcases transfer101 hA hA4 oB oa ob hu ht he hf with h|h
  · exact h.not_ge (hub.trans (growth101 hd4).1)
  exact h.not_ge ((Nat.mul_le_mul hac hub).trans (wide101 hd4 hdc))

end Stage101
