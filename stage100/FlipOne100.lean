import LiftOne100
import FlipFactor100
import FlipFinite100
import Lift100

/-! No rank-five endpoint system with d = 1, without a size restriction. -/
namespace Stage100
set_option maxHeartbeats 1500000

private theorem mersenneImpossible {A B a c u v : ℕ} (hA : 1<A) (hB : 1<B)
    (hA4 : A%4=3) (hB4 : B%4=1) (hab : Nat.Coprime A B)
    (ha : Odd a) (hc : 0<c) (hu : 2≤u) (hv : 2≤v)
    (he : A^a+1=2^v*B^c) (hf : B=2^u*A+1)
    (hm : A+1=2^v) (hd : A∣2^u*c+1) (ht : 2^u∣a-1) : False := by
  have hca : c<a := by
    have hg : A<B := by rw [hf]; exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by positivity))
    have h1 := Nat.pow_lt_pow_left hg hc.ne'
    have h2 := Nat.one_lt_pow hc.ne' hB
    have h3 := Nat.mul_le_mul_right (B^c) (Nat.one_lt_pow (by omega : v≠0) (by decide : 1<2))
    exact (Nat.pow_lt_pow_iff_right hA).mp (by omega)
  have ht' := Nat.le_of_dvd (show 0<a-1 by omega) ht
  have hac := mersenneBound100 (by omega) hm hd
  have hc' := smallMersenne100 (by omega) hB hu hv (by omega) hac hc he hf hm
  have hb : B≤a*A := by nlinarith [show 2^u<a by omega]
  have hbp := mersenneNoComposite100 (by omega) hB hB4 hab ha hc' hb hac hca
    (by rwa [hm])
  have hi := plusIndex100 hA hB hab (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) ha he
  rw [Nat.totient_prime hbp,hf,Nat.add_sub_cancel] at hi
  have hda : a∣A := ((Nat.coprime_two_right.mpr ha).pow_right u).dvd_of_dvd_mul_left
    ((dvd_mul_left _ _).trans hi)
  obtain ⟨s,hs⟩ := hda
  have hs' : s=1 := by
    by_contra hn
    have h2 : 2≤s := by
      by_contra! h
      rw [show s=0 by omega,mul_zero] at hs
      omega
    nlinarith
  rw [hs',mul_one] at hs
  have ht4 := (show 2^2∣2^u from pow_dvd_pow _ hu).trans ht
  omega


theorem noOne100 {A B a b c u v : ℕ} (hA : 1<A) (hB : 1<B)
    (hA4 : A%4=3) (hB4 : B%4=1) (hab : Nat.Coprime A B)
    (ha : Odd a) (hb : Odd b) (hc : 0<c) (hu : 2≤u) (hv : 2≤v)
    (he : A^a+1=2^v*B^c) (hf : B=2^u*A^b+1) : False := by
  obtain ⟨rfl,hm,hd,ht⟩ := liftOne100 hA hB hA4 hB4 ha hb hc hu hv he hf
  rw [pow_one] at hf
  exact mersenneImpossible hA hB hA4 hB4 hab ha hc hu hv he hf hm hd ht

end Stage100
