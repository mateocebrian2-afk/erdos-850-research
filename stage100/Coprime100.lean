import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

/-! Conditional exclusion of common odd prime factors at the two
endpoints. The Diophantine input is an explicit hypothesis. -/
namespace Stage100

def ribet100 : Prop :=
  ∀ Z T m n : ℕ, 1<Z → 0<T → 2≤m → Nat.Prime n → Odd n →
    Z^n+1 ≠ 2^m*T^n ∧ Z^n ≠ 2^m*T^n+1

private theorem oddFactor {n a : ℕ} (hn : Nat.Prime n) (ha : Odd a)
    (hd : n∣a) : Odd n := by
  apply hn.odd_of_ne_two
  rintro rfl
  have := Nat.odd_iff.mp ha
  omega

theorem ribetCoprime100 {A B a b c d u v : ℕ} (hr : ribet100)
    (hA : 1<A) (hB : 1<B) (oa : Odd a) (ob : Odd b) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    Nat.Coprime a c ∧ Nat.Coprime b d := by
  constructor
  · apply Nat.coprime_of_dvd
    intro n hn ha hc
    have ho := oddFactor hn oa ha
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hc
    have hi0 : i≠0 := by
      intro hz
      rw [hz,mul_zero] at hi
      have := Nat.odd_iff.mp oa
      omega
    apply (hr (A^i) (B^j) v n (Nat.one_lt_pow hi0 hA)
      (Nat.pow_pos (by omega)) hv hn ho).1
    rwa [←pow_mul,←pow_mul,mul_comm i n,mul_comm j n,←hi,←hj]
  apply Nat.coprime_of_dvd
  intro n hn hb hd'
  have ho := oddFactor hn ob hb
  obtain ⟨i,hi⟩ := hd'
  obtain ⟨j,hj⟩ := hb
  have hi0 : i≠0 := by
    intro hz
    rw [hz,mul_zero] at hi
    exact hd.ne' hi
  apply (hr (B^i) (A^j) u n (Nat.one_lt_pow hi0 hB)
    (Nat.pow_pos (by omega)) hu hn ho).2
  rwa [←pow_mul,←pow_mul,mul_comm i n,mul_comm j n,←hi,←hj]

theorem ribetProducts100 {A B a b c d u v : ℕ} (hr : ribet100)
    (hA : 1<A) (hB : 1<B) (oa : Odd a) (ob : Odd b) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) :
    Nat.Coprime (a*d) (b*c) := by
  obtain ⟨hac,hbd⟩ := ribetCoprime100 hr hA hB oa ob hd hu hv he hf
  exact (hab.mul_right hac).mul_left (hbd.symm.mul_right hcd.symm)

end Stage100
