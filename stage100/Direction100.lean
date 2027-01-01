import Opposite100
import EvenIndex100
import Coprime100
import OddRight100

/-! Strict orientation of both pairs of odd exponents. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 1500000

theorem oddStep100 {A B b d u : ℕ} (hA : Odd A) (hB : 1<B) (h4 : B%4=1)
    (hd : 2≤d) (ho : Odd d) (hf : B^d=2^u*A^b+1) :
    2^u ∣ B-1 ∧ B^(d-1)≤A^b := by
  have hh := (smallBase100 hA hB h4 hd hf).2.2
  rw [Nat.factorization_eq_zero_of_not_dvd
    (show ¬2∣d by have := Nat.odd_iff.mp ho; omega),add_zero] at hh
  have hu := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : B-1≠0)).mpr hh.le
  refine ⟨hu,?_⟩
  have ht := Nat.le_of_dvd (by omega : 0<B-1) hu
  have he : B*B^(d-1)=B^d := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have hp := hA.pow (n:=b)
  have := hp.pos
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<B)
  rw [he,hf]
  nlinarith only [Nat.mul_le_mul_right (A^b) (show 2^u+1≤B by omega), this]

theorem direction100 {A B a b c d u v : ℕ}
    (hm : minusFermat100)
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (ha : 3≤a) (ob : Odd b) (hd : 2≤d) (hdA : d<A) (hu : 2≤u)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (ht : 2^v<A) (hl : min a b+1<d)
    (hk : B^(min c d)∣2^(u*a)-1) :
    (b<a ∧ d<c ∧ b+1<d ∧ (Odd d → d+1<a) ∧ (Even d → b=1)) ∨
    (a<b ∧ c<d ∧ a+1<d ∧ c+1<a ∧ Odd d) := by
  have hp : A^(a-1)<B^c := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [←pow_succ',Nat.sub_add_cancel (show 1≤a by omega)]
    have := Nat.mul_le_mul_right (B^c) ht.le
    omega
  have heven := fun h => evenIndex100 hm oA hB h4 ob (by omega) h hf
  have heq : a≠b := by
    intro h
    have := hab.gcd_eq_one
    rw [←h,Nat.gcd_self] at this
    omega
  rcases lt_or_gt_of_ne heq with h|h
  · have ho : Odd d := by
      by_contra hn
      have := heven (Nat.not_odd_iff_even.mp hn)
      omega
    have hs := oppositeRight100 hB ha hu (oddStep100 oA hB h4 hd ho hf).1 hk
    exact .inr ⟨h,by omega,by omega,by omega,ho⟩
  have hcp : d≤c := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (by omega : 0<B) (by omega : c≤d-1)
    rcases Nat.even_or_odd d with ho|ho
    · have h1 := heven ho
      have hb := (smallBase100 oA hB h4 hd hf).2.1
      rw [h1,pow_one] at hb
      have ht' : d*A ≤ A^(a-1) := by
        exact (Nat.mul_le_mul_right A hdA.le).trans (by
          rw [←pow_two]
          exact Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hb := (oddStep100 oA hB h4 hd ho hf).2
    have := Nat.pow_le_pow_right (by omega : 0<A) (by omega : b≤a-1)
    omega
  have hc : d<c := by
    have hh := hcd.gcd_eq_one
    by_contra! hn
    rw [show c=d by omega,Nat.gcd_self] at hh
    omega
  refine .inl ⟨h,hc,by omega,?_,heven⟩
  intro ho
  have := oppositeRight100 hB ha hu (oddStep100 oA hB h4 hd ho hf).1 hk
  omega

end Stage100
