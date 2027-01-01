import Trap101
import OddShort101
import Center101
import CenterFermat101
import FlipOne100
import Cross99

/-! The two endpoint equations force a unit exponent.
No condition at the center or bound on the common index is used here. -/
namespace Stage101
open Stage99 Stage100
set_option maxHeartbeats 1500000

theorem forcedUnit101 {A B a b c d u v : ℕ} (hA : 1<A) (hB : 1<B)
    (hA4 : A%4=3) (hB4 : B%4=1) (hab : Nat.Coprime A B)
    (oa : Odd a) (ob : Odd b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) : a=1 := by
  have hd2 : 2≤d := by
    by_contra! h
    rw [show d=1 by omega,pow_one] at hf
    exact noOne100 hA hB hA4 hB4 hab oa ob hc hu hv he hf
  have oA := Nat.odd_iff.mpr (by omega : A%2=1)
  have hdA := (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
    (minusIndex100 hA hB hab oA hB4 hd hf)).trans_lt (Nat.totient_lt A hA)
  obtain ⟨ht,hl⟩ := oppositeLeft100 hA hB hA4 hB4 oa ob hc hd2 hv hcd he hf
  by_contra hn
  have ha : 3≤a := by have := Nat.odd_iff.mp oa; omega
  rcases le_or_gt c d with hlo|hhi
  · rcases lt_or_ge (2^u) (B^c) with h|h
    · exact oddShort101 hA hA4 hB4 ob ha hlo hu ht he hf h
    exact centerNoFermat101 hA hB oA hB4 ha hc hd2 hdA ht h he hf
  have hba : b<a := by
    by_contra! h
    exact (positiveCross99 hA hc (by omega) (by omega) he hf).not_ge (Nat.mul_le_mul h hhi.le)
  rw [min_eq_right hba.le] at hl
  rcases Nat.even_or_odd d with ed|od
  · exact rightDecrease101 hA hB hA4 hB4 oa ob hba hhi hl hdA ed hu hv hcd he hf ht
  exact center101 hA hB oA hB4 ob.pos hd2 od (by omega) ht hba he hf

end Stage101
