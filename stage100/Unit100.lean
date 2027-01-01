import LogInput100
import Height100
import Fermat100
import FlipOne100

/-! No unit exponent in the two period positions. The case a=1 uses
the two stated classical inputs, with no bound on any parameter. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 1500000

theorem noUnitLeft100 {A B b c d u v : ℕ} (hs : stormerOdd100) (hl : lmn100)
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (ob : Odd b) (hc : 0<c) (hd : 0<d) (hu : 2≤u) (hv : 2≤v)
    (hcd : Nat.Coprime c d)
    (he : A^1+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hg : 8≤flipIndex99 1 b c d u v) : False := by
  have hc' : c<d := by
    have hh := positiveCross99 hA hc (by omega) (by omega) he hf
    rw [one_mul] at hh
    exact (Nat.le_mul_of_pos_left c ob.pos).trans_lt hh
  have oB := Nat.odd_iff.mpr (by omega : B%2=1)
  have hk := (flipOrder99 oA oB (by decide : Odd 1) ob he hf).2.1
  rw [min_eq_left hc'.le,mul_one] at hk
  have hd2 : 2≤d := by omega
  have h4d := (even100 oA hB h4 hd2 hc hu hf hk).1
  obtain rfl := stormerIndex100 hs hB oB ob hd h4d hf
  have hm : dyadic100 := fun _ _ _ _ _ => logInput100 hl
  have hh := height100 hm oA hB h4 hc hd2 hu he hf hk hc'
  exact fermat100 oA hB h4 hd2 hh hc hu hf hk he hg hcd

theorem unitIndices100 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (hA4 : A%4=3) (hB4 : B%4=1)
    (hab : Nat.Coprime A B) (ha : Odd a) (hb : Odd b)
    (hc : 0<c) (hd : 0<d) (hu : 2≤u) (hv : 2≤v) (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (hg : 8≤flipIndex99 a b c d u v) :
    2≤d ∧ (stormerOdd100 → lmn100 → 3≤a) := by
  constructor
  · by_contra! h
    rw [show d=1 by omega,pow_one] at hf
    exact noOne100 hA hB hA4 hB4 hab ha hb hc hu hv he hf
  intro hs hl
  by_contra! h
  have := Nat.odd_iff.mp ha
  obtain rfl : a=1 := by omega
  exact noUnitLeft100 hs hl hA hB (Nat.odd_iff.mpr (by omega)) hB4 hb hc hd hu hv hcd he hf hg

end Stage100
