import Main101
import UpperSpread100

/-! Simultaneous tests at the center and the opposite endpoint. At least
one fixed endpoint passes the tests for every choice of exponents. -/
namespace Stage101
open Stage98 Stage99 Stage100
set_option maxHeartbeats 1500000

def residue101 (i t j s : ℕ) : ℤ := 2^j * ((i:ℤ)-t)^s

def passes101 (x y i : ℕ) : Prop :=
  ∀ M N j k s r : ℕ, Odd M → Odd N → M∣Nat.gcd (x+1) (y+1) →
    N∣Nat.gcd (x+(2-i)) (y+(2-i)) → 0<s → 0<r →
    residue101 i 1 j s ≡ residue101 i 1 k r [ZMOD (M:ℤ)] →
    residue101 i (2-i) j s ≡ residue101 i (2-i) k r [ZMOD (N:ℤ)] →
    let U := 2^j*(x+i)^s
    let V := 2^k*(y+i)^r
    M*N < max (frac99 U V) (frac99 V U)

private theorem local101 {x y i t j k s r M : ℕ} (hm : M∣Nat.gcd (x+t) (y+t))
    (h : residue101 i t j s ≡ residue101 i t k r [ZMOD (M:ℤ)]) :
    2^j*(x+i)^s ≡ 2^k*(y+i)^r [MOD M] := by
  have aux {w : ℕ} (hw : M∣w+t) : (w:ℤ)+i ≡ (i:ℤ)-t [ZMOD (M:ℤ)] := by
    have hh := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hw)
    push_cast at hh
    simpa only [zero_add,show (w:ℤ)+t+((i:ℤ)-t)=w+i by ring] using hh.add_right ((i:ℤ)-t)
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact (((aux (hm.trans (Nat.gcd_dvd_left _ _))).pow s).mul_left ((2:ℤ)^j)).trans
    (h.trans (((aux (hm.trans (Nat.gcd_dvd_right _ _))).pow r).mul_left ((2:ℤ)^k)).symm)

private theorem neighbor101 {m x i : ℕ} (h : m∣x+1) (hi : i=0 ∨ i=2) :
    m.Coprime (x+i) := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpx
  have h1 := hpm.trans h
  rcases hi with rfl|rfl
  · exact hp.not_dvd_one ((Nat.dvd_add_right hpx).mp h1)
  exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp hpx)

theorem independentTest101 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hi : i=0 ∨ i=2) (hind : ¬proportional99 (x+i) (y+i)) : passes101 x y i := by
  intro M N j k s r oM oN hm hn hs hr hc he
  have hM := hm.trans (Nat.gcd_dvd_left _ _)
  have hN := hn.trans (Nat.gcd_dvd_left _ _)
  have hMN := (neighbor101 hM (by omega : 2-i=0 ∨ 2-i=2)).of_dvd_right hN
  have hN' : N.Coprime (x+i) := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpx
    have h1 := hpn.trans hN
    have hd : p∣2 := by
      rcases hi with rfl|rfl
      · exact (Nat.dvd_add_right hpx).mp h1
      exact (Nat.dvd_add_right h1).mp hpx
    have hh := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    have := Nat.odd_iff.mp oN
    omega
  have hu := ((Nat.coprime_two_right.mpr (oM.mul oN)).pow_right j).mul_right
    (((neighbor101 hM hi).mul_left hN').pow_right s)
  have hne : 2^j*(x+i)^s ≠ 2^k*(y+i)^r := by
    intro h
    have hh := congrArg oddPart99 h
    rw [oddMul99,oddMul99,oddPow99,oddPow99,oddPow99,oddPow99,
      show oddPart99 2=1 by unfold oddPart99; rw [Nat.prime_two.factorization_self]; decide,
      one_pow,one_pow,one_mul,one_mul] at hh
    exact hind ⟨s,r,hs,hr,hh⟩
  have hy : 0<y := by omega
  exact lt_max_iff.mpr (fractionStep100 (by positivity) (by positivity) hne hu
    ((Nat.modEq_and_modEq_iff_modEq_mul hMN).mp ⟨local101 hm hc,local101 hn he⟩))

theorem simultaneous101 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hst : stormerOdd100) (hlm : lmn100) : passes101 x y 0 ∨ passes101 x y 2 := by
  rcases oddIndependence101 hx hxy hs hst hlm with h|h
  · exact Or.inl (independentTest101 hx hxy (Or.inl rfl) h)
  exact Or.inr (independentTest101 hx hxy (Or.inr rfl) h)

end Stage101
