import EvenPower102
import PlusRoot102
import MixedOddRoots102

/-! Working at the roots avoids any assumption on their relative order. -/
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1500000

theorem mixedLeft102 {Z W k : ℕ} (hZ : 9<Z) (hW : 9<W) (he : ¬2∣Z) (hf : ¬2∣W)
    (hk : k.Prime) (ok : Odd k) (hs : same98 Z W) (hm : same98 (Z^2-1) (W^k-1))
    (hc : (Z^2-1).primeFactors.card=2) (hne : Z≠W) : False := by
  have hz : 1<Z^2 := Nat.one_lt_pow (by decide) (by omega)
  have hw : 1<W^k := Nat.one_lt_pow hk.ne_zero (by omega)
  have hz2 : 2∣Z^2-1 := by
    have hh : ¬ 2∣Z^2 := fun h => he (Nat.prime_two.dvd_of_dvd_pow h)
    omega
  have hw2 := (hm 2 Nat.prime_two).mp hz2
  obtain ⟨m,hm0,hm'⟩ := rootForm102 (by omega) hz2 hc (by omega : Z^2-1+1=Z^2) hZ
  have hc' : (W^k-1).primeFactors.card=2 := by
    rwa [←supportEq102 (by omega) (by omega) hm]
  obtain ⟨n,hn,hn'⟩ := rootOddForm102 (by omega) hw2 (Or.inl hc') hk.one_lt ok
    (by omega : W^k-1+1=W^k) hW
  rcases lt_or_gt_of_ne hne with h|h
  · exact centerForms102 hm0 hn hZ h he hm' hn' (fun r hr => (hs r hr).mpr)
  exact centerForms102 hn hm0 hW h hf hn' hm' (fun r hr => (hs r hr).mp)

theorem oddPair102 {Z W k l : ℕ} (hZ : 2<Z) (hW : 2<W) (he : 2∣Z) (hf : 2∣W)
    (hk : k.Prime) (hl : l.Prime) (ok : Odd k) (ol : Odd l) (hs : same98 Z W)
    (hm : same98 (Z^k-1) (W^l-1)) (hp : same98 (Z^k+1) (W^l+1))
    (h0 : (Z^k-1).primeFactors.card=2) (h2 : (Z^k+1).primeFactors.card=2)
    (hne : Z≠W) : False := by
  have hz : 1<Z^k := Nat.one_lt_pow hk.ne_zero (by omega)
  have hw : 1<W^l := Nat.one_lt_pow hl.ne_zero (by omega)
  obtain ⟨zm,zp⟩ := rootSides102 hZ hk.one_lt ok h0 h2
  obtain ⟨wm,wp⟩ := rootSides102 hW hl.one_lt ol
    (by rwa [←supportEq102 (by omega) (by omega) hm])
    (by rwa [←supportEq102 (by omega) (by omega) hp])
  have hs' : same98 W Z := fun p h => (hs p h).symm
  have hh : l∣Z-2 := by
    have hu := slotDichotomy102 (Z:=Z) (W:=W) (k:=k) (by omega) (by omega) hl ok false zm wm hm
    refine hu.resolve_left ?_
    intro h
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact noOldMinus102 hZ hlt he hs zm h
    exact noOldMinus102 hW hlt hf hs' wm (fun p t => (h p t).symm)
  have ha : same98 (Z+1) (W+1) := by
    have hu := slotDichotomy102 (Z:=Z) (W:=W) (k:=k) (by omega) (by omega) hl ok true zp wp hp
    refine hu.resolve_right ?_
    intro h
    have hd := Nat.dvd_sub (show l∣Z from h) hh
    rw [show Z-(Z-2)=2 by omega] at hd
    have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hd
    have := Nat.odd_iff.mp ol
    omega
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact noOldPlus102 hZ hlt ol hs zp ha hm
  exact noOldPlus102 (k:=l) hW hlt ok hs' wp (fun p t => (ha p t).symm)
    (fun p t => (hm p t).symm)
end Stage102
