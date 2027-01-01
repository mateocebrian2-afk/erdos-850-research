import PowerPair102
import MixedEven102

namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1800000

private theorem rootBounds102 {Z p q k : ℕ} (hZ : 0<Z)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hpZ : p∣Z^k) (hqZ : q∣Z^k) : 4<Z ∧ (¬2∣Z → 9<Z) := by
  refine ⟨?_,fun h => rootOddLarge102 hZ h hp hq hne hpZ hqZ⟩
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => hne
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hl := Nat.le_of_dvd hZ (hc.mul_dvd_of_dvd_of_dvd
    (hp.dvd_of_dvd_pow hpZ) (hq.dvd_of_dvd_pow hqZ))
  have := hp.two_le
  have := hq.two_le
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.mul_le_mul hp.two_le (show 3≤q by omega)
    omega
  have := Nat.mul_le_mul (show 3≤p by omega) hq.two_le
  omega

private theorem sym102 {a b : ℕ} (h : same98 a b) : same98 b a :=
  fun p hp => (h p hp).symm

private theorem mixed102 {Z W k : ℕ}
    (hz : 4<Z ∧ (¬2∣Z → 9<Z)) (hw : 4<W ∧ (¬2∣W → 9<W))
    (hk : k.Prime) (ok : Odd k) (hs : same98 Z W)
    (hm : same98 (Z^2-1) (W^k-1)) (hp : same98 (Z^2+1) (W^k+1))
    (hc : (Z^2-1).primeFactors.card=2 ∨ (Z^2+1).primeFactors.card=2)
    (hd : 2∣Z → (W^k-1).primeFactors.card=2 ∧ (W^k+1).primeFactors.card=2)
    (hne : Z≠W) (hne' : Z^2≠W^k) : False := by
  by_cases he : 2∣Z
  · exact mixedOddRoots102 hw.1 hz.1 ((hs 2 Nat.prime_two).mp he) he hk.one_lt ok
      (sym102 hs) (sym102 hm) (hd he).1 (hd he).2 (sym102 hp) hne'.symm
  have hf := mt (hs 2 Nat.prime_two).mpr he
  rcases hc with h|h
  · exact mixedLeft102 (hz.2 he) (hw.2 hf) he hf hk ok hs hm h hne
  exact mixedRight102 (hz.2 he) (hw.2 hf) he hf hk.one_lt ok hs hp h

theorem primePair102 {x y Z W k l : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hk : k.Prime) (hl : l.Prime)
    (hZ : x+1=Z^k) (hW : y+1=W^l) :
    5≤(x*(x+2)).primeFactors.card := by
  by_contra! h
  obtain ⟨hc,hd⟩ := fourShape102 hx hxy hs (by omega)
  obtain ⟨p,q,hp,hq,hpq,hpx,hqx⟩ := twoPrimes98 hx hxy hs (by decide : 1≤2)
  have hpy := (hs 1 (by decide) p hp).mp hpx
  have hqy := (hs 1 (by decide) q hq).mp hqx
  rw [hZ] at hpx hqx
  rw [hW] at hpy hqy
  have hz0 : 0<Z := by
    by_contra! ht
    rw [show Z=0 by omega, zero_pow hk.ne_zero] at hZ
    omega
  have hw0 : 0<W := by
    by_contra! ht
    rw [show W=0 by omega, zero_pow hl.ne_zero] at hW
    omega
  have hz := rootBounds102 hz0 hp hq hpq hpx hqx
  have hw := rootBounds102 hw0 hp hq hpq hpy hqy
  have hne : Z≠W := by
    intro ht
    apply rankTwo98 hx hxy hs (by decide : 1≤2) hl.pos hk.pos
    rw [hZ,hW,ht,←pow_mul,←pow_mul,mul_comm k l]
  have hs' : same98 Z W := by
    intro r hr'
    have hh := hs 1 (by decide) r hr'
    rw [hZ,hW] at hh
    exact ⟨fun ht => hr'.dvd_of_dvd_pow (hh.mp (dvd_pow ht hk.ne_zero)),
           fun ht => hr'.dvd_of_dvd_pow (hh.mpr (dvd_pow ht hl.ne_zero))⟩
  have hzm : Z^k-1=x := by omega
  have hwm : W^l-1=y := by omega
  have hzp : Z^k+1=x+2 := by omega
  have hwp : W^l+1=y+2 := by omega
  have hm : same98 (Z^k-1) (W^l-1) := by rw [hzm,hwm]; exact hs 0 (by decide)
  have hplus : same98 (Z^k+1) (W^l+1) := by rw [hzp,hwp]; exact hs 2 (by decide)
  have hc' : (Z^k-1).primeFactors.card=2 ∨ (Z^k+1).primeFactors.card=2 := by
    rwa [hzm,hzp]
  have hd' : 2∣Z → (Z^k-1).primeFactors.card=2 ∧ (Z^k+1).primeFactors.card=2 := by
    rw [hzm,hzp]
    intro he
    have := dvd_pow he hk.ne_zero
    exact hd (Nat.odd_iff.mpr (by omega))
  have h0 := supportEq102 (by omega) (by omega) hm
  have h2 := supportEq102 (by omega) (by omega) hplus
  have hcW : (W^l-1).primeFactors.card=2 ∨ (W^l+1).primeFactors.card=2 := by
    rwa [←h0,←h2]
  have hdW : 2∣Z → (W^l-1).primeFactors.card=2 ∧ (W^l+1).primeFactors.card=2 := by
    rwa [←h0,←h2]
  have hne' : Z^k≠W^l := by omega
  rcases hk.eq_two_or_odd with rfl|ok <;> rcases hl.eq_two_or_odd with rfl|ol
  · exact (Nat.not_le.mpr h) (squareFive102 hx hxy hs hZ hW)
  · exact mixed102 hz hw hl (Nat.odd_iff.mpr ol) hs' hm hplus hc' hdW hne hne'
  · exact mixed102 hw hz hk (Nat.odd_iff.mpr ok) (sym102 hs') (sym102 hm) (sym102 hplus)
      hcW (fun he => hd' ((hs' 2 Nat.prime_two).mpr he)) hne.symm hne'.symm
  rcases Nat.even_or_odd x with he|ho
  · exact evenOddPowers102 hx hxy hs he hc hk.one_lt (Nat.odd_iff.mpr ok)
      hl.one_lt (Nat.odd_iff.mpr ol) hZ hW
  have he := Nat.prime_two.dvd_of_dvd_pow (show 2∣Z^k by have := Nat.odd_iff.mp ho; omega)
  exact oddPair102 (by omega) (by omega) he ((hs' 2 Nat.prime_two).mp he)
    hk hl (Nat.odd_iff.mpr ok) (Nat.odd_iff.mpr ol) hs' hm hplus (hd' he).1 (hd' he).2 hne
end Stage102
