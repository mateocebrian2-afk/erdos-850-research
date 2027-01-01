import Root102
import OldPrime102
import MixedOdd102

/-! A mixed pair of even roots, one with an odd exponent greater than
one and one with exponent two, in either order. -/
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1500000

private theorem fourAtRoot102 {Z W k : ℕ} (he : 2∣Z) (ok : Odd k)
    (hc : (Z+1).primeFactors.card=1)
    (hp : same98 (Z^k+1) (W^2+1)) : 4∣Z := by
  obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp hc
  obtain ⟨hP,hd,h0⟩ := Nat.mem_primeFactors.mp (show p∈(Z+1).primeFactors by
    rw [hp']; simp)
  have hdiv := (hp p hP).mp (hd.trans (show Z+1∣Z^k+1 by
    simpa using ok.nat_add_dvd_pow_add_pow Z 1))
  haveI : Fact p.Prime := ⟨hP⟩
  have hh : (W : ZMod p)^2 = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hh
  have hne : p≠2 := by rintro rfl; omega
  have := hP.odd_of_ne_two hne
  have := Nat.odd_iff.mp this
  have h1 : p ≡ 1 [MOD 4] := by change p%4=1; omega
  have hx : (∏ r ∈ (Z+1).primeFactors, r^(Z+1).factorization r)=Z+1 :=
    Nat.factorization_prod_pow_eq_self h0
  rw [hp',Finset.prod_singleton] at hx
  have hm := h1.pow ((Z+1).factorization p)
  rw [one_pow,hx] at hm
  change (Z+1)%4=1 at hm
  omega

private theorem splitAtSquare102 {Z W k : ℕ} (hz : 4<Z) (hw : 4<W)
    (hf : 2∣W) (hk : 1<k) (hm : same98 (Z^k-1) (W^2-1))
    (h0 : (Z^k-1).primeFactors.card=2) (hc : (Z-1).primeFactors.card=1) :
    same98 (Z-1) (W-1) ∨ same98 (Z-1) (W+1) := by
  have hZ := Nat.one_lt_pow (by omega : k≠0) (by omega : 1<Z)
  have hW := Nat.one_lt_pow (by decide : 2≠0) (by omega : 1<W)
  have hprod : W^2-1=(W-1)*(W+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]; omega
  have hwc : Nat.Coprime (W-1) (W+1) := by
    rw [show W+1=W-1+2 by omega,Nat.coprime_self_add_right,Nat.coprime_two_right,Nat.odd_iff]
    omega
  have hh := supportEq102 (by omega) (by omega) hm
  rw [hh,hprod,hwc.primeFactors_mul,Finset.card_union_of_disjoint hwc.disjoint_primeFactors] at h0
  have hpos {n : ℕ} (hn : 1<n) : 0<n.primeFactors.card := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    exact Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  have hleft := hpos (by omega : 1<W-1)
  have hright := hpos (by omega : 1<W+1)
  obtain ⟨p,heq⟩ := Finset.card_eq_one.mp hc
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (show p∈(Z-1).primeFactors by rw [heq]; simp)
  have hPw := (hm p hp).mp (hd.trans (show Z-1∣Z^k-1 by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one Z (one_dvd k)))
  rw [hprod] at hPw
  have aux {n : ℕ} (hn : 0<n) (hc' : n.primeFactors.card=1) (hn' : p∣n) :
      same98 (Z-1) n := by
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hc'
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hn',hn.ne'⟩
    rw [hq,Finset.mem_singleton] at hmem
    subst q
    intro r hr
    have hu := Finset.ext_iff.mp (heq.trans hq.symm) r
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors] at hu
    exact ⟨fun h => (hu.mp ⟨hr,h,by omega⟩).2.1,fun h => (hu.mpr ⟨hr,h,hn.ne'⟩).2.1⟩
  rcases hp.dvd_mul.mp hPw with h|h
  · exact Or.inl (aux (by omega) (by omega) h)
  exact Or.inr (aux (by omega) (by omega) h)

theorem mixedOddRoots102 {Z W k : ℕ} (hz : 4<Z) (hw : 4<W)
    (he : 2∣Z) (hf : 2∣W) (hk : 1<k) (ok : Odd k) (hs : same98 Z W)
    (hm : same98 (Z^k-1) (W^2-1)) (h0 : (Z^k-1).primeFactors.card=2)
    (h2 : (Z^k+1).primeFactors.card=2) (hp : same98 (Z^k+1) (W^2+1))
    (hne : Z^k ≠ W^2) : False := by
  obtain ⟨hl,hr⟩ := rootSides102 (by omega : 2<Z) hk ok h0 h2
  rcases splitAtSquare102 hz hw hf hk hm h0 hl with h|h
  · rcases lt_trichotomy Z W with hlt|heq|hgt
    · exact noOldMinus102 (by omega) hlt he hs hl h
    · subst W
      have hne2 : k ≠ 2 := by rintro rfl; exact hne rfl
      have hh := squareIndex98 (by omega : 1<Z) (by decide : 0<2)
        (by omega : 2<k) (fun p hP => (hm p hP).mp)
      have := Nat.odd_iff.mp ok
      omega
    have hc : (W-1).primeFactors.card=1 := by
      rwa [←supportEq102 (by omega) (by omega) h]
    exact noOldMinus102 (by omega) hgt hf (fun p hP => (hs p hP).symm)
      hc (fun p hP => (h p hP).symm)
  exact mixedOdd102 hz (by omega) (fourAtRoot102 he ok hr hp) hs hl h

end Stage102
