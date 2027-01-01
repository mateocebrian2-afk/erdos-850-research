import GapRank98
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Any even power at the endpoint in the zero residue class
has a root divisible by eight. -/
namespace Stage99
open Stage98
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

private theorem plusRoot {B R d : ℕ} (hB : B%4=1) (hr : R%2=1)
    (hdiv : B∣R-1)
    (h : ∀ p : ℕ, p.Prime → p∣R → p∣2*B^d-1) :
    R%8=1 ∨ R%8=7 := by
  have hb : B%2=1 := by omega
  have hrp := (Nat.odd_iff.mpr hr).pos
  have ht : J(B | R)=1 := by
    rw [←jacobiSym.quadratic_reciprocity_if hb hr,if_neg (by omega)]
    have he := ((Nat.modEq_iff_dvd' hrp).mpr hdiv).symm
    rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he)]
    exact jacobiSym.one_left _
  have hs : J(↑(2*B^d : ℕ) | R)=J(1 | R) := by
    have hh : ∀ p ∈ R.primeFactorsList, p≠0 :=
      fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero
    rw [←Nat.prod_primeFactorsList hrp.ne',jacobiSym.list_prod_right hh,
      jacobiSym.list_prod_right hh]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hv := h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    have hpos : 0<2*B^d := by
      have : 0<B := by omega
      positivity
    apply jacobiSym.mod_left'
    exact Int.natCast_modEq_iff.mpr ((Nat.modEq_iff_dvd' hpos).mpr hv).symm
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,ht,
    one_pow,mul_one,jacobiSym.one_left,jacobiSym.at_two (Nat.odd_iff.mpr hr),
    ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by omega : R%2≠0)] at hs
  split at hs
  · assumption
  omega

theorem flipRoot99 {B c d v h : ℕ} (hB : B%4=1) (hc : 0<c)
    (hh : Even h) (hd : h∣v+1) (he : h∣c)
    (hs : same98 (2^(v+1)*B^c-1) (2*B^d-1)) :
    3*h≤v+1 := by
  obtain ⟨r,hr⟩ := hd
  obtain ⟨s,hk⟩ := he
  let W := 2^r*B^s
  have hw : W^h = 2^(v+1)*B^c := by
    unfold W
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm r,mul_comm s,←hr,←hk]
  have hw' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<h*r)
  have he2 : 2∣W := dvd_mul_of_dvd_left (dvd_pow_self _ hw'.ne') _
  have hb' : B∣W := dvd_mul_of_dvd_right
    (dvd_pow_self _ (Nat.pos_of_mul_pos_left (show 0<h*s by omega)).ne') _
  have hr' : W+1 ∣ 2^(v+1)*B^c-1 := by
    rw [←hw]
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one W (even_iff_two_dvd.mp hh))
    refine ⟨W-1,?_⟩
    rw [Nat.mul_sub]
    ring_nf
    omega
  have hh' := plusRoot (R:=W+1) (d:=d) hB (by omega) (by rwa [Nat.add_sub_cancel])
    (fun p hp hx => (hs p hp).mp (hx.trans hr'))
  have hs' : B^s%4=1 := by
    rw [Nat.pow_mod,hB,one_pow]; decide
  have hh3 : 3≤r := by
    by_contra! h
    rcases (by omega : r=1 ∨ r=2) with rfl|rfl <;> unfold W at hh' <;> norm_num at hh' <;> omega
  rw [hr,mul_comm 3]
  exact Nat.mul_le_mul_left _ hh3

end Stage99
