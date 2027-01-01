import Finitud850
import RecoverShift63
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Stage83
open Cubic850 Stage63
set_option maxHeartbeats 1300000

/-- If 3 is a nonsquare modulo p, no odd exponent maps it to 1.
    Thus all the p-power divisibility goes into the plus factor. -/
theorem oddPlus83 {p n b : ℕ} (hp : p.Prime) (hp3 : p%3=1) (hp4 : p%4=3)
    (hn : Odd n) (hd : p^b ∣ 3^(n*2)-1) : p^b ∣ 3^n+1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2<p) := ⟨by omega⟩
  have hs : legendreSym p 3 = -1 := by
    rw [(by rfl : (3 : ℤ) = (3 : ℕ)),
        legendreSym.quadratic_reciprocity_three_mod_four (by decide) hp4,
        legendreSym.mod]
    rw_mod_cast [hp3]
    simp
  have h1 := one_le_pow₀ (n:=n) (by decide : (1:ℕ) ≤ 3)
  have hminus : ¬ p ∣ 3^n-1 := by
    intro hm
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at hm
    have H := legendreSym.eq_pow p 3
    rw [hs] at H
    push_cast at H
    have he := congrArg (fun z : ZMod p => z^n) H
    dsimp at he
    rw [hn.neg_one_pow, pow_right_comm, hm, one_pow] at he
    exact ZMod.neg_one_ne_one he
  have hprod : (3^n-1)*(3^n+1) = 3^(n*2)-1 := by
    rw [pow_mul]
    have hh := congrArg (fun z : ℕ => z * (3^n+1)) (Nat.sub_add_cancel h1)
    dsimp at hh
    exact (Nat.sub_eq_of_eq_add (by nlinarith only [hh])).symm
  rw [← hprod] at hd
  exact ((hp.coprime_iff_not_dvd.mpr hminus).pow_left b).dvd_of_dvd_mul_left hd

/-- The shift 6 modulo 8 forces the negative sign already in the full
    family. No bound on p and no modular screen are required. -/
theorem sign83 {p q a b c d t u r : ℕ} (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c<a) (ht : (t-u)%8=6) :
    c=3 ∧ p%4=3 ∧ p^b ∣ 3^((t-u)/2)+1 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
  obtain ⟨hr1,_,_,_,hd6,_,ha5,_,htwo,hdsmall,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  have hbd : b ≤ d := by
    by_contra! h
    exact hca.not_ge (hdsmall h).le
  rw [min_eq_right hca.le] at htwo
  have hc' : c=3 := by
    by_contra hn
    have h4 : 4∣t-u := (Nat.pow_dvd_pow 2 (show 2≤c-2 by omega)).trans htwo
    omega
  rw [hr1,pow_one] at hx
  rw [hc'] at hy
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hn : ¬ 3∣p := fun h3 => (hp.eq_one_or_self_of_dvd 3 h3).elim (by omega) (by omega)
  have he : p^2 ≡ 1 [MOD 12] := by
    have hres : p%12=1 ∨ p%12=5 ∨ p%12=7 ∨ p%12=11 := by omega
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases hres with h|h|h|h <;> rw [h]
  have hdp : p^d ≡ p [MOD 12] := by
    obtain ⟨m,hm⟩ := (show Odd d from Nat.odd_iff.mpr (by omega))
    rw [hm,pow_succ,pow_mul]
    simpa using (he.pow m).mul_right p
  have hp3 : p%3=1 := by
    have hd3 : 3∣2^3*p^d+1 := by
      rw [hy]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have hm : p^d ≡ p [MOD 3] := hdp.of_dvd (by decide)
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,hm] at hd3
    rcases (show p%3=1 ∨ p%3=2 by omega) with hh|hh
    · exact hh
    · rw [hh] at hd3
      contradiction
  have hp4 : p%4=3 := by
    have heX : 1 ≡ 2^a*p^b+1 [MOD 32] := by
      rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^a*p^b+1), Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha5) _
    have heT : 3^(t-u) ≡ 25 [MOD 32] := by
      let m := (t-u)/8
      have hh := (show 3^6 ≡ 25 [MOD 32] by decide).mul
        ((show 3^8 ≡ 1 [MOD 32] by decide).pow m)
      rw [one_pow,mul_one,← pow_mul,← pow_add,show 6+8*m=t-u by unfold m; omega] at hh
      exact hh
    have hh : 2^3*p^d+1 ≡ 25 [MOD 32] := by
      have hx' : 3^(t-u)*(2^a*p^b+1)^u=2^3*p^d+1 := by
        rw [hx,hy,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
      rw [← hx']
      simpa using heT.mul (heX.symm.pow u)
    have h4 : p^d ≡ 3 [MOD 4] := by
      apply Nat.ModEq.mul_left_cancel' (by decide : (8:ℕ)≠0)
      exact Nat.ModEq.add_right_cancel' 1 hh
    exact (hdp.symm.of_dvd (by decide : 4∣12)).trans h4
  refine ⟨hc',hp4,oddPlus83 hp hp3 hp4 (Nat.odd_iff.mpr (by omega)) ?_⟩
  rw [show (t-u)/2*2=t-u by omega, ← Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : (1:ℕ)≤3))]
  exact (shiftMod63 p q a b 3 d t u (by omega) hbd hx hy).symm

end Stage83

#print axioms Stage83.oddPlus83
#print axioms Stage83.sign83
