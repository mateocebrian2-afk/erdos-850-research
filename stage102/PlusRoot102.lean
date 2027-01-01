import Root102
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1500000
private theorem eqPrime102 {n p : ℕ} (_hn : 1<n) (h : n.primeFactors={p}) :
    ∃ a : ℕ, 0<a ∧ n=p^a := by
  obtain ⟨hp,hd,h0⟩ := Nat.mem_primeFactors.mp (show p∈n.primeFactors by rw [h]; simp)
  have he : (∏ r ∈ n.primeFactors, r^n.factorization r)=n :=
    Nat.factorization_prod_pow_eq_self (by omega)
  rw [h,Finset.prod_singleton] at he
  exact ⟨_,hp.factorization_pos_of_dvd h0 hd,he.symm⟩

private theorem oldSquare102 {Z W : ℕ} (hz : 2<Z) (hzw : Z<W) (hs : same98 Z W)
    (hc : (Z+1).primeFactors.card=1) (hr : same98 (Z+1) (W+1)) :
    W+1=(Z+1)^2 := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  have hw := (supportEq102 (by omega) (by omega) hr).symm.trans hp
  have hP := Nat.prime_of_mem_primeFactors
    (show p∈(Z+1).primeFactors by rw [hp]; simp)
  obtain ⟨a,ha,he⟩ := eqPrime102 (by omega) hp
  obtain ⟨b,_,hf⟩ := eqPrime102 (by omega) hw
  have hab := (Nat.pow_lt_pow_iff_right hP.one_lt).mp (show p^a<p^b by omega)
  have hb := squareIndex98 hP.one_lt ha hab (by
    rw [←he,←hf,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact fun q hq hd => (hs q hq).mpr hd)
  rw [hf,hb,mul_comm,pow_mul,←he]

private theorem modEight102 (n : ℕ) : 3^n%8=1 ∨ 3^n%8=3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

open scoped NumberTheorySymbols

/-- If the plus sides align then the minus sides cannot agree after odd powers. -/
theorem noOldPlus102 {Z W k l : ℕ} (hz : 2<Z) (hzw : Z<W)
    (ol : Odd l) (hs : same98 Z W) (hc : (Z+1).primeFactors.card=1)
    (hr : same98 (Z+1) (W+1)) (hm : same98 (Z^k-1) (W^l-1)) : False := by
  have hh := oldSquare102 hz hzw hs hc hr
  have he : W=Z*(Z+2) := by nlinarith
  have hu : ∀ {p : ℕ}, p.Prime → p∣Z+2 → p=2 := by
    intro p hq h
    have hqZ := (hs p hq).mpr (show p∣W by rw [he]; exact dvd_mul_of_dvd_right h _)
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((Nat.dvd_add_right hqZ).mp h)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : Z+2≠0) hu
  have h3 : 3≤(Z+2).primeFactorsList.length := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show (Z+2).primeFactorsList.length≤2 by omega)
    omega
  have h8 : 8∣Z+2 := by rw [hpow]; exact pow_dvd_pow 2 h3
  have hn : ¬3∣Z+2 := fun h => absurd (hu Nat.prime_three h) (by decide)
  have hn' : ¬3∣Z+1 := by
    intro h
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
    have ha := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,by omega⟩
    rw [hp,Finset.mem_singleton] at ha
    subst p
    obtain ⟨b,_,hb⟩ := eqPrime102 (by omega) hp
    have := modEight102 b
    omega
  have hz12 : (Z-1)%12=5 := by omega
  have ho : Odd (Z-1) := Nat.odd_iff.mpr (by omega)
  have hj : J((W^l : ℕ) | Z-1) = J(1 | Z-1) := by
    apply slot102 ho
    intro p hp hd
    have ha := hd.trans (by simpa using Nat.pow_sub_one_dvd_pow_sub_one Z (one_dvd k) :
      Z-1 ∣ Z^k-1)
    have hw := (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<W))).mpr ((hm p hp).mp ha)
    exact_mod_cast (Int.natCast_modEq_iff.mpr hw.symm)
  have hj' : J(W | Z-1) = -1 := by
    have hw3 : W ≡ 3 [MOD Z-1] := by
      have hh' : 1 ≡ Z [MOD Z-1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
      rw [he]
      exact (hh'.mul (hh'.add_right 2)).symm
    rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hw3 : (W:ℤ) ≡ ↑(3:ℕ) [ZMOD ↑(Z-1:ℕ)]),
      jacobiSym.mod_right' 3 ho,show 4*3=12 by decide,hz12]
    rw [←jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (b:=3) (by decide) (by decide)]
    rw [jacobiSym.mod_left,show (↑(5:ℕ):ℤ)%↑(3:ℕ)=2 by decide,jacobiSym.at_two (by decide),
      ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  rw [Nat.cast_pow,jacobiSym.pow_left,hj',ol.neg_one_pow,jacobiSym.one_left] at hj
  contradiction
end Stage102
