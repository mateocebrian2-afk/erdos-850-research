import All104

/-! If neither endpoint loses multiplicity, the two endpoint moduli
together forbid any integer interval of length four in the center. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage99 Stage103
set_option maxHeartbeats 1500000

private theorem closeFour104 {P M Z R : ℕ} (hp : 1<P)
    (hu : P^2-1 ∣ 2*M) (hz : 1<Z) (hsmall : Z<P^2) (hd : Z∣P^4)
    (hne : Z≠P) (hr : R=1 ∨ R=P) (he : Z ≡ R [MOD M]) : False := by
  have hp2 := Nat.pow_le_pow_left (show 2≤P by omega) 2
  have hh : R<Z := by
    by_contra! h
    have hv : M∣R-Z := (Nat.modEq_iff_dvd' h).mp he
    have hw : P^2-1∣2*(R-Z) := hu.trans (mul_dvd_mul (dvd_refl _) hv)
    have := Nat.le_of_dvd (show 0<2*(R-Z) by omega) hw
    have hsq : 2*P≤P^2 := by nlinarith
    omega
  have hv : M∣Z-R := (Nat.modEq_iff_dvd' hh.le).mp he.symm
  have hw : P^2-1∣2*(Z-R) := hu.trans (mul_dvd_mul (dvd_refl _) hv)
  have heq : P^2-1=2*(Z-R) :=
    (Nat.eq_of_dvd_of_lt_two_mul (show 2*(Z-R)≠0 by omega) hw (by omega)).symm
  obtain ⟨p,hp',hz'⟩ := Nat.exists_prime_and_dvd (show Z≠1 by omega)
  have hpP := hp'.dvd_of_dvd_pow (hz'.trans hd)
  have hp2' : p∣P^2 := hpP.trans (dvd_pow_self _ (by decide))
  have hz2 : p∣2*Z := dvd_mul_of_dvd_right hz' _
  apply hp'.not_dvd_one
  rcases hr with hr|hr
  · exact (Nat.dvd_add_right hp2').mp (show p∣P^2+1 by rwa [show P^2+1=2*Z by omega])
  have hv' : p∣P^2+2*P := dvd_add hp2' (dvd_mul_of_dvd_right hpP _)
  exact (Nat.dvd_add_right hz2).mp (show p∣2*Z+1 by rwa [show 2*Z+1=P^2+2*P by omega])


theorem modFourBand104 {P Q M n r : ℕ} (hp : 1<P) (hq : 1<Q) (hr : 0<r)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → P^i≠Q^j)
    (hh : P ≡ Q [MOD M]) (he : P^2 ≡ 1 [MOD M]) (hm : P^2-1 ∣ 2*M)
    (hl : P^n ∣ Q^r) (hu : Q^r ∣ P^(n+4)) : False := by
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  have hprod : A*B=P^4 := by
    apply Nat.mul_left_cancel (show 0<P^n by positivity)
    rw [←mul_assoc,←hA,←hB,pow_add]
  have ha : 1<A := by
    have ha0 : 0<A := Nat.pos_of_mul_pos_left (a:=P^n) (by rw [←hA]; positivity)
    by_contra! h
    rw [show A=1 by omega,mul_one] at hA
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [pow_zero] at hA
      exact (Nat.one_lt_pow hr.ne' hq).ne' hA
    exact hi _ _ hn hr hA.symm
  have hb : 1<B := by
    have hb0 : 0<B := Nat.pos_of_mul_pos_left (a:=Q^r) (by rw [←hB]; positivity)
    by_contra! h
    rw [show B=1 by omega,mul_one] at hB
    exact hi _ _ (by omega) hr hB
  have hne : A≠P := by
    intro h
    rw [h,←pow_succ] at hA
    exact hi _ _ (by omega) hr hA.symm
  have hne' : B≠P := by
    intro h
    rw [h,show n+4=n+3+1 by omega,pow_succ] at hB
    exact hi _ _ (by omega) hr (Nat.eq_of_mul_eq_mul_right (by omega : 0<P) hB)
  have heq : A≠P^2 := by
    intro h
    rw [h,←pow_add] at hA
    exact hi _ _ (by omega) hr hA.symm
  have close {Z l : ℕ} (hz : 1<Z) (hsmall : Z<P^2) (hd : Z∣P^4) (hn : Z≠P)
      (hx : Z ≡ P^l [MOD M]) : False := by
    have hp' : P^l ≡ P^(l%2) [MOD M] := by
      conv_lhs => rw [←Nat.div_add_mod l 2,pow_add,pow_mul]
      simpa only [one_pow,one_mul] using (he.pow (l/2)).mul_right (P^(l%2))
    apply closeFour104 hp hm hz hsmall hd hn _ (hx.trans hp')
    rcases (show l%2=0 ∨ l%2=1 by omega) with hv|hv
    · exact Or.inl (by rw [hv,pow_zero])
    exact Or.inr (by rw [hv,pow_one])
  rcases lt_or_gt_of_ne heq with hs|hs
  · exact close ha hs (by rw [←hprod]; exact dvd_mul_right _ _) hne
      (shiftQuot103 he hh hA.symm)
  have hsm : B<P^2 := by
    by_contra! h
    have hu := Nat.mul_lt_mul_of_pos_right hs (by omega : 0<B)
    have hv := Nat.mul_le_mul_left (P^2) h
    rw [show P^4=P^2*P^2 by ring] at hprod
    omega
  have he' : Q^2 ≡ 1 [MOD M] := (hh.symm.pow 2).trans he
  exact close hb hsm (by rw [←hprod]; exact dvd_mul_left _ _) hne'
    ((shiftQuot103 he' hh.symm hB.symm).trans (hh.symm.pow _))


theorem centerScaledFour104 {x y k r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2)
    (hr : 0<r) (hl : (x+1)^k∣(y+1)^r) (hu : (y+1)^r∣(x+1)^(k+4)) : False := by
  let M := x.lcm (x+2)
  have he : (x+1)^2-1=x*(x+2) := by
    apply Nat.sub_eq_of_eq_add
    ring
  have hh : x ≡ y [MOD M] := by
    rw [Nat.modEq_iff_dvd' hxy.le]
    apply Nat.lcm_dvd (Nat.dvd_sub h0 (dvd_refl _))
    simpa using Nat.dvd_sub h2 (dvd_refl (x+2))
  have hm : (x+1)^2 ≡ 1 [MOD M] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (show 1≤(x+1)^2 by have : 0<(x+1)^2 := (by positivity); omega),he]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hd : (x+1)^2-1 ∣ 2*M := by
    rw [he,←Nat.gcd_mul_lcm]
    exact mul_dvd_mul (show x.gcd (x+2)∣2 by rw [Nat.gcd_self_add_right]; exact Nat.gcd_dvd_right _ _) (dvd_refl _)
  exact modFourBand104 (by omega) (by omega) hr
    (fun _ _ h h' => rankTwo98 hx hxy hs (by decide : 1≤2) h h')
    (hh.add_right 1) hm hd hl hu

theorem centerFour104 {x y k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : x∣y) (h2 : x+2∣y+2)
    (hl : (x+1)^k∣y+1) (hu : y+1∣(x+1)^(k+4)) : False := by
  exact centerScaledFour104 (k:=k) hx hxy hs h0 h2 (by decide : 0<1) (by simpa) (by simpa)
end Stage104
