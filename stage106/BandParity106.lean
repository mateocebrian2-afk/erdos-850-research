import FourParity106

/-! Classify the surviving translated bands of width three at the left
endpoint. One signed parameter handles both orders of the two quotients. -/
namespace Stage106
open Stage98 Stage103
set_option maxHeartbeats 1400000

private theorem leftIndex106 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (hr : 0<r) (hl : x^n∣y^r) (hu : y^r∣x^(n+3)) : r<n := by
  by_contra! h
  rcases h.lt_or_eq with h|h
  · apply leftFree106 hx hxy hs hc
    apply (Nat.pow_dvd_pow_iff hr.ne').mp
    rw [←pow_mul]
    exact hu.trans (pow_dvd_pow _ (by omega))
  subst n
  apply leftFour106 hx hxy hs hc ((Nat.pow_dvd_pow_iff hr.ne').mp hl)
  apply (Nat.pow_dvd_pow_iff hr.ne').mp
  rw [←pow_mul]
  exact hu.trans (pow_dvd_pow _ (by omega))

theorem leftBand106 {x y n r : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hc : x+1∣y+1)
    (hr : 0<r) (hl : x^n∣y^r) (hu : y^r∣x^(n+3)) :
    r<n ∧ ∃ b : ℤ, (x:ℤ)=b*(b+1) ∧ (-(y:ℤ))^r=(-(x:ℤ))^n*b^3 := by
  have hn := leftIndex106 hx hxy hs hc hr hl hu
  refine ⟨hn,?_⟩
  have hh : x ≡ y [MOD x+1] :=
    Nat.ModEq.add_right_cancel' 1 ((dvd_refl _).modEq_zero_nat.trans hc.modEq_zero_nat.symm)
  have he : x^2 ≡ 1 [MOD x+1] := by
    apply Nat.ModEq.add_right_cancel' x
    rw [pow_two,show x*x+x=x*(x+1) by ring,add_comm 1]
    exact (dvd_mul_left _ _).modEq_zero_nat.trans (dvd_refl _).modEq_zero_nat.symm
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  have hprod : x^3=A*B := by
    apply Nat.mul_left_cancel (show 0<x^n by positivity)
    rw [←mul_assoc (x^n) A B,←hA,←hB,pow_add]
  have hi (i : ℕ) (h : 0 < i) : x^i≠y^r := rankTwo98 hx hxy hs (by decide : 0≤2) h hr
  have hy0 : 0<y := by omega
  have ha : 1<A := by
    have ha0 : 0<A := Nat.pos_of_mul_pos_left (a:=x^n) (by rw [←hA]; positivity)
    by_contra! h
    rw [show A=1 by omega,mul_one] at hA
    exact hi _ (by omega) hA.symm
  have hb : 1<B := by
    have hb0 : 0<B := Nat.pos_of_mul_pos_left (a:=y^r) (by rw [←hB]; positivity)
    by_contra! h
    rw [show B=1 by omega,mul_one] at hB
    exact hi _ (by omega) hB
  have ha' := shiftQuot103 he hh hA.symm
  have he' : y^2 ≡ 1 [MOD x+1] := (hh.symm.pow 2).trans he
  have hb' := (shiftQuot103 he' hh.symm hB.symm).trans (hh.symm.pow _)
  have parity (l : ℕ) : x^l ≡ x^(l%2) [MOD x+1] := by
    conv_lhs => rw [←Nat.div_add_mod l 2,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (he.pow (l/2)).mul_right (x^(l%2))
  have larger {u : ℕ} (h : u ≡ x [MOD x+1]) (hne : x≠u) : x<u := by
    have hd := ((h.add_right 1).dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    have ht := Nat.le_of_dvd (show 0<u+1 by omega) hd
    omega
  have hy : (y:ℤ)^r=(x:ℤ)^n*A := by exact_mod_cast hA
  have hneg (m : ℕ) : (-1:ℤ)^m=(-1:ℤ)^(m%2) := by
    conv_lhs => rw [←Nat.div_add_mod m 2,pow_add,pow_mul]
    norm_num
  have hfin {b : ℤ} (h : (-1:ℤ)^(n+r)*A=b^3) :
      (-(y:ℤ))^r=(-(x:ℤ))^n*b^3 := by
    have h1 : (-1:ℤ)^n * (-1:ℤ)^(n+r) = (-1:ℤ)^r := by
      rw [←pow_add,show n+(n+r)=2*n+r by omega,pow_add,pow_mul]
      norm_num
    rw [←h,neg_eq_neg_one_mul (y:ℤ),neg_eq_neg_one_mul (x:ℤ),mul_pow,mul_pow,hy]
    rw [show (-1:ℤ)^n*(x:ℤ)^n*((-1:ℤ)^(n+r)*A) = ((-1:ℤ)^n*(-1:ℤ)^(n+r))*((x:ℤ)^n*A) by ring,h1]
  rcases (show (n+r)%2=0 ∨ (n+r)%2=1 by omega) with hv|hv
  · have hm := hb'.trans (parity _)
    rw [show (r+(n+3))%2=1 by omega,pow_one] at hm
    have hnB : x≠B := by
      intro h
      rw [←h] at hB
      exact hi (n+2) (by omega) (Nat.mul_right_cancel hx (by rw [←pow_succ]; exact hB))
    obtain ⟨a,_,heq,_,hA'⟩ := cubeFactors106 hx (larger hm hnB) ha
      (hprod.trans (mul_comm A B)) (((hm.add_right 1).dvd_iff (dvd_refl _)).mpr (dvd_refl _))
    refine ⟨a,by exact_mod_cast heq,hfin ?_⟩
    rw [hneg,hv,hA']; push_cast; ring
  have hm := ha'.trans (parity _)
  rw [hv,pow_one] at hm
  have hnA : x≠A := by
    intro h
    rw [←h,←pow_succ] at hA
    exact hi _ (by omega) hA.symm
  obtain ⟨a,_,heq,hA',_⟩ := cubeFactors106 hx (larger hm hnA) hb hprod
    (((hm.add_right 1).dvd_iff (dvd_refl _)).mpr (dvd_refl _))
  refine ⟨-(a:ℤ)-1,?_,hfin ?_⟩
  · rw [heq]; push_cast; ring
  rw [hneg,hv,hA']; push_cast; ring

end Stage106
