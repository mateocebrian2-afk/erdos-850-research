import Scaled109

/-! A rational step, with no restriction on multiplicities. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem special109 {x y t D : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hD : 0<D)
    (ht : 2*D*(y-x)=t*block95 x) (he : t=D*(3*(x+1)+2)) : False := by
  have ht' : 2*(y-x)=(3*(x+1)+2)*block95 x := by
    apply Nat.mul_left_cancel hD
    rw [←mul_assoc,←mul_assoc,←he,mul_comm D 2,ht]
  obtain ⟨hl,hr⟩ := sides108 hxy ht'
  have hc : x+1∣y+1 := by
    have hh : 2∣(3*(x+1)+2)*(x*(x+2)) := by
      by_cases h : 2∣x
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
      exact dvd_mul_of_dvd_left (by omega) _
    obtain ⟨b,hb⟩ := hh
    unfold block95 at ht'
    exact ⟨1+b,by linarith only [ht',congrArg ((x+1)* ·) hb,show y-x+x=y by omega]⟩
  have hm : monotone106 x y := by
    intro i hi
    interval_cases i
    · exact hl
    · exact hc
    exact hr
  exact exclude109 hx hxy hs ((denominator106 hx hxy).mpr hm) ht' rfl

theorem rational109 {x y t D R U : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (ht : 2*D*(y-x)=t*block95 x) (hD : 0<D) (hR : 0<R) (hU : 0<U)
    (hc : (x+1)^2∣R*(2*D*(y+1))) (he : t+D∣U*(x*(x+2))) :
    x+1<max (9*D^2*R^3*U) (6*D*R^3*U^2) := by
  let G := Nat.gcd (x+1) R
  let Z := (x+1)/G
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgR : G≤R := Nat.gcd_le_right _ hR
  have hgz : G*Z=x+1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hz : 0<Z := Nat.pos_of_mul_pos_left (a:=G) (by omega)
  have hdv : x+1∣R*(2*D) + R*t*(x+1)^2 - R*t := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<x+1 by omega)
    rw [←pow_two,Nat.mul_sub]
    unfold block95 at ht
    have eq : (x+1)*(R*(2*D)+R*t*(x+1)^2)=R*(2*D*(y+1))+(x+1)*(R*t) := by
      linarith only [congrArg (R* ·) ht,congrArg (fun z => 2*D*R*z) (show y-x+x=y by omega)]
    rwa [eq,Nat.add_sub_cancel]
  have hraw : R*(2*D) ≡ R*t [MOD x+1] := by
    have heq : R*(2*D)+R*t*(x+1)^2=R*t+(R*(2*D)+R*t*(x+1)^2-R*t) := by
      have hh := Nat.mul_le_mul_left (R*t) (show 1≤(x+1)^2 by nlinarith)
      omega
    have h1 := (dvd_mul_of_dvd_right (dvd_pow_self (x+1) (by decide : 2≠0)) (R*t)).modEq_zero_nat.add_left (R*(2*D))
    have h2 := hdv.modEq_zero_nat.add_left (R*t)
    rw [add_zero] at h1 h2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hzmod : 2*D ≡ t [MOD Z] := by
    exact Nat.ModEq.cancel_left_div_gcd (by omega : 0<x+1) hraw
  by_contra! h
  have hb : 9*D^2*G^2*U≤Z := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [hgz]
    linarith only [(le_max_left _ _).trans h,Nat.mul_le_mul_left (D^2*U) (Nat.pow_le_pow_left hgR 3)]
  have hc' : 6*D*G^2*U^2≤Z := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [hgz]
    linarith only [(le_max_right _ _).trans h,Nat.mul_le_mul_left (D*U^2) (Nat.pow_le_pow_left hgR 3)]
  have ht2 : 2*D<t := by
    by_contra! hle
    have hD2 : D≤D^2 := by nlinarith only [hD]
    have hl : 2*D<Z := by
      linarith only [hb,hD2,hD,Nat.le_mul_of_pos_right (D^2) (show 0<G^2*U by positivity)]
    have heq := hzmod.eq_of_lt_of_lt hl (hle.trans_lt hl)
    rw [←heq] at ht
    have hgap := Nat.mul_left_cancel (show 0<2*D by positivity) ht
    unfold block95 at hgap
    apply rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<3) (by decide : 0<1)
    rw [pow_one]
    linarith only [hgap,show y-x+x=y by omega]
  obtain ⟨d,hde⟩ := (Nat.modEq_iff_dvd' ht2.le).mp hzmod
  rw [mul_comm Z d] at hde
  have hd0 : 0<d := Nat.pos_of_mul_pos_right (b:=Z) (by omega)
  have heq := scaled109 hD hg hz hU hd0 (H:=x*(x+2)) (by rw [hgz];ring)
    (by rwa [show d*Z+3*D=t+D by omega]) hb hc'
  apply special109 hx hxy hs hD ht
  rw [heq,mul_assoc _ G Z,hgz] at hde
  linarith only [hde,show t-2*D+2*D=t by omega]
end Stage109
