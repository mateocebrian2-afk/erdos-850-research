import ScaleDual97

namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

private theorem slot {a b k s t f : ℕ} (ha : 0<a) (hab : a<b)
    (he : s*(b-a)=t*(a*f)) (hk : k*part95 a b 1=s) :
    k*part95 b a 1=s+t*f := by
  apply Nat.mul_left_cancel ha
  have hh : a*part95 b a 1 = b*part95 a b 1 := by
    unfold part95
    rw [pow_one,pow_one,Nat.gcd_comm b a]
    apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left b ha)
    rw [mul_left_comm _ a, mul_left_comm _ b,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm]
  rw [mul_left_comm a k,hh,mul_left_comm k b,hk]
  have hb : b*s=a*s+s*(b-a) := by
    rw [mul_comm b,mul_comm a,←mul_add,show a+(b-a)=b by omega]
  rw [hb,he]
  ring

private theorem small {x y : ℕ} : part95 x y 1 ∣ x := by
  unfold part95
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private theorem anti {d a b : ℕ} (hd : d ∣ a+b) :
    a^2 ≡ b^2 [MOD d] := by
  have h0 := Nat.modEq_zero_iff_dvd.mpr hd
  have h1 := (h0.mul_right (2*b)).add_left (a^2)
  have h2 := (h0.pow 2).add_left (b^2)
  rw [zero_mul,add_zero,show a^2 + (a+b)*(2*b) = b^2+(a+b)^2 by ring] at h1
  rw [show (0:ℕ)^2=0 by decide,add_zero] at h2
  exact h1.symm.trans h2

/-- Exact recovery of the central increase truncated at twice the
valuation of the common difference, using only the lower block and t. -/
theorem centerRecover97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    risePart96 x y 1 2 =
      Nat.gcd ((x+1)^2) (sep97 (scale96 x y) (reducedStep96 x y m)) := by
  let k := edge96 x * part95 x y 1 * part95 (x+2) (y+2) 1
  let s := scale96 x y
  let t := reducedStep96 x y m
  let n := part95 (y+1) (x+1) 1
  let c := Nat.gcd ((x+1)^2) (sep97 s t)
  have h1 : x.Coprime (x+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  have h2 : (x+2).Coprime (x+1) := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))).symm
  have hk : k.Coprime (x+1) := ((Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left x 2) h1).mul_left
    (Nat.Coprime.of_dvd_left small h1)).mul_left (Nat.Coprime.of_dvd_left small h2)
  have hs : s*(y-x)=t*block95 x := scaleEq96 hx hxy hm
  have he : k*n=s+t*(x*(x+2)) := by
    apply slot (by omega) (by omega)
    · rw [show y+1-(x+1)=y-x by omega,hs]
      unfold block95
      ring
    unfold k s scale96 tail95
    ring
  have hn : n ∣ (x+1)+(y-x) := by rw [show x+1+(y-x)=y+1 by omega]; exact small
  have ha := anti hn
  apply Nat.dvd_antisymm
  · have hh : risePart96 x y 1 2 ∣ n := Nat.gcd_dvd_left _ _
    exact Nat.dvd_gcd ((ha.dvd_iff hh).mpr (Nat.gcd_dvd_right _ _))
      (sepDvd97.mpr (riseCongruences96 hx hxy hs).2)
  have hv : c ∣ (x+1)^2 := Nat.gcd_dvd_left _ _
  have hm' : s ≡ t [MOD c] := sepDvd97.mp (Nat.gcd_dvd_right _ _)
  have hw : c ∣ k*n := by
    rw [he]
    apply ((hm'.add_right (t*(x*(x+2)))).dvd_iff (dvd_refl _)).mpr
    rw [show t+t*(x*(x+2))=t*(x+1)^2 by ring]
    exact dvd_mul_of_dvd_right hv _
  have hc := (Nat.Coprime.of_dvd_left hv (hk.symm.pow_left 2)).dvd_of_dvd_mul_left hw
  exact Nat.dvd_gcd hc ((ha.dvd_iff hc).mp hv)

/-- Odd prime powers on either endpoint can be read from the other
linear form. The extra intersection with the endpoints keeps the
middle position separate. -/
theorem endsRecover97 {x y m d : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ho : d.Coprime 2) (hd : d ∣ x*(x+2)) :
    d ∣ scale96 x y + 2*reducedStep96 x y m ↔
      d ∣ Nat.gcd (tail95 y x 1) (y-x) := by
  let s := scale96 x y
  let u := upperScale97 x y
  let t := reducedStep96 x y m
  have he : d.Coprime (edge96 x) := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right x 2) ho
  have es : s*(y-x)=t*block95 x := scaleEq96 hx hxy hm
  have eu : u*(y-x)=t*block95 y := upperScaleEq97 hx hxy hm
  have localEq (hg : d ∣ y-x) : u ≡ s+2*t [MOD d] := by
    have hc := crossEq97 hxy es eu
    have hz : y+1 ≡ x+1 [MOD d] := ((Nat.modEq_iff_dvd' hxy.le).mpr hg).symm.add_right 1
    have hf : cross97 x y ≡ 3 [MOD d] := by
      unfold cross97
      have hh := ((((hz.mul_left (x+1)).add_left ((x+1)^2))).add (hz.pow 2))
      apply hh.trans
      rw [show (x+1)^2+(x+1)*(x+1)+(x+1)^2 = 3*x*(x+2)+3 by ring,
        mul_assoc]
      simpa only [zero_add] using
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 3)).add_right 3
    have hb := (hf.mul_left t).add_left s
    rw [←hc,show s+t*3=s+2*t+t by ring] at hb
    exact Nat.ModEq.add_right_cancel' t hb
  constructor
  · intro h
    have hc : d.Coprime t := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpt
      have hs : p∣s := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpt 2)).mp (hpd.trans h)
      have hm' := (hp.dvd_mul.mp hs).resolve_left (fun v => hp.ne_one (Nat.eq_one_of_dvd_coprimes he hpd v))
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (reducedCoprime97 hx hxy hm) hm' hpt)
    have h1 : d ∣ s*(y-x) := by
      rw [es,show block95 x=x*(x+2)*(x+1) by unfold block95; ring]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
    have h2 : d ∣ (s+2*t)*(y-x) := dvd_mul_of_dvd_left h _
    rw [add_mul] at h2
    have hg := (ho.mul_right hc).dvd_of_dvd_mul_left ((Nat.dvd_add_right h1).mp h2)
    exact Nat.dvd_gcd (he.dvd_of_dvd_mul_left (((localEq hg).dvd_iff (dvd_refl _)).mpr h)) hg
  rw [Nat.dvd_gcd_iff]
  rintro ⟨hn,hg⟩
  exact ((localEq hg).dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right hn _)

end Stage97
