import Shift104

/-! Linear interpolation of all three rise congruences, including the center. -/
namespace Stage105
open Stage95 Stage96 Stage97 Stage104
set_option maxHeartbeats 1700000

def lin105 (s t X : ℕ) := s*(X^2+1)+t*(5*X^2-1)

private theorem riseUpper105 (x y i : ℕ) : risePart96 x y i 2 ∣ y+i :=
  (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

private theorem riseSquare105 {x y : ℕ} (hxy : x<y) (i : ℕ) :
    risePart96 x y i 2 ∣ (x+i)^2 := by
  let L := risePart96 x y i 2
  have ha : L ∣ y+i := riseUpper105 x y i
  have hb : L ∣ (y-x)^2 := Nat.gcd_dvd_right _ _
  have hh : (x+i)^2+(y+i)*(y-x)=(y-x)^2+(y+i)*(x+i) := by
    have hg : x+(y-x)=y := by omega
    generalize y-x=d at *
    rw [←hg]; ring
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_left ha _)).mp
    (hh.symm ▸ dvd_add hb (dvd_mul_of_dvd_left ha _))

theorem centerLift105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    (part95 (y+1) (x+1) 1:ℤ) ∣ (s:ℤ)-t+t*((y-x:ℕ):ℤ)^2 := by
  let t := reducedStep96 x y m
  let s := scale96 x y
  let u := upperScale97 x y
  have h : u+t=s+t*cross97 x y := crossEq97 hxy (scaleEq96 hx hxy hm) (upperScaleEq97 hx hxy hm)
  have he : (u:ℤ)+t=s+(t:ℤ)*cross97 x y := by exact_mod_cast h
  have hu : part95 (y+1) (x+1) 1 ∣ u :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hv : part95 (y+1) (x+1) 1 ∣ y+1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  convert dvd_sub (Nat.cast_dvd_cast hu : (part95 (y+1) (x+1) 1:ℤ)∣u)
    (dvd_mul_of_dvd_right (Nat.cast_dvd_cast hv) (3*(t:ℤ)*(x+1))) using 1
  change (s:ℤ)-t+t*((y-x:ℕ):ℤ)^2=_
  unfold cross97 at he
  rw [Nat.cast_sub hxy.le]
  push_cast at he ⊢
  linarith only [he]

private theorem atSlot105 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) :
    (risePart96 x y i 2:ℤ) ∣ shift104 (scale96 x y) (reducedStep96 x y m) (x+1) i := by
  rcases (show i=1 ∨ i=0 ∨ i=2 by omega) with rfl|h
  · have hc := (riseCongruences96 hx hxy (scaleEq96 hx hxy hm)).2
    have hd := Int.modEq_iff_dvd.mp (show (reducedStep96 x y m:ℤ) ≡ scale96 x y
        [ZMOD (risePart96 x y 1 2:ℤ)] from Int.natCast_modEq_iff.mpr hc.symm)
    simpa [shift104] using hd
  exact shiftDvd104 hx hxy hm h

theorem interpolate105 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i≤2) :
    risePart96 x y i 2 ∣ lin105 (scale96 x y) (reducedStep96 x y m) (x+1) := by
  let t := reducedStep96 x y m
  let X : ℤ := x+1
  have hs := atSlot105 hx hxy hm hi
  have hu : (risePart96 x y i 2:ℤ) ∣ ((x:ℤ)+i)^2 := by
    exact_mod_cast riseSquare105 hxy i
  have hv := dvd_add (dvd_mul_of_dvd_left hs (X^2+1))
    (dvd_mul_of_dvd_right hu (3*(t:ℤ)*(X*((i:ℤ)-1)+2*(1-((i:ℤ)-1)^2))))
  rw [←Int.natCast_dvd_natCast]
  convert hv using 1
  unfold lin105 shift104 X t
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by nlinarith : 1≤5*(x+1)^2)]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> push_cast <;> ring


private theorem edgeCop105 {x y : ℕ} (hxy : x<y) :
    (risePart96 x y 0 2).Coprime (risePart96 x y 2 2) := by
  have ha (j : ℕ) (h : 2∣risePart96 x y j 2) : 4∣y+j := by
    have hu := h.trans (riseUpper105 _ _ _)
    have hv := Nat.prime_two.dvd_of_dvd_pow (h.trans (riseSquare105 hxy j))
    have hg := Nat.dvd_gcd hu hv
    have hn : 2 ∣ part95 (y+j) (x+j) 1 := h.trans (Nat.gcd_dvd_left _ _)
    have ht := mul_dvd_mul hn hg
    unfold part95 at ht
    rw [pow_one,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at ht
    exact ht
  apply Nat.coprime_of_dvd
  intro p hp h0 h2
  have hv : p∣y := h0.trans (riseUpper105 _ _ _)
  have he : p∣2 := (Nat.dvd_add_right hv).mp (h2.trans (riseUpper105 _ _ _))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he
  have := ha 0 h0
  have := ha 2 h2
  omega

private theorem slotSplit105 {x y : ℕ} (hx : 0<x) (hxy : x<y) (i : ℕ) :
    part95 (y+i) (x+i) 3 * risePart96 x y i 2 = part95 (y+i) (x+i) 1 :=
  localCollapse95 (x:=y+i) (y:=x+i) (δ:=y-x) (by omega)
    (by omega) (Or.inr (by omega)) 2

theorem allLift105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let s := scale96 x y
    let t := reducedStep96 x y m
    let S := tail95 y x 3
    let N := tail95 y x 1
    N ∣ S*lin105 s t (x+1) := by
  have h01 : (risePart96 x y 0 2).Coprime (risePart96 x y 1 2) :=
    Nat.Coprime.of_dvd (riseUpper105 _ _ _) (riseUpper105 _ _ _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y))
  have h12 : (risePart96 x y 1 2).Coprime (risePart96 x y 2 2) :=
    Nat.Coprime.of_dvd (riseUpper105 _ _ _) (riseUpper105 _ _ _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+1)))
  have hh (i : ℕ) (hi : i≤2) := interpolate105 hx hxy hm hi
  have hd := ((edgeCop105 hxy).mul_left h12).mul_dvd_of_dvd_of_dvd
    (h01.mul_dvd_of_dvd_of_dvd (hh 0 (by decide)) (hh 1 (by decide))) (hh 2 (by decide))
  have he : tail95 y x 1 = tail95 y x 3 *
      (risePart96 x y 0 2 * risePart96 x y 1 2 * risePart96 x y 2 2) := by
    unfold tail95
    rw [←slotSplit105 hx hxy 1,←slotSplit105 hx hxy 2,
      ←show part95 y x 3 * risePart96 x y 0 2=part95 y x 1 from slotSplit105 hx hxy 0]
    ring
  dsimp only
  rw [he]
  exact mul_dvd_mul (dvd_refl _) hd


def form105 (X Y : ℕ) := X^5+5*X^2*Y-(5*X^3+Y)

private theorem formEq105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let s := scale96 x y
    let t := reducedStep96 x y m
    lin105 s t (x+1)*(y-x)=t*form105 (x+1) (y+1) := by
  let X := x+1
  let t := reducedStep96 x y m
  let s := scale96 x y
  have he : s*(y-x)=t*block95 x := scaleEq96 hx hxy hm
  have hh : form105 (x+1) (y+1) =
      block95 x*((x+1)^2+1)+(5*(x+1)^2-1)*(y-x) := by
    have hu : 5*(x+1)^2-1+1=5*(x+1)^2 := Nat.sub_add_cancel (by nlinarith)
    have hv : y=x+(y-x) := by omega
    unfold form105
    apply Nat.sub_eq_of_eq_add
    generalize y-x=d at *
    rw [hv]
    unfold block95
    nlinarith only [congrArg (· * d) hu]
  dsimp only
  rw [hh,lin105,add_mul,mul_right_comm (scale96 x y),he]
  ring

/-- All three shifted lifts give a single nonzero integer quotient.
The variables in the second identity only involve the two centers. -/
theorem quotientLift105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let s := scale96 x y
    let t := reducedStep96 x y m
    let S := tail95 y x 3
    let N := tail95 y x 1
    ∃ c : ℕ, 0<c ∧ N*c=S*lin105 s t (x+1) ∧
      block95 y*c=edge96 x*S*form105 (x+1) (y+1) := by
  let t := reducedStep96 x y m
  let s := scale96 x y
  let S := tail95 y x 3
  let N := tail95 y x 1
  obtain ⟨c,hc⟩ := allLift105 hx hxy hm
  have he : edge96 x*N*(y-x) = t*block95 y := upperScaleEq97 hx hxy hm
  have hp : 0<edge96 x := Nat.gcd_pos_of_pos_left _ hx
  have hn : 0<N := tailPos95 (hx.trans hxy) x 1
  have ht : 0<t := Nat.pos_of_mul_pos_right (b:=block95 y)
    (by rw [←he]; exact Nat.mul_pos (Nat.mul_pos hp hn) (by omega))
  have hs : 0<s := Nat.mul_pos hp (tailPos95 hx y 1)
  have hz : 0<lin105 s t (x+1) := by unfold lin105; positivity
  have hc' : N*c=S*lin105 s t (x+1) := hc.symm
  refine ⟨c,Nat.pos_of_mul_pos_left (a:=N) (by
    rw [hc']; exact Nat.mul_pos (tailPos95 (hx.trans hxy) x 3) hz),hc',?_⟩
  apply Nat.mul_left_cancel ht
  change t*(block95 y*c)=t*(edge96 x*S*form105 (x+1) (y+1))
  have hf : lin105 s t (x+1)*(y-x)=t*form105 (x+1) (y+1) := formEq105 hx hxy hm
  calc
    _ = edge96 x*(N*c)*(y-x) := by rw [←mul_assoc,←he]; ring
    _ = edge96 x*S*(lin105 s t (x+1)*(y-x)) := by rw [hc']; ring
    _ = _ := by rw [hf]; ring


/-- The quotient satisfies a congruence modulo the *entire* lower
denominator product, not just its part in the common difference. -/
theorem lossLift105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let E := edge96 x * tail95 y x 3
    let D := tail95 x y 1
    ∃ c : ℕ, 0<c ∧ block95 y*c=E*form105 (x+1) (y+1) ∧
      (cross97 x y-1)*c ≡ E*(5*(x+1)^2-1) [MOD D] := by
  let D := tail95 x y 1
  let E := edge96 x * tail95 y x 3
  let s := scale96 x y
  let u := upperScale97 x y
  let t := reducedStep96 x y m
  let B := cross97 x y-1
  let W := 5*(x+1)^2-1
  obtain ⟨c,hc,hv,hf⟩ := quotientLift105 hx hxy hm
  have hc' : 1≤cross97 x y := by unfold cross97; nlinarith
  have hu : u=s+t*B := by
    have hu' : u+t=s+t*cross97 x y :=
      crossEq97 hxy (scaleEq96 hx hxy hm) (upperScaleEq97 hx hxy hm)
    have hg : cross97 x y=B+1 := (Nat.sub_add_cancel hc').symm
    rw [hg,mul_add,mul_one] at hu'
    omega
  have hu' : u*c=E*(s*((x+1)^2+1)+t*W) := by
    unfold E u upperScale97
    rw [mul_assoc,hv,mul_assoc]
    rfl
  have hh : s*c+t*(B*c)=s*(E*((x+1)^2+1))+t*(E*W) := by
    rw [hu] at hu'
    calc
      _ = (s+t*B)*c := by ring
      _ = _ := hu'.trans (by ring)
  have ht : D.Coprime t := Nat.Coprime.of_dvd_left
    (dvd_mul_right _ _) (commonCoprime97 hx hxy hm)
  refine ⟨c,hc,hf,Nat.ModEq.cancel_left_of_coprime ht.gcd_eq_one ?_⟩
  have hs : s ≡ 0 [MOD D] := (show D ∣ s from dvd_mul_left _ _).modEq_zero_nat
  change t*(B*c) ≡ t*(E*W) [MOD D]
  have h1 := (hs.mul_right c).add_right (t*(B*c))
  have h2 := (hs.mul_right (E*((x+1)^2+1))).add_right (t*(E*W))
  rw [zero_mul,zero_add,hh] at h1
  rw [zero_mul,zero_add] at h2
  exact h1.symm.trans h2


theorem centerTest105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let E := edge96 x * tail95 y x 3
    let d := part95 (x+1) (y+1) 1
    ∃ c : ℕ, 0<c ∧ block95 y*c=E*form105 (x+1) (y+1) ∧
      c ≡ E+(y+1)^2*c [MOD d] ∧ c ≡ E [MOD d.gcd ((y+1)^2)] := by
  let E := edge96 x * tail95 y x 3
  let d := part95 (x+1) (y+1) 1
  obtain ⟨c,hc,hf,hu⟩ := lossLift105 hx hxy hm
  have hd : d∣tail95 x y 1 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hx' : d∣x+1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have he := Nat.ModEq.of_dvd hd hu
  have hh : c ≡ E+(y+1)^2*c [MOD d] := by
    have hu' := he.add (show c+E ≡ c+E [MOD d] from Nat.ModEq.refl _)
    have ha : 1≤cross97 x y := by unfold cross97; nlinarith
    have hb : 1≤5*(x+1)^2 := by nlinarith
    have h1 : (cross97 x y-1)*c+(c+E)=E+(y+1)^2*c+(x+1)*((x+1+(y+1))*c) := by
      have h := congrArg (·*c) (Nat.sub_add_cancel ha)
      unfold cross97 at h ⊢
      linarith only [h]
    have h2 : E*(5*(x+1)^2-1)+(c+E)=c+(x+1)*(5*E*(x+1)) := by
      linarith only [congrArg (E*·) (Nat.sub_add_cancel hb)]
    change (cross97 x y-1)*c+(c+E) ≡ E*(5*(x+1)^2-1)+(c+E) [MOD d] at hu'
    rw [h1,h2] at hu'
    have h3 := (hx'.modEq_zero_nat.mul_right ((x+1+(y+1))*c)).add_left (E+(y+1)^2*c)
    have h4 := (hx'.modEq_zero_nat.mul_right (5*E*(x+1))).add_left c
    rw [zero_mul,add_zero] at h3 h4
    exact h4.symm.trans (hu'.symm.trans h3)
  refine ⟨c,hc,hf,hh,?_⟩
  have h1 := Nat.ModEq.of_dvd (Nat.gcd_dvd_left d ((y+1)^2)) hh
  have h2 := ((Nat.gcd_dvd_right d ((y+1)^2)).modEq_zero_nat.mul_right c).add_left E
  rw [zero_mul,add_zero] at h2
  exact h1.trans h2


private theorem shortForm105 {X Y : ℕ} (hx : 1<X) (hxy : X<Y)
    (hy : 6*X^5≤Y^3) : form105 X Y < Y^3-Y := by
  have ht : 3*X≤Y := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    by_cases h : X=2
    · subst X
      by_contra! h
      have hh := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp h
      have := Nat.pow_le_pow_left (by omega : Y≤5) 3
      omega
    apply le_trans _ hy
    have hu := Nat.pow_le_pow_left (show 3≤X by omega) 2
    nlinarith only [Nat.mul_le_mul_right (X^3) hu,show 0≤X^3 by omega]
  have hs : 6*X^2 ≤ Y^2 := by
    have := Nat.pow_le_pow_left ht 2
    nlinarith
  have hu : X^5 + 5*X^2*Y ≤ Y^3 := by
    nlinarith only [hy,Nat.mul_le_mul_right Y hs]
  have hv : 0<X^3 := by positivity
  have hw : Y<Y^3 := by nlinarith [Nat.mul_le_mul_right (Y^2) hxy]
  unfold form105
  omega

/-- In the large-height range the same exact quotient is strictly
smaller than the cubic excess with its endpoint correction. -/
theorem centerCost105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hy : 6*(x+1)^5≤(y+1)^3) :
    let E := edge96 x * tail95 y x 3
    let h := Nat.gcd (part95 (x+1) (y+1) 1) ((y+1)^2)
    ∃ c : ℕ, 0<c ∧ block95 y*c=E*form105 (x+1) (y+1) ∧ c+h≤E := by
  let E := edge96 x * tail95 y x 3
  have he : 0<E := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (tailPos95 (hx.trans hxy) _ _)
  obtain ⟨c,hc,hf,_,hd⟩ := centerTest105 hx hxy hm
  have hl := shortForm105 (by omega : 1<x+1) (by omega : x+1<y+1) hy
  rw [show (y+1)^3-(y+1)=block95 y by
    apply Nat.sub_eq_of_eq_add; unfold block95; ring] at hl
  have hv : c<E := by
    apply Nat.lt_of_mul_lt_mul_left (a:=block95 y)
    rw [hf,mul_comm (block95 y)]
    exact Nat.mul_lt_mul_of_pos_left hl he
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hv) ((Nat.modEq_iff_dvd' hv.le).mp hd)
  exact ⟨c,hc,hf,by omega⟩

/-- The two endpoint factors alone divide a linear expression in the
scales, without the center constraint. -/
theorem linearEdges105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let s := scale96 x y
    let t := reducedStep96 x y m
    risePart96 x y 0 2 * risePart96 x y 2 2 ∣ 2*s+t+3*t*(x+1)^2 := by
  let t := reducedStep96 x y m
  let s := scale96 x y
  have hh (i : ℕ) (hi : i=0 ∨ i=2) : risePart96 x y i 2 ∣ 2*s+t+3*t*(x+1)^2 := by
    have hu : (risePart96 x y i 2:ℤ) ∣ ((x:ℤ)+i)^2 := by
      exact_mod_cast riseSquare105 hxy i
    have hv := dvd_add (dvd_mul_of_dvd_right (shiftDvd104 hx hxy hm hi) 2)
      (dvd_mul_of_dvd_right hu (3*(t:ℤ)))
    rw [←Int.natCast_dvd_natCast]
    convert hv using 1
    unfold shift104 s t
    rcases hi with rfl|rfl <;> push_cast <;> ring
  exact (edgeCop105 hxy).mul_dvd_of_dvd_of_dvd (hh 0 (Or.inl rfl)) (hh 2 (Or.inr rfl))

end Stage105
