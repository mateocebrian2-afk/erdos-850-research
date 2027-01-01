import Lift104

/-! Shift the two lift coefficients by multiples of the corresponding
upper entries to obtain a bound in terms of the lower center. -/
namespace Stage104
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

def shift104 (s t X i : ℕ) : ℤ := (s:ℤ)-t-((i:ℤ)-1)*(3*t*X)

private theorem numDvd104 (x y i : ℕ) : part95 (y+i) (x+i) 1 ∣ y+i :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem shiftDvd104 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    (risePart96 x y i 2:ℤ) ∣ shift104 s t (x+1) i := by
  let L := risePart96 x y i 2
  let t := reducedStep96 x y m
  let s := scale96 x y
  have hn : L ∣ part95 (y+i) (x+i) 1 := Nat.gcd_dvd_left _ _
  have hl : L ∣ (y-x)^2 := Nat.gcd_dvd_right _ _
  have h := (Nat.cast_dvd_cast hn : (L:ℤ) ∣ (part95 (y+i) (x+i) 1:ℤ)).trans
    (signedLift104 hx hxy hm hi)
  have ht : (L:ℤ) ∣ (t:ℤ)*((y-x:ℕ):ℤ)^2 :=
    dvd_mul_of_dvd_right (by rw [←Nat.cast_pow]; exact Nat.cast_dvd_cast hl) _
  have hv : (L:ℤ) ∣ linear104 s t (y-x) i := by
    simpa [s,t] using dvd_sub h ht
  have he : (L:ℤ) ∣ ((i:ℤ)-1)*(3*t*(y+i:ℕ)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Nat.cast_dvd_cast (hn.trans (numDvd104 x y i))) _) _
  change (L:ℤ) ∣ shift104 s t (x+1) i
  convert dvd_sub hv he using 1
  unfold linear104 shift104
  rw [Nat.cast_sub hxy.le]
  rcases hi with rfl|rfl <;> push_cast <;> ring

private theorem nonzeroShift104 {x y s t : ℕ} (hx : 0<x) (ht : 0<t)
    (he : s*(y-x)=t*block95 x) : s≠t+3*t*(x+1) := by
  intro h
  have hv : 3*(x+1)+1 ∣ block95 x := by
    refine ⟨y-x, Nat.mul_left_cancel ht ?_⟩
    rw [←he,h]; ring
  have hd : 3*(x+1)+1 ∣ 8 := by
    have hh := dvd_add (dvd_mul_of_dvd_right hv 27) (dvd_mul_right (3*(x+1)+1) 8)
    rw [show 27*block95 x + (3*(x+1)+1)*8 =
      8 + (3*(x+1)+1)*(9*x^2+15*x+6) by unfold block95; ring] at hh
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp hh
  have := Nat.le_of_dvd (by decide : 0<8) hd
  have hx1 : x=1 := by omega
  subst x
  exact (by decide : ¬7∣8) hd


def obstruction104 (s t X : ℕ) :=
  (((s:ℤ)-t)^2-(3*(t:ℤ)*X)^2).natAbs

theorem shiftProduct104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    0<obstruction104 s t (x+1) ∧
    risePart96 x y 0 2 * risePart96 x y 2 2 ∣ obstruction104 s t (x+1) := by
  let t := reducedStep96 x y m
  let s := scale96 x y
  have he : s*(y-x)=t*block95 x := scaleEq96 hx hxy hm
  have ht : 0<t := by
    have hs : 0<s := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (tailPos95 hx y 1)
    exact Nat.pos_of_mul_pos_right (b:=block95 x) (by rw [←he]; exact Nat.mul_pos hs (by omega))
  have hr := nonzeroShift104 hx ht he
  have h0 : 0<shift104 s t (x+1) 0 := by
    unfold shift104
    push_cast
    have h1 : (0:ℤ)<t := by exact_mod_cast ht
    have h2 : (0:ℤ)≤s := by positivity
    have h3 : (0:ℤ)≤(t:ℤ)*x := by positivity
    linarith
  have h2 : shift104 s t (x+1) 2 ≠ 0 := by
    intro h
    apply hr
    have hi : (s:ℤ)=(t:ℤ)+3*t*(x+1:ℕ) := by
      unfold shift104 at h
      push_cast at h ⊢
      linarith
    exact_mod_cast hi
  change 0<obstruction104 s t (x+1) ∧ _ ∣ obstruction104 s t (x+1)
  have heq : obstruction104 s t (x+1) =
      (shift104 s t (x+1) 0 * shift104 s t (x+1) 2).natAbs := by
    unfold obstruction104 shift104
    congr 1
    push_cast
    ring
  rw [heq]
  refine ⟨Int.natAbs_pos.mpr (mul_ne_zero h0.ne' h2),?_⟩
  rw [←Int.natCast_dvd,Nat.cast_mul]
  exact mul_dvd_mul (shiftDvd104 hx hxy hm (Or.inl rfl)) (shiftDvd104 hx hxy hm (Or.inr rfl))


private theorem split104 {x y : ℕ} (hx : 0<x) (hxy : x<y) (i : ℕ) :
    y+i = Nat.gcd (x+i) (y+i) * part95 (y+i) (x+i) 3 * risePart96 x y i 2 := by
  have hh := localCollapse95 (x:=y+i) (y:=x+i) (δ:=y-x) (by omega)
    (by omega) (Or.inr (by omega)) 2
  rw [mul_assoc,risePart96,hh,part95,pow_one,Nat.gcd_comm (x+i),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- A nonzero divisibility for both endpoint excesses simultaneously.
The bound uses the lower center even when the upper one is very large. -/
theorem shiftBound104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let t := reducedStep96 x y m
    let s := scale96 x y
    let A := x.gcd y * (x+2).gcd (y+2) *
      (part95 y x 3 * part95 (y+2) (x+2) 3) * obstruction104 s t (x+1)
    y*(y+2) ∣ A ∧ y*(y+2) ≤ A := by
  obtain ⟨hp,hd⟩ := shiftProduct104 hx hxy hm
  let G := x.gcd y * (x+2).gcd (y+2) * (part95 y x 3 * part95 (y+2) (x+2) 3)
  have hg : 0<G := Nat.mul_pos
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx) (Nat.gcd_pos_of_pos_left _ (by omega)))
    (Nat.mul_pos (partPos95 (by omega) _ _) (partPos95 (by omega) _ _))
  have he : y*(y+2) = G*(risePart96 x y 0 2 * risePart96 x y 2 2) := by
    have hh := congrArg₂ (· * ·) (split104 hx hxy 0) (split104 hx hxy 2)
    simp only [add_zero] at hh
    exact hh.trans (by unfold G; ring)
  rw [he]
  exact ⟨mul_dvd_mul (dvd_refl G) hd, Nat.mul_le_mul_left G (Nat.le_of_dvd hp hd)⟩
end Stage104
