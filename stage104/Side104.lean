import Geom104

/-! The two cubic differences at the adjacent pairs can be shifted
by three to detect the opposite endpoint gcd. -/
namespace Stage104
set_option maxHeartbeats 2000000

private theorem notSquare104 {x z : ℕ} (hx : 0<x)
    (hz : z^2=9*x^4+42*x^3+69*x^2+36*x+4) : False := by
  have hh (a : ℕ) (hl : a^2<z^2) (hu : z^2<(a+1)^2) : False := by
    have := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp hl
    have := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp hu
    omega
  by_cases h : x<4
  · interval_cases x
    · exact hh 12 (by omega) (by omega)
    · exact hh 28 (by omega) (by omega)
    exact hh 50 (by omega) (by omega)
  apply hh (3*x^2+7*x+3)
  · nlinarith
  nlinarith

private theorem notThree104 {x y : ℕ} (hx : 0<x)
    (h : (x+2)^3*(y+1) = (x+1)^3*(y+2)+3*((y+1)*(y+2))) : False := by
  let A := 6*(y+1)
  let B := 3*x^2+9*x+4
  rcases le_total A B with h1|h1
  · apply notSquare104 (z:=B-A) hx
    have hh := Nat.sub_add_cancel h1
    have he : (B-A)^2+2*A*B=A^2+B^2 := by nlinarith [congrArg (·^2) hh]
    unfold A B at he ⊢
    linarith only [he,h]
  apply notSquare104 (z:=A-B) hx
  have hh := Nat.sub_add_cancel h1
  have he : (A-B)^2+2*A*B=A^2+B^2 := by nlinarith [congrArg (·^2) hh]
  unfold A B at he ⊢
  linarith only [he,h]

private theorem joinSide104 {g T E W : ℕ} (_hp : 0<g) (hg : g.gcd T ∣ 2)
    (he : 0<E) (hw : 0<W) (h1 : g ∣ W) (h2 : T ∣ E*W) :
    g*T≤2*E*W := by
  have hl := Nat.lcm_dvd (dvd_mul_of_dvd_right h1 E) h2
  have hd := mul_dvd_mul hg hl
  rw [Nat.gcd_mul_lcm,←mul_assoc] at hd
  exact Nat.le_of_dvd (by positivity) hd

private theorem sideAux104 {g X Y a b E : ℕ} (hp : 0<g) (hx : 1<X) (ha : 0<a)
    (hab : a<b) (hl : a≤X) (hy : Y≤b+1) (he : 0<E)
    (hg : g.gcd (b*(b+1)) ∣ 2)
    (h0 : b∣E*a^3) (h1 : b+1∣E*(a+1)^3)
    (h : ∀ F : ℕ, F+a^3*(b+1)=(a+1)^3*b →
      g∣F+3*(b*(b+1)) ∨
       (F≠3*(b*(b+1)) ∧ g∣F-3*(b*(b+1)) ∧ g∣3*(b*(b+1))-F)) :
    g*Y ≤ 12*E*(X^2+Y) := by
  let T := b*(b+1)
  have hb : 0<b := by omega
  let F := (a+1)^3*b-a^3*(b+1)
  have ht : 0<T := by unfold T; positivity
  have hf : 0<F := by
    apply Nat.sub_pos_of_lt
    nlinarith [Nat.mul_le_mul_right (a^2) hab.le,show 0<a^2*b by positivity]
  have hv : F+a^3*(b+1)=(a+1)^3*b := Nat.sub_add_cancel (by unfold F at hf; omega)
  have hu : T∣E*F := by
    have hu := mul_dvd_mul (dvd_refl b) h1
    have hv := mul_dvd_mul h0 (dvd_refl (b+1))
    unfold T F
    rw [Nat.mul_sub,←mul_assoc,←mul_assoc,mul_comm (E*(a+1)^3)]
    exact Nat.dvd_sub hu hv
  have hj : g*T≤2*E*(F+3*T) := by
    rcases h F hv with h2|⟨hs,h2,h3⟩
    · exact joinSide104 hp hg he (by positivity) h2 (by rw [mul_add]; exact dvd_add hu (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
    change F≠3*T at hs
    rcases lt_or_gt_of_ne hs with hs|hs
    · apply (joinSide104 hp hg he (Nat.sub_pos_of_lt hs) h3 ?_).trans
      · exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_sub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) hu
    apply (joinSide104 hp hg he (Nat.sub_pos_of_lt hs) h2 ?_).trans
    · exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub]
    exact Nat.dvd_sub hu (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hk : F≤6*X^2*b := by
    have hw : 3*a^2+3*a+1≤6*X^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right b hw]
  have hq : F*Y≤6*X^2*T := by
    exact (Nat.mul_le_mul hk hy).trans (le_of_eq (by unfold T; ring))
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    _ = g*T*Y := by ring
    _ ≤ 2*E*(F+3*T)*Y := Nat.mul_le_mul_right _ hj
    _ = 2*E*(F*Y+3*T*Y) := by ring
    _ ≤ 2*E*(6*X^2*T+6*T*Y) := Nat.mul_le_mul_left _ (Nat.add_le_add hq (by nlinarith))
    _ = _ := by ring

theorem side104 {x y E i : ℕ} (hx : 0<x) (hxy : x<y) (he : 0<E)
    (hi : i=0 ∨ i=2) (h : ∀ j : ℕ, j≤2 → j≠i → y+j ∣ E*(x+j)^3) :
    (x+i).gcd (y+i) * (y+1) ≤ 12*E*((x+1)^2+(y+1)) := by
  have cop (u : ℕ) : u.Coprime (u+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)
  rcases hi with rfl|rfl
  · let g := x.gcd y
    have hgx : g∣x := Nat.gcd_dvd_left _ _
    have hgy : g∣y := Nat.gcd_dvd_right _ _
    have hg : g.gcd ((y+1)*(y+2)) ∣ 2 := by
      let z := g.gcd ((y+1)*(y+2))
      have hz : z∣y := (Nat.gcd_dvd_left _ _).trans hgy
      have hh := Nat.Coprime.of_dvd_left hz (cop y)
      exact (Nat.dvd_add_right hz).mp (hh.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _))
    apply sideAux104 (Nat.gcd_pos_of_pos_left _ hx) (by omega) (by omega : 0<x+1)
      (by omega : x+1<y+1) le_rfl (by omega) he hg
      (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide))
    intro F hf
    right
    have hh : F+x*(x^2)+y*(3*y+2)=3*((y+1)*(y+2))+x*(3*x*y+9*y+6) := by
      linarith only [hf]
    have hm : F ≡ 3*((y+1)*(y+2)) [MOD g] := by
      have h1 := (dvd_mul_of_dvd_left hgx (x^2)).modEq_zero_nat
      have h2 := (dvd_mul_of_dvd_left hgy (3*y+2)).modEq_zero_nat
      have h3 := (dvd_mul_of_dvd_left hgx (3*x*y+9*y+6)).modEq_zero_nat
      have hu := ((h1.add_left F).add h2).symm.trans (by rw [hh]; exact h3.add_left _ : F+x*(x^2)+y*(3*y+2) ≡ 3*((y+1)*(y+2))+0 [MOD g])
      simpa only [add_zero] using hu
    refine ⟨?_,?_,?_⟩
    · intro heq
      rw [heq, add_comm] at hf
      exact notThree104 (y:=y) hx hf.symm
    · rcases le_total F (3*((y+1)*(y+2))) with hl|hl
      · rw [Nat.sub_eq_zero_of_le hl]; exact dvd_zero _
      exact (Nat.modEq_iff_dvd' hl).mp hm.symm
    rcases le_total (3*((y+1)*(y+2))) F with hl|hl
    · rw [Nat.sub_eq_zero_of_le hl]; exact dvd_zero _
    exact (Nat.modEq_iff_dvd' hl).mp hm
  let g := (x+2).gcd (y+2)
  have hgx : g∣x+2 := Nat.gcd_dvd_left _ _
  have hgy : g∣y+2 := Nat.gcd_dvd_right _ _
  have hg : g.gcd (y*(y+1)) ∣ 2 := by
    let z := g.gcd (y*(y+1))
    have hz : z∣y+2 := (Nat.gcd_dvd_left _ _).trans hgy
    have hh := Nat.Coprime.of_dvd_left hz (cop (y+1)).symm
    exact (Nat.dvd_add_right (hh.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))).mp hz
  apply sideAux104 (Nat.gcd_pos_of_pos_left _ (by omega)) (by omega) hx hxy
    (by omega) le_rfl he hg
    (h 0 (by decide) (by decide)) (h 1 (by decide) (by decide))
  intro F hf
  left
  have hh : F+3*(y*(y+1))+((x+2)*((x+2)^2+9*(y+2))+(y+2)*2) =
      (x+2)*(3*(x+2)*(y+2)+6)+(y+2)*(3*(y+2)) := by
    linarith only [hf]
  exact (Nat.dvd_add_left (dvd_add (dvd_mul_of_dvd_left hgx _) (dvd_mul_of_dvd_left hgy _))).mp
    (by rw [hh]; exact dvd_add (dvd_mul_of_dvd_left hgx _) (dvd_mul_of_dvd_left hgy _))
end Stage104
