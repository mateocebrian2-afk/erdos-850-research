import Local103

/-! The two endpoint cubic excesses constrain the center denominator.
The bounds do not assume equality of prime supports. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103
set_option maxHeartbeats 1800000

private theorem next104 (a : ℕ) : a.Coprime (a+1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem detGeom104 {x y E : ℕ} (hx : 0<x) (hxy : x<y)
    (h0 : y ∣ E*x^3) (h2 : y+2 ∣ E*(x+2)^3) :
    let X := x+1
    let Y := y+1
    let F := (x+2)^3*y - x^3*(y+2)
    0<F ∧ X.gcd Y ∣ F ∧ y*(y+2) ∣ E*F ∧
    F*Y < (6*X^2+2)*(y*(y+2)) ∧ y*(y+2) ∣ 2*E*(y-x)^3 := by
  let X := x+1
  let Y := y+1
  let F := (x+2)^3*y - x^3*(y+2)
  let T := y*(y+2)
  let Δ := y-x
  have hd : 0<Δ := by unfold Δ; omega
  have hy : y=x+Δ := by unfold Δ; omega
  have hp : x^3*(y+2)<(x+2)^3*y := by
    rw [hy]
    nlinarith [show 0<4*x^3+12*x^2+8*x+6*x^2*Δ+12*x*Δ+8*Δ by positivity]
  have he : F + x^3*(y+2)=(x+2)^3*y := Nat.sub_add_cancel hp.le
  have ht : F+2*X*(X^2+3)=(6*X^2+2)*Y := by
    unfold X Y
    linarith only [he]
  have hdiv : T ∣ E*F := by
    have hu := mul_dvd_mul (dvd_refl y) h2
    have hv := mul_dvd_mul h0 (dvd_refl (y+2))
    unfold T F
    rw [Nat.mul_sub,←mul_assoc,←mul_assoc,mul_comm (E*(x+2)^3)]
    exact Nat.dvd_sub hu hv
  refine ⟨Nat.sub_pos_of_lt hp,?_,hdiv,?_,?_⟩
  · have h : X.gcd Y ∣ F + 2*X*(X^2+3) := by
      rw [ht]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) _)).mp h
  · have h' : 6*X^2+2 < 2*X*(X^2+3) := by
      unfold X
      nlinarith [show 0<x^3 by positivity]
    have hu := Nat.le_mul_of_pos_right (2*X*(X^2+3)) (by unfold Y; omega : 0<Y)
    have hv := congrArg (· * Y) ht
    dsimp only at hv
    change F*Y < (6*X^2+2)*T
    have hw : (6*X^2+2)*Y*Y = (6*X^2+2)*T+(6*X^2+2) := by unfold Y T; ring
    rw [add_mul] at hv
    omega
  · have he' : E*F + 2*E*Y*T=2*E*Δ^3+6*E*X*T := by
      have hh := congrArg (E * ·) he
      dsimp only at hh
      unfold X Y T
      rw [hy] at hh ⊢
      linarith only [hh]
    have hh := dvd_add hdiv (dvd_mul_left T (2*E*Y))
    rw [he'] at hh
    exact (Nat.dvd_add_left (dvd_mul_left T (6*E*X))).mp hh


/-- The two complementary bounds come from a single cubic determinant.
The multiplier E can be any common multiple of the endpoint excesses. -/
theorem centerGeom104 {x y E : ℕ} (hx : 0<x) (hxy : x<y)
    (he : 0<E) (h0 : y ∣ E*x^3) (h2 : y+2 ∣ E*(x+2)^3) :
    let X := x+1
    let Y := y+1
    let g := X.gcd Y
    g*Y < E*(6*X^2+2) ∧ g^3 < 2*E*Y := by
  let X := x+1
  let Y := y+1
  let g := X.gcd Y
  let F := (x+2)^3*y - x^3*(y+2)
  let T := y*(y+2)
  have ht : 0<T := by unfold T; have := hx.trans hxy; positivity
  have hc : g.Coprime T := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _)
    ((next104 y).symm.mul_right (next104 (y+1)))
  obtain ⟨hp,hg,hd,hu,hv⟩ := detGeom104 hx hxy h0 h2
  change 0<F at hp
  change F*Y < (6*X^2+2)*T at hu
  constructor
  · have hl : g*T ≤ E*F := Nat.le_of_dvd (by positivity)
      (hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hg _) hd)
    apply Nat.lt_of_mul_lt_mul_right (a:=T)
    calc
      _ = g*T*Y := by ring
      _ ≤ E*F*Y := Nat.mul_le_mul_right _ hl
      _ < _ := by rw [mul_assoc,mul_assoc E (6*X^2+2)]; exact Nat.mul_lt_mul_of_pos_left hu he
  have hL : g∣y-x := by
    simpa using Nat.dvd_sub (Nat.gcd_dvd_right (x+1) (y+1)) (Nat.gcd_dvd_left (x+1) (y+1))
  have hl : g^3*T ≤ 2*E*(y-x)^3 := Nat.le_of_dvd
    (by have := Nat.sub_pos_of_lt hxy; positivity)
    ((hc.pow_left 3).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hL 3) _) hv)
  have hh : (y-x)^3 < Y*T := by
    have h := Nat.pow_lt_pow_left (show y-x<y by omega) (by decide : 3≠0)
    unfold Y T
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=T)
  rw [mul_assoc (2*E)]
  exact hl.trans_lt (Nat.mul_lt_mul_of_pos_left hh (by positivity))

theorem centerLossGeom104 {x y E : ℕ} (hx : 0<x) (hxy : x<y)
    (he : 0<E) (h0 : y ∣ E*x^3) (h2 : y+2 ∣ E*(x+2)^3) :
    let X := x+1
    let g := X.gcd (y+1)
    g^4 < 4*E^2*(3*X^2+1) ∧ X < 4*E*loss103 X (y+1)^2 := by
  let X := x+1
  let Y := y+1
  let g := X.gcd Y
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by unfold X; omega)
  have hy : 0<Y := by unfold Y; omega
  have hx' : 1<X := by unfold X; omega
  obtain ⟨ha,hb⟩ := centerGeom104 hx hxy he h0 h2
  have hl : g^4 < 4*E^2*(3*X^2+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    calc
      _ = g*Y*g^3 := by ring
      _ < (E*(6*X^2+2))*(2*E*Y) := Nat.mul_lt_mul_of_pos_right ha (by positivity : 0<g^3)
          |>.trans_le (Nat.mul_le_mul_left _ hb.le)
      _ = _ := by ring
  refine ⟨hl,?_⟩
  let d := loss103 X Y
  have hd : d*g=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hs : g^2<4*E*X := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    calc
      _ = g^4 := by ring
      _ < _ := hl
      _ ≤ 4*E^2*(4*X^2) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a:=g^2)
  calc
    X*g^2 < X*(4*E*X) := Nat.mul_lt_mul_of_pos_left hs (by omega)
    _ = 4*E*d^2*g^2 := by rw [←hd]; ring


/-- The multiplier B covers losses at the primes of the *upper* center
only. A small B yields a missing prime specifically at the center. -/
theorem centerEscapeGeom104 {x y E B : ℕ} (hx : 0<x) (hxy : x<y)
    (he : 0<E) (h0 : y ∣ E*x^3) (h2 : y+2 ∣ E*(x+2)^3)
    (hb : 0<B)
    (hl : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ B.factorization p+(y+1).factorization p)
    (hs : 4*E*B^2 ≤ x+1) :
    ∃ p : ℕ, p∣x+1 ∧ ¬p∣y+1 ∧ Escape96 x y p := by
  by_contra hn
  have hd : x+1 ∣ B*(y+1) := by
    apply (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mp
    rw [Nat.factorization_mul hb.ne' (by omega)]
    intro p
    rw [Finsupp.add_apply]
    by_cases h : (x+1).factorization p=0
    · rw [h]; omega
    have hu : p∈(x+1).primeFactors :=
      (show p∈(x+1).factorization.support from Finsupp.mem_support_iff.mpr h)
    obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp hu
    apply hl p hp
    by_contra hnp
    exact hn ⟨p,hdp,hnp,siteEscape96 hxy (by decide : 1≤2) hp hdp hnp⟩
  let g := (x+1).gcd (y+1)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hu : loss103 (x+1) (y+1) ∣ B*((y+1)/g) := by
    apply (Nat.dvd_div_iff_mul_dvd (show g∣B*(y+1) from
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)).mpr _ |>.trans
    · exact dvd_of_eq (Nat.mul_div_assoc B (Nat.gcd_dvd_right (x+1) (y+1)))
    unfold g
    rw [mul_comm ((x+1).gcd (y+1)),loss103,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact hd
  have hv := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right hu
  have hw := Nat.le_of_dvd hb hv
  have ht := (centerLossGeom104 hx hxy he h0 h2).2
  exact ht.not_ge ((Nat.mul_le_mul_left (4*E) (Nat.pow_le_pow_left hw 2)).trans hs)
end Stage104
