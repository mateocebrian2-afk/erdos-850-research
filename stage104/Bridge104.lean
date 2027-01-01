import Endpoint104
import Nonzero104

/-! A quadratic congruence couples endpoint rises to the center.
Use naturals on both sides to avoid truncating any signed remainder. -/
namespace Stage104
open Stage95 Stage96 Stage98
set_option maxHeartbeats 2400000

theorem bridgeResidue104 {G d n T C : ℕ} (hn : d<n)
    (ht : T+1=G^2*n^2) (hm : T∣C*(n-d)^3) :
    C*(3*n^2+6*d^2) ≡ C*(8*n*d+G^2*d^4) [MOD T] := by
  have hc : T.Coprime (n^2) := by
    have hh : T.Coprime (T+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right T)
    exact hh.of_dvd_right (by rw [ht]; exact dvd_mul_left _ _)
  apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
  have he : n^2*(3*n^2+6*d^2)+d^4*T =
      n^2*(8*n*d+G^2*d^4)+(3*n+d)*(n-d)^3 := by
    have e := congrArg (· * d^4) ht
    dsimp only at e
    have ha : n=n-d+d := (Nat.sub_add_cancel hn.le).symm
    generalize n-d=z at *
    rw [ha] at e ⊢
    linarith only [e]
  have h1 := (dvd_mul_left T (C*d^4)).modEq_zero_nat
  have h2 := (dvd_mul_of_dvd_right hm (3*n+d)).modEq_zero_nat
  calc
    _ = n^2*(C*(3*n^2+6*d^2))+0 := by ring
    _ ≡ n^2*(C*(3*n^2+6*d^2))+(C*d^4)*T [MOD T] := h1.symm.add_left _
    _ = C*(n^2*(3*n^2+6*d^2)+d^4*T) := by ring
    _ = n^2*(C*(8*n*d+G^2*d^4))+(3*n+d)*(C*(n-d)^3) := by rw [he]; ring
    _ ≡ _ [MOD T] := by simpa only [add_zero] using h2.add_left (n^2*(C*(8*n*d+G^2*d^4)))

theorem bridgeBound104 {G d n T C : ℕ} (hd : 0<d) (hn : d<n)
    (ht : T+1=G^2*n^2) (he : 0<C) (hm : T∣C*(n-d)^3)
    (hne : 3*n^2+6*d^2 ≠ 8*n*d+G^2*d^4) :
    G^2<3*C ∨ n^2<C*d^4 := by
  have hr := bridgeResidue104 hn ht hm
  have h1 : 8*n*d+2≤3*n^2+6*d^2 := by
    have hh : 0≤((n : ℤ)-2*d)^2 := sq_nonneg _
    have hj : 1≤((n : ℤ)-d)^2 := by
      have ha : 1≤(n : ℤ)-d := by omega
      nlinarith
    have : 8*(n : ℤ)*d+2≤3*(n : ℤ)^2+6*(d : ℤ)^2 := by linarith
    exact_mod_cast this
  have h2 : 6*d^2+2≤8*n*d := by
    have hu := Nat.mul_le_mul_right d hn.le
    have hp : 1≤d^2 := by exact Nat.pow_pos hd
    nlinarith
  rcases lt_or_gt_of_ne hne with h|h
  · right
    have ha := Nat.mul_lt_mul_of_pos_left h he
    have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt ha) ((Nat.modEq_iff_dvd' ha.le).mp hr)
    by_contra! hh
    have hv := Nat.mul_le_mul_left (G^2) hh
    have hw := Nat.mul_le_mul_left C h1
    nlinarith only [he,ht,hv,hw,show T + C*(3*n^2+6*d^2) ≤ C*(8*n*d+G^2*d^4) by omega]
  left
  have ha := Nat.mul_lt_mul_of_pos_left h he
  have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt ha) ((Nat.modEq_iff_dvd' ha.le).mp hr.symm)
  by_contra! hh
  have hv := Nat.mul_le_mul_right (n^2) hh
  have hw := Nat.mul_le_mul_left C h2
  nlinarith only [he,ht,hv,hw,show T + C*(8*n*d+G^2*d^4) ≤ C*(3*n^2+6*d^2) by omega,
    show 0≤C*(G^2*d^4) by omega]

theorem centralNonzero104 {x y : ℕ} (hxy : x<y) (hu : upperRad95 y∣y-x) :
    let G := (x+1).gcd (y+1)
    let d := loss104 x y
    let n := gain104 x y
    3*n^2+6*d^2 ≠ 8*n*d+G^2*d^4 := by
  let G := (x+1).gcd (y+1)
  let d := loss104 x y
  let n := gain104 x y
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : G*d=x+1 := (reduce98 _ _).1
  have ey : G*n=y+1 := (reduce98 _ _).2
  have hh := (upperInclusion95 hxy).mpr hu
  have hs : ∀ p : ℕ, p.Prime → p∣n → p∣G := by
    intro p hp hpn
    have hpY : p∣y+1 := by rw [←ey]; exact dvd_mul_of_dvd_right hpn _
    exact Nat.dvd_gcd (hh 1 (by decide) p hp hpY) hpY
  obtain ⟨hd,hn,hc⟩ := reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)
  dsimp only
  intro he
  obtain ⟨hg',hd',hn'⟩ := vanishing104 hg hd hn hc hs he
  change d=1 at hd'
  change n=3 at hn'
  rw [hg',hd'] at ex
  rw [hg',hn'] at ey
  have ht := hh 2 (by decide) 5 (by decide) (by omega)
  omega

theorem centerBridge104 {x y E : ℕ} (hxy : x<y) (hu : upperRad95 y∣y-x)
    (he : 0<E) (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3) :
    (x+1)^2 < 6*E*(loss104 x y)^2 ∨
    (y+1)^2 < 2*E*(x+1)^2*(loss104 x y)^2 := by
  let G := (x+1).gcd (y+1)
  let d := loss104 x y
  let n := gain104 x y
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : G*d=x+1 := (reduce98 _ _).1
  have ey : G*n=y+1 := (reduce98 _ _).2
  have ht : y*(y+2)+1=G^2*n^2 := by rw [←mul_pow,ey]; ring
  obtain ⟨hd,hn,_⟩ := reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)
  change 0<d at hd
  change d<n at hn
  rcases bridgeBound104 hd hn ht (by positivity : 0<2*E)
      (stepMultiple104 hxy h0 h2) (centralNonzero104 hxy hu) with h|h
  · left
    rw [←ex,mul_pow,show 6*E=3*(2*E) by ring]
    exact Nat.mul_lt_mul_of_pos_right h (by positivity)
  right
  calc
    _ = G^2*n^2 := by rw [←mul_pow,ey]
    _ < G^2*(2*E*d^4) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by rw [←ex]; unfold d; ring
end Stage104
