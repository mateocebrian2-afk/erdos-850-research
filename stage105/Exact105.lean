import Together105

/-! A prime above five shared with the upper block can occur in the
quotient only at exact tripling of the multiplicity. -/
namespace Stage105
open Stage95 Stage96
set_option maxHeartbeats 1300000

private theorem coeff105 {x i p : ℕ} (hx : 6≤x) (hi : i≤2)
    (hp : 5<p) (ha : p∣x+i) : ¬p∣5*(x+1)^2-1 := by
  intro hw
  have he : 5*(x+1)^2-1+1=5*(x+1)^2 := Nat.sub_add_cancel (by nlinarith)
  have he' : 5*(x+1)^2-1=5*x*(x+2)+4 := by apply Nat.sub_eq_of_eq_add; ring
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [he'] at hw
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 5) (x+2))).mp hw
    have := Nat.le_of_dvd (by decide : 0<4) this
    omega
  · have hh := dvd_mul_of_dvd_right (ha.trans (dvd_pow_self _ (by decide : 2≠0))) 5
    rw [←he] at hh
    have := Nat.le_of_dvd (by decide : 0<1) ((Nat.dvd_add_right hw).mp hh)
    omega
  rw [he'] at hw
  have := (Nat.dvd_add_right (dvd_mul_of_dvd_right ha (5*x))).mp hw
  have := Nat.le_of_dvd (by decide : 0<4) this
  omega

theorem excessDvd105 {x y i p : ℕ} (hx : 0<x) (hxy : x<y) (hi : i≤2)
    (hv : 3*(x+i).factorization p < (y+i).factorization p) : p∣tail95 y x 3 := by
  have ha : x+i≠0 := by omega
  have hb : y+i≠0 := by omega
  have hd : p∣part95 (y+i) (x+i) 3 := by
    apply Nat.dvd_of_factorization_pos
    simp only [part95,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hb (pow_ne_zero 3 ha),Finsupp.tsub_apply,Finsupp.inf_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    omega
  unfold tail95
  interval_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  exact dvd_mul_of_dvd_right hd _

theorem exactTriple105 {x y c i p : ℕ} (hx : 6≤x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (hc : block95 y*c=edge96 x * tail95 y x 3 * form105 (x+1) (y+1))
    (hi : i≤2) (hp : p.Prime) (h5 : 5<p) (hb : p∣y+i) (hd : p∣c) :
    (y+i).factorization p = 3*(x+i).factorization p := by
  have hs : ¬p∣edge96 x := by
    intro he
    have := Nat.le_of_dvd (by decide : 0<2) (he.trans (Nat.gcd_dvd_right _ 2))
    omega
  rcases lt_trichotomy ((y+i).factorization p) (3*(x+i).factorization p) with hl|he|hg
  · obtain ⟨h,_,hf⟩ := factorLift105 hx hxy hi
    have hh := reduced105 (by omega) hc
    rw [hf,mul_add] at hh
    let k := (y+i).factorization p
    have hk : p^(k+1)∣(x+i)^3 := by
      apply (hp.pow_dvd_iff_le_factorization (by positivity)).mpr
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact hl
    have ht : common105 x y i ∣ product105 x y := by
      unfold product105
      interval_cases i
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact dvd_mul_left _ _
    have hg : p^k ∣ common105 x y i := Nat.dvd_gcd
      ((hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl)
      ((pow_dvd_pow p (Nat.le_succ k)).trans hk)
    have hq : p^(k+1)∣product105 x y*c := by
      rw [pow_succ]
      exact mul_dvd_mul (hg.trans ht) hd
    rw [hh] at hq
    have hv := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk h) (edge96 x))).mp hq
    let W := 5*(x+1)^2-1
    rw [show edge96 x*((y+i)*W)=(y+i)*(edge96 x*W) by ring] at hv
    have ha := (upperInclusion95 hxy).mpr hu i hi p hp hb
    have hn : ¬p∣edge96 x*W := by
      intro hw
      exact coeff105 hx hi h5 ha ((hp.dvd_mul.mp hw).resolve_left hs)
    have hn0 : edge96 x*W ≠ 0 := fun he => hn (he.symm ▸ dvd_zero p)
    have hv' := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by omega) hn0)).mp hv
    rw [Nat.factorization_mul (by omega) hn0,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn] at hv'
    unfold k at hv'
    omega
  · exact he
  have h := (Nat.dvd_gcd (excessDvd105 (by omega) hxy hi hg) hd).trans
    (copRise105 hx hxy hu hc)
  have := Nat.le_of_dvd (by decide : 0<5) ((hp.dvd_mul.mp h).resolve_left hs)
  omega
end Stage105
