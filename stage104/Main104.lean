import Balance104
import Strict104

/-! Localized certificates and simultaneous lower bounds. -/
namespace Stage104
open Stage95 Stage96 Stage97 Stage98 Stage103
set_option maxHeartbeats 2000000

theorem forcedEndpoint104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x) (hd : x+1∣(y+1)^2) :
    ∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p∣x+i ∧
      3*(x+i).factorization p < (y+i).factorization p := by
  by_contra hn
  have hh (i : ℕ) (hi : i=0 ∨ i=2) : y+i ∣ (x+i)^3 := by
    by_contra h
    obtain ⟨p,hp,hdp,hj⟩ := witness103 (by omega : 0<y+i) (by omega : 0<x+i)
      (show ¬(y+i)^1 ∣ (x+i)^3 by simpa)
    rw [one_mul] at hj
    exact hn ⟨i,p,hi,hp,(upperInclusion95 hxy).mpr hu i (by omega) p hp hdp,hj⟩
  exact noBothEndpoints104 hx hxy hu hd (hh 0 (Or.inl rfl)) (hh 2 (Or.inr rfl))

theorem endpointEscape104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : upperRad95 y∣y-x)
    (hl : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ 2*(y+1).factorization p)
    (h0 : y∣x^3) (h2 : y+2∣(x+2)^3) :
    ∃ p : ℕ, p∣x+1 ∧ ¬p∣y+1 ∧ Escape96 x y p := by
  have hd : ¬ x+1 ∣ (y+1)^2 := fun hd => noBothEndpoints104 hx hxy hu hd h0 h2
  obtain ⟨p,hp,he,hj⟩ := witness103 (by omega : 0<x+1) (by omega : 0<y+1)
    (show ¬(x+1)^1∣(y+1)^2 by simpa)
  rw [one_mul] at hj
  have hv : ¬p∣y+1 := fun hh => (hl p hp hh).not_gt hj
  exact ⟨p,he,hv,siteEscape96 hxy (by decide : 1≤2) hp he hv⟩

theorem quantitativeEscape104 {x y E B : ℕ} (hxy : x<y)
    (hu : upperRad95 y∣y-x) (he : 0<E) (hb : 0<B)
    (h0 : y∣E*x^3) (h2 : y+2∣E*(x+2)^3)
    (hl : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ B.factorization p+(y+1).factorization p)
    (hs : 6*E*B^2 ≤ (x+1)^2) (ht : 2*E*(x+1)^2*B^2 ≤ (y+1)^2) :
    ∃ p : ℕ, p∣x+1 ∧ ¬p∣y+1 ∧ Escape96 x y p := by
  by_contra hn
  have hd : x+1 ∣ B*(y+1) := by
    apply (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mp
    rw [Nat.factorization_mul hb.ne' (by omega)]
    intro p
    rw [Finsupp.add_apply]
    by_cases h : (x+1).factorization p=0
    · rw [h]; omega
    have hv : p∈(x+1).primeFactors :=
      (show p∈(x+1).factorization.support from Finsupp.mem_support_iff.mpr h)
    obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp hv
    apply hl p hp
    by_contra hnp
    exact hn ⟨p,hdp,hnp,siteEscape96 hxy (by decide : 1≤2) hp hdp hnp⟩
  let G := (x+1).gcd (y+1)
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have he1 : loss104 x y ∣ B*gain104 x y := by
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [mul_left_comm G B]
    unfold G loss104 gain104
    rw [(reduce98 (x+1) (y+1)).1,(reduce98 (x+1) (y+1)).2]
    exact hd
  have hcop := (reducedPos98 (by omega : 0<x+1) (by omega : x+1<y+1)).2.2
  have hw := Nat.pow_le_pow_left (Nat.le_of_dvd hb (hcop.dvd_of_dvd_mul_right he1)) 2
  rcases centerBridge104 hxy hu he h0 h2 with h|h
  · exact h.not_ge ((Nat.mul_le_mul_left _ hw).trans hs)
  exact h.not_ge ((Nat.mul_le_mul_left _ hw).trans ht)

/-- The imbalance S₃ · R₂(center) is necessarily large on either
side of the square. No cap on valuations in any of the rows. -/
theorem global104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let W := tail95 y x 3 * part95 (x+1) (y+1) 2
    let t := reducedStep96 x y m
    (x+1)^2*t^3 < 12*W^2 ∨ (y+1)^2*t^3 < 4*(x+1)^2*W^2 := by
  let d := loss104 x y
  let h := central104 x y 1
  let A := part95 (x+1) (y+1) 2
  let S := tail95 y x 3
  let t := reducedStep96 x y m
  have hf : d=A*h := by
    have hl := localCollapse95 (x:=x+1) (y:=y+1) (δ:=y-x) (by omega) (by omega)
      (Or.inl (by omega)) 1
    rw [pow_one,Nat.gcd_comm (part95 _ _ _)] at hl
    unfold h central104
    rw [pow_one]
    exact hl.symm
  have hc : h^2*t^3 < 2*S :=
    (centerCost104 hx hxy hm 1).1.trans_le (Nat.mul_le_mul_right _ (Nat.gcd_le_right _ (by decide)))
  have ht : 0<t := by
    have h1 := upperScaleEq97 hx hxy hm
    have h2 : 0<upperScale97 x y := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (tailPos95 (hx.trans hxy) x 1)
    exact Nat.pos_of_mul_pos_right (b:=block95 y) (by unfold t; rw [←h1]; exact Nat.mul_pos h2 (by omega))
  have hs : 0<S := tailPos95 (by omega) _ _
  have h0 : y∣S*x^3 := by
    have hdiv : part95 y x 3∣S := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hv := mul_dvd_mul hdiv (Nat.gcd_dvd_right y (x^3))
    rwa [part95,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hv
  have h2 : y+2∣S*(x+2)^3 := by
    have hdiv : part95 (y+2) (x+2) 3∣S := dvd_mul_left _ _
    have hv := mul_dvd_mul hdiv (Nat.gcd_dvd_right (y+2) ((x+2)^3))
    rwa [part95,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hv
  have hu : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  rcases centerBridge104 hxy hu hs h0 h2 with hb|hb
  · left
    calc
      _ < 6*S*d^2*t^3 := Nat.mul_lt_mul_of_pos_right hb (pow_pos ht _)
      _ = 6*S*A^2*(h^2*t^3) := by rw [hf]; ring
      _ ≤ 6*S*A^2*(2*S) := Nat.mul_le_mul_left _ hc.le
      _ = _ := by unfold A S; ring
  right
  calc
    _ < 2*S*(x+1)^2*d^2*t^3 := Nat.mul_lt_mul_of_pos_right hb (pow_pos ht _)
    _ = 2*S*(x+1)^2*A^2*(h^2*t^3) := by rw [hf]; ring
    _ ≤ 2*S*(x+1)^2*A^2*(2*S) := Nat.mul_le_mul_left _ hc.le
    _ = _ := by unfold A S; ring
end Stage104
