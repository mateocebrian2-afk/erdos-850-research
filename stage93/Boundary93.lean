import Square93
import Max93
import Box93
import Nine93

namespace Stage93
open Stage90 Stage91
set_option maxHeartbeats 2200000

theorem sixteen93 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → 3*y.factorization p ≤ 16*x.factorization p) :
    (upperPart90 x y)^16 ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  unfold upperPart90
  rw [Nat.factorization_pow, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  intro p
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have h := H p hp
    omega
  rw [Nat.factorization_eq_zero_of_not_prime y hp]
  simp

/-- If all increases are at most 16/3, the total excess is 4, 5 or 6.
    The two centers also have absolute upper bounds. -/
theorem residual93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    (excess90 x y = 4 ∨ excess90 x y = 5 ∨ excess90 x y = 6) ∧
    x+1 < 1635876000 ∧ y+1 < 2676090287376000000 := by
  have hx0 : 0 < x := by omega
  have hy : 0 < y := hx0.trans hxy
  have h2 : 2∣y → 2∣x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have hu := upperSquare91 hx0 hxy hY h2
  have ht := height93 hx hY H
  have hm := max93 hx0 hxy hY ht h2 H
  have D (i : ℕ) (hi : i≤2) := sixteen93 (by omega : 0<x+i) (by omega : 0<y+i) (H i hi)
  have he := box93 hx hxy hY hs hm D
  have h3 : 3 ≤ excess90 x y := by
    by_contra! h
    have hu' := hu.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show excess90 x y ≤ 2 by omega) 6))
    have hl := (Nat.pow_le_pow_left hx 2).trans hY
    omega
  have hn : excess90 x y ≠ 3 := by
    intro he3
    have hp := excessProduct91 h2
    rw [he3] at hp
    have hdiv := Nat.prime_three.dvd_mul.mp (dvd_of_eq hp)
    have ha : ∃ i : ℕ, i≤2 ∧ 3 ∣ upperPart90 (x+i) (y+i) := by
      rcases hdiv with h|h
      · rcases Nat.prime_three.dvd_mul.mp h with h|h
        · exact ⟨0,by decide,h⟩
        exact ⟨1,by decide,h⟩
      exact ⟨2,by decide,h⟩
    obtain ⟨i,hi,hd⟩ := ha
    have hc := (common91 (x:=x) hy).2
    rw [he3] at hc
    exact nine93 hy hi (hc i hi) ((pow_dvd_pow_of_dvd hd 16).trans (D i hi))
      (even91 hx hY rfl hc h2)
  have hU : y+1 < 2676090287376000000 :=
    hu.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 6))
  refine ⟨by omega,?_,hU⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact hY.trans_lt hU

/-- The strict 16/3 bound holds outside the remaining finite interval. -/
theorem outside93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (ht : 1635876000 ≤ x+1 ∨ 2676090287376000000 ≤ y+1) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      16*(x+i).factorization p < 3*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      3*(y+i).factorization p ≤ 16*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  obtain ⟨_,h1,h2⟩ := residual93 hx hxy hY hs H
  omega

/-- An equality witness must involve 2, 3 or 5. The only possible
    multiplicity pairs are (3,16) and (6,32). -/
theorem equality93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    ∃ i p t : ℕ, i≤2 ∧ p.Prime ∧ (p=2 ∨ p=3 ∨ p=5) ∧ (t=1 ∨ (t=2 ∧ p=2)) ∧
      p^t ∣ excess90 x y ∧ (x+i).factorization p = 3*t ∧ (y+i).factorization p = 16*t := by
  obtain ⟨i,p,hi,hp,hd,h⟩ := rise93 hx hxy hY hs
  have hh := H i hi p hp
  have hx' : 0 < x+i := by omega
  have hy' : 0 < y+i := by omega
  have hpos := hp.factorization_pos_of_dvd hx'.ne' hd
  let t := (y+i).factorization p - 5*(x+i).factorization p
  have hv : (upperPart90 (x+i) (y+i)).factorization p = t := by
    unfold upperPart90 t
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hy'.ne' (by positivity),Nat.factorization_pow]
    simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
    omega
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 (x+i) (y+i)) hy'
  have ht : 0<t := by unfold t; omega
  have hpe : p^t ∣ excess90 x y := by
    refine dvd_trans ((hp.pow_dvd_iff_le_factorization he.ne').mpr hv.ge) ?_
    unfold excess90
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  have he6 := (residual93 hx hxy hY hs H).1
  have h6 : p^t ≤ 6 := (Nat.le_of_dvd (by omega : 0 < excess90 x y) hpe).trans (by omega)
  have hlt : p ≤ 6 := (Nat.le_self_pow ht.ne' p).trans h6
  have hP : p=2 ∨ p=3 ∨ p=5 := by
    have := hp.two_le
    have h4 : p≠4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    have h6' : p≠6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    omega
  have hT : t=1 ∨ (t=2 ∧ p=2) := by
    have h2 : t≤2 := by
      by_contra! h3
      have := (Nat.pow_le_pow_left hp.two_le 3).trans
        ((Nat.pow_le_pow_right hp.pos (show 3≤t by omega)).trans h6)
      omega
    by_cases h1 : t=1
    · exact Or.inl h1
    have heq : t=2 := by omega
    rw [heq] at h6
    rcases hP with hp'|hp'|hp' <;> subst p <;> omega
  refine ⟨i,p,t,hi,hp,hP,hT,hpe,?_,?_⟩ <;> unfold t <;> omega

end Stage93
#print axioms Stage93.residual93
#print axioms Stage93.outside93
#print axioms Stage93.equality93
