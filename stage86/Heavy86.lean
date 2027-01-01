import Translate86
namespace Stage86
open MvPolynomial Finset
set_option maxHeartbeats 1300000
variable {F ι : Type} [Field F]

/-- A degree-weighted pigeonhole principle. The incidence condition
    may be vanishing at a point or divisibility after translation. -/
theorem heavy86 (R : ι → MvPolynomial (Fin 2) F → Prop)
    (hu : ∀ i g, IsUnit g → ¬ R i g)
    (hm : ∀ i f g, R i (f*g) → R i f ∨ R i g)
    (A B : ℕ) {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0)
    (S : Finset ι) (hv : ∀ i ∈ S, R i f)
    (hs : A*f.totalDegree < B*S.card) :
    ∃ (g : MvPolynomial (Fin 2) F) (U : Finset ι), Irreducible g ∧
      g.totalDegree ≤ f.totalDegree ∧ U ⊆ S ∧
      (∀ i ∈ U, R i g) ∧ A*g.totalDegree < B*U.card := by
  classical
  induction f using WfDvdMonoid.induction_on_irreducible generalizing S with
  | zero => exact (hf rfl).elim
  | unit f h =>
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hs))
    exact (hu i f h (hv i hi)).elim
  | mul f g hn hg ih =>
    rw [totalDegree_mul_of_isDomain hg.ne_zero hn, mul_add] at hs
    let T := S.filter fun i => R i g
    have ht : T ⊆ S := filter_subset _ _
    have hc : (S \ T).card + T.card = S.card := card_sdiff_add_card_eq_card ht
    rw [totalDegree_mul_of_isDomain hg.ne_zero hn]
    by_cases h : A*g.totalDegree < B*T.card
    · exact ⟨g,T,hg,by omega,ht,fun i hi => (mem_filter.mp hi).2,h⟩
    have ha : ∀ i ∈ S \ T, R i f := by
      intro i hi
      obtain ⟨he,ha⟩ := mem_sdiff.mp hi
      exact (hm i _ _ (hv i he)).resolve_left fun hg => ha (mem_filter.mpr ⟨he,hg⟩)
    rw [← hc,mul_add] at hs
    obtain ⟨r,U,hr,hd,hsub,hv',hs'⟩ := ih hn _ ha (by omega)
    exact ⟨r,U,hr,by omega,hsub.trans sdiff_subset,hv',hs'⟩

theorem irrPos86 {g : MvPolynomial (Fin 2) F} (hg : Irreducible g) :
    0 < g.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : coeff 0 g ≠ 0 := by
    intro hn
    rw [hn,map_zero] at he
    exact hg.ne_zero he
  apply hg.not_isUnit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map (C (σ:=Fin 2))

end Stage86
