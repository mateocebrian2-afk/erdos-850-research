import Cota29
namespace Cubic850.Interp20
open Matrix Polynomial Finset
variable {W H t u : ℕ}
set_option maxHeartbeats 900000 in
theorem variable_no_relation (k : Fin W → ℕ) (hk : ∀ b, 0 < k b)
    (J : Fin H → ℕ) (hj : ∀ l,W ≤ J l) (hc : ∑ b, k b ≤ ∑ l,(J l-W+1))
    (v w : Fin W → ℚ) (P : Fin W → ℚ[X])
    (hinj : Function.Injective v) (hv : ∀ b, v b ≠ 0) (hw' : ∀ b, w b ≠ 0)
    (hdeg : ∀ b, (P b).natDegree < k b)
    (g : Fin H → ℕ)
    (hnodes : Function.Injective (fun z : (l : Fin H) × Fin (J l-W+1) =>
      t*z.1.val+u*(g z.1 + z.2.val)))
    (hrel : ∀ l : Fin H, ∀ m < J l,
      ∑ b, (P b).eval (↑(t*l.val+u*(g l+m))) * (w b^l.val * v b^(g l+m)) = 0) :
    ∀ b, P b = 0 := by
  intro b
  by_contra hb
  let Q : Fin W → ℚ[X] := fun c => if P c = 0 then 1 else P c
  have hn : ∀ c, Q c ≠ 0 := by intro c;unfold Q;split <;> simp_all
  have hdQ : ∀ c, (Q c).natDegree < k c := by
    intro c
    unfold Q
    split
    · simpa only [natDegree_one] using hk c
    · exact hdeg c
  obtain ⟨hd,hne⟩ := translated_det v Q u hinj hv hn
  have hcard : (∑ c, (Q c).natDegree) < ∑ l,(J l-W+1) := by
    refine lt_of_lt_of_le ?_ hc
    exact Finset.sum_lt_sum_of_nonempty ⟨b,mem_univ _⟩ (fun c _ => hdQ c)
  apply hne
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun z : (l : Fin H) × Fin (J l-W+1) => (↑(t*z.1.val+u*(g z.1 + z.2.val)) : ℚ))
  · exact Nat.cast_injective.comp hnodes
  · intro z
    obtain ⟨l,m⟩ := z
    let x : ℚ := ↑(t*l.val+u*(g l+m.val))
    let y : Fin W → ℚ := fun c => if P c = 0 then 0 else
        w c^l.val * v c^(g l+m.val)
    have hy : y ≠ 0 := by
      intro he
      have hyn : y b = 0 := congrFun he b
      rw [show y b = _ from if_neg hb] at hyn
      exact mul_ne_zero (pow_ne_zero _ (hw' b)) (pow_ne_zero _ (hv b)) hyn
    change evalRingHom x _ = 0
    rw [RingHom.map_det]
    by_contra hb'
    apply hy
    apply Matrix.eq_zero_of_mulVec_eq_zero hb'
    funext a
    change (∑ c, (evalRingHom x (translated v Q u a c)) * y c) = 0
    have hm' := grid_shift (hj l) m.isLt a.isLt
    refine Eq.trans ?_ (hrel l (m.val+a.val) hm')
    apply sum_congr rfl
    intro c _
    by_cases hz : P c = 0
    · simp [y,hz]
    simp only [translated, of_apply, coe_evalRingHom, eval_mul, eval_C,
      eval_comp, eval_add, eval_X, x, y, Q, if_neg hz, mul_add, add_assoc,
      Nat.cast_add, pow_add]
    ring
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hd.trans_lt hcard


noncomputable def variable_mat (t u : ℕ) (U V : ℚ) (k : Fin W → ℕ) (g : Fin H → ℕ) (J : Fin H → ℕ) :
    Matrix (Row k) ((l : Fin H) × Fin (J l)) ℚ :=
  Matrix.of fun i z =>
    ((t*z.1.val + u*(g z.1 + z.2.val)).choose i.2.val : ℚ) *
    (V^z.1.val * U^(g z.1 + z.2.val))^i.1.val

theorem variable_independent (U V : ℚ) (hu : 1 < |U|) (hv : V ≠ 0)
    (k : Fin W → ℕ) (hk : ∀ b, 0 < k b)
    (J : Fin H → ℕ) (hj : ∀ l,W ≤ J l) (hc : ∑ b, k b ≤ ∑ l,(J l-W+1))
    (g : Fin H → ℕ)
    (hnodes : Function.Injective (fun z : (l : Fin H) × Fin (J l-W+1) =>
      t*z.1.val+u*(g z.1 + z.2.val))) :
    LinearIndependent ℚ (variable_mat t u U V k g J).row := by
  have hU : U ≠ 0 := by
    intro he
    rw [he,abs_zero] at hu
    norm_num at hu
  have hinj : Function.Injective (fun b : Fin W => U^b.val) := by
    intro a b he
    have hh := congrArg (fun y : ℚ => |y|) he
    simp only [abs_pow] at hh
    exact Fin.ext ((pow_right_strictMono₀ hu).injective hh)
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let P : Fin W → ℚ[X] := fun b => poly (fun f => a ⟨b,f⟩)
  have he : ∀ b, P b = 0 := by
    refine variable_no_relation k hk J hj hc (fun b => U^b.val) (fun b => V^b.val) P hinj
      (fun _ => pow_ne_zero _ hU) (fun _ => pow_ne_zero _ hv)
      (fun b => poly_degree _ (hk b)) g hnodes ?_
    intro l m hm
    have hh := congrFun ha ⟨l,⟨m,hm⟩⟩
    rw [Finset.sum_apply,Fintype.sum_sigma] at hh
    apply Eq.trans _ hh
    apply sum_congr rfl
    intro b _
    dsimp only [P]
    rw [poly_eval,sum_mul]
    apply sum_congr rfl
    intro f _
    simp only [Pi.smul_apply,smul_eq_mul, Matrix.row, variable_mat, of_apply, mul_pow, ←pow_mul]
    rw [Nat.mul_comm b.val, Nat.mul_comm b.val]
    ring
  exact poly_zero _ (he i.1) i.2


/-- For variable heights the nodes remain distinct as soon as H ≤ u. -/
theorem variable_nodes (hc : Nat.Coprime t u) (hh : H ≤ u) (g J : Fin H → ℕ) :
    Function.Injective (fun z : (l : Fin H) × Fin (J l) => t*z.1.val+u*(g z.1 + z.2.val)) := by
  rintro ⟨l,m⟩ ⟨l',m'⟩ he
  obtain ⟨hl,hm⟩ := node_noncollision hc hh l.isLt l'.isLt he
  have := Fin.ext hl
  subst l'
  have heq : m = m' := Fin.ext (Nat.add_left_cancel hm)
  subst m'
  rfl

end Cubic850.Interp20
#print axioms Cubic850.Interp20.variable_independent
