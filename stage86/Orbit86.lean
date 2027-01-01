import Translate86
namespace Stage86
open Finset MvPolynomial
set_option maxHeartbeats 1200000
variable {p : ℕ} [Fact p.Prime] {ι : Type}

private theorem extend86 (P : (Fin 2 → ZMod p) → Prop)
    (u : Fin 2 → ZMod p) (h : ∀ x, P x → P (x+u))
    (x : Fin 2 → ZMod p) (hx : P x) (t : ZMod p) :
    P (x+t • u) := by
  have hn (n : ℕ) : P (x+(n:ZMod p) • u) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,←add_assoc]
      exact h _ ih
  simpa using hn t.val

/-- Two independent periods would transport any zero to every point. -/
theorem orbit86 (P : (Fin 2 → ZMod p) → Prop) (x y : Fin 2 → ZMod p)
    (hx : P x) (hy : ¬ P y) (S : Finset ι) (hS : S.Nonempty)
    (z : ι → Fin 2 → ZMod p)
    (hv : ∀ i ∈ S, ∀ j ∈ S, ∀ a, P a → P (a+(z i-z j))) :
    ∃ a b c : ZMod p, (a≠0 ∨ b≠0) ∧ ∀ i ∈ S, a*z i 0+b*z i 1=c := by
  obtain ⟨j,hj⟩ := hS
  by_cases he : ∀ i ∈ S, z i = z j
  · exact ⟨1,0,z j 0,Or.inl one_ne_zero,fun i hi => by simp [he i hi]⟩
  push Not at he
  obtain ⟨k,hk,hkj⟩ := he
  let u := z k-z j
  have hu : u 1 ≠ 0 ∨ -u 0 ≠ 0 := by
    by_contra! h
    apply hkj
    apply sub_eq_zero.mp
    change u = 0
    ext i
    fin_cases i
    · simpa using neg_eq_zero.mp h.2
    · exact h.1
  refine ⟨u 1,-u 0,u 1*z j 0+ -u 0*z j 1,hu,?_⟩
  intro i hi
  let v := z i-z j
  let D := u 0*v 1-u 1*v 0
  by_cases hd : D=0
  · dsimp [D,v] at hd
    linear_combination -hd
  let a := ((y 0-x 0)*v 1-(y 1-x 1)*v 0)/D
  let b := (u 0*(y 1-x 1)-u 1*(y 0-x 0))/D
  have he : x + a • u + b • v = y := by
    ext t
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,b]
      <;> field_simp <;> unfold D <;> ring
  have h1 := extend86 P u (hv k hk j hj) x hx a
  have h2 := extend86 P v (hv i hi j hj) _ h1 b
  rw [he] at h2
  exact (hy h2).elim

end Stage86
