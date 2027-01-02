import Mathlib.Tactic
namespace EighthFiber850

theorem child_projects {l x y : ℤ} {k h : ℕ} (hk : k≤h)
    (hh : l^h ∣ x-y) : l^k ∣ x-y :=
  dvd_trans (pow_dvd_pow _ hk) hh

-- Logical rule used by the bitset fiber intersection.
theorem fiber_step_sound {A B C R : Type*}
    (P : C → Prop) (L : A → R → Prop) (M : B → R → Prop) (U : C → R → Prop)
    (a : A) (b : B) (c : C) (r : R)
    (hp : P c) (hl : L a r) (hm : M b r) (hu : U c r) :
    P c ∧ ∃ x, L a x ∧ M b x ∧ U c x := ⟨hp,r,hl,hm,hu⟩

theorem equal_labels_needed {G : Type*} [CommGroup G]
    (x u v : G) (h : x=u*v^8) (hv : v^408=1) :
    x^51=u^51 := by
  rw [h, mul_pow, ← pow_mul]
  norm_num
  rw [hv,mul_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem last_label_table : ((333:ℕ)^51)%409=378 ∧
    ((70:ℕ)^51)%409=378 ∧ ((109:ℕ)^51)%409=266 ∧
    ((288:ℕ)^51)%409=266 := by norm_num

-- Finite exact final contradiction. No floating point or untrusted native_decide.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_common_409 : ∀ m : Fin 409,
    ¬ ((((m.val+408)%409)^51)%409=378 ∧
       (m.val^51)%409=378 ∧ (((m.val+1)%409)^51)%409=266) := by
  decide

#print axioms child_projects
#print axioms fiber_step_sound
#print axioms equal_labels_needed
#print axioms last_label_table
#print axioms no_common_409
end EighthFiber850
