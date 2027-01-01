import Boost85

namespace Stage89
open Cubic850 Stage79 Stage80 Stage81 Real Finset
set_option maxHeartbeats 1600000

/-- Different first indices live in different residue classes modulo u. -/
private theorem fiveInjective89 {u s : ℕ} (hu : 9 ≤ u) (hs : s.Coprime u) :
    Function.Injective (fun w : Fin 5 × ℕ => u*w.2+s*w.1.val) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  change u*j+s*i.val = u*j'+s*i'.val at h
  have he : s*i.val ≡ s*i'.val [MOD u] :=
    (Nat.ModEq.self_mul_add (a:=j) (b:=s*i.val)).symm.trans
      (h ▸ Nat.ModEq.self_mul_add (a:=j') (b:=s*i'.val))
  have hi := (Nat.ModEq.cancel_left_of_coprime hs.symm.gcd_eq_one he).eq_of_lt_of_lt
    (by omega) (by omega)
  rw [hi] at h
  exact Prod.ext (Fin.ext hi) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) (Nat.add_right_cancel h))

/-- The five columns are x^i z^(m-j) for 0 ≤ i ≤ 4 and 0 ≤ j ≤ m.
    The first m levels are preserved by the translation in subset81. -/
theorem invSlots89 {u s m : ℕ} {x z R M : ℤ}
    (hu : 9 ≤ u) (hu' : u ≤ 21) (hs : s.Coprime u) (hs' : s < u)
    (hx : R^s ≡ x [ZMOD M]) (hz : R^u*z ≡ 1 [ZMOD M]) :
    ∃ (E S : Finset ℕ) (f : ℕ → ℤ),
      S.card=5*m ∧ (∃ i ∈ E, f i≠0) ∧ S ⊆ E ∧ E ⊆ range (21*m+84+1) ∧
      (∀ a ∈ S, a+u ∈ E ∧ z * f (a+u)=f a) ∧
      (∀ a ∈ E, R^(u*m)*f a ≡ R^a [ZMOD M]) ∧
      (∀ a ∈ E, ∃ i j : ℕ, i≤4 ∧ j≤m ∧ f a=x^i*z^j) := by
  let F : Fin 5 × ℕ → ℕ := fun w => u*w.2+s*w.1.val
  let G : Fin 5 × ℕ → ℤ := fun w => x^w.1.val*z^(m-w.2)
  let f := Function.extend F G (fun _ => 0)
  have hi : Function.Injective F := fiveInjective89 hu hs
  have hf (i : Fin 5) (j : ℕ) : f (F (i,j)) = x^i.val*z^(m-j) := hi.extend_apply G _ (i,j)
  let grid (k : ℕ) := (univ ×ˢ range k).image F
  have mem {a k : ℕ} : a ∈ grid k ↔ ∃ i : Fin 5, ∃ j : ℕ, j<k ∧ F (i,j)=a := by
    simp [grid,Finset.mem_image]
  refine ⟨grid (m+1),grid m,f,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold grid; rw [card_image_of_injective _ hi,card_product,card_univ,
      Fintype.card_fin,card_range]
  · refine ⟨F (0,m),mem.mpr ⟨0,m,by omega,rfl⟩,?_⟩
    simp [hf]
  · intro a ha
    obtain ⟨i,j,hj,rfl⟩ := mem.mp ha
    exact mem.mpr ⟨i,j,by omega,rfl⟩
  · intro a ha
    obtain ⟨i,j,hj,rfl⟩ := mem.mp ha
    apply mem_range.mpr
    change u*j+s*i.val < 21*m+84+1
    have := Nat.mul_le_mul hu' (by omega : j ≤ m)
    have := Nat.mul_le_mul (by omega : s ≤ 21) (by omega : i.val ≤ 4)
    omega
  · intro a ha
    obtain ⟨i,j,hj,rfl⟩ := mem.mp ha
    have he : F (i,j)+u=F (i,j+1) := by simp only [F]; ring
    rw [he,hf,hf,mul_left_comm,←pow_succ',show m-(j+1)+1=m-j by omega]
    exact ⟨mem.mpr ⟨i,j+1,by omega,rfl⟩,rfl⟩
  · intro a ha
    obtain ⟨i,j,hj,rfl⟩ := mem.mp ha
    rw [hf]
    have H := liftRow79 (m:=m) (j:=j) (by omega) hz 1 (s*i.val)
    rw [one_mul,one_mul,pow_mul R s i.val] at H
    exact (((hx.symm.pow i.val).mul_right (z^(m-j))).mul_left (R^(u*m))).trans H
  · intro a ha
    obtain ⟨i,j,hj,rfl⟩ := mem.mp ha
    exact ⟨i.val,m-j,by omega,by omega,hf i j⟩

end Stage89
