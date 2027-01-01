import Divides79

namespace Stage81
open Finset Stage79
set_option maxHeartbeats 2400000

private def band81 (s m i q v : ℕ) :=
  (Icc q v).image (fun j => 3*(m-j)+s*i)

private def grid81 (s m n l q : ℕ) :=
  band81 s m 0 q m ∪ band81 s m 1 q n ∪ band81 s m 2 q l

private def slot81 (m n l i j : ℕ) :=
  (i=0 ∧ j≤m) ∨ (i=1 ∧ j≤n) ∨ (i=2 ∧ j≤l)

private theorem memGrid81 {s m n l q a : ℕ} :
    a ∈ grid81 s m n l q ↔
      ∃ i j : ℕ, q≤j ∧ slot81 m n l i j ∧ a=3*(m-j)+s*i := by
  simp only [grid81,band81,mem_union,mem_image,mem_Icc]
  constructor
  · rintro ((⟨j,⟨hj,hj'⟩,rfl⟩|⟨j,⟨hj,hj'⟩,rfl⟩)|⟨j,⟨hj,hj'⟩,rfl⟩)
    · exact ⟨0,j,hj,.inl ⟨rfl,hj'⟩,rfl⟩
    · exact ⟨1,j,hj,.inr (.inl ⟨rfl,hj'⟩),rfl⟩
    · exact ⟨2,j,hj,.inr (.inr ⟨rfl,hj'⟩),rfl⟩
  · rintro ⟨i,j,hj,hij,rfl⟩
    rcases hij with ⟨rfl,hj'⟩|⟨rfl,hj'⟩|⟨rfl,hj'⟩
    · exact .inl (.inl ⟨j,⟨hj,hj'⟩,rfl⟩)
    · exact .inl (.inr ⟨j,⟨hj,hj'⟩,rfl⟩)
    · exact .inr ⟨j,⟨hj,hj'⟩,rfl⟩

private theorem gridCard81 (s m n l : ℕ) (hs : s=1 ∨ s=2) (hn : n≤m) (hl : l≤m) :
    (grid81 s m n l 1).card = m+n+l := by
  have band (i v : ℕ) (hv : v≤m) : (band81 s m i 1 v).card=v := by
    unfold band81
    rw [card_image_of_injOn,Nat.card_Icc]
    · omega
    · intro a ha b hb he
      simp only [mem_coe,mem_Icc] at ha hb
      dsimp at he
      omega
  have sep (i j v w : ℕ) (hij : i<j) (hj : j≤2) :
      Disjoint (band81 s m i 1 v) (band81 s m j 1 w) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,he⟩ := mem_image.mp hb
    rcases hs with rfl|rfl <;> omega
  unfold grid81
  rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨sep 0 2 m l (by decide) le_rfl,sep 1 2 n l (by decide) le_rfl⟩),
    card_union_of_disjoint (sep 0 1 m n (by decide) (by decide)),
    band 0 m le_rfl,band 1 n hn,band 2 l hl]

/-- Recover the column from the residue of the node. In column 2
    the offset can exceed three, so subtract the full offset first. -/
private def column81 (s a : ℕ) : ℕ :=
  if a%3=0 then 0 else if a%3=s then 1 else 2

private def data81 (s m : ℕ) (x z : ℤ) (a : ℕ) :=
  x^(column81 s a)*z^(m-((a-s*column81 s a)/3))

private theorem decode81 {s m i j : ℕ} (x z : ℤ)
    (hs : s=1 ∨ s=2) (hi : i≤2) (hj : j≤m) :
    data81 s m x z (3*(m-j)+s*i) = x^i*z^j := by
  have H : column81 s (3*(m-j)+s*i) = i := by
    unfold column81
    rcases hs with rfl|rfl <;> split_ifs <;> omega
  unfold data81
  rw [H,Nat.add_sub_cancel,show m-3*(m-j)/3=j by omega]

/-- Three independently truncated columns. Removing the top node in
    each column leaves exactly m+n+l nodes with a prescribed translate.
    Every monomial has the same reduction rule after scaling by R^(3m). -/
theorem support81 (s m n l : ℕ) (x z R M : ℤ)
    (hs : s=1 ∨ s=2) (hn : n≤m) (hl : l≤m) (hx : x≠0) (hz : z≠0)
    (hR : R^s ≡ x [ZMOD M]) (hZ : R^3*z ≡ 1 [ZMOD M]) :
    ∃ (E S : Finset ℕ) (f : ℕ → ℤ),
      S.card = m+n+l ∧ (∃ a ∈ E, f a ≠ 0) ∧ S ⊆ E ∧
      E ⊆ Finset.range (3*m+5) ∧ (∀ a ∈ S, a+3 ∈ E ∧ z * f (a+3) = f a) ∧
      (∀ a ∈ E, R^(3*m)*f a ≡ R^a [ZMOD M]) ∧
      (∀ a ∈ E, (∃ j≤m, f a = z^j) ∨ (∃ j≤n, f a = x*z^j) ∨
        (∃ j≤l, f a = x^2*z^j)) := by
  refine ⟨grid81 s m n l 0,grid81 s m n l 1,data81 s m x z,
    gridCard81 s m n l hs hn hl,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨3*(m-l)+s*2, memGrid81.mpr ⟨2,l,Nat.zero_le _,
      .inr (.inr ⟨rfl,le_rfl⟩),rfl⟩,?_⟩
    rw [decode81 x z hs le_rfl hl]
    exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hz)
  · intro a ha
    obtain ⟨i,j,_,hij,rfl⟩ := memGrid81.mp ha
    exact memGrid81.mpr ⟨i,j,Nat.zero_le _,hij,rfl⟩
  · intro a ha
    obtain ⟨i,j,_,hij,rfl⟩ := memGrid81.mp ha
    apply mem_range.mpr
    unfold slot81 at hij
    rcases hs with rfl|rfl <;> omega
  · intro a ha
    obtain ⟨i,j,hj,hij,rfl⟩ := memGrid81.mp ha
    unfold slot81 at hij
    have hi : i≤2 := by omega
    have hjm : j≤m := by omega
    rw [show 3*(m-j)+s*i+3 = 3*(m-(j-1))+s*i by omega]
    refine ⟨memGrid81.mpr ⟨i,j-1,Nat.zero_le _,by unfold slot81; omega,rfl⟩,?_⟩
    rw [decode81 x z hs hi (by omega), decode81 x z hs hi hjm,
      mul_left_comm,←pow_succ',Nat.sub_add_cancel hj]
  · intro a ha
    obtain ⟨i,j,_,hij,rfl⟩ := memGrid81.mp ha
    unfold slot81 at hij
    have hj : j≤m := by omega
    rw [decode81 x z hs (by omega) hj]
    have H := liftRow79 (m:=m) (j:=m-j) (by omega) hZ 1 (s*i)
    rw [Nat.sub_sub_self hj,one_mul,one_mul,pow_mul R s i] at H
    exact (((hR.symm.pow i).mul_right (z^j)).mul_left (R^(3*m))).trans H
  · intro a ha
    obtain ⟨i,j,_,hij,rfl⟩ := memGrid81.mp ha
    unfold slot81 at hij
    rw [decode81 x z hs (by omega) (by omega)]
    rcases hij with ⟨rfl,hj⟩|⟨rfl,hj⟩|⟨rfl,hj⟩
    · exact .inl ⟨j,hj,by simp⟩
    · exact .inr (.inl ⟨j,hj,by simp⟩)
    · exact .inr (.inr ⟨j,hj,rfl⟩)

end Stage81

#print axioms Stage81.support81
