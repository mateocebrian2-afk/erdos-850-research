import Engine84
import Tables83
import Mathlib.Tactic

namespace Stage84
open Stage83
set_option maxHeartbeats 1800000

/-- Only use a reverse index after its range and value have been checked. -/
theorem lookup84 {l : ℕ} {G I : Array ℕ}
    (hc : verified84 l G I = true) {x : ℕ} (hx : x<l) (hx0 : x≠0) :
    at83 I x < G.size ∧ at83 G (at83 I x) = x^6%l := by
  unfold verified84 at hc
  have H := List.all_eq_true.mp hc x (List.mem_range.mpr hx)
  simpa [hx0] using H

/-- A successful row is found in the descending scan. -/
theorem scanSuccess84 {E : Field84} {a b B i : ℕ}
    (hit :
      let x := at83 E.F.X i
      let z := (a*x + E.F.l - 1) % E.F.l
      let w := at83 E.F.G ((B * at83 E.I z)%E.F.G.size)
      x ≠ 0 ∧ z ≠ 0 ∧ w = (b*at83 E.W i)%E.F.l)
    (n : ℕ) (hin : i<n) : scan84 E a b B n = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [scan84]
    split
    · rfl
    · rename_i hne
      by_cases he : i=k
      · subst i
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hne
        exact False.elim (hne ⟨⟨hit.1,hit.2.1⟩,hit.2.2⟩)
      · exact ih (by omega)

private theorem atFn84 {n i : ℕ} (f : Fin n → ℕ) (hi : i<n) :
    at83 (Array.ofFn f) i = f ⟨i,hi⟩ := by
  simp [at83,hi]

private theorem gBound84 {A l g i : ℕ} (hl : l.Prime) (hi : i < (make83 A l g).G.size) :
    at83 (make83 A l g).G i < l := by
  rw [sizeG83] at hi
  simp only [make83]
  rw [atFn84 _ hi, powTabEq83]
  exact Nat.mod_lt _ hl.pos

private theorem wEntry84 {A D l g i : ℕ}
    (hi : i < (make83 A l g).G.size) :
    at83 (make84 A D l g).W i =
      at83 (make83 A l g).G ((D*i)%(make83 A l g).G.size) := by
  simp only [make84]
  rw [atFn84 _ hi]

/-- Every nonzero solution gives a successful table row. The two
    uses of the reverse index correspond to y and the shifted cube z.
    Both sides use the sixth-power table with their own exponents. -/
theorem passSound84 {A D l g B R U : ℕ} (hl : l.Prime) (hl5 : 5≤l) (hg : g%l ≠ 0)
    (hc : verified84 l (make84 A D l g).F.G (make84 A D l g).I = true)
    (hy : ∃ y : ZMod l, y≠0 ∧ 1+2^A*y^6≠0 ∧ 3^U*(1+2^A*y^6)^3-1≠0 ∧
      (3^U*(1+2^A*y^6)^3-1)^(6*B) = 2^(6*R)*y^(6*D)) :
    pass84 (make84 A D l g) B R U = true := by
  letI : Fact l.Prime := ⟨hl⟩
  let E := make84 A D l g
  let F := make83 A l g
  let a := at83 F.base3 (U%(l-1))
  let b := at83 F.base2 (R%(l-1))
  have ha : (a:ZMod l)=3^U := (base3_83 (A:=A) (g:=g) hl hl5 U).1
  have hb : (b:ZMod l)=2^(6*R) := (base2_83 (A:=A) (g:=g) hl hl5 R).1
  obtain ⟨y,hy0,hyx,hyz,he⟩ := hy
  have hyv : y.val ≠ 0 := by
    intro hzero
    apply hy0
    exact ZMod.val_injective l (by rw [hzero,ZMod.val_zero])
  let i := at83 E.I y.val
  change verified84 l F.G E.I = true at hc
  obtain ⟨hi,hidx⟩ := lookup84 hc y.val_lt hyv
  change i<F.G.size at hi
  change at83 F.G i = y.val^6%l at hidx
  have hgi : (↑(at83 F.G i):ZMod l) = y^6 := by
    rw [hidx,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val]
  have hx : (↑(at83 F.X i):ZMod l) = (1+2^A*y^6)^3 := by
    rw [←hgi]
    exact x83 (A:=A) (l:=l) (g:=g) hi
  have hx0 : at83 F.X i≠0 := by
    intro hxz
    apply pow_ne_zero 3 hyx
    rw [←hx,hxz,Nat.cast_zero]
  have hwD : (↑(at83 E.W i):ZMod l) = y^(6*D) := by
    rw [wEntry84 (A:=A) (D:=D) (l:=l) (g:=g) hi,pow_mul,←hgi]
    exact g83 (A:=A) hl hl5 hg hi D
  let z := (a * at83 F.X i + l - 1) % l
  have hz : z < l := Nat.mod_lt _ hl.pos
  have hzc : (z:ZMod l) = 3^U*(1+2^A*y^6)^3-1 := by
    unfold z
    rw [ZMod.natCast_mod, Nat.cast_sub (show 1≤a*at83 F.X i+l by omega),
        Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_self,add_zero,ha,hx]
  have hz0 : z≠0 := by
    intro hez
    apply hyz
    rw [←hzc,hez,Nat.cast_zero]
  obtain ⟨hj,hjdx⟩ := lookup84 hc hz hz0
  let j := at83 E.I z
  have hgj : (↑(at83 F.G j):ZMod l) = (z:ZMod l)^6 := by
    change at83 F.G j = z^6%l at hjdx
    rw [hjdx,ZMod.natCast_mod,Nat.cast_pow]
  let w := at83 F.G ((B*j)%F.G.size)
  have hwB : (w:ZMod l) = (z:ZMod l)^(6*B) := by
    rw [pow_mul,←hgj]
    exact g83 (A:=A) hl hl5 hg hj B
  have hw : w<l := gBound84 (A:=A) (g:=g) hl
    (Nat.mod_lt (B*j) (Nat.zero_lt_of_lt hi))
  have hmod : w ≡ b * at83 E.W i [MOD l] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [hwB,hzc,Nat.cast_mul,hb,hwD]
    exact he
  have hwval : w = b * at83 E.W i % l := (Nat.mod_eq_of_lt hw).symm.trans hmod
  exact scanSuccess84 (E:=E) (a:=a) (b:=b) (B:=B) (i:=i)
    ⟨hx0,hz0,hwval⟩ F.G.size hi

end Stage84
#print axioms Stage84.lookup84
#print axioms Stage84.scanSuccess84
#print axioms Stage84.passSound84
