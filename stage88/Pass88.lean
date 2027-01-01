import Engine88
import Pass84

namespace Stage88
open Stage83 Stage84
set_option maxHeartbeats 1800000

private theorem atFn88 {n i : ℕ} (f : Fin n → ℕ) (hi : i<n) :
    at83 (Array.ofFn f) i = f ⟨i,hi⟩ := by
  simp [at83,hi]

private theorem gBound88 {A l g i : ℕ} (hl : l.Prime) (hi : i < (make83 A l g).G.size) :
    at83 (make83 A l g).G i < l := by
  rw [sizeG83] at hi
  simp only [make83]
  rw [atFn88 _ hi, powTabEq83]
  exact Nat.mod_lt _ hl.pos

/-- A witness for the two original powers survives the field test. -/
theorem passSound88 {A D u l g B R U : ℕ} (hl : l.Prime) (hl5 : 5≤l) (hg : g%l ≠ 0)
    (hc : verified84 l (make84 1 1 l g).F.G (make84 1 1 l g).I = true)
    (hy : ∃ y : ZMod l, y≠0 ∧ 1+2^A*y^6≠0 ∧ 3^U*(1+2^A*y^6)^u-1≠0 ∧
      (3^U*(1+2^A*y^6)^u-1)^(6*B) = 2^(6*R)*y^(6*D)) :
    pass84 (tune88 A D u (make84 1 1 l g)) B R U = true := by
  letI : Fact l.Prime := ⟨hl⟩
  let E := tune88 A D u (make84 1 1 l g)
  let F := make83 1 l g
  let a := at83 F.base3 (U%(l-1))
  let b := at83 F.base2 (R%(l-1))
  have ha : (a:ZMod l)=3^U := (base3_83 (A:=1) (g:=g) hl hl5 U).1
  have hb : (b:ZMod l)=2^(6*R) := (base2_83 (A:=1) (g:=g) hl hl5 R).1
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
  have hx : (↑(at83 E.F.X i):ZMod l) = (1+2^A*y^6)^u := by
    change (↑(at83 (Array.ofFn (fun j : Fin F.G.size =>
      powTab83 l 9 (1+2^A * at83 F.G j.val) u)) i) : ZMod l) = _
    rw [atFn88 _ hi,powTabEq83,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_add,
      Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hgi]
  have hx0 : at83 E.F.X i≠0 := by
    intro hxz
    apply pow_ne_zero u hyx
    rw [←hx,hxz,Nat.cast_zero]
  have hwD : (↑(at83 E.W i):ZMod l) = y^(6*D) := by
    change (↑(at83 (Array.ofFn (fun j : Fin F.G.size =>
      at83 F.G ((D*j.val)%F.G.size))) i) : ZMod l) = _
    rw [atFn88 _ hi,pow_mul,←hgi]
    exact g83 (A:=1) hl hl5 hg hi D
  let z := (a * at83 E.F.X i + l - 1) % l
  have hz : z < l := Nat.mod_lt _ hl.pos
  have hzc : (z:ZMod l) = 3^U*(1+2^A*y^6)^u-1 := by
    unfold z
    rw [ZMod.natCast_mod, Nat.cast_sub (show 1≤a*at83 E.F.X i+l by omega),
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
    exact g83 (A:=1) hl hl5 hg hj B
  have hw : w<l := gBound88 (A:=1) (g:=g) hl
    (Nat.mod_lt (B*j) (Nat.zero_lt_of_lt hi))
  have hmod : w ≡ b * at83 E.W i [MOD l] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [hwB,hzc,Nat.cast_mul,hb,hwD]
    exact he
  have hwval : w = b * at83 E.W i % l := (Nat.mod_eq_of_lt hw).symm.trans hmod
  exact scanSuccess84 (E:=E) (a:=a) (b:=b) (B:=B) (i:=i)
    ⟨hx0,hz0,hwval⟩ F.G.size hi

end Stage88
#print axioms Stage88.passSound88
