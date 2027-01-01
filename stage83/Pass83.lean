import Engine83
import Index83
import Tables83
import Mathlib.Tactic

namespace Stage83
set_option maxHeartbeats 1300000

/-- A successful row at any index strictly below n is found by the
    descending scan of the first n rows. -/
theorem scanSuccess83 {F : Field83} {a b D i : ℕ}
    (hit : at83 F.sixth ((a * at83 F.X i + F.l - 1) % F.l) =
      b * at83 F.G ((D*i)%F.G.size) % F.l)
    (n : ℕ) (hin : i<n) : scan83 F a b D n = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [scan83]
    split
    · rfl
    · rename_i hne
      by_cases he : i=k
      · subst i
        exact False.elim (hne (beq_iff_eq.mpr hit))
      · exact ih (by omega)

/-- In an auxiliary prime field a zero witness gives 3^U = 1.
    For a nonzero witness use the verified reverse index, then the
    evaluation of the corresponding row of all three power tables. -/
theorem passSound83 {A l g D R U : ℕ} (hl : l.Prime) (hl5 : 5≤l) (hg : g%l ≠ 0)
    (hc : covers83 l (make83 A l g).G = true) (hod : D%2=1)
    (hy : ∃ y : ZMod l, (3^U*(1+2^A*y^6)^3-1)^6 = 2^(6*R)*y^(6*D)) :
    pass83 (make83 A l g) D R U = true := by
  letI : Fact l.Prime := ⟨hl⟩
  let F := make83 A l g
  let a := at83 F.base3 (U%(l-1))
  let b := at83 F.base2 (R%(l-1))
  have ha : (a:ZMod l)=3^U := (base3_83 (A:=A) (g:=g) hl hl5 U).1
  have hb : (b:ZMod l)=2^(6*R) := (base2_83 (A:=A) (g:=g) hl hl5 R).1
  change ((a == 1) || scan83 F a b D F.G.size) = true
  rw [Bool.or_eq_true]
  obtain ⟨y,he⟩ := hy
  by_cases hy0 : y=0
  · left
    have h3 : (3:ZMod l)^U=1 := by
      by_contra hn
      apply pow_ne_zero 6 (sub_ne_zero.mpr hn)
      simpa only [hy0,zero_pow (by decide : 6≠0),
        zero_pow (show 6*D≠0 by omega),mul_zero,add_zero,one_pow,mul_one] using he
    have ha1 : a ≡ 1 [MOD l] :=
      (ZMod.natCast_eq_natCast_iff a 1 l).mp (by rw [ha,h3,Nat.cast_one])
    have hal : a<l := (base3_83 (A:=A) (g:=g) hl hl5 U).2
    unfold Nat.ModEq at ha1
    rw [Nat.mod_eq_of_lt hal,Nat.mod_eq_of_lt (by omega : 1<l)] at ha1
    exact beq_iff_eq.mpr ha1
  · right
    have hyv : y.val ≠ 0 := by
      intro hzero
      apply hy0
      exact ZMod.val_injective l (by rw [hzero,ZMod.val_zero])
    obtain ⟨i,hi,hidx⟩ := coverage83 hc y.val y.val_lt hyv
    have hgi : (↑(at83 F.G i):ZMod l) = y^6 := by
      change at83 F.G i = y.val^6%l at hidx
      rw [hidx,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val]
    have hx : (↑(at83 F.X i):ZMod l) = (1+2^A*y^6)^3 := by
      rw [←hgi]
      exact x83 (A:=A) (l:=l) (g:=g) hi
    have hgiD : (↑(at83 F.G ((D*i)%F.G.size)):ZMod l) = y^(6*D) := by
      rw [pow_mul,←hgi]
      exact g83 (A:=A) hl hl5 hg hi D
    let z := (a * at83 F.X i + l - 1) % l
    have hz : z < l := Nat.mod_lt _ hl.pos
    have hzc : (z:ZMod l) = 3^U*(1+2^A*y^6)^3-1 := by
      unfold z
      rw [ZMod.natCast_mod, Nat.cast_sub (show 1≤a*at83 F.X i+l by omega),
          Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_self,add_zero,ha,hx]
    have hmod : z^6 ≡ b * at83 F.G ((D*i)%F.G.size) [MOD l] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_pow,hzc,Nat.cast_mul,hb,hgiD]
      exact he
    have hit : at83 F.sixth z = b * at83 F.G ((D*i)%F.G.size) % l :=
      (sixth83 (A:=A) (g:=g) hz).trans hmod
    exact scanSuccess83 (F:=F) (a:=a) (b:=b) (D:=D) (i:=i) hit F.G.size hi

end Stage83

#print axioms Stage83.scanSuccess83
#print axioms Stage83.passSound83
