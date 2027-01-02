import LinearRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- Exact number of second-coordinate vectors in a nonempty character
fiber. This concerns the linear tests alone. -/
theorem countRank117 {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    {V : Submodule K (A × B)} {a : A} {b : B} (h : (a,b)∈V) :
    Nat.card {c : B // (a,c)∈V} =
      Nat.card K ^ (Module.finrank K V - Module.finrank K (V.map (LinearMap.fst K A B))) := by
  let W := movableRank117 V
  let e : {c : B // (a,c)∈V} ≃ W :=
    { toFun := fun c => ⟨c.val-b,by
        change ((0:A),c.val-b)∈V
        simpa using V.sub_mem c.property h⟩
      invFun := fun d => ⟨d.val+b,by
        have hd : ((0:A),d.val)∈V := d.property
        simpa using V.add_mem hd h⟩
      left_inv := fun c => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun d => Subtype.ext (add_sub_cancel_right _ _) }
  have hs : Module.finrank K (V.map (LinearMap.fst K A B)) +
      Module.finrank K W = Module.finrank K V := splitRank117 V
  rw [Nat.card_congr e,Module.natCard_eq_pow_finrank (K:=K),←hs,Nat.add_sub_cancel_left]

end Stage117

