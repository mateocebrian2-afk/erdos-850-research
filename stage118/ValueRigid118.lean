import PowerRigid118
import ResultRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

def scaleRigid118 (i : ℕ) : ℤ := if i=1 then -1 else 2

theorem polyRigid118 {m u v z i j : ℕ} (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣poly112 z u v j) :
    let a : ZMod m := poly112 z u v i
    let k : ZMod m := scaleRigid118 i
    a^2=k*u*a-k^2*u*v := by
  intro a k
  have hh := eliminate116 hi hj hij (Nat.ModEq.refl (poly112 z u v i)) hd
  rw [← ZMod.natCast_eq_natCast_iff] at hh
  unfold a k scaleRigid118
  by_cases h : i=1
  · simp [h] at hh ⊢
    linear_combination hh
  simp [h,hj1] at hh ⊢
  linear_combination hh

theorem divRigid118 {m u v z i j s t n : ℕ} (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣poly112 z u v j) (hn : 0<n)
    (he : s ≡ t*(poly112 z u v i)^n [MOD m]) :
    (m:ℤ) ∣ formRigid118 u v n s t (scaleRigid118 i) := by
  have hh := powRigid118 hn (polyRigid118 hi hj hj1 hij hd)
  apply (CharP.intCast_eq_zero_iff (ZMod m) m _).mp
  rw [← ZMod.natCast_eq_natCast_iff] at he
  unfold formRigid118
  push_cast at he ⊢
  rw [he]
  linear_combination (t:ZMod m)^2*hh

end Stage118
