import PairRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

theorem pairLimitRigid118 {m z u v i j n s : ℕ} {t : ℤ}
    (hv : 0<v) (hne : u≠v)
    (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣poly112 z u v j) (hn : 0<n ∨ (u≠1 ∧ (u:ℤ)∣t))
    (hs : u.Coprime s) (ht : t≠0)
    (he : (s:ZMod m) = (t:ZMod m)*(poly112 z u v i : ZMod m)^n) :
    m ≤ s^2+2^n*(traceRigid118 u v n).natAbs*t.natAbs*s+(4*u*v)^n*t.natAbs^2 := by
  let k := scaleRigid118 i
  have hdiv : (m:ℤ) ∣ pairFormRigid118 u v n s t k := by
    have hh : ((poly112 z u v i : ZMod m)^n)^2 -
        (k:ZMod m)^n * (traceRigid118 u v n : ZMod m)*(poly112 z u v i : ZMod m)^n +
        ((k:ZMod m)^2*u*v)^n=0 := by
      by_cases h : 0<n
      · exact powRigid118 h (polyRigid118 hi hj hj1 hij hd)
      rw [show n=0 by omega]
      norm_num [traceRigid118,coeffRigid118]
    apply (CharP.intCast_eq_zero_iff (ZMod m) m _).mp
    unfold pairFormRigid118
    push_cast
    rw [he]
    linear_combination (t:ZMod m)^2*hh
  have hne' := pairNeRigid118 (k:=k) hv hne hn hs ht
    (by unfold k scaleRigid118;split <;> decide)
  refine (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne'))
    (Int.natAbs_dvd_natAbs.mpr hdiv)).trans ?_
  unfold pairFormRigid118
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right
    (Int.natAbs_sub_le _ _) _).trans ?_)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have hk : k.natAbs≤2 := by unfold k scaleRigid118;split <;> decide
  rw [show 4*u*v=2^2*u*v by rfl]
  gcongr

end Stage118
