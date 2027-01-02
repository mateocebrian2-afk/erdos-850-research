import ValueRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

def costRigid118 (u v n : ℕ) :=
  (v^n)^2 + 2^n*(traceRigid118 u v n).natAbs*v^n + (4*u*v)^n

theorem sizeRigid118 {u v n s t c H : ℕ} {k : ℤ} (hc : c≤v) (hs : s≤H) (ht : t≤H)
    (hk : k.natAbs≤2) :
    (formRigid118 u v n (c^n*s) t k).natAbs ≤ costRigid118 u v n * H^2 := by
  unfold formRigid118 costRigid118
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right
    (Int.natAbs_sub_le _ _) _).trans ?_)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  calc
    _ ≤ (v^n*H)^2 + 2^n*(traceRigid118 u v n).natAbs*H*(v^n*H) + (2^2*u*v)^n*H^2 := by
      gcongr
    _ = _ := by ring

/-- At one endpoint prime power, a rational approximation to any positive
power of either complementary reduced row must have large height. -/
theorem mainRigid118 {u v n z i j m s t : ℕ}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hn : 0<n)
    (hi : i≤2) (hj : j≤2) (hj1 : j≠1) (hij : i≠j)
    (hd : m∣target114 z u v j) (hs : u.Coprime s) (ht : 0<t)
    (he : s ≡ t*(target114 z u v i)^n [MOD m]) :
    m ≤ costRigid118 u v n * (max s t)^2 := by
  let c := (poly112 z u v i).gcd v
  let k := scaleRigid118 i
  have he' : c^n*s ≡ t*(poly112 z u v i)^n [MOD m] := by
    have hh := he.mul_left (c^n)
    rwa [mul_left_comm (c^n) t,←mul_pow,show c*target114 z u v i=poly112 z u v i
      from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
  have hdiv := Int.natAbs_dvd_natAbs.mpr
    (divRigid118 hi hj hj1 hij (polyAnchor117 hd) hn he')
  have hco : u.Coprime (c^n*s) :=
    ((hc.of_dvd_right (Nat.gcd_dvd_right _ _)).pow_right n).mul_right hs
  have hne' := neRigid118 (k:=k) hv hne hn hco ht
    (by unfold k scaleRigid118;split <;> decide)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne')) hdiv).trans
    (sizeRigid118 (Nat.gcd_le_right _ hv) (le_max_left _ _) (le_max_right _ _)
      (by unfold k scaleRigid118;split <;> decide))

end Stage118
