import MainRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

/-- The central resultant works at the full product of both endpoints.
No coprimality between the endpoints is needed. -/
theorem centerRigid118 {u v n z m s t : ℕ}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hn : 0<n)
    (hd : m∣poly112 z u v 0 * poly112 z u v 2) (hs : u.Coprime s) (ht : 0<t)
    (he : s ≡ t*(target114 z u v 1)^n [MOD m]) :
    m ≤ costRigid118 u v n * (max s t)^2 := by
  let c := (poly112 z u v 1).gcd v
  let k : ℤ := -1
  have he' : c^n*s ≡ t*(poly112 z u v 1)^n [MOD m] := by
    have hh := he.mul_left (c^n)
    rwa [mul_left_comm (c^n) t,←mul_pow,show c*target114 z u v 1=poly112 z u v 1
      from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
  let a := poly112 z u v 1
  have hid : poly112 z u v 0 * poly112 z u v 2 = a^2+u*a+u*v := by
    norm_num [a,poly112];ring
  have hh : (a:ZMod m)^2=(k:ZMod m)*u*a-(k:ZMod m)^2*u*v := by
    rw [hid] at hd
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    simp only [k,Int.cast_neg,Int.cast_one]
    linear_combination h
  have hdv : (m:ℤ) ∣ formRigid118 u v n (c^n*s) t k := by
    apply (CharP.intCast_eq_zero_iff (ZMod m) m _).mp
    rw [← ZMod.natCast_eq_natCast_iff] at he'
    unfold formRigid118
    push_cast at he' ⊢
    rw [he']
    unfold a at hh
    linear_combination (t:ZMod m)^2*(powRigid118 hn hh)
  have hdiv := Int.natAbs_dvd_natAbs.mpr hdv
  have hco : u.Coprime (c^n*s) :=
    ((hc.of_dvd_right (Nat.gcd_dvd_right _ _)).pow_right n).mul_right hs
  have hne' := neRigid118 (k:=k) hv hne hn hco ht
    (by decide)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne')) hdiv).trans
    (sizeRigid118 (Nat.gcd_le_right _ hv) (le_max_left _ _) (le_max_right _ _)
      (by decide))

end Stage118
