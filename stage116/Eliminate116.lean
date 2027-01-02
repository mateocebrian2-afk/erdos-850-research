import Main115

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- Resultants for the three possible placements of a fixed row. -/
theorem eliminate116 {u v z i j m c : ℕ} (hi : i≤2) (hj : j≤2) (hij : i≠j)
    (h : c ≡ poly112 z u v i [MOD m]) (hd : m∣poly112 z u v j) :
    c^2+u*(if i=1 then c else 0)+u*v*(if i≠1 ∧ j≠1 then 4 else 1)
      ≡ (if i=1 then 0 else 2*u*c) [MOD m] := by
  let a := poly112 z u v i
  let b := poly112 z u v j
  have hx :
      a^2+u*(if i=1 then a else 0)+u*v*(if i≠1 ∧ j≠1 then 4 else 1)
        + b^2 + b*(if j=1 then u else 0) =
      (if i=1 then 0 else 2*u*a) + 2*b*a + b*(if j=1 then 0 else 2*u) := by
    unfold a b
    interval_cases i <;> interval_cases j <;> first | omega | (norm_num [poly112]; ring)
  have hb : (b : ZMod m)=0 := (ZMod.natCast_eq_zero_iff b m).mpr hd
  have ha : (c : ZMod m)=(a : ZMod m) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have ht := congrArg (fun n : ℕ => (n : ZMod m)) hx
  rw [← ZMod.natCast_eq_natCast_iff]
  split_ifs at ht ⊢ <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_zero,ha,hb,zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero] at ht ⊢ <;> exact ht

def rowBound116 (u v L : ℕ) := L^2+3*u*L+4*u*v+L+1

theorem limit116 {u v z i j m c L : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hc : u.Coprime c) (hl : c≤L) (hi : i≤2) (hj : j≤2) (hij : i≠j)
    (h : c ≡ poly112 z u v i [MOD m]) (hd : m∣poly112 z u v j) :
    m ≤ rowBound116 u v L := by
  by_contra! hbig
  have ht := eliminate116 hi hj hij h hd
  have hx := ht.eq_of_lt_of_lt
    (lt_of_le_of_lt (by unfold rowBound116; split_ifs <;> nlinarith) hbig)
    (lt_of_le_of_lt (by unfold rowBound116; split_ifs <;> nlinarith) hbig)
  by_cases he : i=1
  · rw [if_pos he,if_pos he] at hx
    split_ifs at hx <;> nlinarith
  rw [if_neg he,if_neg he,mul_zero,add_zero] at hx
  have huc : u∣c^2 := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp
    (hx.symm ▸ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _ : u∣2*u*c))
  have hone := (hc.pow_right 2).eq_one_of_dvd huc
  subst u
  split_ifs at hx <;> nlinarith [show 2≤v by omega]

end Stage116
