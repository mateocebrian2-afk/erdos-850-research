import Fixed109

/-! A short residue for the common base in the case of one factor 3. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

theorem order110 {q a n : ℕ} (hq : 11≤q) (hq3 : ¬3∣q) (ha : 2≤a)
    (han : a≤n) (hd : 3*q^a+1∣q^n+1) : 6*a≤n := by
  let k := n/a
  let r := n%a
  let J := 3*q^a+1
  have hk : 0<k := Nat.div_pos han (by omega)
  have he : a*k+r=n := by unfold k r;rw [add_comm];exact Nat.mod_add_div n a
  have hr : r<a := Nat.mod_lt n (by omega)
  have hm : (3:ℤ)*↑(q^a:ℕ) ≡ -1 [ZMOD (J:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1,by unfold J;push_cast;ring⟩
  have hn : (↑(q^n:ℕ):ℤ) ≡ -1 [ZMOD (J:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨l,hl⟩ := hd
    exact ⟨-(l:ℤ),by have h := congrArg (fun z : ℕ => (z:ℤ)) hl;dsimp only at h;unfold J;push_cast at *;linarith only [h]⟩
  have hh := (hm.pow k).mul_right (↑(q^r:ℕ):ℤ)
  rw [mul_pow,←Nat.cast_pow,mul_assoc,←Nat.cast_mul,←pow_mul,←pow_add,he] at hh
  have hz := (hn.mul_left ((3:ℤ)^k)).symm.trans hh
  have hj : J≤3^k+q^r := by
    by_contra! h
    have hu := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp hz)
      ((Int.natAbs_sub_le _ _).trans_lt (by
        simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_neg,
          Int.natAbs_one,one_pow,mul_one,one_mul]
        change q^r+3^k<J
        omega))
    have h' := congrArg Int.natAbs (sub_eq_zero.mp hu)
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_neg,
      Int.natAbs_one,one_pow,mul_one,one_mul] at h'
    change q^r=3^k at h'
    exact hq3 (Nat.prime_three.dvd_of_dvd_pow (show 3∣q^r by rw [h'];exact dvd_pow_self 3 hk.ne'))
  have h6 : 6≤k := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0<3) (show k≤5 by omega)
    have h2 := (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega : 0<q) ha)
    have h3 := Nat.pow_lt_pow_right (by omega : 1<q) hr
    unfold J at hj
    norm_num at h1 h2
    omega
  linarith only [he,Nat.mul_le_mul_left a h6,show 0 ≤ r by omega]

theorem growth110 {q a n : ℕ} (hq : 11≤q) (ha : 2≤a) (hn : 6*a≤n) :
    2*(3*q^a*((q+1)*n))^2<q^n := by
  let k := n-(2*a+2)
  have hk : 6≤k := by unfold k;omega
  have hn2 : n≤2*k := by unfold k;omega
  have hh (i : ℕ) (hi : 6 ≤ i) : 288*i^2<11^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ 11 i]
      nlinarith only [ih,Nat.pow_le_pow_left (show i+1≤2*i by omega) 2,show 0 ≤ 11^i by positivity]
  have h1 := (hh k hk).trans_le (Nat.pow_le_pow_left hq k)
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left (show q+1≤2*q by omega) 2) (Nat.pow_le_pow_left hn2 2)
  conv_rhs => rw [show n=a*2+2+k by unfold k;omega,pow_add,pow_add,pow_mul]
  have hq0 : 0<q := by omega
  linarith only [Nat.mul_le_mul_left ((q^a)^2) h2,Nat.mul_lt_mul_of_pos_right h1
    (show 0<(q^a)^2*q^2 by positivity)]
end Stage110
