import Exclude83

namespace Stage83
set_option maxHeartbeats 1300000

/-- At the exact even order, 3^(T/2) is not 1 modulo p.
    Consequently the entire prime power divides the plus factor. -/
theorem orderPlus83 {p T b : ℕ} (hp : p.Prime) (ht : 0<T) (he : Even T)
    (ho : T = orderOf (3:ZMod p)) (hd : p^b ∣ 3^T-1) :
    p^b ∣ 3^(T/2)+1 := by
  have he2 := Nat.even_iff.mp he
  let n := T/2
  have hn : n*2=T := by unfold n; omega
  have h1 := one_le_pow₀ (n:=n) (by decide : (1:ℕ) ≤ 3)
  have hminus : ¬ p ∣ 3^n-1 := by
    intro hm
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero, ← orderOf_dvd_iff_pow_eq_one, ← ho] at hm
    have := Nat.le_of_dvd (show 0<n by omega) hm
    omega
  have hprod : (3^n-1)*(3^n+1) = 3^T-1 := by
    have hh := congrArg (fun z : ℕ => z * (3^n+1)) (Nat.sub_add_cancel h1)
    dsimp at hh
    have ht2 : 3^T = (3^n)^2 := by rw [←pow_mul,hn]
    rw [ht2]
    exact (Nat.sub_eq_of_eq_add (by nlinarith only [hh])).symm
  rw [← hprod] at hd
  exact ((hp.coprime_iff_not_dvd.mpr hminus).pow_left b).dvd_of_dvd_mul_left hd

/-- Substitute X = 3^((t-1)/3) q and 3q = 1 + 2^a p^6.
    The condition t = 1 modulo 3 makes the cube exponent exact. -/
theorem cubeIdentity83 {p q a d t T X : ℕ} (hT : T=t-3)
    (ht : T%8=6) (ht3 : t%3=1)
    (hY : 1+2^a*p^6 = 3*q) (hX : X = 3^((t-1)/3)*q)
    (he : 8*p^d+1 = 3*X^3) :
    3^T*(1+2^a*p^6)^3 = 8*p^d+1 := by
  rw [hY,he,hX,mul_pow,mul_pow,←pow_mul,←mul_assoc,←pow_add,
      ←mul_assoc,←pow_succ',show T+3=(t-1)/3*3+1 by omega]

/-- The order lift needed for the cube argument already follows by
    reducing the two equations modulo p^6. -/
theorem cubePeriod83 {p a d T : ℕ} (hd : 6≤d)
    (he : 3^T*(1+2^a*p^6)^3 = 8*p^d+1) : p^6 ∣ 3^T-1 := by
  have hY : 1 ≡ 1+2^a*p^6 [MOD p^6] := by
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right 1 _),Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  have hR : 1 ≡ 8*p^d+1 [MOD p^6] := by
    rw [Nat.modEq_iff_dvd' (by omega : 1≤8*p^d+1),Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hd) _
  have hL : 3^T ≡ 8*p^d+1 [MOD p^6] := by
    rw [←he]
    simpa using (hY.pow 3).mul_left (3^T)
  exact (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : (1:ℕ)≤3))).mp (hR.trans hL.symm)

/-- In the cubic branch the signed divisibility forces the
    contradiction between the two Jacobi symbols. -/
theorem cubeExclusion83 {p q a d t T X : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (ha : 5≤a) (hao : Odd a) (hd : 6<d) (hdo : Odd d)
    (hT : T=t-3) (ht : T%8=6) (ht3 : t%3=1)
    (hY : 1+2^a*p^6 = 3*q) (hX : X = 3^((t-1)/3)*q)
    (hs : p^6 ∣ 3^(T/2)+1) (he : 8*p^d+1 = 3*X^3) : False := by
  exact signedExclusion83 hp hp4 ha hao (by decide) (by decide) hd hdo ht (by decide)
    hs (cubeIdentity83 hT ht ht3 hY hX he)

/-- With exact order T no separate divisibility hypothesis is needed. -/
theorem cubeOrderExclusion83 {p q a d t T X : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (ha : 5≤a) (hao : Odd a) (hd : 6<d) (hdo : Odd d)
    (hT : T=t-3) (ht : T%8=6) (ht3 : t%3=1)
    (hY : 1+2^a*p^6 = 3*q) (hX : X = 3^((t-1)/3)*q)
    (ho : T = orderOf (3:ZMod p)) (he : 8*p^d+1 = 3*X^3) : False := by
  have hp6 := cubePeriod83 hd.le (cubeIdentity83 hT ht ht3 hY hX he)
  have hs := orderPlus83 hp (by omega) (Nat.even_iff.mpr (by omega)) ho hp6
  exact cubeExclusion83 hp hp4 ha hao hd hdo hT ht ht3 hY hX hs he

end Stage83

#print axioms Stage83.orderPlus83
#print axioms Stage83.cubeIdentity83
#print axioms Stage83.cubePeriod83
#print axioms Stage83.cubeExclusion83
#print axioms Stage83.cubeOrderExclusion83
