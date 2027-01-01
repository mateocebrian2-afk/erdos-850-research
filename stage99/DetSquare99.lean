import DetFive99

/-! If the right lower power and its extra power of two have even
exponent, the corresponding left odd power has exponent one. -/
namespace Stage99
set_option maxHeartbeats 1500000

private theorem closePowers {u w a : ℕ} (h : u^a+2=w^a) (hu : 0<u^a) (ha : 0<a) :
    a=1 := by
  by_contra hn
  have ha2 : 2≤a := by omega
  have hl : u<w := (Nat.pow_lt_pow_iff_left ha.ne').mp (by omega)
  have hp : 0<u := by
    by_contra! hz
    rw [show u=0 by omega,zero_pow ha.ne'] at hu
    omega
  have hm := Nat.pow_le_pow_left (show u+1≤w by omega) a
  have hh : u^a+2<(u+1)^a := by
    clear h hu hm hn ha
    induction a,ha2 using Nat.le_induction with
    | base => nlinarith
    | succ k _ ih =>
      rw [pow_succ,pow_succ]
      have hmul := Nat.mul_le_mul_right u (show u^k+3≤(u+1)^k by omega)
      rw [add_mul] at hmul
      rw [mul_add ((u+1)^k)]
      omega
  omega

theorem squareLeft99 {A a z : ℕ} (hA : 1<A) (ha : 0<a) (hz : 2∣z)
    (h : A^a+1=z^2) : a=1 := by
  have hp := Nat.one_lt_pow ha.ne' hA
  have hl : 1<z := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have he : (z-1)*(z+1) = A^a := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,←pow_two]
    omega
  have hc : Nat.Coprime (z-1) (z+1) := by
    rw [show z+1=z-1+2 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (z-1) (z+1)) from Nat.isUnit_iff.mpr hc.gcd_eq_one) he
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (z+1) (z-1)) from Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((mul_comm _ _).trans he)
  exact closePowers (u:=u) (w:=w) (by omega) (by omega) ha

theorem normalSquare99 {A B a c v : ℕ} (hA : 1<A) (ha : 0<a) (hv : 0<v)
    (h : A^a+1=2^v*B^c) (he : v%2=0) (hc : c%2=0) :
    a=1 := by
  apply squareLeft99 hA ha (z:=2^(v/2)*B^(c/2))
  · exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by omega : v/2≠0)) _
  rw [h,mul_pow,←pow_mul,←pow_mul,show v/2*2=v by omega,show c/2*2=c by omega]

end Stage99
