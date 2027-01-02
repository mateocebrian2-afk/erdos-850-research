import Base109
import BlocksThree109

/-! The two compressed exponents cannot coincide when the shifted step
is three times the product of the two endpoint blocks. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2200000

theorem unequalThree110 {x t A C M m n d : ℕ} (hx : 6≤x) (ht : 0<t)
    (htx : t≤2*(x+1)) (hM : t+1=3*M) (hM1 : 1<M)
    (ha : 2*A=2+t*(x+1)*(x+2)) (hc : 2*C=2+t*(x+1)*x)
    (hcop : A.Coprime C) (hd : 0<d) (he : A^m*C^n=M^d) :
    m≠n := by
  rintro rfl
  rw [←mul_pow] at he
  have hm : 0<m := by
    by_contra! h
    rw [show m=0 by omega,pow_zero] at he
    have := Nat.one_lt_pow hd.ne' hM1
    omega
  have hca : C≤A := by linarith only [ha,hc,show 0 ≤ t*(x+1) by positivity]
  have hcm : M<C := by
    have hh := Nat.mul_le_mul_left t (show 2≤(x+1)*x by nlinarith)
    linarith only [hh,hc,hM,ht]
  have hmac : M^2<A*C := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) hcm
  obtain ⟨q,a,b,hq,ha0,hab,hMa,hAC⟩ :=
    common109 (by omega : 0<M) (lt_of_le_of_lt (show M≤M^2 by nlinarith only [hM1]) hmac)
      hd hm he.symm
  rw [hMa,hAC,←pow_mul] at hmac
  have hb : 3≤b := by have := (Nat.pow_lt_pow_iff_right hq).mp hmac;omega
  have hu : IsUnit (gcd A C) := Nat.isUnit_iff.mpr hcop.gcd_eq_one
  have hu' : IsUnit (gcd C A) := Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one
  obtain ⟨u,huu⟩ := exists_eq_pow_of_mul_eq_pow hu hAC
  obtain ⟨v,hvv⟩ := exists_eq_pow_of_mul_eq_pow hu' (show C*A=q^b by rwa [mul_comm])
  rw [huu] at ha
  rw [hvv,mul_right_comm t] at hc
  have hh := quarticFixed107 hx ht hb ha hc
  have hh' : 2*(x+1)≤(x-1)*x*(x+2)*(x+3) := by
    have h1 : 2≤(x-1)*x*(x+2) := by
      exact le_trans (show 2≤x+2 by omega) (Nat.le_mul_of_pos_left _ (by have : 0<x-1 := (by omega); positivity))
    exact Nat.mul_le_mul h1 (by omega)
  omega
end Stage110
