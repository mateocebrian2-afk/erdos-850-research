import AnyRoot72
namespace Stage72
open Stage70
set_option maxHeartbeats 0

/-- Twice a binomial truncation, avoiding division by two entirely. -/
theorem doubleBinom72 (x : Int) (n : Nat) :
    x^3∣2*(1-x)^n-(2-2*(n:Int)*x+(n:Int)*((n:Int)-1)*x^2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨V,HV⟩ := ih
    refine ⟨(1-x)*V-(n:Int)*((n:Int)-1),?_⟩
    rw [pow_succ,Nat.cast_succ]
    linear_combination (1-x)*HV

/-- The two q-adic digits of a nonprincipal odd root force a cubic
    lower bound. m is coprime to 3d, and m>1. -/
theorem qRootDigits72 (q m d A Z : Nat) (hq : q.Prime)
    (hqmin : 970000000000000<q) (hm : 1<m) (hmo : Odd m)
    (hdo : Odd d) (hmd : m<d) (hdcap : d≤253) (hcop : m.Coprime (3*d))
    (hA : 0<A) (hZ : 0<Z) (hZA : Z+1=q*A)
    (hcong : (q:Int)^3∣(Z:Int)^m-(3*(q:Int)-1)^d) :
    q^3<8*m^2*Z := by
  have hZA' : (Z:Int)=-1+(q:Int)*(A:Int) := by
    have H : (Z:Int)+1=(q:Int)*(A:Int) := by exact_mod_cast hZA
    linarith only [H]
  have hZd : (Z:Int)^m=-(1-(q:Int)*(A:Int))^m := by
    rw [hZA',show -1+(q:Int)*A=-(1-(q:Int)*A) by ring,hmo.neg_pow]
  have hqd : (3*(q:Int)-1)^d=-(1-3*(q:Int))^d := by
    rw [show 3*(q:Int)-1=-(1-3*(q:Int)) by ring,hdo.neg_pow]
  obtain ⟨V,HV⟩ := hcong
  obtain ⟨R,HR⟩ := doubleBinom72 ((q:Int)*(A:Int)) m
  obtain ⟨W,HW⟩ := doubleBinom72 (3*(q:Int)) d
  rw [hZd,hqd] at HV
  rw [mul_pow] at HR HW
  let L : Int := 2*((m:Int)*A-3*d)-q*((m:Int)*((m:Int)-1)*(A:Int)^2-9*d*((d:Int)-1))
  have HL : (q:Int)*L=(q:Int)^3*(2*V+(A:Int)^3*R-27*W) := by
    unfold L
    linear_combination 2*HV+HR-HW
  let K := 2*V+(A:Int)^3*R-27*W
  have hq0 : (q:Int)≠0 := by exact_mod_cast hq.ne_zero
  have HL' : L=(q:Int)^2*K := by
    apply mul_left_cancel₀ hq0
    dsimp [K]
    linear_combination HL
  have Hfirst : (q:Int)∣2*((m:Int)*A-3*d) := by
    refine ⟨(q:Int)*K+(m:Int)*((m:Int)-1)*(A:Int)^2-9*d*((d:Int)-1),?_⟩
    unfold L at HL'
    linear_combination HL'
  have hn2 : ¬(q:Int)∣(2:Int) := by
    intro H
    have H' : q∣2 := by exact_mod_cast H
    have := Nat.le_of_dvd (by decide : 0<(2:Nat)) H'
    omega
  have Hfirst' := cancelPrimePower70 q 1 ((m:Int)*A-3*d) 2 hq hn2 (by simpa [mul_comm] using Hfirst)
  rw [pow_one] at Hfirst'
  obtain ⟨B,HB⟩ := Hfirst'
  have hne : (m:Int)*(A:Int)≠3*d := by
    intro H
    have HN : m*A=3*d := by exact_mod_cast H
    have HD : m∣3*d := ⟨A,HN.symm⟩
    have Hm1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl m) HD
    omega
  have hBpos : 0<B := by
    by_contra! h
    have hbne : B≠0 := by
      intro HB0
      rw [HB0,mul_zero] at HB
      exact hne (by linarith only [HB])
    have hB1 : B≤-1 := by omega
    have Hq := mul_le_mul_of_nonneg_left hB1 (show (0:Int)≤q by positivity)
    have hqd' : (3:Int)*d<q := by exact_mod_cast (show 3*d<q by omega)
    have hma : 0<(m:Int)*A := by positivity
    linarith only [HB,Hq,hqd',hma]
  have Hsecond : 2*B-(m:Int)*((m:Int)-1)*(A:Int)^2+9*d*((d:Int)-1)=(q:Int)*K := by
    apply mul_left_cancel₀ hq0
    unfold L at HL'
    linear_combination HL'-2*HB
  have Hsq : (m:Int)^2*(A:Int)^2=(3*d+(q:Int)*B)^2 := by
    rw [←mul_pow]
    have H : (m:Int)*A=3*d+q*B := by linarith only [HB]
    rw [H]
  have Hlast : (q:Int)∣2*(m:Int)*B+9*d*((d:Int)-m) := by
    refine ⟨(m:Int)*K+((m:Int)-1)*(6*d*B+q*B^2),?_⟩
    linear_combination (m:Int)*Hsecond+((m:Int)-1)*Hsq
  have Hdpos : 0<(d:Int)-m := sub_pos.mpr (by exact_mod_cast hmd)
  have Hpos : 0<2*(m:Int)*B+9*d*((d:Int)-m) := by positivity
  have Hle := Int.le_of_dvd Hpos Hlast
  have Hsmall : (18:Int)*d*((d:Int)-m)<q := by
    have H1 : (d:Int)-m≤253 := by
      have H : (d:Int)≤253 := by exact_mod_cast hdcap
      have Hm : 0≤(m:Int) := by positivity
      linarith only [H,Hm]
    have H2 : (d:Int)≤253 := by exact_mod_cast hdcap
    have H3 := mul_le_mul H2 H1 Hdpos.le (by norm_num : (0:Int)≤253)
    have H4 : (18:Int)*253*253<q := by exact_mod_cast (show 18*253*253<q by omega)
    nlinarith only [H3,H4]
  have HB4 : (q:Int)<4*(m:Int)*B := by linarith only [Hle,Hsmall]
  have HBA : (q:Int)*B<(m:Int)*A := by
    have H : 0<(d:Int) := by exact_mod_cast (show 0<d by omega)
    linarith only [HB,H]
  have HQ := mul_lt_mul_of_pos_left HB4 (show (0:Int)<q by exact_mod_cast hq.pos)
  have HAA := mul_lt_mul_of_pos_left HBA (show (0:Int)<4*(m:Int) by positivity)
  have Hq2 : (q:Int)^2<4*(m:Int)^2*A := by nlinarith only [HQ,HAA]
  have Hq3 := mul_lt_mul_of_pos_left Hq2 (show (0:Int)<q by exact_mod_cast hq.pos)
  have HZA : (Z:Int)+1=(q:Int)*A := by exact_mod_cast hZA
  have HleZ : (Z:Int)+1≤2*Z := by exact_mod_cast (show Z+1≤2*Z by omega)
  have HZmul := mul_le_mul_of_nonneg_left HleZ (show (0:Int)≤4*(m:Int)^2 by positivity)
  exact_mod_cast (show (q:Int)^3<8*(m:Int)^2*Z by nlinarith only [Hq3,HZmul,congrArg (fun z : Int => 4*(m:Int)^2*z) HZA])

#print axioms Stage72.doubleBinom72
#print axioms Stage72.qRootDigits72
end Stage72
