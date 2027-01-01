import AnySign73
namespace Stage74
open Stage70 Stage71 Stage73
set_option maxHeartbeats 0

/-- Combine coprime natural divisors of a signed integer. -/
theorem mergeDvd74 (a b : Nat) (x : Int) (hcop : a.Coprime b)
    (ha : (a:Int)∣x) (hb : (b:Int)∣x) : (a:Int)*(b:Int)∣x := by
  have H1 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ha)
  have H2 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hb)
  have H := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hcop.mul_dvd_of_dvd_of_dvd H1 H2))
  push_cast at H
  exact H

theorem twoScaleDiv74 (M Z : Nat) (eps S : Int) (heps : eps=1∨eps=-1)
    (hZ : Odd Z) (hS : ((2*M:Nat):Int)∣S-(M:Int)) :
    ((2*M:Nat):Int)∣(M:Int)*(Z:Int)-eps*S := by
  obtain ⟨W,HW⟩ := hS
  obtain ⟨r,hr⟩ := hZ
  have HR : (Z:Int)=2*(r:Int)+1 := by exact_mod_cast hr
  push_cast at HW
  rcases heps with rfl|rfl
  · refine ⟨(r:Int)-W,?_⟩
    push_cast
    linear_combination (M:Int)*HR-HW
  · refine ⟨(r:Int)+W+1,?_⟩
    push_cast
    linear_combination (M:Int)*HR+HW

/-- Signed p-adic cancellation plus an independent small-modulus
    divisor of the carry. The factor M is no longer lost in the bound. -/
theorem normalizedRoot74 (p n M Z L s : Nat) (eps S : Int) (hp : p.Prime)
    (hM : 0<M) (hL : 2≤L) (hMp : L*M<p) (hZ : 0<Z) (hs : 0<s)
    (heps : eps=1∨eps=-1) (hres : (Z:ZMod p)=(eps:ZMod p))
    (hSmod : (S:ZMod p)=(M:ZMod p))
    (hSlo : -(((L-1:Nat):Int)*M*(p:Int)^n)<S)
    (hShi : S<((L-1:Nat):Int)*M*(p:Int)^n)
    (hno : (M:Int)*(Z:Int)≠eps*S)
    (hcarry : ((L*M:Nat):Int)∣(M:Int)*(Z:Int)-eps*S)
    (hpow : (p:Int)^n∣((M:Int)*(Z:Int))^(2^s)-S^(2^s)) :
    p^n<Z := by
  letI : Fact p.Prime := ⟨hp⟩
  let X := (M:Int)*(Z:Int)
  let Y := eps*S
  have heps2 : eps^2=1 := by rcases heps with rfl|rfl <;> norm_num
  have hepsP : eps^(2^s)=1 := by
    conv_lhs => rw [show s=s-1+1 by omega,pow_succ 2,Nat.mul_comm,pow_mul,heps2]
    simp
  have hYpow : Y^(2^s)=S^(2^s) := by unfold Y; rw [mul_pow,hepsP,one_mul]
  have hh : (p:Int)^n∣X^(2^s)-Y^(2^s) := by rw [hYpow]; exact hpow
  have hXY : (X:ZMod p)=(Y:ZMod p) := by
    unfold X Y
    push_cast
    rw [hres,hSmod]
    ring
  have hMlt : M<p := by
    have H := Nat.mul_le_mul_right M (show 1≤L by omega)
    omega
  have hMne : (M:ZMod p)≠0 := by
    intro H
    exact (not_le_of_gt hMlt) (Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff _ _).mp H))
  have hYne : (Y:ZMod p)≠0 := by
    unfold Y
    push_cast
    rw [hSmod]
    exact mul_ne_zero (by rcases heps with rfl|rfl <;> simp) hMne
  have hpp : 2<p := by
    have H := Nat.mul_le_mul_left L (show 1≤M by omega)
    omega
  have h2 : (2:ZMod p)≠0 := by
    intro H
    exact (not_le_of_gt hpp) (Nat.le_of_dvd (by decide : 0<(2:Nat)) ((ZMod.natCast_eq_zero_iff _ _).mp H))
  have hdiv := powerTwoCancel71 p n s X Y hp h2 hXY hYne hh
  have hcop : (p^n).Coprime (L*M) := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro H
    exact (not_le_of_gt hMp) (Nat.le_of_dvd (by positivity) H)
  have Hprod := mergeDvd74 (p^n) (L*M) (X-Y) hcop (by push_cast; exact hdiv) hcarry
  push_cast at Hprod
  have hYlo : -(((L-1:Nat):Int)*M*(p:Int)^n)<Y := by
    unfold Y
    rcases heps with rfl|rfl <;> linarith only [hSlo,hShi]
  have hYhi : Y<((L-1:Nat):Int)*M*(p:Int)^n := by
    unfold Y
    rcases heps with rfl|rfl <;> linarith only [hSlo,hShi]
  have hXpos : 0<X := by unfold X; positivity
  have hPpos : 0<(p:Int)^n := pow_pos (by exact_mod_cast hp.pos) _
  have hcast : ((L-1:Nat):Int)=(L:Int)-1 := by omega
  have hBpos : 0<X-Y := by
    by_contra! H
    have hBneg : 0< -(X-Y) := by have Hn := sub_ne_zero.mpr hno; omega
    have Hle := Int.le_of_dvd hBneg (dvd_neg.mpr Hprod)
    rw [hcast] at hYhi
    nlinarith only [Hle,hYhi,hXpos,mul_pos (show (0:Int)<M by exact_mod_cast hM) hPpos]
  have H := Int.le_of_dvd hBpos Hprod
  rw [hcast] at hYlo
  have H' : (M:Int)*(p:Int)^n<X := by nlinarith only [H,hYlo]
  unfold X at H'
  have HN : (p:Int)^n<(Z:Int) := (mul_lt_mul_iff_right₀ (by exact_mod_cast hM : (0:Int)<M)).mp (by simpa [mul_comm] using H')
  exact_mod_cast HN

#print axioms Stage74.normalizedRoot74
end Stage74
