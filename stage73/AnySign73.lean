import TwoCollision73
namespace Stage73
open Stage70 Stage71
set_option maxHeartbeats 0

/-- Either p-adic sign now supports the same truncation depth:
    the only small cancellation has been independently excluded. -/
theorem nonzeroRootBound73 (p n M Z : Nat) (eps S : Int) (hp : p.Prime)
    (hM : 0<M) (hMp : 2*M<p) (hZ : 0<Z)
    (heps : eps=1∨eps=-1) (hres : (Z:ZMod p)=(eps:ZMod p))
    (hSmod : (S:ZMod p)=(M:ZMod p))
    (hSlo : -(p:Int)^n<2*S) (hShi : 2*S<(p:Int)^n)
    (hno : (M:Int)*(Z:Int)≠eps*S)
    (hpow : (p:Int)^n∣((M:Int)*(Z:Int))^2-S^2) :
    p^n<2*M*Z := by
  letI : Fact p.Prime := ⟨hp⟩
  let X := (M:Int)*(Z:Int)
  let Y := eps*S
  have heps2 : eps^2=1 := by rcases heps with rfl|rfl <;> norm_num
  have hepsne : (eps:ZMod p)≠0 := by rcases heps with rfl|rfl <;> simp
  have hh : (p:Int)^n∣X^(2^1)-Y^(2^1) := by
    change (p:Int)^n∣X^2-Y^2
    have H : Y^2=S^2 := by unfold Y; rw [mul_pow,heps2,one_mul]
    rw [H]
    exact hpow
  have hXY : (X:ZMod p)=(Y:ZMod p) := by
    unfold X Y
    push_cast
    rw [hres,hSmod]
    ring
  have hMne : (M:ZMod p)≠0 := by
    intro H
    have H' := Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff _ _).mp H)
    omega
  have hYne : (Y:ZMod p)≠0 := by
    unfold Y
    push_cast
    rw [hSmod]
    exact mul_ne_zero hepsne hMne
  have h2 : (2:ZMod p)≠0 := by
    intro H
    have H' := Nat.le_of_dvd (by decide : 0<(2:Nat)) ((ZMod.natCast_eq_zero_iff 2 p).mp H)
    omega
  have hdiv := powerTwoCancel71 p n 1 X Y hp h2 hXY hYne hh
  have hYlo : -(p:Int)^n<2*Y := by
    unfold Y
    rcases heps with rfl|rfl <;> linarith only [hSlo,hShi]
  have hYhi : 2*Y<(p:Int)^n := by
    unfold Y
    rcases heps with rfl|rfl <;> linarith only [hSlo,hShi]
  have hXpos : 0<X := by unfold X; positivity
  have hBpos : 0<X-Y := by
    by_contra! H
    have hBneg : 0< -(X-Y) := by have Hn := sub_ne_zero.mpr hno; omega
    have Hle := Int.le_of_dvd hBneg (dvd_neg.mpr hdiv)
    have Hpos : 0<(p:Int)^n := pow_pos (by exact_mod_cast hp.pos) _
    linarith only [Hle,hYhi,hXpos,Hpos]
  have H := Int.le_of_dvd hBpos hdiv
  have H' : (p:Int)^n<2*X := by linarith only [H,hYlo]
  unfold X at H'
  have HN : p^n<2*(M*Z) := by exact_mod_cast H'
  simpa [mul_assoc] using HN

#print axioms Stage73.nonzeroRootBound73
end Stage73
