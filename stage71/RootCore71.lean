import SquareRoot70
namespace Stage71
open Stage70
set_option maxHeartbeats 0

/-- An iterated square root in the principal p-adic residue class
    is unique. The proof cancels one factor at a time. -/
theorem powerTwoCancel71 (p n s : Nat) (X Y : Int) (hp : p.Prime)
    (h2 : (2:ZMod p)≠0)
    (hXY : (X:ZMod p)=(Y:ZMod p)) (hY : (Y:ZMod p)≠0)
    (h : (p:Int)^n∣X^(2^s)-Y^(2^s)) : (p:Int)^n∣X-Y := by
  letI : Fact p.Prime := ⟨hp⟩
  induction s with
  | zero => simpa using h
  | succ s ih =>
    have he : X^(2^(s+1))-Y^(2^(s+1)) =
        (X^(2^s)-Y^(2^s))*(X^(2^s)+Y^(2^s)) := by
      rw [pow_succ 2, pow_mul,pow_mul]
      ring
    rw [he] at h
    have Hsum : ¬(p:Int)∣X^(2^s)+Y^(2^s) := by
      intro hd
      have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      push_cast at H
      rw [hXY,←two_mul] at H
      exact mul_ne_zero h2 (pow_ne_zero _ hY) H
    exact ih (cancelPrimePower70 p n _ _ hp Hsum h)

/-- The general signed-root cancellation argument, with no limitation
    on the even power of two used in the original equation. -/
theorem signedRootBound71 (p n M Z k s : Nat) (S : Int) (hp : p.Prime)
    (hM : 0<M) (hMp : 2*M<p) (hZ : 0<Z) (hk : 0<k) (hs : 0<s)
    (hres : (Z:ZMod p)=(-1:ZMod p)^k) (hSmod : (S:ZMod p)=(M:ZMod p))
    (hbs : 0<(-1:Int)^(k-1)*S)
    (hbs2 : 2*((-1:Int)^(k-1)*S)<(p:Int)^n)
    (hpow : (p:Int)^n∣((M:Int)*(Z:Int))^(2^s)-S^(2^s)) :
    p^n<2*M*Z := by
  letI : Fact p.Prime := ⟨hp⟩
  let eps := (-1:Int)^k
  let X := (M:Int)*(Z:Int)
  let Y := eps*S
  have heps : eps=-((-1:Int)^(k-1)) := by
    unfold eps
    conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
    ring
  have heps2 : eps^2=1 := by unfold eps; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hepsP : eps^(2^s)=1 := by
    conv_lhs => rw [show s=s-1+1 by omega,pow_succ 2,Nat.mul_comm,pow_mul,heps2]
    simp
  have hYpow : Y^(2^s)=S^(2^s) := by unfold Y; rw [mul_pow,hepsP,one_mul]
  have hh : (p:Int)^n∣X^(2^s)-Y^(2^s) := by rw [hYpow]; exact hpow
  have hcast : (eps:ZMod p)=(-1:ZMod p)^k := by unfold eps; push_cast; ring
  have hXY : (X:ZMod p)=(Y:ZMod p) := by
    unfold X Y
    push_cast
    rw [hres,hSmod,hcast]
    ring
  have hMne : (M:ZMod p)≠0 := by
    intro H
    have H' := Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff _ _).mp H)
    omega
  have hYne : (Y:ZMod p)≠0 := by
    unfold Y
    push_cast
    rw [hcast,hSmod]
    exact mul_ne_zero (by simp) hMne
  have h2 : (2:ZMod p)≠0 := by
    intro H
    have H' := Nat.le_of_dvd (by decide : 0<(2:Nat)) ((ZMod.natCast_eq_zero_iff 2 p).mp H)
    omega
  have hdiv := powerTwoCancel71 p n s X Y hp h2 hXY hYne hh
  have hYneg : 0< -Y := by unfold Y; rw [heps]; linarith only [hbs]
  have hYabs : 2*(-Y)<(p:Int)^n := by unfold Y; rw [heps]; linarith only [hbs2]
  have hXpos : 0<X := by unfold X; positivity
  have H := Int.le_of_dvd (show 0<X-Y by linarith only [hYneg,hXpos]) hdiv
  have H' : (p:Int)^n<2*X := by linarith only [H,hYabs]
  unfold X at H'
  have HN : p^n<2*(M*Z) := by exact_mod_cast H'
  simpa [mul_assoc] using HN

#print axioms Stage71.powerTwoCancel71
#print axioms Stage71.signedRootBound71
end Stage71
