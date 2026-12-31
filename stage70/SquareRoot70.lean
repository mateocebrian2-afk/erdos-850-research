import HalfTail70
namespace Stage70
open Finset
set_option maxHeartbeats 0

/-- Cancel a prime-power factor across a factor prime to p. -/
theorem cancelPrimePower70 (p n : Nat) (x y : Int) (hp : p.Prime)
    (hy : ¬(p:Int)∣y) (h : (p:Int)^n∣x*y) : (p:Int)^n∣x := by
  have hn : ¬p∣y.natAbs := by
    intro H
    exact hy (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr H))
  have hc : (p^n).Coprime y.natAbs := (hp.coprime_iff_not_dvd.mpr hn).pow_left n
  have H : p^n∣x.natAbs*y.natAbs := by
    rw [←Int.natAbs_mul]
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    simpa only [Int.natCast_pow] using h
  have H' := hc.dvd_of_dvd_mul_right H
  have HH := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr H')
  simpa only [Int.natCast_pow] using HH

/-- Select the sign of the recovered square root by its residue modulo p.
    The chosen truncation has the opposite real sign, so no small positive
    square root can lie in the same congruence class. -/
theorem signedRootLower70 (p b U Z u k : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hU : 0<U) (hUp : U≤p) (hZ : 0<Z)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : 0<k) (hk10 : k≤10) (hkb : k≤b)
    (hres : (Z:ZMod p)=(-1:ZMod p)^k)
    (h : ((p^b:Nat):Int)^k∣(Z:Int)^2*(1+((p^b:Nat):Int)*(U:Int))^u-1) :
    p^(b*k-1)<Z := by
  letI : Fact p.Prime := ⟨hp⟩
  let P := p^b
  let M := (scale70:Int)
  let S := halfTail70 u k ((P:Int)*(U:Int))
  let eps := (-1:Int)^k
  let B := M*(Z:Int)-eps*S
  let A := M*(Z:Int)+eps*S
  have hsq : eps^2=1 := by unfold eps; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have hsign : eps=-((-1:Int)^(k-1)) := by
    unfold eps
    conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
    ring
  obtain ⟨hbs,hbs2⟩ := halfBounds70 p b U u k hpmin hU hUp hu hk hk10 hkb
  change 0<(-1:Int)^(k-1)*S at hbs
  change 2*((-1:Int)^(k-1)*S)<(P:Int)^k at hbs2
  have hsneg : 0< -(eps*S) := by rw [hsign]; linarith only [hbs]
  have hsbound : 2*(-(eps*S))<(P:Int)^k := by rw [hsign]; linarith only [hbs2]
  have hdiv := halfSquaredCong70 (P:Int) (U:Int) (Z:Int) u k hu hk10 h
  have hBA : B*A=M^2*(Z:Int)^2-S^2 := by
    unfold B A
    linear_combination -(S^2)*hsq
  have hBAdiv : (P:Int)^k∣B*A := by
    rw [hBA]
    simpa [M,mul_pow] using hdiv
  have hp0 : 0<p := hp.pos
  have hPp : p∣P := by
    unfold P
    exact dvd_pow_self p (by omega)
  have hxp : (p:Int)∣(P:Int)*(U:Int) := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hPp) _
  have hSdiv := hxp.trans (halfConstMod70 u k ((P:Int)*(U:Int)) hu hk)
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hSdiv
  push_cast at hcast
  have hSmod : (S:ZMod p)=(scale70:ZMod p) := sub_eq_zero.mp hcast
  have hM2 : ((2*scale70:Nat):ZMod p)≠0 := by
    intro he
    have H := Nat.le_of_dvd (by decide : 0<2*scale70) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    norm_num [scale70] at H
    omega
  have heps : (eps:ZMod p)=(-1:ZMod p)^k := by unfold eps; push_cast; ring
  have hAmod : (A:ZMod p)=((2*scale70:Nat):ZMod p)*(-1:ZMod p)^k := by
    unfold A M
    push_cast
    rw [hres,heps,hSmod]
    ring
  have hAprime : ¬(p:Int)∣A := by
    intro hd
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    rw [hAmod] at H
    exact (mul_ne_zero hM2 (by simp)) H
  have hdivp : (p:Int)^(b*k)∣B*A := by
    simpa [P,pow_mul] using hBAdiv
  have hB := cancelPrimePower70 p (b*k) B A hp hAprime hdivp
  have hMpos : 0<M := by unfold M; decide
  have hBpos : 0<B := by
    unfold B
    have H := mul_pos hMpos (show (0:Int)<Z by exact_mod_cast hZ)
    linarith only [H,hsneg]
  have Hle := Int.le_of_dvd hBpos hB
  have hlow : (p:Int)^(b*k)<2*M*(Z:Int) := by
    unfold B at Hle
    have Hbound : 2*(-(eps*S))<(p:Int)^(b*k) := by
      simpa [P,pow_mul] using hsbound
    linarith only [Hle,Hbound]
  have hpbig : (2:Int)*M<(p:Int) := by
    unfold M
    norm_num [scale70]
    exact_mod_cast (show 524288<p by omega)
  have H1 := hlow.trans (mul_lt_mul_of_pos_right hpbig (show (0:Int)<Z by exact_mod_cast hZ))
  have hbk : 1≤b*k := Nat.mul_pos (by omega) hk
  rw [show b*k=(b*k-1)+1 by omega,pow_succ'] at H1
  exact_mod_cast (show (p:Int)^(b*k-1)<(Z:Int) from (mul_lt_mul_left (show 0<(p:Int) by exact_mod_cast hp0)).mp H1)

#print axioms Stage70.cancelPrimePower70
#print axioms Stage70.signedRootLower70
end Stage70
