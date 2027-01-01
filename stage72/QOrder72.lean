import QDigits72
import POrder72
namespace Stage72
open Stage70
set_option maxHeartbeats 0

/-- The determinant J=a*d-6*c is coprime to 6d. -/
theorem determinantCoprime72 (a c d J : Nat)
    (ha : a.Coprime 6) (hd : d.Coprime 6) (hc : c.Coprime d)
    (hJ : J+6*c=a*d) : J.Coprime (6*d) := by
  apply Nat.coprime_of_dvd'
  intro l hl hlj hl6d
  rcases hl.dvd_mul.mp hl6d with hl6|hld
  · have H : l∣a*d := by rw [←hJ]; exact dvd_add hlj (dvd_mul_of_dvd_left hl6 c)
    rcases hl.dvd_mul.mp H with hla|hld
    · have h1 := Nat.eq_one_of_dvd_coprimes ha hla hl6
      rw [h1]
    · have h1 := Nat.eq_one_of_dvd_coprimes hd hld hl6
      rw [h1]
  · have H : l∣6*c := by
      have Hd : l∣a*d := dvd_mul_of_dvd_right hld a
      rw [←hJ] at Hd
      exact (Nat.dvd_add_iff_right (n:=6*c) hlj).mpr Hd
    rcases hl.dvd_mul.mp H with hl6|hlc
    · have h1 := Nat.eq_one_of_dvd_coprimes hd hld hl6
      rw [h1]
    · have h1 := Nat.eq_one_of_dvd_coprimes hc hlc hld
      rw [h1]

/-- The two original equations give the mixed q-adic congruence
    without assuming an independent local character condition. -/
theorem qMixed72 (p q a c d t u J : Nat)
    (hu : 3≤u) (hJ : J+6*c=a*d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (2:Int)^J ≡ (3*(q:Int)-1)^d [ZMOD (q:Int)^3] := by
  let X := 2^a*p^6
  let Y := 2^c*p^d
  have Hnat : (2:Nat)^J*Y^6=X^d := by
    unfold X Y
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
    rw [←mul_assoc,←pow_add,Nat.mul_comm c 6,hJ,Nat.mul_comm d 6]
  have HX : (X:Int)=3*(q:Int)-1 := by
    change 2^a*p^6+1=3*q at hx
    have H := congrArg Int.ofNat hx
    push_cast at H
    change (X:Int)+1=3*(q:Int) at H
    linarith only [H]
  have Hmix : (2:Int)^J*(Y:Int)^6=(3*(q:Int)-1)^d := by
    rw [←HX]
    exact_mod_cast Hnat
  have Hdiv : (q:Int)^3∣(Y:Int)+1 := by
    have Hd : q^3∣2^c*p^d+1 := by rw [hy]; exact dvd_mul_of_dvd_right (pow_dvd_pow q hu) _
    exact_mod_cast Hd
  have HY : (Y:Int) ≡ -1 [ZMOD (q:Int)^3] := Int.modEq_iff_dvd.mpr (by
    have H : (q:Int)^3∣-((Y:Int)+1) := dvd_neg.mpr Hdiv
    convert H using 1 <;> ring)
  have H := (HY.pow 6).mul_left ((2:Int)^J)
  rw [Hmix] at H
  norm_num at H
  exact H.symm

/-- q-side order multiplier. A nontrivial multiplier must be >=5
    and consumes at least 17 units of d per multiplier. -/
theorem qOrderRatio72 (p q a c d t u J : Nat) (hp : p.Prime) (hq : q.Prime)
    (hpmin : 970000000000000<p) (ha0 : 3≤a) (hheight : 2^a≤p) (hc0 : 0<c)
    (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d) (hdcap : d≤253)
    (ha : a.Coprime 6) (hdo : Odd d) (hd6 : d.Coprime 6) (hcd : c.Coprime d)
    (hJ : J+6*c=a*d) (hJ0 : 0<J)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    let h := orderOf (-2:ZMod q)
    ∃ m : Nat, 0<h ∧ 0<m ∧ J=h*m ∧ m.Coprime (6*d) ∧
      (m=1 ∨ (m=5∨m=7∨m=11∨m=13) ∧ 17*m<d) := by
  letI : Fact q.Prime := ⟨hq⟩
  dsimp only
  let h := orderOf (-2:ZMod q)
  have hJcop := determinantCoprime72 a c d J ha hd6 hcd hJ
  have h6 : 6∣6*d := dvd_mul_right 6 d
  have hJodd := (hJcop.of_dvd_right ((by decide : 2∣6).trans h6)).odd_of_right
  have hqmStrong : p^6+1<q := by
    have H : (8:Nat)≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha0
    have H' := Nat.mul_le_mul_right (p^6) H
    have Hpos : p≤p^6 := Nat.le_self_pow (by decide : 6≠0) p
    omega
  have hqm : p^6<q := by omega
  have hqp : p<q := (Nat.le_self_pow (by decide : 6≠0) p).trans_lt hqm
  have hqmin := hpmin.trans hqp
  have Hmixed := qMixed72 p q a c d t u J hu.1 hJ hx hy
  have Hmod := Hmixed.of_dvd (show (q:Int)∣(q:Int)^3 by exact dvd_pow_self _ (by decide))
  have Hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.modEq_iff_dvd.mp Hmod)
  push_cast at Hcast
  have hqzero : (q:ZMod q)=0 := by simp
  rw [hqzero] at Hcast
  simp at Hcast
  have H2 : (2:ZMod q)^J=-1 := by
    have Hneg : (-1:ZMod q)^d=-1 := by rw [hdo.neg_pow,one_pow]
    rw [Hneg] at Hcast
    exact (sub_eq_zero.mp Hcast).symm
  have Hpow : (-2:ZMod q)^J=1 := by rw [hJodd.neg_pow,H2,neg_neg]
  have hh : h∣J := orderOf_dvd_of_pow_eq_one Hpow
  have hhpos : 0<h := by
    by_contra! h0
    have hzero : h=0 := by omega
    rw [hzero,zero_dvd_iff] at hh
    omega
  obtain ⟨m,hmEq⟩ := hh
  have hmpos : 0<m := by
    by_contra! H
    have hm0 : m=0 := by omega
    rw [hm0,mul_zero] at hmEq
    omega
  have hmodd : Odd m := (Nat.odd_mul.mp (show Odd (h*m) by rwa [←hmEq])).2
  have hodd : Odd h := (Nat.odd_mul.mp (show Odd (h*m) by rwa [←hmEq])).1
  have hmdvd : m∣J := ⟨h,by rw [hmEq,mul_comm]⟩
  have hmcop := hJcop.of_dvd_left hmdvd
  let Z := 2^h
  have hZpos : 0<Z := by unfold Z; positivity
  have Hord : (-2:ZMod q)^h=1 := pow_orderOf_eq_one _
  have hZmod : (Z:ZMod q)=-1 := by
    unfold Z
    push_cast
    rw [hodd.neg_pow] at Hord
    exact neg_eq_iff_eq_neg.mp Hord
  have HqZ : ((Z+1:Nat):ZMod q)=0 := by push_cast; rw [hZmod]; ring
  obtain ⟨A,hA⟩ := (ZMod.natCast_eq_zero_iff _ _).mp HqZ
  have hApos : 0<A := by
    by_contra! H; have HA0 : A=0 := by omega
    rw [HA0,mul_zero] at hA; omega
  have HZlower : q≤Z+1 := Nat.le_of_dvd (by omega) ⟨A,hA⟩
  have HZlower' : p^6<Z := by omega
  have hT : 2^J=Z^m := by rw [hmEq,pow_mul]
  have hJle : J<a*d := by omega
  have hJupper : 2^J<p^d := by
    have H := Nat.pow_lt_pow_right (by decide : 1<(2:Nat)) hJle
    rw [pow_mul] at H
    exact H.trans_le (Nat.pow_le_pow_left hheight d)
  have Hm0 : p^(6*m)<2^J := by rw [pow_mul,hT]; exact Nat.pow_lt_pow_left HZlower' hmpos.ne'
  have Hmd := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (Hm0.trans hJupper)
  have hm42 : m≤42 := by omega
  refine ⟨m,hhpos,hmpos,hmEq,hmcop,?_⟩
  by_cases hm1 : m=1
  · exact Or.inl hm1
  · have hcong : (q:Int)^3∣(Z:Int)^m-(3*(q:Int)-1)^d := by
      have H := Int.modEq_iff_dvd.mp Hmixed.symm
      have Ht : (2:Int)^J=(Z:Int)^m := by exact_mod_cast hT
      rwa [Ht] at H
    have hc3 : m.Coprime (3*d) := hmcop.of_dvd_right (by exact ⟨2,by ring⟩)
    have Hq := qRootDigits72 q m d A Z hq hqmin (by omega) hmodd hdo (by omega) hdcap hc3 hApos hZpos hA hcong
    have Hsmall : 8*m^2<p := by
      have H1 := Nat.pow_le_pow_left hm42 2
      have H2 := Nat.mul_le_mul_left 8 H1
      omega
    have Hq' := Hq.trans (Nat.mul_lt_mul_of_pos_right Hsmall hZpos)
    have Hp18 : p^18<q^3 := by
      change p^(6*3)<q^3
      rw [pow_mul]
      exact Nat.pow_lt_pow_left hqm (by decide)
    have Hpz := Hp18.trans Hq'
    rw [show (18:Nat)=17+1 by decide,pow_succ'] at Hpz
    have Hz := Nat.lt_of_mul_lt_mul_left Hpz
    have Hm1 : p^(17*m)<2^J := by rw [pow_mul,hT]; exact Nat.pow_lt_pow_left Hz hmpos.ne'
    have hGap := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (Hm1.trans hJupper)
    have hm14 : m≤14 := by omega
    have hc6 := hmcop.of_dvd_right h6
    have Htab : ∀ n : Fin 15, n.val.Coprime 6 → 0<n.val → n.val=1∨n.val=5∨n.val=7∨n.val=11∨n.val=13 := by decide
    have Hm := Htab ⟨m,by omega⟩ hc6 hmpos
    exact Or.inr ⟨Hm.resolve_left hm1,hGap⟩

#print axioms Stage72.determinantCoprime72
#print axioms Stage72.qMixed72
#print axioms Stage72.qOrderRatio72
end Stage72
