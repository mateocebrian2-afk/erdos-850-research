import AnyRoot72
import RefinedFrontier71
import Mathlib.GroupTheory.OrderOfElement
namespace Stage72
open Stage70 Stage71
set_option maxHeartbeats 0

def overheadP72 (m : Nat) : Nat := if m≤3 then 1 else if m=4 then 2 else m

theorem overheadBoundP72 (p m : Nat) (hpmin : 970000000000000<p)
    (hm : 1≤m ∧ m≤27) : (2*scale72 m)^m<p^(overheadP72 m) := by
  by_cases H : m≤4
  · have Hm : m=1∨m=2∨m=3∨m=4 := by omega
    have H0 : (2*scale72 m)^m≤970000000000000^(overheadP72 m) := by
      rcases Hm with rfl|rfl|rfl|rfl <;> decide
    exact H0.trans_lt (Nat.pow_lt_pow_left hpmin (by unfold overheadP72; split_ifs <;> omega))
  · have HH := (scaleBounds72 m hm).2.trans hpmin
    have HE : overheadP72 m=m := by unfold overheadP72; split_ifs <;> omega
    rw [HE]
    exact Nat.pow_lt_pow_left HH (by omega)

/-- T is a multiple of the order of 3 modulo p^6, and the principal
    root 3^h is an actual positive integer larger than p^6. -/
theorem orderInitial72 (p q a c d t u : Nat) (hp : p.Prime)
    (htu : u<t) (hd : 6≤d)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    let h := orderOf (3:ZMod (p^6))
    0<h ∧ h∣t-u ∧ p^6<3^h ∧ ((3^h:Nat):ZMod p)=1 := by
  dsimp only
  let P := p^6
  let h := orderOf (3:ZMod P)
  have H := shifted70 p q a 6 c d t u htu.le hx hy
  have HC := congrArg (fun n : Nat => (n:ZMod P)) H
  push_cast at HC
  have hP : (p:ZMod P)^6=0 := by
    have HH : ((p^6:Nat):ZMod P)=0 := by unfold P; simp
    simpa only [Nat.cast_pow] using HH
  have hD : (p:ZMod P)^d=0 := by
    rw [show d=6+(d-6) by omega,pow_add,hP,zero_mul]
  rw [hP,hD] at HC
  simp at HC
  have hh : h∣t-u := orderOf_dvd_of_pow_eq_one HC
  have hpos : 0<h := by
    by_contra! h0
    have hzero : h=0 := by omega
    rw [hzero,zero_dvd_iff] at hh
    omega
  have Hpow : (3:ZMod P)^h=1 := pow_orderOf_eq_one _
  have Hmod : ((3^h:Nat):ZMod P)=1 := by push_cast; exact Hpow
  have h3 : 1<(3:Nat)^h := Nat.one_lt_pow hpos.ne' (by decide)
  have Hsub : (((3^h-1:Nat):ZMod P))=0 := by
    rw [Nat.cast_sub (by omega),Hmod,Nat.cast_one,sub_self]
  have Hdvd := (ZMod.natCast_eq_zero_iff _ _).mp Hsub
  have Hle := Nat.le_of_dvd (show 0<3^h-1 by omega) Hdvd
  have hpd : p∣P := by unfold P; exact dvd_pow_self p (by decide)
  have Hpd := hpd.trans Hdvd
  have Hzmod := (ZMod.natCast_eq_zero_iff _ _).mpr Hpd
  rw [Nat.cast_sub (by omega),Nat.cast_one] at Hzmod
  change 0<h ∧ h∣t-u ∧ P<3^h ∧ ((3^h:Nat):ZMod p)=1
  exact ⟨hpos,hh,by omega,sub_eq_zero.mp Hzmod⟩

/-- A new finite bound for the multiplier of the exact multiplicative order.
    All arithmetic hypotheses are explicit. The only computational
    input is the table of small truncated polynomial identities. -/
theorem orderRatio72 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hca : c<a) (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hcop : t.Coprime u) (hd : 6*u+59≤d) (hcap : d-6*u≤163)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    let h := orderOf (3:ZMod (p^6))
    ∃ m : Nat, 0<h ∧ 0<m ∧ m≤4 ∧ t-u=h*m ∧ m.Coprime u ∧
      36*m<d-6*u+overheadP72 m := by
  dsimp only
  let h := orderOf (3:ZMod (p^6))
  obtain ⟨hhpos,hhdiv,hZP,hZmod⟩ := orderInitial72 p q a c d t u hp htu (by omega) hx hy
  obtain ⟨m,hmEq⟩ := hhdiv
  have hmpos : 0<m := by
    by_contra! hm0
    have hzero : m=0 := by omega
    rw [hzero,mul_zero] at hmEq
    omega
  let Z := 3^h
  have hZpos : 0<Z := by unfold Z; positivity
  have hT : 3^(t-u)=Z^m := by rw [hmEq,pow_mul]
  have hbd : 6*u≤d := by omega
  have hUpper := shiftUpper70 p q a 6 c d t u hp.pos hca (by have := hu.1; omega) htu.le hbd hx hy
  have H0 : p^(6*m)<3^(t-u) := by
    rw [pow_mul,hT]
    exact Nat.pow_lt_pow_left hZP hmpos.ne'
  have Hcap := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (H0.trans hUpper)
  have hm27 : m≤27 := by omega
  let P := p^6
  let U := 2^a
  have H := shifted70 p q a 6 c d t u htu.le hx hy
  rw [hT] at H
  change Z^m*(1+P*U)^u=1+2^c*p^d at H
  have hdiv : ((P:Nat):Int)^6∣(Z:Int)^m*(1+(P:Int)*(U:Int))^u-1 := by
    have H0 : P^6∣2^c*p^d := by
      unfold P
      rw [←pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : 6*6≤d)) _
    have HH := Int.ofNat_dvd.mpr H0
    push_cast at HH
    have HE := congrArg Int.ofNat H
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at HE
    norm_num at HE
    have H1 : (Z:Int)^m*(1+(P:Int)*(U:Int))^u-1=(2:Int)^c*(p:Int)^d := by linarith only [HE]
    rw [H1]
    exact HH
  have Hroot := principalLower72 p U Z m u hp hpmin (by unfold U; positivity) hheight hZpos hZmod ⟨hmpos,hm27⟩ hu hdiv
  have Hroot' : p^(36*m)<(2*scale72 m)^m*3^(t-u) := by
    rw [pow_mul,hT,←mul_pow]
    exact Nat.pow_lt_pow_left Hroot hmpos.ne'
  have Hov := overheadBoundP72 p m hpmin ⟨hmpos,hm27⟩
  have Hmul := Hroot'.trans (Nat.mul_lt_mul_of_lt_of_lt Hov hUpper)
  rw [←pow_add,Nat.add_comm (overheadP72 m)] at Hmul
  have Hgap := (Nat.pow_lt_pow_iff_right hp.one_lt).mp Hmul
  have hm4 : m≤4 := by
    by_contra! H
    have HE : overheadP72 m=m := by unfold overheadP72; split_ifs <;> omega
    rw [HE] at Hgap
    omega
  have hcopT := (Nat.coprime_sub_self_left htu.le).mpr hcop
  have hmdvd : m∣t-u := ⟨h,by rw [hmEq,mul_comm]⟩
  exact ⟨m,hhpos,hmpos,hm4,hmEq,hcopT.of_dvd_left hmdvd,Hgap⟩

theorem frontierMax72 : remaining71.all (fun z => decide (z.2-6*z.1≤163))=true := by native_decide

theorem chartOrder72 (p q a c d t u : Nat) (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hca : c<a) (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hcop : t.Coprime u) (hprior : (u,d)∈remaining71)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    let h := orderOf (3:ZMod (p^6))
    ∃ m : Nat, 0<h ∧ 0<m ∧ m≤4 ∧ t-u=h*m ∧ m.Coprime u ∧
      36*m<d-6*u+overheadP72 m := by
  have H := (List.mem_filter.mp hprior).1
  have HD := of_decide_eq_true (List.mem_filter.mp H).2
  have Hcap := of_decide_eq_true (List.all_eq_true.mp frontierMax72 (u,d) hprior)
  exact orderRatio72 p q a c d t u hp hpmin hheight hca htu hu hcop HD Hcap hx hy

#print axioms Stage72.orderInitial72
#print axioms Stage72.orderRatio72
#print axioms Stage72.chartOrder72
end Stage72
