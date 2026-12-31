import Prime55
import Good55
import Normalization54
namespace Stage55
open Stage51 Stage52 Stage54
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

structure LocalWitness55 (l : Nat) (c : Case) (j e : Nat) where
  x : ZMod l
  y : ZMod l
  hx : x≠0
  hx1 : x+1≠0
  hy : y≠0
  hy1 : y+1≠0
  link : y+1=(3:ZMod l)^e*(x+1)^c.u
  slope : y^c.A=(2:ZMod l)^j*x^c.S

theorem powPeriodZ55 {l : Nat} [Fact l.Prime] (x : ZMod l) (hx : x≠0) (n : Nat) :
    x^(n%(l-1))=x^n := by
  have H := Nat.mod_add_div n (l-1)
  conv_rhs => rw [←H,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow,mul_one]

theorem rootPowEq55 {l : Nat} [Fact l.Prime] {g : ZMod l}
    (hg : g≠0) (ho : orderOf g=l-1) (m n : Nat) :
    g^m=g^n ↔ m%(l-1)=n%(l-1) := by
  let G := Units.mk0 g hg
  have hG : orderOf G=l-1 := (orderOf_units (y:=G)).symm.trans ho
  have H : G^m=G^n ↔ m% (l-1)=n%(l-1) := by
    rw [pow_eq_pow_iff_modEq,hG]
    rfl
  constructor
  · intro h
    apply H.mp
    apply Units.val_injective
    simpa [G] using h
  · intro h
    have H' := H.mpr h
    simpa [G] using congrArg (fun x : (ZMod l)ˣ => (x:ZMod l)) H'

theorem natUnit55 {l x : Nat} [Fact l.Prime] (hpos : 0<x) (hlt : x<l) : (x:ZMod l)≠0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff x l).mp h
  exact hlt.not_ge (Nat.le_of_dvd hpos hd)

theorem powerNatMod55 {l x n m : Nat} [Fact l.Prime] (hx : ¬ l∣x)
    (h : n%(l-1)=m%(l-1)) : (x^n)%l=(x^m)%l := by
  have hp : l.Prime := Fact.out
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hx).symm
  have hf' : x^(l-1)%l=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using hf
  exact Stage50.powerCongruent x (l-1) n m l hp.one_lt hf' h

/-- All the local equalities of the actual equations, for one auxiliary
    prime whose exponent period divides the chart period. -/
def localWitnessFromEquations55
    (p q a b C d t : Nat) (c : Case) (M J l : Nat)
    [Fact l.Prime]
    (hp : p.Prime) (hq : q.Prime) (hl : 3<l) (hlp : l<p) (hlq : l<q)
    (htu : c.u≤t)
    (hleft : 2^a*p^b+1=3*q) (hright : 2^C*p^d+1=3^t*q^c.u)
    (hperiod : l-1∣M)
    (hrel : b*c.S%M=d*c.A%M)
    (hJ : (J+c.S*a)%M=c.A*C%M) :
    LocalWitness55 l c (J%(l-1)) ((t-c.u)%(l-1)) := by
  let X : ZMod l := (2:ZMod l)^a*(p:ZMod l)^b
  let Y : ZMod l := (2:ZMod l)^C*(p:ZMod l)^d
  have hp' : ¬l∣p := fun h => hlp.ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).mp h)
  have hq' : ¬l∣q := fun h => hlq.ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hq).mp h)
  have h2 : (2:ZMod l)≠0 := by
    exact natUnit55 (l:=l) (x:=2) (by decide) (by omega)
  have h3 : (3:ZMod l)≠0 := natUnit55 (by decide : 0<(3:Nat)) hl
  have hpn : (p:ZMod l)≠0 := fun h => hp' ((ZMod.natCast_eq_zero_iff p l).mp h)
  have hqn : (q:ZMod l)≠0 := fun h => hq' ((ZMod.natCast_eq_zero_iff q l).mp h)
  have hX : X≠0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hpn)
  have hY : Y≠0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hpn)
  have hX1 : X+1=(3:ZMod l)*q := by
    have H := congrArg (fun n : Nat => (n:ZMod l)) hleft
    simpa [X] using H
  have hY1 : Y+1=(3:ZMod l)^t*(q:ZMod l)^c.u := by
    have H := congrArg (fun n : Nat => (n:ZMod l)) hright
    simpa [Y] using H
  have hlink : (3:ZMod l)^(t-c.u)*(X+1)^c.u=Y+1 := by
    have H := equationLink55 p q a b C d t c.u htu hleft hright
    have H' := congrArg (fun n : Nat => (n:ZMod l)) H
    simpa [X,Y] using H'
  have hrel' := congrReduce55 hperiod hrel
  have hJ' := congrReduce55 hperiod hJ
  have hL : 1<l := by omega
  have htwo : 2^(l-1)%l=1 := by
    have h := ZMod.pow_card_sub_one_eq_one h2
    exact (by
      have H := (ZMod.natCast_eq_natCast_iff (2^(l-1)) 1 l).mp (by exact_mod_cast h)
      simpa [Nat.ModEq,Nat.mod_eq_of_lt hL] using H)
  have hpp : p^(l-1)%l=1 := by
    have h := ZMod.pow_card_sub_one_eq_one hpn
    have H := (ZMod.natCast_eq_natCast_iff (p^(l-1)) 1 l).mp (by exact_mod_cast h)
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hL] using H
  have hJ'' : (C*c.A)%(l-1)=(J+a*c.S)%(l-1) := by simpa [Nat.mul_comm] using hJ'.symm
  have hrel'' : (d*c.A)%(l-1)=(b*c.S)%(l-1) := hrel'.symm
  have H := Stage50.localIdentity p a b C d c.A c.S J (l-1) l hL htwo hpp hrel'' hJ''
  have hz : Y^c.A=(2:ZMod l)^J*X^c.S := by
    have H' := (ZMod.natCast_eq_natCast_iff ((2^C*p^d)^c.A) (2^J*(2^a*p^b)^c.S) l).mpr H
    simpa [X,Y] using H'
  refine ⟨X,Y,hX,?_,hY,?_,?_,?_⟩
  · rw [hX1]; exact mul_ne_zero h3 hqn
  · rw [hY1]; exact mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ hqn)
  · rw [powPeriodZ55 _ h3,←hlink]
  · rw [powPeriodZ55 _ h2,hz]

end Stage55
#print axioms Stage55.powPeriodZ55
#print axioms Stage55.rootPowEq55
#print axioms Stage55.localWitnessFromEquations55
