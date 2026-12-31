import Weighted56
import Mathlib.Algebra.Ring.GeomSum
namespace Stage56
open Stage55
set_option maxHeartbeats 0

/-- A direct independent proof of the primitive first exponent pair. -/
theorem primitiveFirst56 (p q a b : Nat) (hq : q.Prime)
    (hp : 5≤p) (ha : 5≤a) (hb : 0<b) (hao : a%2=1)
    (heq : 2^a*p^b+1=3*q) : a.Coprime b := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b (by omega)
  change g=1
  by_contra! hne
  have hg2 : 2≤g := by omega
  have hga : g∣a := Nat.gcd_dvd_left _ _
  have hgb : g∣b := Nat.gcd_dvd_right _ _
  have hgo : Odd g := by
    apply Nat.odd_iff.mpr
    by_contra! hn
    have h2g : 2∣g := Nat.dvd_of_mod_eq_zero (by omega)
    have h2a := Nat.mod_eq_zero_of_dvd (h2g.trans hga)
    omega
  let x := 2^(a/g)*p^(b/g)
  have hapos : 0<a/g := Nat.div_pos (Nat.le_of_dvd (by omega) hga) hg
  have hbpos : 0<b/g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hx2 : 2≤2^(a/g) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤a/g by omega)
  have hxp : p≤p^(b/g) := by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤b/g by omega)
  have hx : 10≤x := by
    unfold x
    nlinarith [Nat.mul_le_mul hx2 hxp]
  have hxpwr : x^g=2^a*p^b := by
    unfold x
    rw [mul_pow,←pow_mul,←pow_mul,Nat.div_mul_cancel hga,Nat.div_mul_cancel hgb]
  have hdiv : x+1∣3*q := by
    have H := hgo.nat_add_dvd_pow_add_pow x 1
    rw [one_pow,hxpwr,heq] at H
    exact H
  obtain ⟨k,hk⟩ := hdiv
  have hkpos : 0<k := by
    by_contra! hz
    rw [show k=0 by omega,mul_zero] at hk
    have := hq.pos
    omega
  have hqd : q∣(x+1)*k := by rw [←hk];exact Nat.dvd_mul_left _ _
  rcases hq.dvd_mul.mp hqd with h|h
  · have hqle := Nat.le_of_dvd (show 0<x+1 by omega) h
    have hpow : x^2≤x^g := Nat.pow_le_pow_right (by omega) hg2
    rw [hxpwr] at hpow
    nlinarith
  · have hqle := Nat.le_of_dvd hkpos h
    have H := Nat.mul_le_mul_left (x+1) hqle
    nlinarith [hq.pos]

theorem largeGap56 (p q a b C d t u : Nat) (hp : p.Prime) (hq : q.Prime)
    (hq11 : 11≤q) (hdb : d<b) (htu : 2*u<t) (hu : 3≤u)
    (hleft : 2^a*p^b+1=3*q) (hright : 2^C*p^d+1=3^t*q^u) :
    a+3≤C := by
  by_contra! h
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega : C≤a+3))
    (Nat.pow_le_pow_right hp.pos hdb.le)
  rw [pow_add,mul_right_comm] at hh
  have H := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤t))
    (Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
  rw [←hright,pow_one] at H
  omega

/-- Minimal inherited consequences from the earlier structural reductions;
    all normalization and primitive first-pair facts are derived below. -/
structure DescendingFacts56 (p q a b C d t u : Nat) : Prop where
  hp : p.Prime
  hq : q.Prime
  pmin : 100000000<p
  q11 : 11≤q
  pPowQ : p^b<q
  a5 : 5≤a
  aodd : a%2=1
  b6 : 6∣b
  bpos : 0<b
  d5 : 5≤d
  db : d<b
  dodd : Odd d
  d3 : ¬3∣d
  uSmall : u=5 ∨ u=7
  tu : 2*u<t
  copCD : C.Coprime d
  copTU : t.Coprime u
  dyadic : 2^(a-2)∣t-u
  detPos : 0<b*C-a*d
  detDiv : 2*(b*C-a*d)∣q-1
  eqLeft : 2^a*p^b+1=3*q
  eqRight : 2^C*p^d+1=3^t*q^u
  tmax : t<2*p
  small : 3^t<q

def inputFromFacts56 {p q a b C d t u : Nat} (s : DescendingFacts56 p q a b C d t u) : Input55 := by
  let g := b.gcd d
  let B := b/g
  let D := d/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left d s.bpos
  have hB : B*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hD : D*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hco : B.Coprime D := Nat.coprime_div_gcd_div_gcd hg
  have h6d : Nat.Coprime 6 d := by
    rw [show 6=2*3 by decide]
    exact (Nat.coprime_two_left.mpr s.dodd).mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr s.d3)
  have h6 : 6∣B :=
    (h6d.of_dvd_right (Nat.gcd_dvd_right b d)).dvd_of_dvd_mul_right (by rw [hB];exact s.b6)
  have hq : p<q := by
    have H : p≤p^b := by simpa using Nat.pow_le_pow_right s.hp.pos (show 1≤b by have := s.bpos;omega)
    exact H.trans_lt s.pPowQ
  have hu : 3≤u := by rcases s.uSmall with h|h <;> omega
  exact {
    p:=p,q:=q,a:=a,b:=b,C:=C,d:=d,t:=t,u:=u,B:=B,D:=D,g:=g
    hp:=s.hp,hq:=s.hq,pmin:=s.pmin,qbound:=hq,ha:=s.a5,aodd:=s.aodd
    cLarge:=largeGap56 p q a b C d t u s.hp s.hq s.q11 s.db s.tu hu s.eqLeft s.eqRight
    b6:=s.b6,bpos:=s.bpos,dpos:=by have:=s.d5;omega,db:=s.db,uSmall:=s.uSmall
    tu:=by have:=s.tu;omega
    copAB:=primitiveFirst56 p q a b s.hq (by have:=s.pmin;omega) s.a5 s.bpos s.aodd s.eqLeft
    copCD:=s.copCD,copTU:=s.copTU,dyadic:=s.dyadic
    detPos:=(Nat.sub_pos_iff_lt.mp s.detPos).le,detDiv:=s.detDiv
    bFactor:=hB,dFactor:=hD,norm6:=h6,normCop:=hco,eqLeft:=s.eqLeft,eqRight:=s.eqRight }

theorem descendingClosure56 {p q a b C d t u : Nat}
    (s : DescendingFacts56 p q a b C d t u)
    (hc : FiniteChecks56) (hm : WeightedMatveevThree56) : False :=
  arithmeticClosureWeighted56 (inputFromFacts56 s) hc s.tmax s.small hm
end Stage56
#print axioms Stage56.primitiveFirst56
#print axioms Stage56.largeGap56
#print axioms Stage56.inputFromFacts56
#print axioms Stage56.descendingClosure56
