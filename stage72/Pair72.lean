import QOrder72
import Mathlib.FieldTheory.Finite.Basic
namespace Stage72
open Stage70 Stage71
set_option maxHeartbeats 0

/-- The inherited p^6 Wieferich divisibility transports the order
    from the prime-power ring to p-1. -/
theorem pOrderDiv72 (p : Nat) (hw : p^6∣3^(p-1)-1) :
    orderOf (3:ZMod (p^6))∣p-1 := by
  have H := (ZMod.natCast_eq_zero_iff _ _).mpr hw
  have Hp : 1≤(3:Nat)^(p-1) := Nat.succ_le_iff.mpr (by positivity)
  rw [Nat.cast_sub Hp,Nat.cast_pow,Nat.cast_one] at H
  exact orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp H)

/-- The q-side order is odd, so it divides (q-1)/2 and hence also the
    explicit polynomial 2^(a-1)p^6-1 from the left equation. -/
theorem qOrderDiv72 (p q a J : Nat) (hq : q.Prime) (hqmin : 2<q) (ha : 1≤a)
    (hJodd : Odd J) (hJdiv : orderOf (-2:ZMod q)∣J)
    (hx : 2^a*p^6+1=3*q) :
    orderOf (-2:ZMod q)∣(q-1)/2 ∧ orderOf (-2:ZMod q)∣2^(a-1)*p^6-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  let h := orderOf (-2:ZMod q)
  have h2 : (2:ZMod q)≠0 := by
    intro H
    have H' := (ZMod.natCast_eq_zero_iff 2 q).mp H
    have := Nat.le_of_dvd (by decide : 0<(2:Nat)) H'
    omega
  have Hq : h∣q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr h2))
  have hcop := (hJodd.coprime_two_right).of_dvd_left hJdiv
  obtain ⟨r,hr⟩ := hq.odd_of_ne_two (by omega)
  have Hqe : q-1=2*r := by omega
  rw [Hqe] at Hq
  have Hr := hcop.dvd_of_dvd_mul_left Hq
  have Hlhs : (2:Nat)^(a-1)*p^6=3*r+1 := by
    have HX : 2^a=2*(2:Nat)^(a-1) := by rw [←pow_succ',Nat.sub_add_cancel ha]
    rw [HX,mul_assoc,hr] at hx
    omega
  have Hleft : 2^(a-1)*p^6-1=3*r := by omega
  constructor
  · rw [Hqe,mul_comm 2 r,Nat.mul_div_cancel _ (by decide)]
    exact Hr
  · rw [Hleft]
    exact dvd_mul_of_dvd_right Hr 3

/-- The shared divisor of the two order lengths is constrained by
    the two simultaneous congruences, since p is one modulo it. -/
theorem commonOrder72 (p a h k : Nat) (hp : 0<p)
    (hdiv : h∣p-1) (kdiv : k∣2^(a-1)*p^6-1) :
    Nat.gcd h k∣2^(a-1)-1 := by
  let g := Nat.gcd h k
  let U := 2^(a-1)
  have H1 : g∣p-1 := (Nat.gcd_dvd_left h k).trans hdiv
  have H2 : g∣U*p^6-1 := (Nat.gcd_dvd_right h k).trans kdiv
  have H3 : g∣U*(p^6-1) := dvd_mul_of_dvd_right (H1.trans (Nat.sub_one_dvd_pow_sub_one p 6)) _
  have H4 := Nat.dvd_sub H2 H3
  have hU : 0<U := by unfold U; positivity
  have hP : 0<p^6 := by positivity
  have Hle : U≤U*p^6 := Nat.le_mul_of_pos_right _ hP
  have He : (U*p^6-1)-U*(p^6-1)=U-1 := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    omega
  rwa [He] at H4

def allowed72 (u d m n : Nat) : Bool :=
  decide (0<m ∧ m≤4 ∧ m.Coprime u ∧ 36*m<d-6*u+overheadP72 m ∧
    0<n ∧ n.Coprime (6*d) ∧ (n=1∨(n=5∨n=7∨n=11∨n=13)∧17*n<d))

def pairedLocal72 (u d : Nat) : List (Nat×Nat) :=
  ((List.range 5).flatMap (fun m => (List.range 14).map (fun n => (m,n)))).filter
    (fun z => allowed72 u d z.1 z.2)

def paired72 : List (Nat×Nat×Nat×Nat) :=
  remaining71.flatMap (fun z => (pairedLocal72 z.1 z.2).map (fun w => (z.1,z.2,w.1,w.2)))

theorem pairCoverage72 (u d m n : Nat) (hprior : (u,d)∈remaining71)
    (hm : 0<m ∧ m≤4 ∧ m.Coprime u ∧ 36*m<d-6*u+overheadP72 m)
    (hn : 0<n ∧ n.Coprime (6*d) ∧ (n=1∨(n=5∨n=7∨n=11∨n=13)∧17*n<d)) :
    (u,d,m,n)∈paired72 := by
  apply List.mem_flatMap.mpr
  refine ⟨(u,d),hprior,?_⟩
  apply List.mem_map.mpr
  refine ⟨(m,n),?_,rfl⟩
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,hn.1,hn.2.1,hn.2.2⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨m,List.mem_range.mpr (by have := hm.2.1; omega),?_⟩
  have Hn : n<14 := by
    rcases hn.2.2 with H|⟨H,_⟩
    · omega
    · omega
  exact List.mem_map.mpr ⟨n,List.mem_range.mpr Hn,rfl⟩

theorem simultaneous72 (p q a c d t u J : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (ha0 : 3≤a) (hc0 : 0<c) (hca : c<a)
    (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hcop : t.Coprime u)
    (ha : a.Coprime 6) (hdo : Odd d) (hd6 : d.Coprime 6) (hcd : c.Coprime d)
    (hJ : J+6*c=a*d) (hJ0 : 0<J) (hprior : (u,d)∈remaining71)
    (hw : p^6∣3^(p-1)-1)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    let hpOrd := orderOf (3:ZMod (p^6))
    let hqOrd := orderOf (-2:ZMod q)
    ∃ m n : Nat, (u,d,m,n)∈paired72 ∧ t-u=hpOrd*m ∧ J=hqOrd*n ∧
      hpOrd∣p-1 ∧ hqOrd∣(q-1)/2 ∧ hqOrd∣2^(a-1)*p^6-1 ∧
      Nat.gcd hpOrd hqOrd∣2^(a-1)-1 := by
  dsimp only
  obtain ⟨m,hpPos,hm,hm4,hTm,hmc,hmg⟩ := chartOrder72 p q a c d t u hp hpmin hheight hca htu hu hcop hprior hx hy
  have H := (List.mem_filter.mp hprior).1
  have hd := of_decide_eq_true (List.mem_filter.mp H).2
  change 6*u+59≤d at hd
  have Hcap := of_decide_eq_true (List.all_eq_true.mp frontierMax72 (u,d) hprior)
  change d-6*u≤163 at Hcap
  have hdcap : d≤253 := by have := hu.2.1; omega
  obtain ⟨n,hqPos,hn,hJn,hnc,hng⟩ := qOrderRatio72 p q a c d t u J hp hq hpmin ha0 hheight hc0 hu hd hdcap ha hdo hd6 hcd hJ hJ0 hx hy
  have hJcop := determinantCoprime72 a c d J ha hd6 hcd hJ
  have hJodd := (hJcop.of_dvd_right (show 2∣6*d by exact (by decide : 2∣6).trans (dvd_mul_right 6 d))).odd_of_right
  have hqgt : 2<q := by
    have H : (8:Nat)≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha0
    have H' := Nat.mul_le_mul_right (p^6) H
    have hPpos : 0<p^6 := by positivity
    omega
  have hPD := pOrderDiv72 p hw
  have hQD := qOrderDiv72 p q a J hq hqgt (by omega) hJodd ⟨n,hJn⟩ hx
  exact ⟨m,n,pairCoverage72 u d m n hprior ⟨hm,hm4,hmc,hmg⟩ ⟨hn,hnc,hng⟩,hTm,hJn,hPD,hQD.1,hQD.2,commonOrder72 p a _ _ hp.pos hPD hQD.2⟩

theorem pairCounts72 : paired72.length=1180 := by native_decide
theorem forcedP72 :
    (remaining71.filter (fun z => (pairedLocal72 z.1 z.2).all (fun w => w.1==1))).length=12 := by native_decide
theorem forcedQ72 :
    (remaining71.filter (fun z => (pairedLocal72 z.1 z.2).all (fun w => w.2==1))).length=8 := by native_decide
theorem forcedBoth72 :
    (remaining71.filter (fun z => (pairedLocal72 z.1 z.2).all (fun w => w.1==1 && w.2==1))).length=2 := by native_decide

#print axioms Stage72.commonOrder72
#print axioms Stage72.pairCoverage72
#print axioms Stage72.simultaneous72
#print axioms Stage72.pairCounts72
#print axioms Stage72.forcedBoth72
end Stage72
