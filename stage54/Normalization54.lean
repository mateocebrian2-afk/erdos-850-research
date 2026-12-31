import FreshChain54
import Grouped52
namespace Stage54
open Stage50
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Bézout from the Euclidean recursion, independent of Mathlib. -/
theorem bezout54 (a b : Nat) :
    ∃ x y : Int, x*(a:Int)+y*(b:Int)=(a.gcd b : Nat) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a=0
    · subst a
      exact ⟨0,1,by simp⟩
    · have hap : 0<a := by omega
      obtain ⟨x,y,h⟩ := ih (b%a) (Nat.mod_lt b hap) a
      rw [Nat.gcd_rec a b]
      refine ⟨y-x*((b/a:Nat):Int),x,?_⟩
      have Hd := congrArg (fun n : Nat => (n:Int)) (Nat.mod_add_div b a)
      change ((b%a+a*(b/a):Nat):Int)=(b:Int) at Hd
      rw [Int.natCast_add,Int.natCast_mul] at Hd
      have Hr : ((b%a:Nat):Int)=(b:Int)-(a:Int)*((b/a:Nat):Int) := by omega
      rw [Hr] at h
      grind

theorem intUnitCancel54 (b r u v x y : Int) (hbez : x*b+y*r=1)
    (h : b*u%r=b*v%r) : u%r=v%r := by
  have hd : r∣b*u-b*v := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  obtain ⟨k,hk⟩ := hd
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨x*k+y*(u-v),?_⟩
  grind

theorem modCancel54 (b r u v : Nat) (hc : b.Coprime r)
    (h : b*u%r=b*v%r) : u%r=v%r := by
  obtain ⟨x,y,hbez⟩ := bezout54 b r
  rw [hc.gcd_eq_one] at hbez
  have H := congrArg (fun n : Nat => (n:Int)) h
  change ((b*u%r:Nat):Int)=((b*v%r:Nat):Int) at H
  simp only [Int.natCast_emod,Int.natCast_mul] at H
  have H' := intUnitCancel54 b r u v x y hbez H
  exact Int.natCast_inj.mp (by simpa only [Int.natCast_emod] using H')

/-- Construct the unique normalized chart label modulo the cofactor. -/
theorem labelExists54 (b r D : Nat) (hr : 0<r) (hc : b.Coprime r) :
    ∃ z, z<r ∧ b*z%r=D%r := by
  obtain ⟨x,y,hbez⟩ := bezout54 b r
  rw [hc.gcd_eq_one] at hbez
  have hr' : 0<(r:Int) := by exact_mod_cast hr
  let w := (x*(D:Int))%(r:Int)
  let z := w.toNat
  have hw : 0≤w := Int.emod_nonneg _ (by omega)
  have hz : (z:Int)=w := Int.toNat_of_nonneg hw
  refine ⟨z,?_,?_⟩
  · have H := Int.emod_lt_of_pos (x*(D:Int)) hr'
    change w<(r:Int) at H
    omega
  · apply Int.natCast_inj.mp
    simp only [Int.natCast_emod,Int.natCast_mul,hz]
    calc
      (b:Int)*w%r = ((b:Int)*(x*(D:Int)))%r := by
        rw [Int.mul_emod (b:Int) w r, Int.mul_emod (b:Int) (x*(D:Int)) r]
        simp [w]
      _ = (D:Int)%r := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        apply Int.emod_eq_zero_of_dvd
        refine ⟨-y*(D:Int),?_⟩
        grind

def Normalized54 (B D U : Nat) (q : Chart) : Prop :=
  u q=U ∧ 0<m q ∧ A q=Nat.gcd B (m q) ∧ z q<m q/A q ∧
    (B/A q*z q)%(m q/A q)=D%(m q/A q)

theorem normalizedExists54 (B D U M : Nat) (hM : 0<M) :
    ∃ z, Normalized54 B D U (U,M,Nat.gcd B M,z) := by
  let A := Nat.gcd B M
  have ha : 0<A := Nat.gcd_pos_of_pos_right B hM
  have hr : 0<M/A := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_right B M)) ha
  have hc : (B/A).Coprime (M/A) := Nat.coprime_div_gcd_div_gcd ha
  obtain ⟨z,hz,hrel⟩ := labelExists54 (B/A) (M/A) D hr hc
  exact ⟨z,rfl,hM,rfl,hz,hrel⟩

theorem normalizedDiv54 (B D U : Nat) (q : Chart) (hq : Normalized54 B D U q) : A q∣B := by
  rw [hq.2.2.1]
  exact Nat.gcd_dvd_left B (m q)

theorem finDivisorShape54 (k : Nat) (hk : 0<k)
    (H : ∀ d : Fin (k+1), d.val∣k → d.val=1 ∨ d.val=k) :
    ∀ d, d∣k → d=1 ∨ d=k := by
  intro d hd
  exact H ⟨d,Nat.lt_succ.mpr (Nat.le_of_dvd hk hd)⟩ hd

theorem scheduledShape54 (k : Nat) (hk : k∈([11,13,17,19,23,29]:List Nat)) :
    0<k ∧ ∀ d,d∣k → d=1∨d=k := by
  simp at hk
  rcases hk with h|h|h|h|h|h <;> subst k <;>
    exact ⟨by decide,finDivisorShape54 _ (by decide) (by native_decide)⟩

theorem normalizedRefine54 (B D U : Nat) (p : Chart) (k : Nat)
    (hk : 0<k) (hshape : ∀ d,d∣k → d=1∨d=k)
    (hp : Normalized54 B D U p) :
    ∃ q, q∈children p k ∧ Normalized54 B D U q := by
  rcases p with ⟨v,M,A0,z0⟩
  rcases hp with ⟨hv,hM,hA,hz,hrel⟩
  change v=U at hv
  subst v
  change A0=Nat.gcd B M at hA
  change z0<M/A0 at hz
  change (B/A0*z0)%(M/A0)=D%(M/A0) at hrel
  have hApos : 0<A0 := by rw [hA]; exact Nat.gcd_pos_of_pos_right B hM
  have hAB : A0∣B := by rw [hA]; exact Nat.gcd_dvd_left B M
  have hAM : A0∣M := by rw [hA]; exact Nat.gcd_dvd_right B M
  have hBmul : A0*(B/A0)=B := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hAB
  have hMmul : A0*(M/A0)=M := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hAM
  have hcop : (B/A0).Coprime (M/A0) := by rw [hA]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right B hM)
  have hr : 0<M/A0 := Nat.div_pos (Nat.le_of_dvd hM hAM) hApos
  have hgrowth : Nat.gcd B (M*k)=A0*Nat.gcd (B/A0) k := by
    calc
      _ = Nat.gcd (A0*(B/A0)) (A0*(M/A0)*k) := by rw [hBmul,hMmul]
      _ = A0*Nat.gcd (B/A0) k := by
        rw [Nat.mul_assoc,Nat.gcd_mul_left,Nat.gcd_comm (B/A0) ((M/A0)*k),hcop.symm.gcd_mul_left_cancel k,Nat.gcd_comm k (B/A0)]
  obtain ⟨w,hw⟩ := normalizedExists54 B D U (M*k) (Nat.mul_pos hM hk)
  let A1 := Nat.gcd B (M*k)
  have hw' : Normalized54 B D U (U,M*k,A1,w) := hw
  rcases hw' with ⟨_,_,_,hwbound,hwrel⟩
  change w<(M*k)/A1 at hwbound
  change (B/A1*w)%((M*k)/A1)=D%((M*k)/A1) at hwrel
  rcases hshape _ (Nat.gcd_dvd_right (B/A0) k) with hg|hg
  · have hA1 : A1=A0 := by dsimp [A1]; rw [hgrowth,hg,Nat.mul_one]
    rw [hA1] at hwbound hwrel
    have hdiv : (M*k)/A0=(M/A0)*k := by
      calc
        _ = (A0*(M/A0)*k)/A0 := by rw [hMmul]
        _ = _ := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ hApos]
    rw [hdiv] at hwbound hwrel
    have hmod := congrArg (fun x : Nat => x%(M/A0)) hwrel
    simp only [Nat.mod_mul_right_mod] at hmod
    have hcal : (B/A0*w)%(M/A0)=(B/A0*z0)%(M/A0) := hmod.trans hrel.symm
    have hwz := modCancel54 _ _ _ _ hcop hcal
    rw [Nat.mod_eq_of_lt hz] at hwz
    have hidx : w/(M/A0)<k := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using hwbound)
    have hrep : w=z0+(w/(M/A0))*(M/A0) := by
      have H := Nat.mod_add_div w (M/A0)
      rw [hwz,Nat.mul_comm] at H
      exact H.symm
    refine ⟨(U,M*k,A1,w),?_,hw⟩
    rw [hA1]
    unfold children
    apply List.mem_append.mpr
    left
    apply List.mem_map.mpr
    refine ⟨w/(M/A0),List.mem_range.mpr hidx,?_⟩
    change (U,M*k,A0,z0+(w/(M/A0))*(M/A0))=(U,M*k,A0,w)
    rw [←hrep]
  · have hA1 : A1=A0*k := by dsimp [A1]; rw [hgrowth,hg]
    have hAmul : A0*k∣B := by rw [←hA1]; exact Nat.gcd_dvd_left B (M*k)
    have hBmul2 : (A0*k)*(B/(A0*k))=B := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hAmul
    have hdiv : (M*k)/(A0*k)=M/A0 := Nat.mul_div_mul_right _ _ hk
    have hbeta : B/A0=k*(B/(A0*k)) := by
      calc
        _ = ((A0*k)*(B/(A0*k)))/A0 := by rw [hBmul2]
        _ = _ := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ hApos]
    rw [hA1,hdiv] at hwbound hwrel
    have hcop' : (B/(A0*k)).Coprime (M/A0) := by
      have H := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right B (Nat.mul_pos hM hk))
      change (B/A1).Coprime ((M*k)/A1) at H
      rwa [hA1,hdiv] at H
    rw [hbeta,Nat.mul_comm k (B/(A0*k)),Nat.mul_assoc] at hrel
    have H := modCancel54 _ _ _ _ hcop' (hwrel.trans hrel.symm)
    rw [Nat.mod_eq_of_lt hwbound] at H
    refine ⟨(U,M*k,A1,w),?_,hw⟩
    rw [hA1]
    unfold children
    apply List.mem_append.mpr
    right
    simp [u,m,A,z,H]

theorem normalizedFresh54 (B D U : Nat) : FreshRefines54 (Normalized54 B D U) := by
  intro p k hk _ hp
  obtain ⟨hpos,hshape⟩ := scheduledShape54 k hk
  exact normalizedRefine54 B D U p k hpos hshape hp

theorem normalizedUsed54 (B D U : Nat) : RefinesUsed54 (Normalized54 B D U) :=
  refinesUsedOfFresh54 _ (normalizedFresh54 B D U)

theorem normalizedPrimitive54 (B D A0 r z0 : Nat) (hAB : A0∣B)
    (hc : B.Coprime D) (hrel : (B/A0*z0)%r=D%r) :
    z0.gcd (r.gcd A0)=1 := by
  let g := z0.gcd (r.gcd A0)
  have hgz : g∣z0 := Nat.gcd_dvd_left _ _
  have hgr : g∣r := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgA : g∣A0 := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hgB : g∣B := Nat.dvd_trans hgA hAB
  have hmul : g∣B/A0*z0 := Nat.dvd_trans hgz (Nat.dvd_mul_left _ _)
  have H := congrArg (fun x => x%g) hrel
  change (B/A0*z0)%r%g=D%r%g at H
  rw [Nat.mod_mod_of_dvd _ hgr,Nat.mod_mod_of_dvd _ hgr,Nat.mod_eq_zero_of_dvd hmul] at H
  have hgD : g∣D := Nat.dvd_of_mod_eq_zero H.symm
  have hh := Nat.dvd_gcd hgB hgD
  rw [hc.gcd_eq_one] at hh
  exact Nat.dvd_one.mp hh

theorem normalizedInitial54 (B D U : Nat) (h6 : 6∣B) (hc : B.Coprime D)
    (hU : U∈([5,7]:List Nat)) :
    ∃ c, c∈Stage50.init ∧ Normalized54 B D U c := by
  obtain ⟨z0,hq⟩ := normalizedExists54 B D U 60480 (by decide)
  let A0 := Nat.gcd B 60480
  have hAdiv : A0∣60480 := Nat.gcd_dvd_right _ _
  have hAdivB : A0∣B := Nat.gcd_dvd_left _ _
  have hA6 : 6∣A0 := Nat.dvd_gcd h6 (by decide)
  have hAlo : 6≤A0 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) hA6
  have hAhi : A0≤60480 := Nat.le_of_dvd (by decide) hAdiv
  have hz : z0<60480/A0 := hq.2.2.2.1
  have hzrel : (B/A0*z0)%(60480/A0)=D%(60480/A0) := hq.2.2.2.2
  have hp := normalizedPrimitive54 B D A0 (60480/A0) z0 hAdivB hc hzrel
  refine ⟨(U,60480,A0,z0),?_,hq⟩
  unfold Stage50.init
  apply List.mem_flatMap.mpr
  refine ⟨U,hU,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨A0,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
  · simp [hAlo,Nat.mod_eq_zero_of_dvd hA6,Nat.mod_eq_zero_of_dvd hAdiv]
  · apply List.mem_map.mpr
    exact ⟨z0,List.mem_filter.mpr ⟨List.mem_range.mpr hz,by simp [hp]⟩,rfl⟩

theorem normalizedRepRel54 (B D M A0 z0 S : Nat) (hAB : A0∣B) (hAM : A0∣M)
    (hz : z0<M/A0) (hS : S%(M/A0)=z0) (hrel : (B/A0*z0)%(M/A0)=D%(M/A0)) :
    (B*S)%M=(D*A0)%M := by
  have hb : A0*(B/A0)=B := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hAB
  have hm : A0*(M/A0)=M := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hAM
  have hs' : (B/A0*S)%(M/A0)=(B/A0*z0)%(M/A0) := by
    rw [Nat.mul_mod (B/A0) S, Nat.mul_mod (B/A0) z0,hS,Nat.mod_eq_of_lt hz]
  calc
    B*S%M = (A0*((B/A0)*S))%(A0*(M/A0)) := by rw [←Nat.mul_assoc,hb,hm]
    _ = A0*((B/A0*S)%(M/A0)) := Nat.mul_mod_mul_left _ _ _
    _ = A0*(D%(M/A0)) := by rw [hs',hrel]
    _ = (D*A0)%M := by rw [←Nat.mul_mod_mul_left,hm,Nat.mul_comm A0 D]

theorem normalizedProjection54 (B D U : Nat) (p q : Stage52.Chart)
    (hv : Stage52.validProjection p q=true) (hp : Normalized54 B D U (Stage52.tup p)) :
    Normalized54 B D U (Stage52.tup q) := by
  unfold Stage52.validProjection at hv
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hvp,hvq⟩,hu⟩,hM⟩,hA⟩,hdet⟩
  unfold Stage52.validChart at hvp hvq
  simp only [Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at hvp hvq
  rcases hvp with ⟨⟨⟨⟨hpA,hpMA⟩,hpSA⟩,hpz⟩,hpS⟩
  rcases hvq with ⟨⟨⟨⟨hqA,hqMA⟩,hqSA⟩,hqz⟩,hqS⟩
  rcases hp with ⟨hpu,hpM,hpA',hpz',hprel⟩
  change p.u=U at hpu
  change p.A=Nat.gcd B p.M at hpA'
  change (B/p.A*p.z)%(p.M/p.A)=D%(p.M/p.A) at hprel
  have hdivM : q.M∣p.M := Nat.dvd_of_mod_eq_zero hM
  have hqa' : q.A=Nat.gcd B q.M := by
    rw [hA,hpA',Stage52.gcdProjection B p.M q.M hdivM]
  have hqM : 0<q.M := by
    by_cases h : q.M=0
    · simp [h] at hqz
    · omega
  have hpaB : p.A∣B := by rw [hpA'];exact Nat.gcd_dvd_left _ _
  have hqaB : q.A∣B := by rw [hqa'];exact Nat.gcd_dvd_left _ _
  have hpaM : p.A∣p.M := Nat.dvd_of_mod_eq_zero hpMA
  have hqaM : q.A∣q.M := Nat.dvd_of_mod_eq_zero hqMA
  have hrel := normalizedRepRel54 B D p.M p.A p.z p.S hpaB hpaM hpz hpS hprel
  have hrelN := congrArg (fun x : Nat => x%q.M) hrel
  change (B*p.S)%p.M%q.M=(D*p.A)%p.M%q.M at hrelN
  rw [Nat.mod_mod_of_dvd _ hdivM,Nat.mod_mod_of_dvd _ hdivM] at hrelN
  have Hrel := congrArg (fun n : Nat => (n:Int)) hrelN
  change ((B*p.S%q.M:Nat):Int)=((D*p.A%q.M:Nat):Int) at Hrel
  simp only [Int.natCast_mul,Int.natCast_emod] at Hrel
  have Hdet := congrArg (fun n : Nat => (n:Int)) hdet
  change ((p.A*q.S%q.M:Nat):Int)=((q.A*p.S%q.M:Nat):Int) at Hdet
  simp only [Int.natCast_mul,Int.natCast_emod] at Hdet
  obtain ⟨V,hV⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp Hrel)
  obtain ⟨K,hK⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp Hdet)
  obtain ⟨x,y,hbez⟩ := bezout54 p.A p.S
  rw [Nat.gcd_comm p.A p.S,hpSA] at hbez
  obtain ⟨W,hW⟩ := Stage52.transportSlope B D p.A p.S q.A q.S q.M K x y V hbez (by simpa only [Int.mul_comm (q.A:Int) (p.S:Int)] using hK) hV
  have hb : q.A*(B/q.A)=B := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hqaB
  have hm : q.A*(q.M/q.A)=q.M := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hqaM
  have hbI := congrArg (fun n : Nat => (n:Int)) hb
  change ((q.A*(B/q.A):Nat):Int)=(B:Int) at hbI
  rw [Int.natCast_mul] at hbI
  have hmI := congrArg (fun n : Nat => (n:Int)) hm
  change ((q.A*(q.M/q.A):Nat):Int)=(q.M:Int) at hmI
  rw [Int.natCast_mul] at hmI
  have Hprod : (q.A:Int)*(((B/q.A:Nat):Int)*(q.S:Int)-(D:Int)) =
      (q.A:Int)*(((q.M/q.A:Nat):Int)*W) := by
    rw [Int.mul_sub,←Int.mul_assoc,hbI,←Int.mul_assoc,hmI]
    simpa [Int.mul_comm] using hW
  have hqA' : (q.A:Int)≠0 := by omega
  have Hcancel := Int.eq_of_mul_eq_mul_left hqA' Hprod
  have Hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨W,Hcancel⟩)
  have Hnat : (B/q.A*q.S)%(q.M/q.A)=D%(q.M/q.A) :=
    Int.natCast_inj.mp (by simpa only [Int.natCast_emod,Int.natCast_mul] using Hmod)
  refine ⟨by simpa [Stage52.tup,u] using hu.symm.trans hpu,hqM,hqa',hqz,?_⟩
  change (B/q.A*q.z)%(q.M/q.A)=D%(q.M/q.A)
  calc
    _ = (B/q.A*q.S)%(q.M/q.A) := by rw [Nat.mul_mod (B/q.A) q.z,Nat.mul_mod (B/q.A) q.S,Nat.mod_eq_of_lt hqz,hqS]
    _ = _ := Hnat

end Stage54
#print axioms Stage54.bezout54
#print axioms Stage54.intUnitCancel54
#print axioms Stage54.modCancel54
#print axioms Stage54.labelExists54

#print axioms Stage54.normalizedExists54
#print axioms Stage54.normalizedRefine54
#print axioms Stage54.normalizedUsed54

#print axioms Stage54.normalizedPrimitive54
#print axioms Stage54.normalizedInitial54

#print axioms Stage54.normalizedRepRel54
#print axioms Stage54.normalizedProjection54
