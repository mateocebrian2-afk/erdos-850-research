import LocalFacts55
import LocalBridge51
namespace Stage55
open Stage51 Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def log55 (F : Field) (x : ZMod F.l) : Nat := F.lg[x.val]?.getD F.l

theorem fieldIndexVal55 (F : Field) (hf : fieldOK F=true) (hl : 1<F.l)
    (i : Nat) (hi : i<F.l-1) :
    F.ex[i]?.getD 0=((F.root:ZMod F.l)^i).val := by
  rw [fieldExPower F hf hl i hi,←ZMod.val_natCast F.l (F.root^i),Nat.cast_pow]

theorem logPow55 (F : Field) [Fact F.l.Prime] (hf : fieldOK F=true)
    (x : ZMod F.l) (hx : x≠0) :
    log55 F x<F.l-1 ∧ (F.root:ZMod F.l)^(log55 F x)=x := by
  have hp : F.l.Prime := Fact.out
  have hx0 : 0<x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have h := fieldInverse F hf x.val hx0 (ZMod.val_lt x)
  refine ⟨h.1,?_⟩
  apply ZMod.val_injective F.l
  unfold log55
  rw [←fieldIndexVal55 F hf hp.one_lt _ h.1]
  exact h.2

theorem fieldPlus55 (F : Field) (hf : fieldOK F=true) (i : Nat) (hi : i<F.l-1) :
    F.plus[i]?.getD F.l=F.lg[(F.ex[i]?.getD 0+1)%F.l]?.getD F.l := by
  unfold fieldOK at hf
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at hf
  have H := List.all_eq_true.mp hf.1.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
  have hsize : i<F.plus.size := by rw [hf.1.1.1.1.1.2]; exact hi
  rw [Array.getElem?_eq_getElem hsize] at H ⊢
  exact H.1.2

theorem fieldMinus55 (F : Field) (hf : fieldOK F=true) (i : Nat) (hi : i<F.l-1) :
    F.minus[i]?.getD F.l=F.lg[F.ex[i]?.getD 0-1]?.getD F.l := by
  unfold fieldOK at hf
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at hf
  have H := List.all_eq_true.mp hf.1.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
  have hsize : i<F.minus.size := by rw [hf.1.1.1.1.2]; exact hi
  rw [Array.getElem?_eq_getElem hsize] at H ⊢
  exact H.2

theorem valAddOne55 {l : Nat} [Fact l.Prime] (hl : 1<l)
    (x : ZMod l) (hx : x+1≠0) : (x+1).val=x.val+1 := by
  letI : Fact (1<l) := ⟨hl⟩
  have H := ZMod.val_add x (1:ZMod l)
  rw [ZMod.val_one] at H
  have hlt : x.val+1<l := by
    have Hlt := ZMod.val_lt x
    by_contra! h
    have he : x.val+1=l := by omega
    rw [he,Nat.mod_self] at H
    exact hx ((ZMod.val_eq_zero _).mp H)
  exact H.trans (Nat.mod_eq_of_lt hlt)

/-- A genuine local witness yields an accepting discrete-log table test.
    The finite cyclic table is connected to its generator by fieldOK. -/
theorem smallFromLocal55 (F : Field) [Fact F.l.Prime] (c : Case) (j e : Nat)
    (hl : 3<F.l) (hf : fieldOK F=true)
    (hg : (F.root:ZMod F.l)≠0) (ho : orderOf (F.root:ZMod F.l)=F.l-1)
    (hc : validCase c=true) (W : LocalWitness55 F.l c j e) :
    localOK (item c F) c.u j e=true := by
  let L := F.l-1
  let G := Nat.gcd c.A L
  let T := item c F
  let g : ZMod F.l := F.root
  let i := log55 F W.x
  let b := log55 F W.y
  let a := log55 F (W.x+1)
  let l2 := log55 F (2:ZMod F.l)
  let l3 := log55 F (3:ZMod F.l)
  have hl1 : 1<F.l := by omega
  have hL : 0<L := by dsimp [L]; omega
  have h2 : (2:ZMod F.l)≠0 := natUnit55 (x:=2) (by decide) (by omega)
  have h3 : (3:ZMod F.l)≠0 := natUnit55 (x:=3) (by decide) hl
  obtain ⟨hi,hix⟩ := logPow55 F hf W.x W.hx
  obtain ⟨hb,hby⟩ := logPow55 F hf W.y W.hy
  obtain ⟨ha,hax⟩ := logPow55 F hf (W.x+1) W.hx1
  obtain ⟨h2l,h2p⟩ := logPow55 F hf (2:ZMod F.l) h2
  obtain ⟨h3l,h3p⟩ := logPow55 F hf (3:ZMod F.l) h3
  change i<L at hi
  change g^i=W.x at hix
  change b<L at hb
  change g^b=W.y at hby
  change a<L at ha
  change g^a=W.x+1 at hax
  change g^l2=(2:ZMod F.l) at h2p
  change g^l3=(3:ZMod F.l) at h3p
  have hT2 : T.l2=l2 := by
    change F.lg[2]?.getD F.l=log55 F (2:ZMod F.l)
    unfold log55
    rw [show (2:ZMod F.l).val=2 from ZMod.val_natCast_of_lt (by omega : 2<F.l)]
  have hT3 : T.l3=l3 := by
    change F.lg[3]?.getD F.l=log55 F (3:ZMod F.l)
    unfold log55
    rw [show (3:ZMod F.l).val=3 from ZMod.val_natCast_of_lt hl]
  let w := ((j%L)*l2)%L
  let v := ((e%L)*l3)%L
  have hw : w=(j*l2)%L := by dsimp [w]; simp [Nat.mod_mul_mod]
  have hv : v=(e*l3)%L := by dsimp [v]; simp [Nat.mod_mul_mod]
  have hplus : F.plus[i]?.getD F.l=a := by
    rw [fieldPlus55 F hf i hi,fieldIndexVal55 F hf hl1 i hi,hix]
    change F.lg[(W.x.val+1)%F.l]?.getD F.l=log55 F (W.x+1)
    unfold log55
    letI : Fact (1<F.l) := ⟨hl1⟩
    rw [ZMod.val_add,ZMod.val_one]
  let r := (v+c.u*a)%L
  have hr : r<L := Nat.mod_lt _ hL
  have hgp : g^r=W.y+1 := by
    dsimp [r]
    rw [powPeriodZ55 _ hg,pow_add,hv,powPeriodZ55 _ hg,Nat.mul_comm e l3,pow_mul,h3p,Nat.mul_comm c.u a,pow_mul,hax]
    exact W.link.symm
  have hminus : F.minus[r]?.getD F.l=b := by
    rw [fieldMinus55 F hf r hr,fieldIndexVal55 F hf hl1 r hr,hgp,valAddOne55 hl1 W.y W.hy1]
    simp [b,log55]
  have hEq : (c.A*b)%L=(j*l2+c.S*i)%L := by
    apply (rootPowEq55 hg ho _ _).mp
    calc
      g^(c.A*b) = W.y^c.A := by rw [Nat.mul_comm c.A b,pow_mul,hby]
      _ = (2:ZMod F.l)^j*W.x^c.S := W.slope
      _ = g^(j*l2+c.S*i) := by rw [pow_add,Nat.mul_comm j l2,pow_mul,h2p,Nat.mul_comm c.S i,pow_mul,hix]
  have hEq' : (T.R*b)%L=(w+T.S*i)%L := by
    change (c.A%L*b)%L=(w+c.S%L*i)%L
    rw [Nat.mod_mul_mod,hw,Nat.mod_add_mod]
    calc
      (c.A*b)%L = (j*l2+c.S*i)%L := hEq
      _ = (j*l2+c.S%L*i)%L := by rw [Nat.add_mod (j*l2) (c.S*i),Nat.add_mod (j*l2) (c.S%L*i),Nat.mod_mul_mod]
  have hGpos : 0<G := Nat.gcd_pos_of_pos_right _ hL
  have hGL : G∣L := Nat.gcd_dvd_right _ _
  have hGA : G∣c.A := Nat.gcd_dvd_left _ _
  have hzero : (T.S*i+w)%G=0 := by
    have HH := congrReduce55 hGL hEq'
    have hRG : G∣T.R := by
      change G∣c.A%L
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mod_of_dvd _ hGL,Nat.mod_eq_zero_of_dvd hGA])
    rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hRG (Nat.dvd_mul_right _ _))] at HH
    simpa [Nat.add_comm] using HH.symm
  have hinv : (T.S*T.inv)%G=1%G := by
    unfold validCase at hc
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    have hh := inverseOnGcd c.A c.S c.invA L (by simpa [Nat.mul_comm] using hc.2)
    change (c.S%L*(c.invA%G))%G=1%G
    calc
      (c.S%L*(c.invA%G))%G = (c.S%G*(c.invA%G))%G := by
        rw [Nat.mul_mod (c.S%L) (c.invA%G),Nat.mod_mod_of_dvd _ hGL,Nat.mod_mod]
      _ = (c.S*c.invA)%G := (Nat.mul_mod _ _ _).symm
      _ = 1%G := hh
  have hhit : hit T c.u w v i=true := by
    unfold hit
    change (if F.plus[i]?.getD F.l==F.l then false else
      (F.minus[(v+c.u*(F.plus[i]?.getD F.l))%L]?.getD F.l != F.l &&
      (T.R*(F.minus[(v+c.u*(F.plus[i]?.getD F.l))%L]?.getD F.l))%L==(w+T.S*i)%L))=true
    rw [hplus]
    have ha' : a≠F.l := by dsimp [L] at ha;omega
    have hb' : b≠F.l := by dsimp [L] at hb;omega
    have hminus' : F.minus[(v+c.u*a)%L]?.getD F.l=b := hminus
    simp [ha',hb',hminus',hEq']
  have hGL' : G*(L/G)=L := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel hGL
  apply localCongruenceComplete T c.u j e i hGpos hGL' hi hinv
  · rw [show ((j%T.L)*T.l2)%T.L=w by rw [hT2]; rfl]
    exact hzero
  · rw [show ((j%T.L)*T.l2)%T.L=w by rw [hT2]; rfl,
        show ((e%T.L)*T.l3)%T.L=v by rw [hT3]; rfl]
    exact hhit

end Stage55
#print axioms Stage55.logPow55
#print axioms Stage55.smallFromLocal55
