import ScopeBridge55
namespace Stage56
open Stage51 Stage52 Stage54 Stage55
set_option maxHeartbeats 0

def chart56 (c : Case) (M : Nat) : Stage52.Chart :=
  ⟨c.u,M,c.A,c.S%(M/c.A),c.S⟩

theorem alignedChart56 (s : Input55) (c : Case) (M : Nat)
    (h : CaseAligned55 s c M) : Stage52.validChart (chart56 c M)=true := by
  have hc := h.1
  unfold validCase at hc
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have hm : c.A∣M := by rw [alignedA55 s c M h]; exact Nat.gcd_dvd_right _ _
  simp only [Stage52.validChart,chart56,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hc.1.1,Nat.mod_eq_zero_of_dvd hm⟩,hc.1.2⟩,h.2.2.2.2.1⟩,trivial⟩

/-- The extra and special lift data must implement precisely this projection,
    including the actual parent representative and its modular scaling. -/
def liftAudit56 (pc : Case) (t : Lift) : Bool :=
  validCase pc && validLift t &&
  pc.A==t.parentA && pc.S==t.parentS &&
  Stage52.validProjection (chart56 t.child (t.m*t.k)) (chart56 pc t.m)

theorem alignedParent56 (s : Input55) (pc : Case) (t : Lift)
    (hc : CaseAligned55 s t.child (t.m*t.k)) (ha : liftAudit56 pc t=true) :
    CaseAligned55 s pc t.m := by
  simp only [liftAudit56,Bool.and_eq_true,beq_iff_eq] at ha
  exact ⟨ha.1.1.1.1,normalizedProjection54 s.B s.D s.u _ _ ha.2 hc.2⟩

theorem liftTransport56 (s : Input55) (pc : Case) (t : Lift)
    (ha : liftAudit56 pc t=true) :
    J55 s t.child (t.m*t.k)%t.m=t.lam*(J55 s pc t.m%t.m)%t.m := by
  simp only [liftAudit56,Bool.and_eq_true,beq_iff_eq] at ha
  have H := ha.1.1.1.2
  simp only [validLift,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at H
  rcases H with ⟨⟨⟨⟨⟨hm,hk⟩,hl⟩,hA⟩,hS⟩,_⟩
  exact detTransport55 pc.A pc.S t.child.A t.child.S s.a s.C t.m (t.m*t.k) t.lam
    hm (Nat.mul_pos hm hk) (Nat.dvd_mul_right _ _)
    (by rw [ha.1.1.2];exact hA) (by rw [ha.1.2];exact hS)

theorem req64_56 (s : Input55) (c : Case) (M : Nat)
    (h : CaseAligned55 s c M) (h35 : 35∣c.A) : 64∣E55 s := by
  have H := inputReqDiv55 s c M h
  have h5 : c.A%5=0 := Nat.mod_eq_zero_of_dvd ((by decide : 5∣35).trans h35)
  have h7 : c.A%7=0 := Nat.mod_eq_zero_of_dvd ((by decide : 7∣35).trans h35)
  simpa only [req54,h5,h7,if_pos rfl] using H

def directAudit56 (ls : List (Nat×Nat)) (M : Nat) : Bool :=
  ls.all (fun p => (primeRegistry54.map (fun d => (d.l,d.g))).contains p &&
    p.1>3 && p.1<100000000 && M%(p.1-1)==0)

theorem directAuditSound56 (s : Input55) (c : Case) (M : Nat) (ls : List (Nat×Nat))
    (h : CaseAligned55 s c M) (ha : directAudit56 ls M=true) :
    (ls.map (fun (l,g) => makeDirect c l g)).all
      (fun d => directOK c d (J55 s c M%M) (E55 s%M))=true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨⟨l,g⟩,hp,rfl⟩ := List.mem_map.mp hd
  have H := List.all_eq_true.mp ha (l,g) hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
  obtain ⟨hp,hl,hlim,hL,hg,ho⟩ := registryRoot55 l g M
    (List.contains_iff_mem.mp H.1.1.1) H.1.1.2 H.1.2 (Nat.dvd_of_mod_eq_zero H.2)
  letI : Fact l.Prime := ⟨hp⟩
  exact levelDirect55 s c M M l g h (Nat.dvd_refl _) hl (hlim.trans s.pmin) hL hg ho

def liftArithmetic56 (fs : Fields) (large ls : List (Nat×Nat)) (pc : Case) (t : Lift) : Prop :=
  ∃ Jp Ep J E,
    Stage51.Compatible pc 64 (prepare pc fs) 1 Jp Ep ∧
    (large.map (fun (l,g) => makeDirect pc l g)).all
      (fun d => directOK pc d (Jp%t.m) (Ep%t.m))=true ∧
    J%t.m=t.lam*(Jp%t.m)%t.m ∧ E%t.m=Ep%t.m ∧
    good t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k)) 64=true ∧
    qAll t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k))=true ∧
    (ls.map (fun (l,g) => makeDirect t.child l g)).all
      (fun d => directOK t.child d (J%(t.m*t.k)) (E%(t.m*t.k)))=true

/-- All arithmetic premises of certifiedNoLift follow from one aligned
    child, simple finite plan audits, and the original equations. -/
theorem liftCompatible56 (s : Input55) (fs : Fields) (large ls : List (Nat×Nat))
    (pc : Case) (t : Lift)
    (hc : CaseAligned55 s t.child (t.m*t.k)) (ha : liftAudit56 pc t=true)
    (hpart : (t.m*t.k).gcd 4096∣64) (h35p : 35∣pc.A) (h35c : 35∣t.child.A)
    (hfs : fieldsAudit55 fs 1 t.m=true)
    (hlarge : directAudit56 large t.m=true) (hls : directAudit56 ls (t.m*t.k)=true) :
    liftArithmetic56 fs large ls pc t := by
  have hp := alignedParent56 s pc t hc ha
  have hrp := req64_56 s pc t.m hp h35p
  have hrc := req64_56 s t.child (t.m*t.k) hc h35c
  exact ⟨J55 s pc t.m,E55 s,J55 s t.child (t.m*t.k),E55 s,
    compatibleFields55 s pc t.m 1 64 fs hp (gcdPart55 _ _ (Nat.dvd_mul_right _ _) hpart) hrp
      (fieldsAuditSound55 fs 1 t.m hfs),
    directAuditSound56 s pc t.m large hp hlarge,
    liftTransport56 s pc t ha,rfl,
    levelGood55 s t.child _ _ 64 hc (Nat.dvd_refl _) hpart hrc,
    levelQ55 s t.child _ _ hc (Nat.dvd_refl _),
    directAuditSound56 s t.child (t.m*t.k) ls hc hls⟩
end Stage56
#print axioms Stage56.alignedParent56
#print axioms Stage56.liftTransport56
#print axioms Stage56.directAuditSound56
#print axioms Stage56.liftCompatible56
