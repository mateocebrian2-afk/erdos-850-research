import Cover17_53
import Special52
import Bridge51
import NativeGroup000
import NativeGroup001
import NativeGroup002
import NativeGroup003
import NativeGroup004
import NativeGroup005
import NativeGroup006
import NativeGroup007
import NativeGroup008
import NativeGroup009
import NativeGroup010
import NativeGroup011
import NativeGroup012
import NativeGroup013
import NativeGroup014
import NativeGroup015
import NativeGroup016
import NativeGroup017
import NativeGroup018
import NativeGroup019
import NativeGroup020
import NativeGroup021
import NativeGroup022
import NativeGroup023
import NativeGroup024
import NativeGroup025
import NativeGroup026
import NativeGroup027
import NativeGroup028
import NativeGroup029
import NativeGroup030
import NativeGroup031
import NativeGroup032
import NativeGroup033
import NativeGrow00
import NativeGrow01
import NativeGrow02
import NativeGrow03
namespace Stage53
open Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
structure Entry where
  label : Stage50.Chart
  plan : RawPlan
  c : Stage51.Case
def entries17 : List Entry := [
  ⟨(5,12252240,720720,11),NativeGroup000.raw0,NativeGroup000.c0⟩,
  ⟨(5,12252240,720720,5),NativeGroup001.raw0,NativeGroup001.c0⟩,
  ⟨(5,12252240,720720,6),NativeGroup002.raw0,NativeGroup002.c0⟩,
  ⟨(5,12252240,720720,13),NativeGroup003.raw0,NativeGroup003.c0⟩,
  ⟨(5,12252240,720720,7),NativeGroup004.raw0,NativeGroup004.c0⟩,
  ⟨(5,12252240,720720,1),NativeGroup005.raw0,NativeGroup005.c0⟩,
  ⟨(7,12252240,720720,10),NativeGroup006.raw0,NativeGroup006.c0⟩,
  ⟨(5,12252240,720720,10),NativeGroup007.raw0,NativeGroup007.c0⟩,
  ⟨(5,12252240,720720,16),NativeGroup008.raw0,NativeGroup008.c0⟩,
  ⟨(5,12252240,720720,8),NativeGroup009.raw0,NativeGroup009.c0⟩,
  ⟨(7,12252240,720720,1),NativeGroup010.raw0,NativeGroup010.c0⟩,
  ⟨(5,12252240,720720,9),NativeGroup011.raw0,NativeGroup011.c0⟩,
  ⟨(5,12252240,720720,14),NativeGroup012.raw0,NativeGroup012.c0⟩,
  ⟨(5,12252240,720720,15),NativeGroup013.raw0,NativeGroup013.c0⟩,
  ⟨(5,12252240,720720,3),NativeGroup014.raw0,NativeGroup014.c0⟩,
  ⟨(5,12252240,720720,2),NativeGroup015.raw0,NativeGroup015.c0⟩,
  ⟨(7,12252240,720720,5),NativeGroup016.raw0,NativeGroup016.c0⟩,
  ⟨(7,12252240,720720,14),NativeGroup017.raw0,NativeGroup017.c0⟩,
  ⟨(7,12252240,720720,2),NativeGroup018.raw0,NativeGroup018.c0⟩,
  ⟨(5,12252240,720720,0),NativeGroup019.raw0,NativeGroup019.c0⟩,
  ⟨(7,12252240,720720,0),NativeGroup020.raw0,NativeGroup020.c0⟩,
  ⟨(7,12252240,720720,15),NativeGroup021.raw0,NativeGroup021.c0⟩,
  ⟨(7,12252240,720720,7),NativeGroup022.raw0,NativeGroup022.c0⟩,
  ⟨(5,12252240,720720,4),NativeGroup023.raw0,NativeGroup023.c0⟩,
  ⟨(7,12252240,720720,9),NativeGroup024.raw0,NativeGroup024.c0⟩,
  ⟨(7,12252240,720720,13),NativeGroup025.raw0,NativeGroup025.c0⟩,
  ⟨(7,12252240,720720,8),NativeGroup026.raw0,NativeGroup026.c0⟩,
  ⟨(7,12252240,720720,16),NativeGroup027.raw0,NativeGroup027.c0⟩,
  ⟨(7,12252240,720720,4),NativeGroup028.raw0,NativeGroup028.c0⟩,
  ⟨(7,12252240,720720,12),NativeGroup029.raw0,NativeGroup029.c0⟩,
  ⟨(5,12252240,720720,12),NativeGroup030.raw0,NativeGroup030.c0⟩,
  ⟨(7,12252240,720720,6),NativeGroup031.raw0,NativeGroup031.c0⟩,
  ⟨(7,12252240,720720,3),NativeGroup032.raw0,NativeGroup032.c0⟩,
  ⟨(7,12252240,720720,11),NativeGroup033.raw0,NativeGroup033.c0⟩,
  ⟨(5,147026880,24504480,1),NativeGrow00.raw0,NativeGrow00.c0⟩,
  ⟨(5,147026880,24504480,5),NativeGrow01.raw0,NativeGrow01.c0⟩,
  ⟨(7,147026880,24504480,1),NativeGrow02.raw0,NativeGrow02.c0⟩,
  ⟨(7,147026880,24504480,5),NativeGrow03.raw0,NativeGrow03.c0⟩]
theorem allEntryChecks : entries17.all (fun e => excludedFast e.plan 128 e.c)=true := by
  simp only [entries17,List.all_cons,List.all_nil,
    NativeGroup000.check0,
    NativeGroup001.check0,
    NativeGroup002.check0,
    NativeGroup003.check0,
    NativeGroup004.check0,
    NativeGroup005.check0,
    NativeGroup006.check0,
    NativeGroup007.check0,
    NativeGroup008.check0,
    NativeGroup009.check0,
    NativeGroup010.check0,
    NativeGroup011.check0,
    NativeGroup012.check0,
    NativeGroup013.check0,
    NativeGroup014.check0,
    NativeGroup015.check0,
    NativeGroup016.check0,
    NativeGroup017.check0,
    NativeGroup018.check0,
    NativeGroup019.check0,
    NativeGroup020.check0,
    NativeGroup021.check0,
    NativeGroup022.check0,
    NativeGroup023.check0,
    NativeGroup024.check0,
    NativeGroup025.check0,
    NativeGroup026.check0,
    NativeGroup027.check0,
    NativeGroup028.check0,
    NativeGroup029.check0,
    NativeGroup030.check0,
    NativeGroup031.check0,
    NativeGroup032.check0,
    NativeGroup033.check0,
    NativeGrow00.check0,
    NativeGrow01.check0,
    NativeGrow02.check0,
    NativeGrow03.check0,Bool.and_self]
theorem allEntryLabels : Stage50.sameSet (entries17.map Entry.label) (common17Charts++growing17)=true := by native_decide
def specialLabels : List Stage50.Chart := [(7,147026880,665280,7),(7,147026880,665280,20),(7,147026880,665280,33),(7,147026880,665280,46),(7,147026880,665280,59),(7,147026880,665280,72),(7,147026880,665280,85),(7,147026880,665280,98),(7,147026880,665280,111),(7,147026880,665280,124),(7,147026880,665280,137),(7,147026880,665280,150),(7,147026880,665280,163),(7,147026880,665280,176),(7,147026880,665280,189),(7,147026880,665280,202),(7,147026880,665280,215),(7,147026880,11309760,2)]

def specialEntries := specialLabels.zip (lifts.zip certs)

theorem specialEntryLabels : Stage50.sameSet (specialEntries.map Prod.fst) specials=true := by native_decide

theorem specialData : (specialEntries.map (fun x => x.2.1.2)).all
    (fun t => t.pairs==pairs && t.m==8648640 && t.k==17)=true := by native_decide

theorem specialParentPeriod :
    (Stage51.prepare parent (Stage51.makeFields ps)).foldl (fun n (k,_) => n*k) 1=8648640 := by native_decide

def EntryCompatible (e : Entry) : Prop :=
  ∃ J E, let prep := prepareHybrid e.c e.plan
    Compatible e.c 64 (evaluate e.c prep.1) prep.2 1 J E

def SpecialCompat (item : (List (Nat × Nat) × Stage51.Lift) × String) : Prop :=
  let ls := item.1.1
  let t := item.1.2
  ∃ Jp Ep J E,
    Stage51.Compatible parent 64 (Stage51.prepare parent (Stage51.makeFields ps)) 1 Jp Ep ∧
    (large.map (fun (l,g) => Stage51.makeDirect parent l g)).all
      (fun d => Stage51.directOK parent d (Jp%t.m) (Ep%t.m))=true ∧
    J%t.m=t.lam*(Jp%t.m)%t.m ∧ E%t.m=Ep%t.m ∧
    Stage51.good t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k)) 64=true ∧
    Stage51.qAll t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k))=true ∧
    (ls.map (fun (l,g) => Stage51.makeDirect t.child l g)).all
      (fun d => Stage51.directOK t.child d (J%(t.m*t.k)) (E%(t.m*t.k)))=true

theorem noEntryCompatible (e : Entry) (he : e ∈ entries17) : ¬EntryCompatible e := by
  intro h
  obtain ⟨J,E,hc⟩ := h
  have hc' := List.all_eq_true.mp allEntryChecks e he
  exact excludedFastSound e.plan 128 e.c hc' J E hc

theorem noSpecialCompatible (x : Stage50.Chart × ((List (Nat × Nat) × Stage51.Lift) × String))
    (hx : x ∈ specialEntries) : ¬SpecialCompat x.2 := by
  intro h
  rcases x with ⟨q,⟨⟨ls,t⟩,s⟩⟩
  have ht := List.all_eq_true.mp specialData t (List.mem_map.mpr ⟨(q,((ls,t),s)),hx,rfl⟩)
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at ht
  have hp : Stage51.samePairs (Stage51.parentPairs (Stage51.makeFields ps) large parent) t.pairs=true := by
    rw [ht.1.1]
    exact parentOK
  have hm : (Stage51.prepare parent (Stage51.makeFields ps)).foldl (fun n (k,_) => n*k) 1=t.m := by
    rw [ht.1.2]
    exact specialParentPeriod
  have hcert := List.all_eq_true.mp allLifts ((ls,t),s) (List.of_mem_zip (show (q,((ls,t),s)) ∈ specialLabels.zip (lifts.zip certs) from hx)).2
  rcases h with ⟨Jp,Ep,J,E,hparent,hbig,hJ,hE,hg,hq,hl⟩
  exact Stage51.certifiedNoLift (Stage51.makeFields ps) large ls parent t s Jp Ep J E hp hm hparent hbig hcert (by rw [ht.1.2]; decide) (by rw [ht.2]; decide) hJ hE hg hq hl

/-- All 294 local numerical rejections now enter one Lean theorem.
    The hypotheses are only the structural transport and local compatibility
    consequences required to connect an actual descending solution to the
    exact checked inputs. -/
theorem period17FromCertificates (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hlocal : ∀ e∈entries17, good e.label → EntryCompatible e)
    (hspecial : ∀ e∈specialEntries, good e.1 → SpecialCompat e.2) :
    Stage50.ProjRejects good Stage50.base17 17 Stage50.f17 := by
  have h1 : ∀ q, q∈common17Charts++growing17 → ¬good q := by
    intro q hq hg
    have H := allEntryLabels
    unfold Stage50.sameSet at H
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp H.2 q hq)
    obtain ⟨e,he,hq'⟩ := List.mem_map.mp hm
    exact noEntryCompatible e he (hlocal e he (hq' ▸ hg))
  have h2 : ∀ q, q∈specials → ¬good q := by
    intro q hq hg
    have H := specialEntryLabels
    unfold Stage50.sameSet at H
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp H.2 q hq)
    obtain ⟨e,he,hq'⟩ := List.mem_map.mp hm
    exact noSpecialCompatible e he (hspecial e he (hq' ▸ hg))
  exact projection17Rejects good hproj
    (fun q hq => h1 q (List.mem_append.mpr (Or.inl hq)))
    h2
    (fun q hq => h1 q (List.mem_append.mpr (Or.inr hq)))

end Stage53
#print axioms Stage53.allEntryChecks
#print axioms Stage53.allEntryLabels
#print axioms Stage53.specialEntryLabels
#print axioms Stage53.specialData
#print axioms Stage53.specialParentPeriod
#print axioms Stage53.noEntryCompatible
#print axioms Stage53.noSpecialCompatible
#print axioms Stage53.period17FromCertificates
