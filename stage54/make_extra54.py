from pathlib import Path
with open('Extra54.lean','w')as f:
 f.write('import BundleCoverage51\nimport Compose50\nimport Bridge51\n')
 for i in range(13):f.write(f'import ParentCert{i:02d}\nimport DigitProof{i:02d}\n')
 f.write('''namespace Stage54
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
structure ExtraBundle where
  spec : Specs
  parent : Case
  pairs : List (Nat × Nat)
  lifts : List (List (Nat × Nat) × Lift)
  certs : List String
def extraBundles : List ExtraBundle := [
''')
 f.write(',\n'.join(f'  ⟨parSpec{i:02d},par{i:02d},parPairs{i:02d},lifts{i:02d},certs{i:02d}⟩'for i in range(13))+']\n')
 f.write('theorem allParentChecks54 : extraBundles.all (fun b => samePairs (parentPairs (makeFields b.spec) bigParent b.parent) b.pairs)=true := by\n  simp only [extraBundles,List.all_cons,List.all_nil,'+','.join(f'parentCert{i:02d}'for i in range(13))+',Bool.and_self]\n')
 f.write('theorem allDigitChecks54 : extraBundles.all (fun b => (b.lifts.zip b.certs).all (fun (d,s) => verifyDigitCert d.1 d.2 s))=true := by\n  simp only [extraBundles,List.all_cons,List.all_nil,'+','.join(f'digitProof{i:02d}'for i in range(13))+',Bool.and_self]\n')
 f.write('''def extraEntries54 : List (ExtraBundle × ((List (Nat × Nat) × Lift) × String)) :=
  extraBundles.flatMap fun b => (b.lifts.zip b.certs).map (fun item => (b,item))
def extraLabel54 (e : ExtraBundle × ((List (Nat × Nat) × Lift) × String)) : Stage50.Chart :=
  chartOfLift e.2.1.2
theorem extraPairs54 : extraBundles.all (fun b => b.lifts.all (fun (_,t) =>
    t.pairs==b.pairs && t.m==8648640 && t.k==17))=true := by native_decide
theorem extraPeriods54 : extraBundles.all (fun b =>
    (prepare b.parent (makeFields b.spec)).foldl (fun n (k,_) => n*k) 1==8648640)=true := by native_decide
theorem extraLabels54 : Stage50.sameSet (extraEntries54.map extraLabel54) Stage50.extras17=true := by native_decide
theorem extraCount54 : extraEntries54.length=234 := by native_decide
def ExtraCompatible54 (e : ExtraBundle × ((List (Nat × Nat) × Lift) × String)) : Prop :=
  let b := e.1
  let ls := e.2.1.1
  let t := e.2.1.2
  ∃ Jp Ep J E,
    Compatible b.parent 64 (prepare b.parent (makeFields b.spec)) 1 Jp Ep ∧
    (bigParent.map (fun (l,g) => makeDirect b.parent l g)).all
      (fun d => directOK b.parent d (Jp%t.m) (Ep%t.m))=true ∧
    J%t.m=t.lam*(Jp%t.m)%t.m ∧ E%t.m=Ep%t.m ∧
    good t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k)) 64=true ∧
    qAll t.child (t.m*t.k) (J%(t.m*t.k)) (E%(t.m*t.k))=true ∧
    (ls.map (fun (l,g) => makeDirect t.child l g)).all
      (fun d => directOK t.child d (J%(t.m*t.k)) (E%(t.m*t.k)))=true
theorem noExtraCompatible54 (e : ExtraBundle × ((List (Nat × Nat) × Lift) × String))
    (he : e ∈ extraEntries54) : ¬ExtraCompatible54 e := by
  intro hc
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp he
  obtain ⟨item,hi,hie⟩ := List.mem_map.mp hb'
  subst e
  rcases item with ⟨⟨ls,t⟩,s⟩
  have ht := List.all_eq_true.mp (List.all_eq_true.mp extraPairs54 b hb) (ls,t) (List.of_mem_zip hi).1
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at ht
  have hcheck : samePairs (parentPairs (makeFields b.spec) bigParent b.parent) t.pairs=true := by
    rw [ht.1.1]
    exact List.all_eq_true.mp allParentChecks54 b hb
  have hm : (prepare b.parent (makeFields b.spec)).foldl (fun n (k,_) => n*k) 1=t.m := by
    rw [ht.1.2]
    exact beq_iff_eq.mp (List.all_eq_true.mp extraPeriods54 b hb)
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp allDigitChecks54 b hb) ((ls,t),s) hi
  rcases hc with ⟨Jp,Ep,J,E,hparent,hbig,hJ,hE,hg,hq,hl⟩
  exact certifiedNoLift (makeFields b.spec) bigParent ls b.parent t s Jp Ep J E hcheck hm hparent hbig hcert (by rw [ht.1.2]; decide) (by rw [ht.2]; decide) hJ hE hg hq hl
theorem extraRejectsFromChecks54 (good : Stage50.Chart → Prop)
    (hlocal : ∀ e∈extraEntries54, good (extraLabel54 e) → ExtraCompatible54 e) :
    Stage50.Rejects good Stage50.extras17 Stage50.fextra := by
  intro q hq hg
  have hmem := (List.of_mem_zip hq).1
  have H := extraLabels54
  unfold Stage50.sameSet at H
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at H
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp H.2 q hmem)
  obtain ⟨e,he,hq'⟩ := List.mem_map.mp hm
  exact noExtraCompatible54 e he (hlocal e he (hq' ▸ hg))
end Stage54
#print axioms Stage54.allParentChecks54
#print axioms Stage54.allDigitChecks54
#print axioms Stage54.extraPairs54
#print axioms Stage54.extraPeriods54
#print axioms Stage54.extraLabels54
#print axioms Stage54.extraCount54
#print axioms Stage54.noExtraCompatible54
#print axioms Stage54.extraRejectsFromChecks54
''')
