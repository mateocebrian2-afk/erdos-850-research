from pathlib import Path
assert {int(l.split()[0].split('.')[0][-2:])for f in ['root_status53.txt','root_old_status53.txt']for l in Path(f).read_text().splitlines()if l.split()[1]=='0'}==set(range(61))
B=[list(range(i,min(i+10,61)))for i in range(0,61,10)]
with open('Initial53.lean','w')as f:
 f.write('import RootCoverage51\nimport Compose50\nimport Sound51\n')
 for i in range(61):f.write(f'import Root{i:02d}\n')
 f.write('namespace Stage53\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 for b,ids in enumerate(B):
  f.write(f'def initialPart{b} : List Case := '+' ++ '.join(f'casesRoot{i:02d}'for i in ids)+'\n')
  f.write(f'theorem initialPartOK{b} : initialPart{b}.all (excluded (makeFields rootPlan) 8)=true := by\n  simp only [initialPart{b},List.all_append,'+','.join(f'checkRoot{i:02d}'for i in ids)+',Bool.and_self]\n')
 f.write('def initialCases53 : List Case := '+' ++ '.join(f'initialPart{b}'for b in range(len(B)))+'\n')
 f.write('theorem initialChecks53 : initialCases53.all (excluded (makeFields rootPlan) 8)=true := by\n  simp only [initialCases53,List.all_append,'+','.join(f'initialPartOK{b}'for b in range(len(B)))+',Bool.and_self]\n')
 f.write('''def initialLabels53 := Std.HashSet.ofList (initialCases53.map rootChart)
theorem initialCounts53 : initialCases53.length=24112 ∧ initialLabels53.size=24112 := by native_decide
theorem initialCover53 : (Stage50.init.zip (Stage50.bits Stage50.f0)).all (fun (q,b) => b || initialLabels53.contains q)=true := by native_decide
theorem initialSubset53 : initialCases53.all (fun c => rejectedRoots.contains (rootChart c))=true := by native_decide
theorem initialRejectsFromChecks53 (good : Stage50.Chart → Prop)
    (hlocal : ∀ c∈initialCases53, good (rootChart c) →
      ∃ J E, Compatible c 8 (prepare c (makeFields rootPlan)) 1 J E) :
    Stage50.Rejects good Stage50.init Stage50.f0 := by
  intro q hq hg
  have H := List.all_eq_true.mp initialCover53 (q,false) hq
  have hm : initialLabels53.contains q=true := by simpa using H
  have hm' : q∈(initialCases53.map rootChart) := List.contains_iff_mem.mp (by simpa only [initialLabels53,Std.HashSet.contains_ofList] using hm)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hm'
  have hg' : good (rootChart c) := by rw [he]; exact hg
  obtain ⟨J,E,hC⟩ := hlocal c hc hg'
  exact exclusionSound (makeFields rootPlan) 8 c (List.all_eq_true.mp initialChecks53 c hc) J E hC
end Stage53
#print axioms Stage53.initialChecks53
#print axioms Stage53.initialCounts53
#print axioms Stage53.initialCover53
#print axioms Stage53.initialSubset53
#print axioms Stage53.initialRejectsFromChecks53
''')
