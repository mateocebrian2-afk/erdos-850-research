from pathlib import Path
import re
done=sorted({int(l.split()[0].split('.')[0][-2:])for l in Path('root_status53.txt').read_text().splitlines()if l.split()[1]=='0'})
old={0,1,2,3,6,7,8,9,10,11,12,13,15}
assert not old.intersection(done)
N=sum(int(re.search(r'\.length=(\d+) := by',Path(f'../stage51/Root{i:02d}.lean').read_text()).group(1))for i in done)
with open('RootCoverage53.lean','w')as f:
 f.write('import RootCoverage51\n')
 for i in done:f.write(f'import Root{i:02d}\n')
 f.write('namespace Stage53\nopen Stage51\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n')
 f.write('def newRoots53 : List Case := '+' ++ '.join(f'casesRoot{i:02d}'for i in done)+'\n')
 f.write('theorem newRootChecks53 : newRoots53.all (excluded (makeFields rootPlan) 8)=true := by\n  simp only [newRoots53,List.all_append,'+','.join(f'checkRoot{i:02d}'for i in done)+',Bool.and_self]\n')
 f.write(f'theorem newRootCount53 : newRoots53.length={N} := by native_decide\n')
 f.write('theorem newRootSubset53 : newRoots53.all (fun c => rejectedRoots.contains (rootChart c))=true := by native_decide\n')
 f.write(f'theorem combinedDistinct53 : (Std.HashSet.ofList ((checkedRoots++newRoots53).map rootChart)).size={5200+N} := by native_decide\n')
 f.write('#print axioms newRootChecks53\n#print axioms newRootCount53\n#print axioms newRootSubset53\n#print axioms combinedDistinct53\nend Stage53\n')
print('additional initial batches',len(done),'new initial exclusions',N,'combined',5200+N,'remaining',24112-5200-N)
