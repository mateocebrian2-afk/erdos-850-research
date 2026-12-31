from pathlib import Path
import ast, re, math, hashlib
base=Path(__file__).resolve().parent.parent
rows=[]
for f in sorted([*base.glob("stage53/NativeGroup*.lean"),*base.glob("stage53/NativeGrow*.lean")]):
    for name,literal in re.findall(r'^def (\w+) : Specs := (.+)$',f.read_text(),re.M):
        s=ast.literal_eval(literal)
        rows.append((f.stem,name,math.prod(k for k,_ in s),literal))
unique=sorted({(m,literal) for _,_,m,literal in rows})
pairs=sorted({p for _,literal in unique for k,ls in ast.literal_eval(literal) for p in ls})
p=base/"stage55/ScopeData55.lean"
p.write_text("import Spec55\nnamespace Stage55\nopen Stage51 Stage52 Stage54\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n"+
    "def scopePairs55 : List (Nat×Nat) := "+str(pairs)+"\n"+
    "def scopeSpecs55 : List (Nat×Specs) := [\n"+",\n".join(f"({m},{l})" for m,l in unique)+"]\n"+
    "theorem scopePairCount55 : scopePairs55.length="+str(len(pairs))+" := by native_decide\n"+
    "theorem scopeRegistry55 : scopePairs55.all (fun p => (primeRegistry54.map (fun d => (d.l,d.g))).contains p && p.1>3 && p.1<100000000)=true := by native_decide\n"+
    "theorem scopeFields55 : (scopePairs55.filter (fun p => p.1≤100000)).all (fun (l,g) => fieldOK (makeField l g))=true := by native_decide\n"+
    "end Stage55\n#print axioms Stage55.scopeFields55\n")
(base/"stage55/scope_manifest55.tsv").write_text("source\tdefinition\tperiod\tunique_spec_index\tspec_sha256\n"+"\n".join(f"{f}\t{d}\t{m}\t{unique.index((m,l))}\t{hashlib.sha256(l.encode()).hexdigest()}" for f,d,m,l in rows)+"\n")
print(len(rows),len(unique),len(pairs))
