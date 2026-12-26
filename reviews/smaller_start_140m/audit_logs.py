import ast,os,re,sys
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","..")
from collections import Counter
logs=["middle_reconstruct_16_30M.log","middle_reconstruct_30_50M.log","middle_reconstruct_50_88M.log","middle_reconstruct_88_100M.log","middle_reconstruct_100_140M.log"]
cover=[];grand=Counter();bad=[]
for f in logs:
    run=Counter();first=None;last=None
    for line in open(os.path.join(ROOT,f)):
        line=line.rstrip("\n")
        m=re.match(r"^(\d+) (\d+) (\[.*\])$",line)
        if m:
            lo,hi,c=int(m[1]),int(m[2]),Counter(dict(ast.literal_eval(m[3])))
            if last is not None and lo!=last+1:bad.append((f,"gap",last,lo))
            if first is None:first=lo
            last=hi
            if c["starts"]!=hi-lo+1:bad.append((f,"starts",lo))
            if c["unresolved"]:bad.append((f,"unresolved",lo))
            run.update(c);continue
        if line.startswith("TOTALS"):
            t=Counter(dict(ast.literal_eval(line[7:])))
            if +t!=+run:bad.append((f,"totals",first))
            continue
        m=re.match(r"^Verified (\d+) (\d+) ",line)
        if m:
            if (int(m[1]),int(m[2]))!=(first,last):bad.append((f,"verified",first,last,m[1],m[2]))
            cover.append((first,last));grand.update(run);run=Counter();first=last=None
        elif line.strip():bad.append((f,"other",line[:80]))
cover.sort()
gaps=[(a[1],b[0]) for a,b in zip(cover,cover[1:]) if b[0]!=a[1]+1]
print("runs",len(cover),"range",cover[0][0],cover[-1][1],"gaps",gaps,"problems",bad[:10])
print("starts",grand["starts"],"unresolved",grand["unresolved"])
for k in ("single_support","baseline_candidates","partner_quartic_excluded","fixed_candidates","middle_surviving","exclude_support_joint","exclude_new_prime","exclude_linked_prime","exclude_multi","multi_candidates","pell_unique"):print(k,grand[k])
