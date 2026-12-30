import json
a=json.load(open('data34.json'));assert len(a)==16
def vec(xs):return '#v['+','.join(str(int(x)) for x in xs)+']'
def csv(xs):return ','.join(str(int(x)) for x in xs)
with open('Data34.lean','w') as f:
 f.write('import Curv34\nimport Budget32\nnamespace Cubic850.N32.Corners34\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n')
 for name,key in [('lowsI','lo'),('highsI','hi'),('meshes','mesh'),('curvatureY','CY'),('curvatureT','CT')]:
  f.write(f'def {name}Data : Vector ℕ 16 := '+vec([x[key] for x in a])+'\n'+f'def {name} (i : Fin 16) : ℕ := {name}Data[i.val]\n')
 f.write('def parseInts (s : String) : Array ℤ := (s.splitOn ",").toArray.map (fun x => x.toInt?.getD 0)\n')
 f.write('def parseNats (s : String) : Array ℕ := (s.splitOn ",").toArray.map (fun x => x.toNat?.getD 0)\n')
 f.write('def offsetsData : Array ℤ := parseInts "'+csv(x for r in a for x in r['offsets'])+'"\n')
 f.write('def slopesData : Array ℤ := parseInts "'+csv(x for r in a for row in r['slopes'] for x in row)+'"\n')
 f.write('def logpowersData : Array ℕ := parseNats "'+csv(x for r in a for x in r['logpowers'])+'"\n')
 f.write('def offsetsI (i : Fin 16) (k : Fin 7) : ℤ := offsetsData[i.val*7+k.val]?.getD 0\n')
 f.write('def slopesI (i : Fin 16) (k : Fin 7) (d : Fin 48) : ℤ := slopesData[(i.val*7+k.val)*48+d.val]?.getD 0\n')
 f.write('def logpowers (i : Fin 16) (k : Fin 7) : ℕ := logpowersData[i.val*7+k.val]?.getD 0\n')
 f.write('theorem dataLengths : offsetsData.size=112 ∧ slopesData.size=5376 ∧ logpowersData.size=112 := by native_decide\n')
 f.write('end Cubic850.N32.Corners34\n')
