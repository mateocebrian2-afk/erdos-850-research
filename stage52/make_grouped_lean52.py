from pathlib import Path
import csv
D=Path('.')
R=list(csv.DictReader(open('grouped52.csv')));assert len(R)==1146
pre=r'''import Projection52
import Compose50
namespace Stage52
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def tup (c : Chart) : Stage50.Chart := (c.u,c.M,c.A,c.z)
def rejected (rs : List ((Stage50.Chart × Stage50.Chart) × Bool)) : List Stage50.Chart :=
  (rs.filter (fun t => !t.2)).map (fun t => t.1.2)
def expected : List Stage50.Chart :=
  rejected (Stage50.projRows Stage50.base17 17 Stage50.f17) ++
  rejected (Stage50.projRows Stage50.roots12 19 Stage50.f19) ++
  rejected (Stage50.projRows Stage50.roots12 23 Stage50.f23) ++
  rejected (Stage50.projRows Stage50.roots12 29 Stage50.f29)
'''
def enc(r,fields):return '⟨'+','.join(str(r[k])for k in fields)+'⟩'
with open('Grouped52.lean','w')as f:
 f.write(pre)
 names=[]
 for i in range(0,len(R),60):
  name=f'rows{i//60}';names.append(name)
  f.write(f'def {name} : List (Chart × Chart) := [\n')
  f.write(',\n'.join('('+enc(r,('u','M','A','z','S'))+','+enc(r,('u','n','Ap','zp','Sp'))+')'for r in R[i:i+60]))
  f.write(']\n')
 f.write('def links : List (Chart × Chart) := '+' ++ '.join(names)+'\n')
 f.write(r'''def targets : List Stage50.Chart := links.map (fun r => tup r.2)
theorem projectionCoverage : Stage50.sameSet expected (links.map (fun r => tup r.1))=true := by native_decide
theorem allProjectionsValid : links.all (fun r => validProjection r.1 r.2)=true := by native_decide
theorem counts : links.length=1146 ∧ targets.eraseDups.length=333 := by native_decide
theorem groupedRefute (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hred : ∀ q, q∈targets → ¬good q) :
    ∀ p, p∈expected → ¬good p := by
  intro p hp hg
  have hc := projectionCoverage
  unfold Stage50.sameSet at hc
  simp only [Bool.and_eq_true_iff,beq_iff_eq] at hc
  have hp' := List.contains_iff_mem.mp (List.all_eq_true.mp hc.1.2 p hp)
  obtain ⟨l,hl,hp''⟩ := List.mem_map.mp hp'
  have hv := List.all_eq_true.mp allProjectionsValid l hl
  have hq : tup l.2∈targets := List.mem_map.mpr ⟨l,hl,rfl⟩
  rw [←hp''] at hg
  exact hred _ hq (hproj l.1 l.2 hv hg)

theorem fromRejected (good : Stage50.Chart → Prop) (ps : List Stage50.Chart)
    (k : Nat) (s : String)
    (hr : ∀ c, c∈rejected (Stage50.projRows ps k s) → ¬good c) :
    Stage50.ProjRejects good ps k s := by
  intro p c h
  apply hr c
  unfold rejected
  exact List.mem_map.mpr ⟨((p,c),false),List.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem groupedPremises (good : Stage50.Chart → Prop)
    (hproj : ∀ p q, validProjection p q=true → good (tup p) → good (tup q))
    (hred : ∀ q, q∈targets → ¬good q) :
    Stage50.ProjRejects good Stage50.base17 17 Stage50.f17 ∧
    Stage50.ProjRejects good Stage50.roots12 19 Stage50.f19 ∧
    Stage50.ProjRejects good Stage50.roots12 23 Stage50.f23 ∧
    Stage50.ProjRejects good Stage50.roots12 29 Stage50.f29 := by
  have H := groupedRefute good hproj hred
  refine ⟨fromRejected good _ _ _ ?_,fromRejected good _ _ _ ?_,fromRejected good _ _ _ ?_,fromRejected good _ _ _ ?_⟩
  · intro c hc
    apply H c
    unfold expected
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl hc))
  · intro c hc
    apply H c
    unfold expected
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr hc))
  · intro c hc
    apply H c
    unfold expected
    simp only [List.mem_append]
    exact Or.inl (Or.inr hc)
  · intro c hc
    apply H c
    unfold expected
    simp only [List.mem_append]
    exact Or.inr hc
end Stage52
#print axioms Stage52.projectionCoverage
#print axioms Stage52.allProjectionsValid
#print axioms Stage52.counts
#print axioms Stage52.groupedRefute
#print axioms Stage52.fromRejected
#print axioms Stage52.groupedPremises
''')
