from pathlib import Path
import json
from fractions import Fraction
p=Path(__file__).parent
rows=json.loads((p/'plans69.json').read_text())
s=['import Blocks69','import Frontier68','namespace Stage69','open Real Cubic850 Stage68','set_option maxHeartbeats 0','']
s+=['def intervals69 : List (Nat×Nat×Nat×Nat) :=', '  ['+',\n   '.join('('+','.join(r[k] for k in ('b','u','d0','d1'))+')' for r in rows)+']','']
s+=['''def matches69 (b u d : Nat) (r : Nat×Nat×Nat×Nat) : Bool :=
  decide (b=r.1 ∧ u=r.2.1 ∧ r.2.2.1≤d ∧ d≤r.2.2.2)
def killed69 (b u d : Nat) : Bool := intervals69.any (matches69 b u d)

theorem noBlock69 (b u d t : Nat) (w : ℝ)
    (hw1 : (b:ℝ)^2≤w)
    (hw2 : (d:ℝ)-(u:ℝ)*((b:ℝ)+1)≤w)
    (hw3 : w≤(d:ℝ)-(b:ℝ)*u+1)
    (ht : 31*w≤t)
    (hNoPlan : ∀ L : ℝ, 1≤L → (u:ℝ)*((b:ℝ)+1)≤(L-1)*w → ¬ feasible21 t w L) :
    killed69 b u d=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨r,hr,hmatch⟩ := List.any_eq_true.mp h
  simp only [intervals69,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with '''+'|'.join(['rfl']*len(rows))]
for i,r in enumerate(rows):
 s+=['  · have H := of_decide_eq_true hmatch','    simp only [matches69] at hmatch','    change b='+r['b']+' ∧ u='+r['u']+' ∧ '+r['d0']+'≤d ∧ d≤'+r['d1']+' at H',
     '    obtain ⟨rfl,rfl,hl,hh⟩ := H','    norm_num at hw1 hw2 hw3 hNoPlan',
     f'    obtain ⟨hp,hs⟩ := block{i} t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht',
     '    exact hNoPlan _ (by norm_num) hs hp']
s+=['''
def remaining69 (b : Nat) : List (Nat×Nat) :=
  (bennett68 b).filter (fun z => !killed69 b z.1 z.2)

theorem remainingCounts69 :
    (remaining69 6).length=233 ∧ (remaining69 12).length=31 := by native_decide

/-- All 218 exclusions follow within Lean from the two equations,
    inherited assumptions and the exact determinant plans. The finite
    count, unlike the exclusion theorem, uses native_decide. -/
theorem frontier69 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 6∣b) (hb0 : 0<b) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hca : c<a) (htu : 2*u<t) (hbd : (u+2)*b<d)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hdu : d.Coprime u)
    (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) :
    (b=6∨b=12) ∧ (u,d)∈remaining69 b := by
  obtain ⟨hb',hl,hh⟩ := finiteLowHeight68 p q a b c d t u hp hpmin hq hq11 hb hb0 hu hca htu hbd hcd hod h3d hheight hx hy htern
  obtain ⟨w,hw1,hw2,hw3,htw,he,hYlow,hYupper⟩ := chartInputs69 p q a b c d t u hp hpmin hq hq11 hb' hu hca htu hl hheight hx hy
  have hwpos : 0<w := by
    rcases hb' with rfl|rfl <;> norm_num at hw1 <;> linarith only [hw1]
  have hNoPlan : ∀ L : ℝ, 1≤L → (u:ℝ)*((b:ℝ)+1)≤(L-1)*w → ¬feasible21 t w L := by
    intro L hL hLS hPlan
    obtain ⟨B,hB,ho,hCong⟩ := signedLow67 hy hod hp (by omega)
    exact closeLow67 hB ho h3d hod hcd hCong hwpos (by omega)
      (by exact_mod_cast (show (0:ℝ)<t by linarith only [hwpos,htw]))
      hL he hYlow (hYupper L hL hLS) hPlan
  have hn := noBlock69 b u d t w hw1 hw2 hw3 htw hNoPlan
  have H := chartMember68 b u d hb' hu hl hh hod h3d
  have HB := bennettMember68 b u d H hdu
  exact ⟨hb',List.mem_filter.mpr ⟨HB,by simp [hn]⟩⟩

#print axioms Stage69.noBlock69
#print axioms Stage69.frontier69
#print axioms Stage69.remainingCounts69
end Stage69
''']
(p/'Frontier69.lean').write_text('\n'.join(s)+'\n')
