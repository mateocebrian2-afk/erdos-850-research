import Blocks69
import Frontier68
namespace Stage69
open Real Cubic850 Stage68
set_option maxHeartbeats 0

def intervals69 : List (Nat×Nat×Nat×Nat) :=
  [(6,3,149,167),
   (6,3,169,215),
   (6,5,167,179),
   (6,5,181,229),
   (6,7,185,187),
   (6,7,191,227),
   (6,7,229,241),
   (6,9,203,203),
   (6,9,205,227),
   (6,9,229,257),
   (6,11,221,235),
   (6,11,239,271),
   (6,13,239,253),
   (6,13,257,283),
   (6,15,257,271),
   (6,15,277,299),
   (12,3,181,233),
   (12,5,209,241),
   (12,5,247,259),
   (12,7,229,229),
   (12,7,239,257),
   (12,7,263,283),
   (12,9,269,283),
   (12,9,287,311),
   (12,11,299,305),
   (12,11,307,337),
   (12,13,329,331),
   (12,13,335,361),
   (12,15,361,367),
   (12,15,371,389)]

def matches69 (b u d : Nat) (r : Nat×Nat×Nat×Nat) : Bool :=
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
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=3 ∧ 149≤d ∧ d≤167 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block0 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=3 ∧ 169≤d ∧ d≤215 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block1 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=5 ∧ 167≤d ∧ d≤179 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block2 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=5 ∧ 181≤d ∧ d≤229 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block3 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=7 ∧ 185≤d ∧ d≤187 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block4 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=7 ∧ 191≤d ∧ d≤227 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block5 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=7 ∧ 229≤d ∧ d≤241 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block6 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=9 ∧ 203≤d ∧ d≤203 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block7 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=9 ∧ 205≤d ∧ d≤227 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block8 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=9 ∧ 229≤d ∧ d≤257 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block9 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=11 ∧ 221≤d ∧ d≤235 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block10 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=11 ∧ 239≤d ∧ d≤271 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block11 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=13 ∧ 239≤d ∧ d≤253 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block12 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=13 ∧ 257≤d ∧ d≤283 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block13 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=15 ∧ 257≤d ∧ d≤271 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block14 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=6 ∧ u=15 ∧ 277≤d ∧ d≤299 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block15 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=3 ∧ 181≤d ∧ d≤233 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block16 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=5 ∧ 209≤d ∧ d≤241 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block17 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=5 ∧ 247≤d ∧ d≤259 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block18 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=7 ∧ 229≤d ∧ d≤229 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block19 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=7 ∧ 239≤d ∧ d≤257 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block20 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=7 ∧ 263≤d ∧ d≤283 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block21 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=9 ∧ 269≤d ∧ d≤283 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block22 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=9 ∧ 287≤d ∧ d≤311 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block23 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=11 ∧ 299≤d ∧ d≤305 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block24 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=11 ∧ 307≤d ∧ d≤337 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block25 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=13 ∧ 329≤d ∧ d≤331 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block26 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=13 ∧ 335≤d ∧ d≤361 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block27 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=15 ∧ 361≤d ∧ d≤367 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block28 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp
  · have H := of_decide_eq_true hmatch
    simp only [matches69] at hmatch
    change b=12 ∧ u=15 ∧ 371≤d ∧ d≤389 at H
    obtain ⟨rfl,rfl,hl,hh⟩ := H
    norm_num at hw1 hw2 hw3 hNoPlan
    obtain ⟨hp,hs⟩ := block29 t d w hl hh hw1 (by linarith only [hw2]) (by linarith only [hw3]) ht
    exact hNoPlan _ (by norm_num) hs hp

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

