import Chord105
import Convex105
import Pure105
import Mathlib.Data.Finset.Max

/-! A single occurrence realizes the greatest ratio across the entire block. -/
namespace Stage105
open Stage98
set_option maxHeartbeats 1200000

noncomputable def ratio105 (x y i p : ℕ) : ℝ := ((y+i).factorization p:ℝ) / ((x+i).factorization p:ℝ)

theorem peak105 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ j q : ℕ, j≤2 ∧ q.Prime ∧ q∣x+j ∧ ∀ i p : ℕ, i≤2 → p.Prime → p∣x+i →
      ratio105 x y i p ≤ ratio105 x y j q := by
  let S := (Finset.range 3 ×ˢ Finset.range (x+3)).filter
    (fun u : ℕ × ℕ => u.2.Prime ∧ u.2∣x+u.1)
  let f (u : ℕ × ℕ) := ((y+u.1).factorization u.2 : ℝ) / (x+u.1).factorization u.2
  have mem {i p : ℕ} (hi : i≤2) (hp : p.Prime) (hd : p∣x+i) : (i,p)∈S := by
    have := Nat.le_of_dvd (by omega : 0<x+i) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by change i<3; omega),Finset.mem_range.mpr
        (by change p<x+3; omega)⟩,hp,hd⟩
  have hS : S.Nonempty := by
    obtain ⟨p,_,hp,_,_,hp',_⟩ := twoPrimes98 hx hxy hs (by decide : 0≤2)
    exact ⟨_,mem (by decide : 0≤2) hp hp'⟩
  obtain ⟨⟨j,q⟩,hq,hm⟩ := Finset.exists_max_image S f hS
  obtain ⟨hw,hq',hd⟩ := Finset.mem_filter.mp hq
  have hj : j<3 := Finset.mem_range.mp (Finset.mem_product.mp hw).1
  change q.Prime at hq'
  change q∣x+j at hd
  refine ⟨j,q,by omega,hq',hd,?_⟩
  intro i p hi hp hp'
  exact hm (i,p) (mem hi hp hp')

theorem gap105 {x y i j p q : ℕ} (hx : 0<x) (hi : i≤2) (hj : j≤2) (hne : i≠j)
    (hp : p.Prime) (hq : q.Prime) (ha : p∣x+i) (hb : q∣x+j)
    (hn : ¬ across105 x y) : ratio105 x y i p ≤ 3+ratio105 x y j q := by
  have ha' : 0<((x+i).factorization p:ℝ) := by
    exact_mod_cast hp.factorization_pos_of_dvd (by omega) ha
  have hb' : 0<((x+j).factorization q:ℝ) := by
    exact_mod_cast hq.factorization_pos_of_dvd (by omega) hb
  have H : (y+i).factorization p*(x+j).factorization q ≤
      (3*(x+j).factorization q + (y+j).factorization q)*(x+i).factorization p :=
    le_of_not_gt (fun h => hn ⟨i,j,p,q,hi,hj,hne,hp,hq,ha,hb,h⟩)
  unfold ratio105
  rw [add_div' _ _ _ hb'.ne']
  apply (div_le_div_iff₀ ha' hb').mpr
  exact_mod_cast H


def interval105 (x y i : ℕ) (l u : ℝ) :=
  ∀ p : ℕ, p.Prime → p∣x+i →
    l*((x+i).factorization p:ℝ) ≤ ((y+i).factorization p:ℝ) ∧
    ((y+i).factorization p:ℝ) ≤ (3+u)*((x+i).factorization p:ℝ)

theorem split105 {x y i p : ℕ} (hx : 0<x) (hi : i≤2)
    (hp : p.Prime) (ha : p∣x+i) (hn : ¬ across105 x y)
    {u : ℝ} (hu : 0≤u) (he : ratio105 x y i p = 3+u)
    (hm : ∀ j q : ℕ, j≤2 → q.Prime → q∣x+j → ratio105 x y j q ≤ 3+u) :
    ∃ l : ℝ, 0≤l ∧ l≤u ∧ interval105 x y i l u ∧
      ∀ j : ℕ, j≤2 → j≠i → interval105 x y j u l := by
  have mem := Nat.mem_primeFactors.mpr ⟨hp,ha,(by omega : x+i≠0)⟩
  obtain ⟨q,hq,hl⟩ := Finset.exists_min_image (x+i).primeFactors (ratio105 x y i) ⟨p,mem⟩
  obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
  have pos {j r : ℕ} (hr : r.Prime) (hv : r∣x+j) : 0<((x+j).factorization r:ℝ) := by
    exact_mod_cast hr.factorization_pos_of_dvd (by omega) hv
  refine ⟨min (ratio105 x y i q) u, le_min (by unfold ratio105; positivity) hu, min_le_right _ _, ?_, ?_⟩
  · intro r hr hv
    exact ⟨(le_div_iff₀ (pos hr hv)).mp ((min_le_left _ _).trans
      (hl r (Nat.mem_primeFactors.mpr ⟨hr,hv,by omega⟩))),
      (div_le_iff₀ (pos hr hv)).mp (hm i r hi hr hv)⟩
  intro j hj hne r hr hv
  have h1 := gap105 hx hi hj hne.symm hp hr ha hv hn
  have h2 := gap105 hx hj hi hne hr hq' hv hd hn
  refine ⟨(le_div_iff₀ (pos hr hv)).mp (show u ≤ ratio105 x y j r by linarith),?_⟩
  apply (div_le_iff₀ (pos hr hv)).mp
  change ratio105 x y j r ≤ _
  rw [min_def]
  split
  · exact h2
  exact hm j r hj hr hv

end Stage105
