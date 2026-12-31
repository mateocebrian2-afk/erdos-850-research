import Hybrid52
namespace Stage52
open Stage51

def Compatible (c : Case) (Ereq : Nat) (f : Key → Bool) : Plan → Nat → Nat → Nat → Prop
  | [],_,_,_ => True
  | (k,ts)::ps,m,J,E =>
    0<k ∧
    good c (m*k) (J%(m*k)) (E%(m*k)) Ereq=true ∧
    qAll c (m*k) (J%(m*k)) (E%(m*k))=true ∧
    (keys ts (J%(m*k)) (E%(m*k))).all f=true ∧
    Compatible c Ereq f ps (m*k) J E

theorem walkComplete (c : Case) (Ereq : Nat) (f : Key → Bool)
    (ps : Plan) (m J E : Nat) (hm : 0<m)
    (hc : Compatible c Ereq f ps m J E) :
    walk c Ereq f ps m (J%m) (E%m)=true := by
  induction ps generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,ts⟩
    rcases hc with ⟨hk,hg,hq,hl,hr⟩
    obtain ⟨i,hi,hJ⟩ := digitComplete m k J hm hk
    obtain ⟨z,hz,hE⟩ := digitComplete m k E hm hk
    have hgood := hg
    unfold good at hgood
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at hgood
    have hA := hgood.1.1.1.1
    have hS := hgood.1.1.1.2
    have hrec := ih (m*k) (Nat.mul_pos hm hk) hr
    unfold walk
    apply anyBelowWitness _ k i hi
    rw [hJ]
    simp [hA,hS]
    apply anyBelowWitness _ k z hz
    rw [hE,hg,hq,hl,hrec]
    rfl

/-- The optimized verifier is sound because the proof-carrying cache
    computes exactly the same Boolean tree.  All local compatibility
    requirements remain explicit in the premise. -/
theorem excludedMemoSound (r : RawPlan) (Ereq : Nat) (c : Case)
    (hex : excludedMemo r Ereq c=true) (J E : Nat) :
    let prep := prepareHybrid c r
    ¬Compatible c Ereq (evaluate c prep.1) prep.2 1 J E := by
  dsimp only
  intro hc
  have H := walkComplete c Ereq (evaluate c (prepareHybrid c r).1) (prepareHybrid c r).2 1 J E (by decide) hc
  simp only [Nat.mod_one] at H
  have H' := memoWalkCorrect c Ereq (evaluate c (prepareHybrid c r).1) (prepareHybrid c r).2 1 0 0
    (empty (evaluate c (prepareHybrid c r).1))
  unfold excludedMemo at hex
  simp only [H',H,Bool.not_true,Bool.and_false] at hex
  contradiction

end Stage52
#print axioms Stage52.walkComplete
#print axioms Stage52.excludedMemoSound
