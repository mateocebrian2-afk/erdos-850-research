import Cube96
import Sieve96

/-! A joint obstruction for the progression y-x=m rad(y(y+1)(y+2)).
    Only the right hand branch of target96 is still open. -/
namespace Stage96
open Stage95
set_option maxHeartbeats 1500000

/-- Conditions still required when no denominator prime escapes. -/
def Remaining96 (x y m : ℕ) : Prop :=
  ((x%8=y%8 ∧ m%4=0) ∨ (x%8=0 ∧ y%8=6 ∧ m%2=1) ∨
    (x%8=6 ∧ y%8=0 ∧ m%2=1)) ∧
  (∃ p : ℕ, p.Prime ∧ 11≤p ∧ p∣block95 y ∧
    (testProduct96 x y m).factorization p % 2 = 1) ∧
  (((x+1)^3 < y+1 ∧ x < reducedStep96 x y m) ∨
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p≠2 ∧ p∣y+i ∧
      (y+i).factorization p < 2*(m.factorization p+1))

theorem target96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    (∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬ p∣m*upperRad95 y) ∨
    Remaining96 x y m := by
  rw [←hm]
  by_cases hn : ∃ p : ℕ, Escape96 x y p
  · exact Or.inl hn
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have hs := matchOfNoEscape96 hxy hr hn
  refine Or.inr ⟨multiplierResidue96 hxy hm hs,?_,?_⟩
  · rcases oddBlock96 hx hxy hr with ⟨p,hp,_⟩|⟨p,hp,h11,hd,hv⟩
    · exact (hn ⟨p,hp⟩).elim
    exact ⟨p,hp,h11,hd,(testVal96 hx hxy hm hp hd).trans hv⟩
  by_cases hu : UpperCondition96 y m
  · have hh := upperHeavy96 hxy hm hu
    exact Or.inl ⟨cubeThreshold96 hx hxy hm hs hh,
      lt_of_not_ge (fun ht => hn (reducedMissing96 hx hxy hm hh ht))⟩
  right
  unfold UpperCondition96 at hu
  push_neg at hu
  obtain ⟨i,hi,p,hp⟩ := hu
  exact ⟨i,p,hi,hp⟩

theorem twoModFour96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ht : m%4=2) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬ p∣m*upperRad95 y := by
  rw [←hm]
  exact residueMissing96 hx hxy hm (by omega)

end Stage96
