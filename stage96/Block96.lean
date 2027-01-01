import Odd96
import Multiplier96

/-! Any escape supplied here is small, or occurs to odd order in D. -/
namespace Stage96
open Stage95
set_option maxHeartbeats 1600000

def Found96 (x y : ℕ) : Prop :=
  ∃ p : ℕ, Escape96 x y p ∧ (p≤7 ∨ (tail95 x y 1).factorization p % 2 = 1)

private theorem separate {p a h : ℕ} (hp : 11 ≤ p) (hh : h=1 ∨ h=2) (ha : p∣a)
    (hb : p∣a+h) : False := by
  have t := Nat.le_of_dvd (show 0<h by omega) ((Nat.dvd_add_right ha).mp hb)
  omega

theorem single96 {x i p : ℕ} (hx : 0<x) (hi : i≤2) (hp : 11≤p) (hd : p ∣ x+i) :
    (block95 x).factorization p = (x+i).factorization p := by
  unfold block95
  rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_mul hx.ne' (by positivity),
    Finsupp.add_apply,Finsupp.add_apply]
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬p∣x+1 from separate hp (h:=1) (Or.inl rfl) hd),
        Nat.factorization_eq_zero_of_not_dvd (show ¬p∣x+2 from separate hp (h:=2) (Or.inr rfl) hd)]
    simp
  · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬p∣x from fun h => separate hp (h:=1) (Or.inl rfl) h hd),
        Nat.factorization_eq_zero_of_not_dvd (show ¬p∣x+2 from separate hp (h:=1) (Or.inl rfl) hd)]
    simp
  · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬p∣x from fun h => separate hp (h:=2) (Or.inr rfl) h hd),
        Nat.factorization_eq_zero_of_not_dvd (show ¬p∣x+1 from fun h => separate hp (h:=1) (Or.inl rfl) h hd)]
    simp

theorem oddBlock96 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hr : upperRad95 y ∣ y-x) :
    Found96 x y ∨
    ∃ p : ℕ, p.Prime ∧ 11≤p ∧ p∣block95 y ∧
      (block95 x * block95 y).factorization p % 2 = 1 := by
  have hy := hx.trans hxy
  rcases witness96 hx hxy hr with ⟨p,h7,he⟩|⟨i,p,hi,hp,h11,ho,h⟩
  · exact Or.inl ⟨p,he,Or.inl h7⟩
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at ho
  by_cases hu : p∣y+i
  · have hl := (upperInclusion95 hxy).mpr hr i hi p hp hu
    have hQ : p∣block95 y := by
      unfold block95
      rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _
      exact dvd_mul_of_dvd_right hu _
    refine Or.inr ⟨p,hp,h11,hQ,?_⟩
    rw [Nat.factorization_mul (by unfold block95; positivity) (by unfold block95; positivity),
      Finsupp.add_apply,single96 hx hi h11 hl,single96 hy hi h11 hu]
    exact ho
  have he := h.resolve_left hu
  refine Or.inl ⟨p,he,Or.inr ?_⟩
  rw [Nat.factorization_eq_zero_of_not_dvd hu,add_zero] at ho
  have hl := Nat.dvd_of_factorization_pos (show (x+i).factorization p ≠ 0 by omega)
  have hg : ¬p∣mass95 x y := by
    intro ht
    have ht' := (hp.dvd_mul.mp (ht.trans (massGap95 hxy))).resolve_right he.2.2
    have := Nat.le_of_dvd (by decide : 0<2) ht'
    omega
  have pos := Nat.pos_of_dvd_of_pos (massGap95 hxy) (by omega)
  have hh := single96 hx hi h11 hl
  rw [←splitGap95 x y,Nat.factorization_mul (tailPos95 hx y 1).ne' pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hg,add_zero] at hh
  rwa [hh]

end Stage96
