import Tenth104
import Main104

/-! A common increase or three simultaneous decreases. -/
namespace Stage104
open Stage95 Stage96 Stage97 Stage98 Stage103
set_option maxHeartbeats 1500000

theorem smallEscape104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hu : cap104 x y) (hs : tail95 y x 3 ≤ 2) :
    ∃ p : ℕ, p∣x+1 ∧ ¬p∣y+1 ∧ Escape96 x y p := by
  let d := loss104 x y
  let t := reducedStep96 x y m
  have ht : 0<t := by
    have h1 := upperScaleEq97 hx hxy hm
    have h2 : 0<upperScale97 x y := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (tailPos95 (hx.trans hxy) x 1)
    exact Nat.pos_of_mul_pos_right (b:=block95 y) (by unfold t; rw [←h1]; exact Nat.mul_pos h2 (by omega))
  have hd : d≠1 := by
    intro he
    have h1 : (x+1).gcd (y+1)*d=x+1 := (reduce98 _ _).1
    rw [he,mul_one] at h1
    have hx1 : x+1∣y+1 := h1 ▸ Nat.gcd_dvd_right (x+1) (y+1)
    obtain ⟨i,p,hi,hp,_,hh⟩ := strict104 hx hxy hm (hx1.trans (dvd_pow_self _ (by decide)))
    have hv := Nat.dvd_of_factorization_pos (show (y+i).factorization p≠0 by omega)
    exact (hu i hi p hp hv).not_gt hh
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  have hh : edge96 x * tail95 y x 3 ≤ p^2*t^3 := by
    have he : edge96 x ≤ 2 := Nat.gcd_le_right _ (by decide)
    exact (Nat.mul_le_mul he hs).trans ((Nat.pow_le_pow_left hp.two_le 2).trans
      (Nat.le_mul_of_pos_right _ (pow_pos ht _)))
  have he := costEscape104 hx hxy hm hp hpd hh
  have hpx : p∣x+1 := hpd.trans ⟨_,(reduce98 (x+1) (y+1)).1.symm.trans (mul_comm _ _)⟩
  refine ⟨p,hpx,?_,he⟩
  intro hpy
  exact he.2.2 (by simpa using Nat.dvd_sub hpy hpx)

/-- Only the drop condition on a single upper support is needed.
The escape is at that position or at the center. -/
theorem oneRowEscape104 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hu : cap104 x y) (hi : i≤2)
    (hl : ∀ p : ℕ, p.Prime → p∣y+i →
      (x+i).factorization p ≤ 2*(y+i).factorization p) :
    ∃ j p : ℕ, (j=i ∨ j=1) ∧ p∣x+j ∧ ¬p∣y+j ∧ Escape96 x y p := by
  by_cases hd : x+i∣(y+i)^2
  · rcases (show i=1 ∨ (i=0 ∨ i=2) by omega) with rfl|hs
    · obtain ⟨p,hp⟩ := strictEscape104 hx hxy hm hl hu
      exact ⟨1,p,Or.inr rfl,hp⟩
    obtain ⟨p,hp⟩ := smallEscape104 hx hxy hm hu (sideTenth104 hx hxy hm hs hd hu)
    exact ⟨1,p,Or.inr rfl,hp⟩
  obtain ⟨p,hp,he,hj⟩ := witness103 (by omega : 0<x+i) (by omega : 0<y+i)
    (show ¬(x+i)^1∣(y+i)^2 by simpa)
  rw [one_mul] at hj
  have hv : ¬p∣y+i := fun hh => (hl p hp hh).not_gt hj
  exact ⟨i,p,Or.inl rfl,he,hv,siteEscape96 hxy hi hp he hv⟩

theorem all104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    (∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      10*(x+i).factorization p < 3*(y+i).factorization p) ∨
    (∀ i : ℕ, i≤2 → ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      2*(y+i).factorization p < (x+i).factorization p) := by
  by_cases hu : cap104 x y
  · right
    have hr := (upperInclusion95 hxy).mp (fun i hi p hp => (hs i hi p hp).mpr)
    obtain ⟨m,hm⟩ := hr
    intro i hi
    by_contra hn
    obtain ⟨j,p,hj,h1,h2,h3⟩ := oneRowEscape104 hx hxy (hm.trans (mul_comm _ _)) hu hi
      (fun p hp hd => le_of_not_gt (fun h => hn ⟨p,hp,(hs i hi p hp).mpr hd,h⟩))
    exact h2 ((hs j (by omega) p h3.1).mp h1)
  left
  unfold cap104 at hu
  push_neg at hu
  obtain ⟨i,hi,p,hp,hd,hh⟩ := hu
  exact ⟨i,p,hi,hp,(hs i hi p hp).mpr hd,hh⟩
end Stage104
