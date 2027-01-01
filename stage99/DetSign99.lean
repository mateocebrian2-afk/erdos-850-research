import DetGcd99

/-! A rank-five relation forces opposite residues of the two consecutive
determinants, with orientation determined by their common divisor. -/
namespace Stage99
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

theorem detSign99 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : relation99 x y) :
    let t := reducedStep96 x y m
    let C := adjacent98 x y
    let E := adjacent98 (x+1) (y+1)
    t%2=1 ∧ C%4=t%4 ∧ E%4=(3*t)%4 ∧ (C*E)%4=3 := by
  obtain ⟨hl,hu⟩ := rankGcd99 hx hxy hs hr
  have hh := rankResidues99 hx hxy hs hr
  have he : edge96 x=2 := Nat.gcd_eq_right (by omega)
  obtain ⟨hc,hd⟩ := detEnds98 hx hxy hm
  rw [he] at hc hd
  have ht : reducedStep96 x y m%2=1 := by
    have := multiplierResidue96 hxy hm hs
    have hdv : reducedStep96 x y m ∣ m :=
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    by_contra hn
    have h2 := dvd_trans (show 2∣reducedStep96 x y m by omega) hdv
    omega
  have hc' := congrArg (· % 8) hc
  have hd' := congrArg (· % 8) hd
  dsimp only at hc' hd' ⊢
  rw [Nat.mul_mod (reducedStep96 x y m),hu] at hc'
  rw [Nat.mul_mod (reducedStep96 x y m),hl] at hd'
  refine ⟨ht,by omega,by omega,?_⟩
  rw [Nat.mul_mod]
  rcases (by omega : adjacent98 x y%4=1 ∨ adjacent98 x y%4=3) with h|h <;> rw [h] <;> omega

theorem detRankSix99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hbad : (adjacent98 x y * adjacent98 (x+1) (y+1))%4≠3 ∨
      adjacent98 x y%4≠Nat.gcd (adjacent98 x y) (adjacent98 (x+1) (y+1))%4) :
    ¬relation99 x y := by
  intro hr
  obtain ⟨m,hm⟩ := (upperInclusion95 hxy).mp (fun i hi p hp => (hs i hi p hp).mpr)
  have he := hm.trans (mul_comm _ _)
  obtain ⟨_,hc,_,hp⟩ := detSign99 hx hxy he hs hr
  rw [detCommon98 hx hxy he] at hbad
  exact hbad.elim (fun h => h hp) (fun h => h hc)

end Stage99
