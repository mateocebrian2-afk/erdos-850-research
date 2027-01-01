import DetPowers99
import RankNormal99

/-! Character restrictions on the odd bases in either order of the starts. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

theorem normalSigns99 {X Y A B a b c d u v : ℕ} (hA : Odd A) (hB : Odd B)
    (hu : 0<u) (hcd : Nat.Coprime c d)
    (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b) (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d)
    (hs : ∀ i : ℕ, i≤2 → same98 (X+i) (Y+i)) :
    A%4=3 ∧ Odd a ∧ Odd b ∧ B%4=1 ∧ 2≤u ∧ 2≤v := by
  have ha := Nat.odd_iff.mp (hA.pow (n:=a))
  have h4 : 4∣Y := by
    rw [ey]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2≤u+1 by omega)) _
  have hx : 0<X := by omega
  have hy : 0<Y := by rw [ey]; have := hA.pos; positivity
  have h8 := Stage96.residues96 hs
  have hc : X%8=6 ∧ Y%8=0 := by omega
  obtain ⟨hl,hr,hf,hg⟩ := flipCharacters99 hx hy hs (Or.inl hc)
  rw [ex] at hl
  rw [←pow_one 2,stripPowers99 hA] at hl
  rw [ey,stripPowers99 hA] at hr
  rw [ex2,stripPowers99 hB] at hf
  rw [ey2,←pow_one 2,stripPowers99 hB] at hg
  have ho := Nat.odd_iff.mp hA
  have hp := Nat.odd_iff.mp hB
  obtain ⟨h0,h1,h2,h3⟩ := signsOfPowers99 (by omega) (by omega) hcd hl hr hf hg
  refine ⟨h0,Nat.odd_iff.mpr h1,Nat.odd_iff.mpr h2,h3,?_,?_⟩
  · by_contra! h
    rw [show u=1 by omega] at ey
    norm_num at ey
    omega
  by_contra! h
  interval_cases v <;> norm_num at ex2 <;> omega

end Stage99
