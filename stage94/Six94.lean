import Boundary93
import PlaceSix94
import SixTable94

namespace Stage94
open Stage90 Stage91 Stage93
open private Stage93.eliminate Stage93.screen from Box93
set_option maxHeartbeats 2400000

private theorem quotient6 {x y : ℕ} (hx : 2^27 ≤ x+1) (hY : (x+1)^2 ≤ y+1)
    (hd : ∀ i : ℕ, i≤2 → y+i ∣ 6*(x+i)^5) (h2 : 2∣y → 2∣x) :
    ∃ q : ℤ, (1 ≤ q ∧ q ≤ 12) ∧
      q*((y:ℤ)*(y+1)*(y+2))^3 = 4*6^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1) ∧
      q*((y:ℤ)+1) < 7573500*6^3*((x:ℤ)+1) := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hxy' : ((x:ℤ)+1)^2 ≤ y+1 := by exact_mod_cast hY
  have hy : 0 < y := by nlinarith
  have hy' : (0:ℤ) < y := by omega
  let f := growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)
  let J := ((y:ℤ)*(y+1)*(y+2))^3
  have hJ : 0 < J := by unfold J; positivity
  have hf : 0 < f := positiveForm90 hx' hxy'
  have hu := boundForm90 hx' hxy'
  rw [show (y:ℤ)+1-1=y by ring,show (y:ℤ)+1+1=y+2 by ring] at hu
  change ((y:ℤ)+1)*f < 1893375*((x:ℤ)+1)*J at hu
  have hdiv : J ∣ 4*((6:ℤ)^3*f) := by simpa [f,J] using joinFour91 hy hd h2
  obtain ⟨q,hq⟩ := hdiv
  have hq0 : 0 < q := by
    apply pos_of_mul_pos_right _ hJ.le
    rw [← hq]
    exact mul_pos (by decide : (0:ℤ)<4) (mul_pos (by decide : (0:ℤ)<6^3) hf)
  have hlt : q*((y:ℤ)+1) < 7573500*6^3*((x:ℤ)+1) := by
    apply lt_of_mul_lt_mul_left _ hJ.le
    rw [← mul_assoc,← hq]
    linarith only [hu]
  refine ⟨q,⟨by omega,?_⟩,by change q*J = 4*6^3*f; rw [mul_comm q,←hq,mul_assoc],hlt⟩
  by_contra! h
  have h1 : (13:ℤ) ≤ q := by omega
  have h2' : (2:ℤ)^27 ≤ x+1 := by exact_mod_cast hx
  linarith only [hlt,hxy',mul_le_mul_of_nonneg_right h1 (by omega : (0:ℤ)≤y+1),
    mul_le_mul_of_nonneg_right h2' (by omega : (0:ℤ)≤x+1),hx']

private theorem recover6 {y : ℕ} (hu : y+1 < 74335841316000000)
    (hd : 3^16∣y+1) (ht : 2^16∣y ∨ 2^16∣y+2) :
    Stage93.screen 6 3 (3^3) ((y+1)/3^16) = true := by
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.mul_div_cancel_left _ (by decide : 0<3^16)]
  have hn : k/65536 < 26350 := by omega
  have hall := List.all_eq_true.mp sixTable94 (k/65536) (List.mem_range.mpr hn)
  simp only [Bool.and_eq_true] at hall
  have hr : k%65536 = 47297 ∨ k%65536 = 18239 := by
    have inv : 1 ≡ 47297*3^16 [MOD 65536] := by decide
    have h := inv.mul_right k
    rw [one_mul,mul_assoc,←hk] at h
    rcases ht with ht|ht
    · have h1 : y+1 ≡ 1 [MOD 65536] := (Nat.modEq_zero_iff_dvd.mpr ht).add_right 1
      exact Or.inl ((h.trans (h1.mul_left 47297)).trans (by decide : 47297*1 ≡ 47297 [MOD 65536]))
    · have h1 : y+1 ≡ 65535 [MOD 65536] := Nat.ModEq.add_right_cancel' 1
        ((Nat.modEq_zero_iff_dvd.mpr ht).trans (by decide : 0 ≡ 65535+1 [MOD 65536]))
      exact Or.inr ((h.trans (h1.mul_left 47297)).trans (by decide : 47297*65535 ≡ 18239 [MOD 65536]))
  have hsum := Nat.mod_add_div k 65536
  rw [add_comm] at hsum
  rcases hr with h|h
  · rw [h] at hsum
    exact hsum ▸ hall.1
  · rw [h] at hsum
    exact hsum ▸ hall.2

private theorem nontrivial {x y p : ℕ} (hp : p.Prime) (he : p ∣ excess90 x y)
    (h2 : 2∣y → 2∣x) :
    ∃ i : ℕ, i≤2 ∧ p ∣ upperPart90 (x+i) (y+i) := by
  rw [excessProduct91 h2] at he
  rcases hp.dvd_mul.mp he with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact ⟨0,by decide,h⟩
    exact ⟨1,by decide,h⟩
  exact ⟨2,by decide,h⟩

/-- The factor 2 must be at an endpoint, the factor 3 at the center.
    The local quotient and the resulting two-class check exclude excess six. -/
theorem six94 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p)
    (he : excess90 x y = 6) : False := by
  have hx0 : 0 < x := by omega
  have hy : 0 < y := hx0.trans hxy
  have h2 : 2∣y → 2∣x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have hc := (common91 (x:=x) hy).2
  rw [he] at hc
  obtain ⟨q,hq,hh,hl⟩ := quotient6 hx hY hc h2
  obtain ⟨i,hi,hu⟩ := nontrivial (x:=x) (y:=y) Nat.prime_two (by rw [he]; decide) h2
  obtain ⟨j,hj,hv⟩ := nontrivial (x:=x) (y:=y) Nat.prime_three (by rw [he]; decide) h2
  have hd (t : ℕ) (ht : t≤2) := sixteen93 (by omega : 0<x+t) (by omega : 0<y+t) (H t ht)
  have hy2 := (pow_dvd_pow_of_dvd hu 16).trans (hd i hi)
  have hy3 := (pow_dvd_pow_of_dvd hv 16).trans (hd j hj)
  have hx2 : 8 ∣ x+i := by
    apply (Nat.pow_dvd_pow_iff (by decide : 5≠0)).mp
    have d := hy2.trans (hc i hi)
    have h : 2*8^5 ∣ 2*(3*(x+i)^5) := by rw [←mul_assoc]; exact d
    exact (by decide : Nat.Coprime (8^5) 3).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h)
  have hx3 : 9 ∣ x+j := by
    apply (Nat.pow_dvd_pow_iff (by decide : 5≠0)).mp
    have d := (by decide : (3:ℕ)*9^5∣3^16).trans (hy3.trans (hc j hj))
    have h : 3*9^5 ∣ 3*(2*(x+j)^5) := by rw [←mul_assoc]; exact d
    exact (by decide : Nat.Coprime (9^5) 2).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h)
  obtain ⟨hi',hq'⟩ := twoPlace94 hy hi (hc i hi) hx2 ((by decide : (32:ℕ)∣2^16).trans hy2) hh hq
  obtain ⟨rfl,rfl⟩ := threePlace94 hy hj (hc j hj) hx3 ((by decide : (9:ℕ)∣3^16).trans hy3) hh hq'
  have hend : 2^16∣y ∨ 2^16∣y+2 := by
    rcases hi' with rfl|rfl
    · exact Or.inl hy2
    exact Or.inr hy2
  have hei : upperPart90 (x+1) (y+1) = 3 := by
    have hd' : upperPart90 (x+1) (y+1) ∣ 6 := by
      rw [←he]
      exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    have hlt := Nat.le_of_dvd (by decide : 0<6) hd'
    have hpos := Nat.pos_of_dvd_of_pos hd' (by decide : 0<6)
    have ho : ¬2 ∣ upperPart90 (x+1) (y+1) := by
      intro h
      have := h.trans (upperDvd91 _ _)
      have hpar : 2∣y ∨ 2∣y+2 :=
        hend.imp (dvd_trans (by decide : (2:ℕ)∣2^16)) (dvd_trans (by decide : (2:ℕ)∣2^16))
      clear * - this hpar
      omega
    clear * - hlt hpos hv ho
    omega
  have hlt : y+1 < 272646000*(x+1) := by clear * - hl; omega
  have hlt' := lt_of_le_of_lt hY hlt
  rw [pow_two] at hlt'
  have hbound := lt_of_mul_lt_mul_right hlt' (Nat.zero_le (x+1))
  have hU : y+1 < 74335841316000000 := by clear * - hbound hlt; omega
  exact Stage93.eliminate (recover6 hU hy3 hend) hx hxy hY hs he (by decide : 1≤2) hei (by decide) hy3

end Stage94
#print axioms Stage94.six94
