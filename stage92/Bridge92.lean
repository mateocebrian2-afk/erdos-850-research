import Bound91
import Reduce92

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

/-- Finite test involving a large prime power at one position and a
    twentieth power at a different position. Both orders are tested. -/
def Reach92 : Prop :=
  ∀ {p b z d : ℕ}, p.Prime → p≤23 → 1≤b → b≤7573500 → 0<z → (d=1 ∨ d=2) →
    (z+d)^7 ≤ 7573500^20*b^120 →
    ((p^100 ∣ z ∧ b^20 ∣ z+d) ∨ (p^100 ∣ z+d ∧ b^20 ∣ z)) → False

private theorem local20 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → 19*y.factorization p ≤ 100*x.factorization p) :
    (upperPart90 x y)^20 ∣ y := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  unfold upperPart90
  rw [Nat.factorization_pow, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity), Nat.factorization_pow]
  intro p
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · have h := H p hp
    omega
  rw [Nat.factorization_eq_zero_of_not_prime y hp]
  simp

/-- Choose the larger factor among the remaining two positions. -/
private theorem partner92 (E : ℕ → ℕ) {i : ℕ} (hi : i ≤ 2) :
    ∃ j : ℕ, j ≤ 2 ∧ i ≠ j ∧ E 0*E 1*E 2 ≤ E i*E j*E j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rcases le_total (E 1) (E 2) with h|h
    · refine ⟨2,by decide,by decide,?_⟩
      rw [mul_right_comm (E 0) (E 1)]
      exact Nat.mul_le_mul_left _ h
    · exact ⟨1,by decide,by decide,Nat.mul_le_mul_left _ h⟩
  · rw [mul_comm (E 0) (E 1)]
    rcases le_total (E 0) (E 2) with h|h
    · refine ⟨2,by decide,by decide,?_⟩
      rw [mul_right_comm (E 1) (E 0)]
      exact Nat.mul_le_mul_left _ h
    · exact ⟨0,by decide,by decide,Nat.mul_le_mul_left _ h⟩
  · rw [show E 0*E 1*E 2 = E 2*E 0*E 1 by ring]
    rcases le_total (E 0) (E 1) with h|h
    · refine ⟨1,by decide,by decide,?_⟩
      rw [mul_right_comm (E 2) (E 0)]
      exact Nat.mul_le_mul_left _ h
    · exact ⟨0,by decide,by decide,Nat.mul_le_mul_left _ h⟩

private theorem pairBound92 {Z a b : ℕ} (hz : 0 < Z)
    (ha : a^20 ≤ Z) (hm : Z ≤ 7573500^2*(a*b*b)^6) :
    Z^7 ≤ 7573500^20*b^120 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<Z^3 by positivity)
  calc
    Z^7*Z^3 = Z^10 := by rw [←pow_add]
    _ ≤ (7573500^2*(a*b*b)^6)^10 := Nat.pow_le_pow_left hm _
    _ = 7573500^20*b^120*(a^20)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 3)

private theorem pairReject92 (test : Reach92) {p b y i j : ℕ}
    (hp : p.Prime) (hp' : p ≤ 23) (hb : 1 ≤ b) (hb' : b ≤ 7573500) (hy : 0 < y)
    (hi : i ≤ 2) (hj : j ≤ 2) (hne : i ≠ j)
    (hm : (y+2)^7 ≤ 7573500^20*b^120) (h0 : p^100 ∣ y+i) (h1 : b^20 ∣ y+j) : False := by
  rcases lt_or_gt_of_ne hne with h|h
  · apply test (z:=y+i) (d:=j-i) hp hp' hb hb' (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (by omega : y+i+(j-i) ≤ y+2) _).trans hm
    · exact Or.inl ⟨h0,by rwa [show y+i+(j-i)=y+j by omega]⟩
  · apply test (z:=y+j) (d:=i-j) hp hp' hb hb' (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (by omega : y+j+(i-j) ≤ y+2) _).trans hm
    · exact Or.inr ⟨by rwa [show y+j+(i-j)=y+i by omega],h1⟩

/-- A slope in (21/4,100/19] forces an upper multiplicity at least 100.
    Its prime is at most 23. Pairing it with the larger remaining excess
    gives exactly the finite test Reach92. -/
theorem bridge92 (test : Reach92) {x y : ℕ}
    (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (h21 : ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      21*(x+i).factorization p < 4*(y+i).factorization p) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      100*(x+i).factorization p < 19*(y+i).factorization p := by
  by_contra hn
  have hx0 : 0<x := by omega
  have hy : 0<y := by omega
  have h2 : 2 ∣ y → 2 ∣ x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have H (j : ℕ) (hj : j≤2) (q : ℕ) (hq : q.Prime) :
      19*(y+j).factorization q ≤ 100*(x+j).factorization q := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+j).factorization q ≠ 0 by omega)
    exact hn ⟨j,q,hj,hq,(hs j hj q hq).mpr d,h⟩
  have hc : (y+1)^10 < 7573500^200 :=
    ceiling91 (a:=100) (b:=19) hx0 hxy hY h2 (by decide) (by decide) (by decide) H
  have hz : y+2 ≤ 7573500^20 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show 7573500^20 ≤ y+1 by omega) 10
    rw [← pow_mul] at h'
    exact hc.not_ge h'
  obtain ⟨i,p,hi,hp,_,h⟩ := h21
  have h0 : p^100 ∣ y+i :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr
      (by linarith only [Nat.succ_le_of_lt h, H i hi p hp])
  have hp' : p ≤ 23 := by
    by_contra! hn'
    have hl := (Nat.pow_le_pow_left (show 24 ≤ p by omega) 100).trans
      (Nat.le_of_dvd (by omega) h0)
    exact (by decide : ¬ (24:ℕ)^100 ≤ 7573500^20) (hl.trans (by omega))
  let E (j : ℕ) := upperPart90 (x+j) (y+j)
  have D (j : ℕ) (hj : j≤2) : (E j)^20 ∣ y+j :=
    local20 (by omega : 0 < x+j) (by omega : 0 < y+j) (H j hj)
  obtain ⟨j,hj,hne,hb⟩ := partner92 E hi
  have hj0 : 1 ≤ E j := Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega)
  have hj' : E j ≤ 7573500 := by
    by_contra! hn'
    have hl := Nat.pow_lt_pow_left hn' (by decide : 20 ≠ 0)
    exact hl.not_ge ((Nat.le_of_dvd (by omega) (D j hj)).trans (by omega))
  have hu : y+2 ≤ 7573500^2*(E i*E j*E j)^6 := by
    have hh := upperSquare91 hx0 hxy hY h2
    rw [excessProduct91 h2] at hh
    exact (show y+2 ≤ 7573500^2*(E 0*E 1*E 2)^6 from hh).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  have ha : (E i)^20 ≤ y+2 := (Nat.le_of_dvd (by omega) (D i hi)).trans (by omega)
  exact pairReject92 test hp hp' hj0 hj' hy hi hj hne
    (pairBound92 (by omega) ha hu) h0 (D j hj)

end Stage92
#print axioms Stage92.bridge92
