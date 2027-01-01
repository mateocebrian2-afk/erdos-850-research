import Wide91
import WideCut91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- All remaining local excesses in the closed interval up to 26/5. -/
theorem short91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime →
      5*(y+i).factorization p ≤ 26*(x+i).factorization p) :
    (excess90 x y = 3 ∨ excess90 x y = 4 ∨ excess90 x y = 5 ∨ excess90 x y = 6) ∧
    ∀ i : ℕ, i≤2 → 1 ≤ upperPart90 (x+i) (y+i) ∧ upperPart90 (x+i) (y+i) ≤ 5 ∧
       (upperPart90 (x+i) (y+i))^26 ∣ y+i := by
  have hx0 : 0 < x := by omega
  have h2 : 2 ∣ y → 2 ∣ x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  have h := (Nat.pow_le_pow_left hx 2).trans hY
  obtain ⟨hm,hd⟩ := wideCut91 hx0 hxy hY H
  have hh (i : ℕ) (hi : i ≤ 2) : 1 ≤ upperPart90 (x+i) (y+i) ∧
      upperPart90 (x+i) (y+i) ≤ 62 :=
    ⟨Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega), (hd i hi).1⟩
  have hE : excess90 x y = 3 ∨ excess90 x y = 4 ∨ excess90 x y = 5 ∨ excess90 x y = 6 := by
    rw [excessProduct91 h2] at hm ⊢
    exact wide91 h hm (hh 0 (by decide)) (hh 1 (by decide)) (hh 2 (by decide))
      (adjacent91 _ _) (endpoints91 h2) (adjacent91 (x+1) (y+1))
      (hd 0 (by decide)).2 (hd 1 (by decide)).2 (hd 2 (by decide)).2
  refine ⟨hE, fun i hi => ⟨(hh i hi).1, ?_, (hd i hi).2⟩⟩
  by_contra! h6
  change 6 ≤ upperPart90 (x+i) (y+i) at h6
  have hl := (Nat.pow_le_pow_left h6 26).trans (Nat.le_of_dvd (by omega) (hd i hi).2)
  have he : excess90 x y ≤ 6 := by omega
  have ht := Nat.mul_le_mul_left (15147000^2) (Nat.pow_le_pow_left he 6)
  have hbad : (6:ℕ)^26 ≤ 15147000^2 * 6^6 := by omega
  exact (by decide : ¬ (6:ℕ)^26 ≤ 15147000^2 * 6^6) hbad

private theorem smallLCM :
    ∀ a b c : Fin 6,
      let e := Nat.lcm a.val (Nat.lcm b.val c.val)
      (e=3 ∨ e=4 ∨ e=5) → a.val=e ∨ b.val=e ∨ c.val=e := by decide +kernel

/-- For total 3, 4 or 5 some entry carries the full excess. -/
theorem oneSpot91 {x y e : ℕ} (he : excess90 x y = e) (hr : e=3 ∨ e=4 ∨ e=5)
    (h : ∀ i : ℕ, i≤2 → 1 ≤ upperPart90 (x+i) (y+i) ∧ upperPart90 (x+i) (y+i) ≤ 5 ∧
       (upperPart90 (x+i) (y+i))^26 ∣ y+i) :
    ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=e ∧ e^26∣y+i := by
  have H := smallLCM ⟨upperPart90 x y, Nat.lt_succ_of_le (h 0 (by decide)).2.1⟩
    ⟨upperPart90 (x+1) (y+1), Nat.lt_succ_of_le (h 1 (by decide)).2.1⟩
    ⟨upperPart90 (x+2) (y+2), Nat.lt_succ_of_le (h 2 (by decide)).2.1⟩
  have hh : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=e := by
    rw [←he] at hr ⊢
    rcases H hr with a|a|a
    · exact ⟨0, by decide, a⟩
    · exact ⟨1, by decide, a⟩
    · exact ⟨2, by decide, a⟩
  obtain ⟨i,hi,ho⟩ := hh
  exact ⟨i,hi,ho,ho ▸ (h i hi).2.2⟩

end Stage91
#print axioms Stage91.short91
#print axioms Stage91.oneSpot91
