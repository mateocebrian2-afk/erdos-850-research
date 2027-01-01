import Close84

namespace Stage84
set_option maxHeartbeats 1500000

/-- Minimal multiples, ordered by divisibility. -/
def minimal84 : List ℕ :=
  [105,110,112,120,126,132,140,144,154,160,165,168,176,180,192,198,231,385]

private theorem shortList84 :
    (List.range 1155).all (fun n => decide (n<105) || !(decide (n ∣ 221760)) ||
      minimal84.any (fun m => decide (m∣n))) = true := by decide +kernel

/-- A finite list of divisibility conditions equivalent to the gcd test,
    without any upper bound on the integer being tested. -/
theorem listIff84 (n : ℕ) :
    105 ≤ Nat.gcd n 221760 ↔ ∃ z ∈ minimal84, z∣n := by
  constructor
  · intro hn
    suffices ∀ x : ℕ, 105≤x → x∣221760 → ∃ z ∈ minimal84, z∣x by
      obtain ⟨z,hz,hdiv⟩ := this _ hn (Nat.gcd_dvd_right n 221760)
      exact ⟨z,hz,hdiv.trans (Nat.gcd_dvd_left _ _)⟩
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx hd
      by_cases hs : x < 1155
      · have ht := List.all_eq_true.mp shortList84 x (List.mem_range.mpr hs)
        simpa [not_lt.mpr hx,hd,List.any_eq_true] using ht
      obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
      have hp11 : p ≤ 11 := by
        have hpp := hpx.trans hd
        rw [show 221760=2^6*3^2*5*7*11 by decide] at hpp
        simp only [hp.dvd_mul] at hpp
        rcases hpp with (((h|h)|h)|h)|h
        · exact (Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_dvd_pow h)).trans (by decide)
        · exact (Nat.le_of_dvd (by decide : 0<3) (hp.dvd_of_dvd_pow h)).trans (by decide)
        · exact (Nat.le_of_dvd (by decide : 0<5) h).trans (by decide)
        · exact (Nat.le_of_dvd (by decide : 0<7) h).trans (by decide)
        · exact Nat.le_of_dvd (by decide) h
      have hy : 105 ≤ x/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have hyx := Nat.div_dvd_of_dvd hpx
      obtain ⟨z,hz,h⟩ := ih (x/p) (Nat.div_lt_self (by omega) hp.one_lt) hy (hyx.trans hd)
      exact ⟨z,hz,h.trans hyx⟩
  · rintro ⟨z,hz,hd⟩
    have H : minimal84.all (fun m => decide (105≤m ∧ m∣221760)) = true := by decide
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp H z hz)
    exact h1.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) (Nat.dvd_gcd hd h2))

/-- The weaker, d-independent obstruction excludes this many residue
    classes of m, counted in a complete period. -/
theorem count84 :
    ((List.range 221760).filter (fun n => decide (Nat.gcd n 221760 < 105))).length = 205392 := by
  native_decide

end Stage84
#print axioms Stage84.listIff84
#print axioms Stage84.count84

