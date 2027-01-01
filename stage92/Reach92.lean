import Bridge92
import ReachGrid92
import Residues92

namespace Stage92
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2048

private theorem fromReach {p b : ℕ} (ht : reachTable = true)
    (hp : p.Prime) (hp' : p≤23) (hb : 1≤b) (hb' : b≤7573500) :
    testPower p (p^(quickExp p)) (p^100) b = true ∧
    1 ≤ quickExp p ∧ quickExp p ≤ 100 := by
  have sm : ∀ t : Fin 24, t.val.Prime →
      t.val ∈ smallList ∧ 1 ≤ quickExp t.val ∧ quickExp t.val ≤ 100 := by decide +kernel
  obtain ⟨hl,hu⟩ := sm ⟨p,by omega⟩ hp
  refine ⟨?_, hu⟩
  have h := List.all_eq_true.mp ht p hl
  let i := (b-1)/1500
  have hi : i ∈ List.range 5049 := List.mem_range.mpr (by unfold i; omega)
  have f := List.all_eq_true.mp h i hi
  apply List.all_eq_true.mp f
  apply List.mem_range'.mpr
  exact ⟨(b-1)%1500, by omega, by unfold i; omega⟩

private theorem kBound {k b z d : ℕ} (hb : 1≤b) (hb' : b≤7573500)
    (he : b^20*k ≤ z+d) (h : (z+d)^7 ≤ 7573500^20*b^120) : k ≤ maxK b := by
  have hb0 : 0 < b := hb
  have hk : k^7*b^20 ≤ 7573500^20 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<b^120 by positivity)
    rw [show k^7*b^20*b^120 = (b^20*k)^7 by ring]
    exact (Nat.pow_le_pow_left he 7).trans h
  have hk' : k*b^3 ≤ 7573500^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7≠0)).mp
    rw [show (k*b^3)^7=k^7*b^20*b by ring, show (7573500^3:ℕ)^7=7573500^20*7573500 by ring]
    exact Nat.mul_le_mul hk hb'
  apply Nat.le_of_mul_le_mul_right _ (show 0<b^3 by positivity)
  unfold maxK
  rw [mul_comm ((7573500/b+1)^3) (b^3), ←mul_pow]
  exact hk'.trans (Nat.pow_le_pow_left (Nat.lt_mul_div_succ 7573500 hb0).le _)

private theorem avoidValid {A q h K k d : ℕ} (hq : 2 ≤ q) (hk : k≤K)
    (hd : d=1 ∨ d=2) (hv : valid92 A q h K = true)
    (hf : q ∣ A*k+d ∨ A*k ≡ d [MOD q]) : False := by
  simp only [valid92, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hi,hu⟩,hu'⟩,hw⟩,hw'⟩ := hv
  exact avoid92 hq hk hd hi hu hu' hw hw' hf

/-- Turn the nine-prime computation into an obstruction for two entries. -/
theorem reachSound92 (table : reachTable = true) : Reach92 := by
  intro p b z d hp hp' hb hb' hz hd hm hf
  obtain ⟨h,he,he'⟩ := fromReach table hp hp' hb hb'
  have hl : p^100 ≤ z+d := by
    rcases hf with ⟨h0,_⟩|⟨h0,_⟩
    · exact (Nat.le_of_dvd hz h0).trans (Nat.le_add_right _ _)
    · exact Nat.le_of_dvd (by omega) h0
  have hn : b ≠ 1 := by
    rintro rfl
    rw [one_pow,mul_one] at hm
    have hu := (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hp.two_le 100).trans hl) 7).trans hm
    exact (by decide : ¬ ((2:ℕ)^100)^7 ≤ 7573500^20) hu
  have hg : ¬ p ∣ b := by
    intro hg
    have h1 := pow_dvd_pow_of_dvd hg 20
    have h2 := pow_dvd_pow p (by decide : 20 ≤ 100)
    have h3 : p^20 ∣ d := by
      rcases hf with ⟨h0,hb0⟩|⟨h0,hb0⟩
      · exact (Nat.dvd_add_right (h2.trans h0)).mp (h1.trans hb0)
      · exact (Nat.dvd_add_right (h1.trans hb0)).mp (h2.trans h0)
    have hu := (Nat.pow_le_pow_left hp.two_le 20).trans (Nat.le_of_dvd (by omega) h3)
    omega
  simp only [testPower, Bool.or_eq_true, beq_iff_eq] at h
  have hv := h.resolve_left (not_or.mpr ⟨hn,mt Nat.dvd_iff_mod_eq_zero.mpr hg⟩)
  have gen (k : ℕ) (hk : b^20*k ≤ z+d)
      (hs : ∀ q : ℕ, q ∣ p^100 → q ∣ b^20*k+d ∨ b^20*k ≡ d [MOD q]) : False := by
    have hu := kBound hb hb' hk hm
    have hq : 2 ≤ p^(quickExp p) := hp.two_le.trans
      ((pow_one p).ge.trans (Nat.pow_le_pow_right hp.pos he))
    have hq' := hq.trans (Nat.pow_le_pow_right hp.pos he')
    rcases hv with a|a
    · exact avoidValid hq hu hd a (hs _ (pow_dvd_pow p he'))
    · exact avoidValid hq' hu hd a (hs _ (dvd_refl _))
  rcases hf with ⟨h0,k,hk⟩|⟨h0,k,hk⟩
  · apply gen k hk.ge
    intro q hq
    right
    rw [←hk]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (hq.trans h0)).add_right d
  · subst z
    exact gen k (Nat.le_add_right _ _) (fun q hq => Or.inl (hq.trans h0))

end Stage92
#print axioms Stage92.reachSound92
