import Grid92
import Residues92
import Reduce92

namespace Stage92
set_option maxHeartbeats 1500000

private theorem fromValid {A q h K k d : ℕ} (hq : 2 ≤ q) (hk : k≤K)
    (hd : d=1 ∨ d=2) (hv : valid92 A q h K = true)
    (hf : q ∣ A*k+d ∨ A*k ≡ d [MOD q]) : False := by
  simp only [valid92, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hi,hu⟩,hu'⟩,hw⟩,hw'⟩ := hv
  exact avoid92 hq hk hd hi hu hu' hw hw' hf

private theorem gridCell {a b : ℕ} (table : grid92 4 38562 = true)
    (ha : 4 ≤ a) (ha' : a ≤ 38565) (hb : 2 ≤ b) (hb' : b < a)
    (hsize : a^21 ≤ 7573500^2 * (a*b*b)^6) :
    cell92 a (a^21) (rough92 a) b = true := by
  have hr := List.all_eq_true.mp table a
    (List.mem_range'.mpr ⟨a-4,by omega,by omega⟩)
  simp only [row92, Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
  have ht : start92 a < b := by
    rcases hr.1 with h|h
    · omega
    by_contra! hbt
    have H := Nat.mul_le_mul (Nat.mul_le_mul_left a hbt) hbt
    exact h.not_ge (hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H _)))
  exact List.all_eq_true.mp hr.2 b
    (List.mem_range'.mpr ⟨b-(start92 a+1),by omega,by omega⟩)

private theorem thirdCap {a b c : ℕ} (hb : b<a) (hc : 1≤c ∧ c<b)
    (hac : a.Coprime c) : c ≤ cap92 a b := by
  unfold cap92
  split
  next h =>
    subst a
    by_contra! hh
    have he : c=2 := by omega
    rw [he] at hac
    exact (by decide : ¬ (4:ℕ).Coprime 2) hac
  omega

private theorem cellReject {a b c k d : ℕ} (ha : 4≤a)
    (hb : 2 ≤ b ∧ b < a) (hc : 1 ≤ c ∧ c < b)
    (hac : a.Coprime c) (hab : a.Coprime b) (hd : d=1 ∨ d=2)
    (hm : a^21*k ≤ 7573500^2 * (a*b*c)^6)
    (hc' : cell92 a (a^21) (rough92 a) b = true)
    (h : ∀ q : ℕ, q ∣ b^21 → q ∣ a^21*k+d ∨ a^21*k ≡ d [MOD q]) : False := by
  have ha0 : 0 < a := by omega
  have hg : a.gcd b = 1 := hab
  simp only [cell92,hg,bne_self_eq_false,Bool.false_or,Bool.or_eq_true] at hc'
  have hb2 := Nat.pow_le_pow_left hb.1 2
  rcases hc' with u|u
  · have hk : k ≤ rough92 a := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < a^3)).mpr
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < a^18)
      calc
        k*a^3*a^18 = a^21*k := by ring
        _ ≤ _ := hm
        _ ≤ 7573500^2 * (a*a*a)^6 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left a hb.2.le) (by omega)) _)
        _ = _ := by ring
    exact fromValid (by omega) hk hd u (h _ (pow_dvd_pow _ (by decide)))
  · have hk : k ≤ exact92 a b := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < a^21)).mpr
      rw [mul_comm]
      exact hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (thirdCap hb.2 hc hac)) _))
    have hb21 := Nat.pow_le_pow_left hb.1 21
    exact fromValid (by omega) hk hd u (h _ (dvd_refl _))

/-- Soundness of the entire finite test. This implication uses no compiled decision. -/
theorem sound92 (table : grid92 4 38562 = true) : Reject92 := by
  intro a b c z d hz hm ha hb hc hac ha4 hab hd hv
  have hh : a^21 ≤ z+d := by
    rcases hv with ⟨hl,_⟩|⟨hl,_⟩
    · exact (Nat.le_of_dvd hz hl).trans (Nat.le_add_right _ _)
    · exact Nat.le_of_dvd (by omega) hl
  have hf := gridCell table ha4 ha.2 hb.1 hb.2
    ((hh.trans hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc.2.le) 6)))
  rcases hv with ⟨⟨k,hk⟩,h1⟩|⟨⟨k,hk⟩,h1⟩
  · subst z
    apply cellReject ha4 hb hc hac hab hd ((Nat.le_add_right _ _).trans hm) hf
    exact fun q hq => Or.inl (hq.trans h1)
  · apply cellReject (k:=k) ha4 hb hc hac hab hd (hk ▸ hm) hf
    intro q hq
    right
    rw [←hk]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (hq.trans h1)).add_right d

end Stage92
#print axioms Stage92.sound92
