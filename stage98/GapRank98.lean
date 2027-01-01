import GapIndependent98

namespace Stage98

theorem commBase98 {x y a b : ℕ} (hx : 0<x) (hxy : x<y)
    (_ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b) (h : x^a=y^b) :
    ∃ p : ℕ, 1<p ∧ x=p^b ∧ y=p^a := by
  have hd (q : ℕ) : b∣x.factorization q := by
    have hh := congrArg (fun z : ℕ => z.factorization q) h
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hh
    exact hc.symm.dvd_of_dvd_mul_left (by rw [hh]; exact dvd_mul_right _ _)
  let p := ∏ q ∈ x.factorization.support, q^(x.factorization q / b)
  have ex : x=p^b := by
    unfold p
    rw [←Finset.prod_pow]
    refine (Nat.factorization_prod_pow_eq_self hx.ne').symm.trans ?_
    apply Finset.prod_congr rfl
    intro q _
    rw [←pow_mul,Nat.div_mul_cancel (hd q)]
  have ey : y=p^a := by
    apply (Nat.pow_left_inj hb.ne').mp
    rw [←h,ex,←pow_mul,←pow_mul,mul_comm b a]
  have hp : 1<p := by
    by_contra! hle
    interval_cases p
    · simp [Nat.zero_pow hb] at ex
      omega
    simp at ex ey
    omega
  exact ⟨p,hp,ex,ey⟩

/-- Each pair of aligned entries is multiplicatively independent. -/
theorem rankTwo98 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {i : ℕ} (hi : i≤2) {r s : ℕ} (hr : 0<r) (hsp : 0<s) :
    (x+i)^r ≠ (y+i)^s := by
  intro h
  have hg := Nat.gcd_pos_of_pos_left s hr
  have ha := Nat.div_pos (Nat.gcd_le_left s hr) hg
  have hb := Nat.div_pos (Nat.gcd_le_right r hsp) hg
  have he : (x+i)^(r/Nat.gcd r s)=(y+i)^(s/Nat.gcd r s) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left r s),
      Nat.div_mul_cancel (Nat.gcd_dvd_right r s),h]
  obtain ⟨p,hp,ex,ey⟩ := commBase98 (by omega) (by omega) ha hb
    (Nat.coprime_div_gcd_div_gcd hg) he
  exact noBase98 hx hxy hs hi hp hb ex ey

end Stage98
