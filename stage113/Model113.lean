import Join113

/-! No endpoint allocation, implicit pair, or prime-support equality
is assumed in this arithmetic test. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

structure Test113 (u v d L n Q H z : ℕ) : Prop where
  hd : 0<d
  hl : 0<L
  hH : 0<H
  hz : 0<z
  hcn : d.Coprime n
  ev : v=d*L
  en : n=d+u*H
  eq : Q=L+u*(n+d)*z
  inside : ∀ p : ℕ, p.Prime → (p∣d ∨ p∣n) → p∣z
  outside : ∀ p : ℕ, p.Prime → (p∣L ∨ p∣Q) → p∣H

def lifts113 (u d n Q z a b : ℕ) :=
  d*Q ≡ u [MOD a] ∧ n^2*z ≡ 1 [MOD b]

theorem budget113 {u v d L n Q H z : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H z) :
    n.Coprime Q ∧ d^2*z<n*Q ∧ L*H<n*Q := by
  have hd := t.hd
  have hz := t.hz
  have hl := t.hl
  have hn : d<n := by rw [t.en];exact Nat.lt_add_of_pos_right (Nat.mul_pos hu t.hH)
  have hc : n.Coprime Q := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpQ
    have hh := t.outside p hp (Or.inr hpQ)
    have hpd : p∣d := (Nat.dvd_add_left (dvd_mul_of_dvd_right hh u)).mp (t.en ▸ hpn : p∣d+u*H)
    exact hp.not_dvd_one (by simpa only [t.hcn.gcd_eq_one] using Nat.dvd_gcd hpd hpn)
  have hf : n*z<Q := by
    rw [t.eq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right z
      (show n≤u*(n+d) from le_trans (by omega) (Nat.le_mul_of_pos_left _ hu)))
      (Nat.lt_add_of_pos_left hl)
  have hL : L<Q := by
    rw [t.eq]
    apply Nat.lt_add_of_pos_right
    positivity
  have hh : H<n := by rw [t.en];exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hu) (Nat.lt_add_of_pos_left hd)
  refine ⟨hc,?_,?_⟩
  · have := Nat.mul_le_mul_right z (Nat.pow_le_pow_left hn.le 2)
    rw [sq n,mul_assoc] at this
    exact lt_of_le_of_lt this (Nat.mul_lt_mul_of_pos_left hf (by omega))
  rw [mul_comm n]
  exact Nat.mul_lt_mul_of_lt_of_le hL hh.le (by omega)

theorem exact113 {u v d L n Q H z : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H z) :
    lifts113 u d n Q z n Q ↔ (d^2*z=L*H+1 ∧ n^2*z=Q*H+1) := by
  obtain ⟨hc,h1,h2⟩ := budget113 hu t
  exact join113 t.hd t.hcn t.en t.eq (dvd_refl n) (dvd_refl Q) hc ⟨h1.le,h2⟩ t.hz

theorem partial113 {u v d L n Q H z a b : ℕ} (hu : 0<u)
    (t : Test113 u v d L n Q H z) (ha : a∣n) (hb : b∣Q)
    (hl : lifts113 u d n Q z a b) (hf : ¬lifts113 u d n Q z n Q) :
    a*b<d^2*z ∨ a*b≤L*H := by
  by_contra! h
  have hab := ((budget113 hu t).1.of_dvd_left ha).of_dvd_right hb
  exact hf ((exact113 hu t).mpr ((join113 t.hd t.hcn t.en t.eq ha hb hab h t.hz).mp hl))

end Stage113
