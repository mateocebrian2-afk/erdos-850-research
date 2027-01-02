import Main115
import Mathlib.FieldTheory.Finite.Basic

/-! A supported correction that is neutral at the initial modulus
and moves one new p-adic digit gives all later digits at once. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

def moveLift116 (B M t p b : ℕ) :=
  ∃ a : ℕ, supported114 B a ∧ a ≡ 1 [MOD M/(t.gcd M)] ∧
     p^b ∣ a-1 ∧ ¬ p^(b+1) ∣ a-1

theorem screenLift116 {B M t p b : ℕ} (hM : 0<M) (hB : B∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (hb : 0<b) (hb2 : p=2 → 2≤b)
    (ha : moveLift116 B M t p b)
    (hs : screen114 B (M*p^b) t) (k : ℕ) :
    screen114 B (M*p^k) t := by
  obtain ⟨a,hsup,ha,hd,he⟩ := ha
  have hm (r : ℕ) : 0<M*p^r := Nat.mul_pos hM (pow_pos hp.pos _)
  have hh (r l : ℕ) (_ : l.Prime) (hl : l∣B) : l∣M*p^r :=
    (hl.trans hB).trans (dvd_mul_right _ _)
  obtain ⟨n,hn,hnt⟩ := (exactScreen114 (hm b) (hh b)).mp hs
  have hu {u : ℕ} (h : supported114 B u) : ¬p∣u :=
    fun h' => hpM ((h.2 _ hp h').trans hB)
  obtain ⟨i,_,hi⟩ := digitProbe113 (S:=1) (w:=0) (d:=t) hp hsup.1 hb hb2 (hu hsup) hd he
    hp.not_dvd_one (hu hn) (by rw [add_zero];exact hnt.of_dvd (dvd_mul_left _ _)) k 0
  rw [one_mul,add_zero] at hi
  apply (exactScreen114 (hm k) (hh k)).mpr
  refine ⟨n*a^i,⟨Nat.mul_pos hn.1 (pow_pos hsup.1 _),?_⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul (hp.coprime_pow_of_not_dvd hpM)).mp ⟨?_,hi⟩⟩
  · intro l hl h
    rcases hl.dvd_mul.mp h with h|h
    · exact hn.2 _ hl h
    exact hsup.2 _ hl (hl.dvd_of_dvd_pow h)
  have hnt' := hnt.of_dvd (dvd_mul_right M (p^b))
  apply (hnt'.mul_right (a^i)).trans
  have h1 := (ha.pow i).mul_left' (t.gcd M)
  rw [one_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),mul_one] at h1
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left t M
  conv => lhs;lhs;rw [hs,mul_comm]
  rw [mul_assoc]
  conv => rhs;rw [hs,mul_comm]
  exact h1.mul_left s

end Stage116
