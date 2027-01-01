import Approx99
import Mathlib.Tactic.Ring

/-! Optimize the approximation length at the scale 4A/L.
All variables and strict inequalities remain integral. -/
namespace Stage99

theorem optimize99 {A B L W : ℕ} (ha : 0<A) (hl : 0<L) (hmax : L≤2*A)
    (h : ∀ r s e : ℕ, 0<r → r*B≤s*A+e → s*A≤r*B+e → A*L≤2*(r*W+e*A)) :
    L^2<24*W := by
  let N := 4*A/L+1
  have hn : 0<N := Nat.succ_pos _
  have low : 4*A<N*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have high : N*L≤6*A := by
    unfold N
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (4*A) L
    omega
  obtain ⟨r,s,e,hr,hrn,he,hu,hv⟩ := approx99 (B:=B) ha hn
  have herr : 4*e<L := by
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    rw [mul_left_comm N 4]
    exact lt_trans (Nat.mul_lt_mul_of_pos_left he (by decide)) low
  have hsmall := Nat.mul_lt_mul_of_pos_right herr ha
  rw [mul_assoc,mul_comm L A] at hsmall
  have hb := h r s e hr hu hv
  have hw := Nat.mul_le_mul_right W hrn
  have hgap : A*L<4*(N*W) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  calc
    A*L^2 = (A*L)*L := by ring
    _ < 4*(N*W)*L := Nat.mul_lt_mul_of_pos_right hgap hl
    _ = 4*((N*L)*W) := by ring
    _ ≤ 4*((6*A)*W) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ high)
    _ = A*(24*W) := by ring

end Stage99
