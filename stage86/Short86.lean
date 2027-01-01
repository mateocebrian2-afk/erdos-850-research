import Ratio86
import Ratios86
import Interp86
namespace Stage86
open Stage85 Real
set_option maxHeartbeats 1500000

theorem bases86 {p d M E T h : ℕ} (H : Narrow85 p d M E T)
    (hs : Short86 M E T h) : Nonempty (Bases86 p M E T (1000*h)) := by
  let L := 1000*h
  obtain ⟨α,β,γ,hr,hpos,hb⟩ := hs
  have hp := prime86 H
  have hg := relationGcd85 H hr hpos hb
  obtain ⟨he,ht,hx,hy⟩ := ratios86 H
  have hl : 0 ≤ (L:ℝ) := by positivity
  have h2 : log 2 ≤ 0.7 := by linarith only [log_two_lt_d9]
  have h3 : log 3 ≤ 1.1 := by linarith only [Stage78.logThreeUpper78]
  by_cases ha : α=0
  · rw [if_pos ha] at hg
    subst α
    have hr' : β*T+(0:ℤ)*E=γ*M := by rw [add_comm];exact hr
    have hn : β≠0 := by intro h; simp [h] at hpos
    apply signedBases86 (H:=L) (A:=3) (B:=2) (a:=1.01) (b:=0.7) (c:=1.46) H
      (by decide) hp (by decide) (by omega) hn (le_trans (le_max_right _ _) hb) hr' hg
      (by push_cast;ring) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) he
    · norm_num
      linarith only [mul_le_mul_of_nonneg_right hy hl]
    · norm_num
      linarith only [mul_le_mul_of_nonneg_left h2 hl]
  · rw [if_neg ha] at hg
    apply signedBases86 (H:=L) (A:=2) (B:=3) (a:=2.02) (b:=1.8) (c:=0.00001) H
      (by decide) (by omega) (by decide) hp ha (le_trans (le_max_left _ _) hb) hr hg
      (by push_cast;rfl) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ht
    · have hβ : (β.natAbs:ℝ)≤L := by exact_mod_cast (le_max_right _ _).trans hb
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hx hl,
        mul_le_mul_of_nonneg_left hβ (show 0≤(T:ℝ)*log 2 by positivity)]
    · have hβ : (β.natAbs:ℝ)≤L := by exact_mod_cast (le_max_right _ _).trans hb
      push_cast
      linarith only [mul_le_mul_of_nonneg_left h3 hl,
        mul_le_mul_of_nonneg_left h2 hl, mul_le_mul_of_nonneg_right hβ
          (show 0≤log 2 by positivity)]
end Stage86
#print axioms Stage86.bases86
