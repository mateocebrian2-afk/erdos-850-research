import Bounds82
import Cauchy82
import TechoLow67

/-! Archimedean normalization from TechoLow67 for sheared nodes.
The separation test on the original rectangular grid remains independent
of the cost of the shear on the nodes and of its gain in the radius. -/
namespace Stage82
open Cubic850 Real
set_option maxHeartbeats 2400000

variable {q t u c W H K J : ℕ} {w L r R D k F : ℝ}

private theorem grid82 (P : Plan82 c w L W H K r R D k F) :
    0 < K ∧ 0 < gridHeight W K H ∧ (gridHeight W K H : ℝ) ≤ D*K := by
  have hK : 0 < K := by exact_mod_cast (P.hk.trans P.hK)
  have hH : (0:ℝ) < H := by exact_mod_cast P.hh
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one P.hk
  obtain ⟨hl,_,h⟩ := grid_card_bounds P.hh P.hw hK (le_refl W)
  refine ⟨hK, P.hw.trans_le hl, ?_⟩
  have hj : (H:ℝ)*gridHeight W K H < (W:ℝ)*(K+H) := by exact_mod_cast h
  have h1 : (gridHeight W K H : ℝ) ≤ (W:ℝ)/H*K + W := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hH]
    linarith only [hj]
  have h2 : (W:ℝ) ≤ (W:ℝ)/k*K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    exact mul_le_mul_of_nonneg_left P.hK (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right P.hd (Nat.cast_nonneg (α := ℝ) K)
  linarith only [h1,h2,h3]

private theorem separation82 (P : Plan82 c w L W H K r R D k F)
    (hw : 0 < w) (hq : 5 ≤ q) (he : w * log q = c*log 3)
    (hz : (c:ℝ)*log 3 < t*log 2 + u*log q) (hJ : (J:ℝ) ≤ D*K) :
    H ≤ u ∨ J ≤ t := by
  have hw' : 0 < w := by linarith only [hw]
  have hr : 0 < r := by
    have hW : 0 < (W:ℝ) := by exact_mod_cast P.hw
    linarith only [hW,P.hr]
  have hD : 0 ≤ D := le_trans (by have := P.hh; have := P.hk; positivity) P.hd
  have hq' : 0 < log q := log_pos (by exact_mod_cast (show 1 < q by omega))
  have h2 : 0 < log 3 := log_pos (by norm_num)
  have h3 : 0 < log 2 := log_pos (by norm_num)
  by_contra! h
  have ht : (t:ℝ) ≤ D*K := (show (t:ℝ) ≤ J by exact_mod_cast h.2.le).trans hJ
  have hu : (u:ℝ) ≤ H := by exact_mod_cast h.1.le
  have h1 : (u:ℝ)*log q ≤ ((H:ℝ)/w)*(c*log 3) := by
    rw [← he, ← mul_assoc, div_mul_cancel₀ _ hw'.ne']
    exact mul_le_mul_of_nonneg_right hu hq'.le
  have h4 : (t:ℝ)*log 2 ≤ (0.631*D/r)*(c*log 3) := by
    refine (mul_le_mul ht ratioLogLow67.2 h3.le (le_trans (Nat.cast_nonneg _) ht)).trans ?_
    have h5 := mul_le_mul_of_nonneg_left P.hlo
      (show 0 ≤ 0.631*D*log 3 by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith only [h5]
  have h6 := mul_le_mul_of_nonneg_right P.hnodes (show 0 ≤ (c:ℝ)*log 3 by positivity)
  linarith only [hz,h1,h4,h6]

private theorem nodes82 (P : Plan82 c w L W H K r R D k F)
    (hw : 0 < w) (hc : 0 < c) (hL0 : 1 ≤ L) (he : w * log q = c*log 3)
    (hz' : (t:ℝ)*log 2 + u*log q ≤ L*c*log 3) (hJ : (J:ℝ) ≤ D*K)
    (a : ℕ) (ha : (a:ℝ)*log 2 ≤ 0.5*log q) :
    ∀ l m : ℕ, l < H → m < J → ((t*l+u*(m+a*l):ℕ):ℝ) ≤ 4*K*F := by
  intro l m hl hm
  have hw' : 0 < w := by linarith only [hw]
  have hc' : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL0
  have h2 : 0 < log 3 := log_pos (by norm_num)
  have hF : 0 < F := lt_of_lt_of_le zero_lt_one P.hf
  have hl' : (l:ℝ) ≤ H - (1:ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hl
  have hm' : (m:ℝ) ≤ D*K := (show (m:ℝ) ≤ J by exact_mod_cast hm.le).trans hJ
  have h1 : (t:ℝ)*0.630*w + u*c ≤ L*c*w := by
    apply le_of_mul_le_mul_right _ h2
    linarith only [mul_le_mul_of_nonneg_right ratioLogLow67.1
      (show 0 ≤ (t:ℝ)*w by positivity), mul_le_mul_of_nonneg_right hz' hw'.le,
      congrArg (fun x : ℝ => (u:ℝ)*x) he]
  have hL : (l:ℝ)*c*L ≤ 4*0.630*F*K := by
    have hl0 := (Nat.cast_nonneg (α := ℝ) l).trans hl'
    linarith only [mul_le_mul_of_nonneg_right hl' (mul_pos hc' hL').le,
      mul_le_mul_of_nonneg_left P.hhi (mul_nonneg hl0 hL'.le),
      mul_le_mul_of_nonneg_right P.hf₁ (Nat.cast_nonneg (α := ℝ) K)]
  have ha' : (a:ℝ)*0.630*w ≤ 0.5*c := by
    apply le_of_mul_le_mul_right _ h2
    linarith only [mul_le_mul_of_nonneg_right ratioLogLow67.1
      (show 0 ≤ (a:ℝ)*w by positivity), mul_le_mul_of_nonneg_right ha hw'.le, he]
  have hM : ((m:ℝ)+a*l)*w*L ≤ 4*F*K := by
    have hl0 := (Nat.cast_nonneg (α := ℝ) l).trans hl'
    have hshift : (a:ℝ)*l*w*L ≤ ((H:ℝ)-1)*R*L/1.26*K := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ)<1.26)]
      linarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ (l:ℝ)*L by positivity),
        mul_le_mul_of_nonneg_right hl' (mul_pos hc' hL').le,
        mul_le_mul_of_nonneg_left P.hhi (mul_nonneg hl0 hL'.le)]
    linarith only [mul_le_mul_of_nonneg_right hm' (mul_pos hw' hL').le, hshift,
      mul_le_mul_of_nonneg_right P.hf₂ (Nat.cast_nonneg (α := ℝ) K)]
  push_cast
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hc' hw') hL')
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4*F*K by positivity),
    mul_le_mul_of_nonneg_right hL (show 0 ≤ (t:ℝ)*w by positivity),
    mul_le_mul_of_nonneg_right hM (show 0 ≤ (u:ℝ)*c by positivity)]

private theorem logdec82 (P : Plan82 c w L W H K r R D k F) :
    0 ≤ log (2*W*k) ∧ log (2*W*K:ℝ) ≤ log (2*W*k) * ((K:ℝ)/k) := by
  have hw : (2:ℝ) ≤ W := by exact_mod_cast P.hw2
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one P.hk
  have hK : (0:ℝ) < K := hk.trans_le P.hK
  have hf : 1 ≤ log (2*W*k) := by
    have hh : (2:ℝ)^2 ≤ 2*W*k := by
      linarith only [hw, mul_le_mul_of_nonneg_left P.hk (Nat.cast_nonneg (α := ℝ) W)]
    have hl := log_le_log (by positivity) hh
    rw [log_pow] at hl
    norm_num at hl
    linarith only [hl,log_two_gt_d9]
  refine ⟨le_trans zero_le_one hf, ?_⟩
  have hh : 1 ≤ (K:ℝ)/k := (one_le_div hk).mpr P.hK
  have hl : log (2*W*K:ℝ) = log (2*W*k) + log ((K:ℝ)/k) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hl]
  linarith only [log_le_sub_one_of_pos (show 0 < (K:ℝ)/k by positivity),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hf)]

private theorem archRest82 (P : Plan82 c w L W H K r R D k F) :
    (W:ℝ)*K^2/2*(log F+3/2) + ((W:ℝ)*K)*log (2*W*K:ℝ) ≤
      ((W:ℝ)/2*((log F+1.5)/1.098 + 2*log (2*W*k)/(k*1.098))) * K^2 * log 3 := by
  obtain ⟨hl,hh⟩ := logdec82 P
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one P.hk
  have hF := log_nonneg P.hf
  have h2 : 1.098 ≤ log 3 := log3Low67
  calc
    _ ≤ (W:ℝ)*K^2/2*(log F+3/2) + ((W:ℝ)*K)*(log (2*W*k) * ((K:ℝ)/k)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = ((W:ℝ)/2*((log F+1.5)/1.098 + 2*log (2*W*k)/(k*1.098))) * K^2 * 1.098 := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem scaleRoot82 {X Y S T A B Z : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hZ : Z ≤ (K:ℝ)^2 * T)
    (hX : X ≤ (S*A)^2) (hY : Y ≤ (S*B)^2) :
    √Z/12 * (√X+2*√(0.521^2*X+Y)) ≤ ((K:ℝ)*√T)/12 * (S*(A+2*√((0.521*A)^2+B^2))) := by
  have hz : √Z ≤ (K:ℝ)*√T := by
    apply (sqrt_le_left (by positivity)).mpr
    rw [mul_pow, sq_sqrt hT]
    exact hZ
  apply mul_le_mul (div_le_div_of_nonneg_right hz (by norm_num)) _ (by positivity) (by positivity)
  rw [mul_add S, ← mul_assoc S 2, mul_comm S 2, mul_assoc (2:ℝ) S]
  refine add_le_add ((sqrt_le_left (by positivity)).mpr hX)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply (sqrt_le_left (by positivity)).mpr
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith only [hX,hY]

private theorem archRadio82 (P : Plan82 c w L W H K r R D k F)
    (hw : 0 < w) (hq : 5 ≤ q) (hc : 0 < c) (he : w * log q = c*log 3)
    (hJ : (J:ℝ) ≤ D*K) :
    let A := √((H:ℝ)^2-1)*R/w
    let C := 0.631*D
    radio82 W K H J (log q) (log 2) ≤
      √((W:ℝ)*((W:ℝ)^2-1)*H*D)/12 * (A+2*√((0.521*A)^2+C^2)) * K^2 * log 3 := by
  intro A C
  have hw' : 0 < w := by linarith only [hw]
  have hc' : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hK : 0 < (K:ℝ) := lt_of_lt_of_le zero_lt_one (P.hk.trans P.hK)
  have hR : 0 < R := pos_of_mul_pos_left (hc'.trans_le P.hhi) hK.le
  have hD : 0 ≤ D := le_trans (by have := P.hh; have := P.hk; positivity) P.hd
  have hq' : 0 < log q := log_pos (by exact_mod_cast (show 1 < q by omega))
  have h2 : 0 < log 3 := log_pos (by norm_num)
  have h3 : 0 < log 2 := log_pos (by norm_num)
  have hW : (1:ℝ) ≤ W := by exact_mod_cast P.hw
  have hH : (1:ℝ) ≤ H := by exact_mod_cast P.hh
  have hW' : 0 ≤ (W:ℝ)^2-1 := by nlinarith only [hW]
  have hH' : 0 ≤ (H:ℝ)^2-1 := by nlinarith only [hH]
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hZ : (W:ℝ)*((W:ℝ)^2-1)*K*H*J ≤ (K:ℝ)^2*((W:ℝ)*((W:ℝ)^2-1)*H*D) := by
    linarith only [mul_le_mul_of_nonneg_left hJ
      (show 0 ≤ (W:ℝ)*((W:ℝ)^2-1)*K*H by positivity)]
  have hX : ((H:ℝ)^2-1)*(log q)^2 ≤ ((K:ℝ)*log 3*A)^2 := by
    rw [← sq_sqrt hH', ← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    unfold A
    rw [← mul_div_assoc, le_div_iff₀ hw']
    have h := mul_le_mul_of_nonneg_left P.hhi
      (show 0 ≤ √((H:ℝ)^2-1)*log 3 by positivity)
    linarith only [h, congrArg (fun x : ℝ => √((H:ℝ)^2-1)*x) he]
  have hY : ((J:ℝ)^2-1)*(log 2)^2 ≤ ((K:ℝ)*log 3*C)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      (sq_nonneg _)) ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    unfold C
    refine (mul_le_mul hJ ratioLogLow67.2 h3.le (le_trans (Nat.cast_nonneg _) hJ)).trans ?_
    exact le_of_eq (by ring)
  unfold radio82
  rw [show ((H:ℝ)^2-1)*(0.521*log q)^2 = 0.521^2*(((H:ℝ)^2-1)*(log q)^2) by ring]
  refine (scaleRoot82 (by positivity) (by positivity) hA hC hZ hX hY).trans ?_
  exact le_of_eq (by ring)

/-- A plan gives admissible nodes, a nonempty grid and the normalized real bound. -/
theorem techo82 (P : Plan82 c w L W H K r R D k F) (hw : 0 < w)
    (hq : 5 ≤ q) (hc : 0 < c) (hL : 1 ≤ L) (he : w * log q = c*log 3)
    (hz : (c:ℝ)*log 3 < t*log 2 + u*log q)
    (hz' : (t:ℝ)*log 2 + u*log q ≤ L*c*log 3)
    (a : ℕ) (ha : (a:ℝ)*log 2 ≤ 0.5*log q) :
    0 < K ∧ 0 < gridHeight W K H ∧ (H ≤ u ∨ gridHeight W K H ≤ t) ∧
    (∀ l m : ℕ, l < H → m < gridHeight W K H → ((t*l+u*(m+a*l):ℕ):ℝ) ≤ 4*K*F) ∧
    radio82 W K H (gridHeight W K H) (log q) (log 2) +
      (W:ℝ)*K^2/2*(log F+3/2) + ((W:ℝ)*K)*log (2*W*K:ℝ) ≤
      upper82 W H w R D k F * (K:ℝ)^2 * log 3 := by
  obtain ⟨hK,hJ,hj⟩ := grid82 P
  refine ⟨hK,hJ,separation82 P hw hq he hz hj,nodes82 P hw hc hL he hz' hj a ha,?_⟩
  have hrad := archRadio82 P hw hq hc he hj
  have hb := archRest82 P
  unfold upper82
  dsimp only at hrad ⊢
  linarith only [hrad,hb]

end Stage82
#print axioms Stage82.techo82

