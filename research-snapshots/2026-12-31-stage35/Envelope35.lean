import Core35
import Affine35
namespace Cubic850.N35
open Finset
open Cubic850.Momentos26.Cert11 (chebQ)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Rational score in the analytic certificates. -/
def qScore {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ) (k : Fin 7) (w z : ℚ) : ℚ :=
  ((k.val:ℚ)-3)*w+(s k:ℚ)/100000+
    ∑ d : Fin M,(l k d:ℚ)/100000*chebQ (d.val+1) z

def qEnv {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ) (w z : ℚ) : ℚ :=
    (List.finRange 7).foldr (fun k a => max (qScore s l k w z) a) 0

def rawScore {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (k : Fin 7) (wn wd : ℤ) (v : Vector ℤ M) : ℤ :=
  ((k.val:ℤ)-3)*wn*100000*S+wd*(s k*S+∑ d : Fin M,l k d*v[d.val])

def rawEnv {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (wn wd zn zd : ℤ) : ℤ :=
  let v := approxVec M zn zd
  (List.finRange 7).foldr (fun k a => max (rawScore s l k wn wd v) a) 0

/-- Common error for all seven rows, independent of the ordinates. -/
def err {M : ℕ} (l : Fin 7 → Fin M → ℤ) : ℚ :=
  (∑ k : Fin 7,∑ d : Fin M, |(l k d:ℚ)|)*(3:ℚ)^M/(100000*(S:ℚ))

theorem err_nonneg {M : ℕ} (l : Fin 7 → Fin M → ℤ) : 0 ≤ err l := by
  unfold err
  exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))) (by positivity))
    (mul_nonneg (by norm_num) Spos.le)

theorem score_bound {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (k : Fin 7) (wn wd zn zd : ℤ) (hw : 0 < wd) (hz : 0 < zd)
    (habs : |(zn:ℚ)/(zd:ℚ)|≤1) :
    qScore s l k ((wn:ℚ)/(wd:ℚ)) ((zn:ℚ)/(zd:ℚ)) ≤
      (rawScore s l k wn wd (approxVec M zn zd):ℚ)/(100000*(S:ℚ)*(wd:ℚ))+err l := by
  let v := approxVec M zn zd
  let z : ℚ := (zn:ℚ)/(zd:ℚ)
  have hwq : (0:ℚ)<wd := by exact_mod_cast hw
  have hD : 0 < 100000*(S:ℚ) := mul_pos (by norm_num) Spos
  have hden : 0 < 100000*(S:ℚ)*(wd:ℚ) := mul_pos hD hwq
  have hterm (d : Fin M) : (l k d:ℚ)/100000 * chebQ (d.val+1) z ≤
      (l k d:ℚ)*(v[d.val]:ℚ)/(100000*(S:ℚ)) +
      |(l k d:ℚ)| *(3:ℚ)^M/(100000*(S:ℚ)) := by
    have H := approxVec_error M zn zd hz habs d
    change |(v[d.val]:ℚ)-(S:ℚ)*chebQ (d.val+1) z| ≤ (3:ℚ)^M at H
    have H' := mul_le_mul_of_nonneg_left H (abs_nonneg (l k d:ℚ))
    have HA : (l k d:ℚ)*((S:ℚ)*chebQ (d.val+1) z-(v[d.val]:ℚ)) ≤ |(l k d:ℚ)| *(3:ℚ)^M := by
      calc
        _ ≤ |(l k d:ℚ)*((S:ℚ)*chebQ (d.val+1) z-(v[d.val]:ℚ))| := le_abs_self _
        _ = |(l k d:ℚ)| *|(v[d.val]:ℚ)-(S:ℚ)*chebQ (d.val+1) z| := by rw [abs_mul,abs_sub_comm]
        _ ≤ _ := H'
    have HH := div_le_div_of_nonneg_right HA hD.le
    have HE : (l k d:ℚ)*((S:ℚ)*chebQ (d.val+1) z-(v[d.val]:ℚ))/(100000*(S:ℚ)) =
        (l k d:ℚ)/100000 * chebQ (d.val+1) z -
        (l k d:ℚ)*(v[d.val]:ℚ)/(100000*(S:ℚ)) := by norm_num [S] <;> ring
    rw [HE] at HH
    linarith
  have H := sum_le_sum (s:=(univ : Finset (Fin M))) (fun d _ => hterm d)
  rw [sum_add_distrib,←sum_div,←sum_div,←sum_mul] at H
  have hrow : (∑ d : Fin M, |(l k d:ℚ)|) ≤ ∑ j : Fin 7,∑ d : Fin M, |(l j d:ℚ)| :=
    single_le_sum (f:=fun j : Fin 7 => ∑ d : Fin M, |(l j d:ℚ)|) (fun j _ => sum_nonneg (fun d _ => abs_nonneg _)) (mem_univ k)
  have herr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrow (by positivity : 0≤(3:ℚ)^M)) hD.le
  unfold err
  have hq : (rawScore s l k wn wd v:ℚ)/(100000*(S:ℚ)*(wd:ℚ)) =
    ((k.val:ℚ)-3)*((wn:ℚ)/(wd:ℚ))+(s k:ℚ)/100000+
      (∑ d : Fin M, (l k d:ℚ)*(v[d.val]:ℚ))/(100000*(S:ℚ)) := by
    unfold rawScore
    push_cast
    norm_num [S] <;> field_simp [hwq.ne'] 
    ring
  change qScore s l k ((wn:ℚ)/(wd:ℚ)) z ≤
    (rawScore s l k wn wd v:ℚ)/(100000*(S:ℚ)*(wd:ℚ))+_
  rw [hq]
  unfold qScore
  linarith only [H,herr]

theorem env_bound {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (wn wd zn zd : ℤ) (hw : 0 < wd) (hz : 0 < zd)
    (habs : |(zn:ℚ)/(zd:ℚ)|≤1) :
    qEnv s l ((wn:ℚ)/(wd:ℚ)) ((zn:ℚ)/(zd:ℚ)) ≤
      (rawEnv s l wn wd zn zd:ℚ)/(100000*(S:ℚ)*(wd:ℚ))+err l := by
  have hd : 0 < 100000*(S:ℚ)*(wd:ℚ) := by
    have hwq : (0:ℚ)<wd := by exact_mod_cast hw
    exact mul_pos (mul_pos (by norm_num) Spos) hwq
  let v := approxVec M zn zd
  unfold qEnv rawEnv
  generalize List.finRange 7 = L
  induction L with
  | nil => simpa using err_nonneg l
  | cons k L ih =>
    simp only [List.foldr_cons]
    apply max_le
    · have h := score_bound s l k wn wd zn zd hw hz habs
      refine h.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ hd.le) _)
      exact_mod_cast le_max_left (rawScore s l k wn wd v) (L.foldr (fun k a => max (rawScore s l k wn wd v) a) 0)
    · apply ih.trans
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ hd.le
      exact_mod_cast le_max_right (rawScore s l k wn wd v) (L.foldr (fun k a => max (rawScore s l k wn wd v) a) 0)

end Cubic850.N35
#print axioms Cubic850.N35.env_bound
