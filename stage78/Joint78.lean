import Triangle78

namespace Stage78
open Real Cubic850 Stage70 Stage75
set_option maxHeartbeats 3000000

/-- All the arithmetic and archimedean inputs to a joint interpolation test. -/
structure Window78 (p b d : ℕ) (y z : ℤ) (x v h : ℝ) : Prop where
  hp : p.Prime
  hmin : 970000000000000 < p
  hb : 0 < b
  hd : 6*d ≤ 95*b
  hd0 : 65 ≤ d
  hy : (p:ℤ)^b ∣ y-1
  hz : (p:ℤ)^b ∣ z-1
  he : (p:ℤ)^d ∣ y^3*z^2-1
  h3 : (3:ℤ) ∣ y
  h27 : (27:ℤ) ∣ z
  hy0 : 0 < |(y:ℝ)|
  hz0 : 0 < |(z:ℝ)|
  hx : x = log |(y:ℝ)|
  hv : v = log |(z:ℝ)|
  hh : h = (d:ℝ)*log p/95
  hlo : 10.05*h ≤ x
  hvlo : 6*h ≤ v
  hsum : 3*x+1.96*v ≤ 95.033*h

variable {p b d : ℕ} {y z : ℤ} {x v h : ℝ}

theorem Window78.posH (w : Window78 p b d y z x v h) : 0<h := by
  rw [w.hh]
  have hp := log_pos (show (1:ℝ)<p by exact_mod_cast w.hp.one_lt)
  have hd : 0<d := by have := w.hd0; omega
  positivity

theorem Window78.mon (w : Window78 p b d y z x v h) (C : ℝ) (i j : ℕ)
    (hmon : (i:ℝ)*x+(j:ℝ)*v ≤ C*h) :
    -(exp (C*h)) ≤ (y:ℝ)^i*(z:ℝ)^j ∧ (y:ℝ)^i*(z:ℝ)^j ≤ exp (C*h) := by
  apply abs_le.mp
  rw [abs_mul,abs_pow,abs_pow]
  have hy := w.hy0
  have hz := w.hz0
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,←w.hx,←w.hv]
  exact hmon

/-- A common exact polynomial certificate, with no division in its identity. -/
theorem Window78.divides (w : Window78 p b d y z x v h) (m k : ℕ) (F R Q : ℤ)
    (hid : (y*z)^m*F=(y^3*z^2-1)*R+(y*z-1)^k*Q) :
    (p:ℤ)^(min (k*b) d) ∣ F := by
  have hs : (p:ℤ)^b ∣ y*z-1 := by
    rw [show y*z-1 = (y-1)*z+(z-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left w.hy _) w.hz
  have hsk : (p:ℤ)^(k*b) ∣ (y*z-1)^k := by
    rw [Nat.mul_comm k b,pow_mul]
    exact pow_dvd_pow_of_dvd hs _
  have hpI := Nat.prime_iff_prime_int.mp w.hp
  have hnot : ¬ (p:ℤ) ∣ (y*z)^m := by
    intro H
    have H' := hpI.dvd_of_dvd_pow H
    have hs' := (dvd_pow_self _ w.hb.ne').trans hs
    apply hpI.not_dvd_one
    simpa using dvd_sub H' hs'
  apply hpI.pow_dvd_of_dvd_mul_left _ hnot
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (min_le_right _ _)).trans w.he) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (min_le_left _ _)).trans hsk) _)

/-- The absolute coefficient sum S costs less than (r/n) log p. -/
theorem Window78.exclude (w : Window78 p b d y z x v h) (k : ℕ) (F : ℤ)
    (S n r : ℕ) (C : ℝ) (hS : 0<S) (hn : 0<n)
    (hs : S^n < 970000000000000^r)
    (hk : (C+95*(r:ℝ)/(65*(n:ℝ)))≤6*(k:ℝ)) (hC : C+95*(r:ℝ)/(65*(n:ℝ))≤(95:ℝ))
    (hdiv : (p:ℤ)^(min (k*b) d) ∣ F) (hne : F≠0)
    (hsize : |(F:ℝ)| ≤ S*exp (C*h)) : False := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast w.hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast w.hp.one_lt)
  have hD : (65:ℝ)≤d := by exact_mod_cast w.hd0
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hS0 : 0<(S:ℝ) := by exact_mod_cast hS
  have hls := log_lt_log (by positivity : 0<(S:ℝ)^n)
    (show (S:ℝ)^n<(p:ℝ)^r by exact_mod_cast hs.trans_le (Nat.pow_le_pow_left w.hmin.le _))
  rw [Real.log_pow,Real.log_pow] at hls
  have hM : log S < 95*(r:ℝ)/(65*(n:ℝ))*h := by
    rw [w.hh,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith only [hls,mul_le_mul_of_nonneg_right hD (show 0≤(r:ℝ)*log p by positivity)]
  have he : (C+95*(r:ℝ)/(65*(n:ℝ)))*h ≤ (min (k*b) d:ℕ)*log p := by
    rcases le_total (k*b) d with H|H
    · rw [min_eq_left H,Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_right hk w.posH.le).trans ?_
      rw [w.hh]
      have hbd : 6*(d:ℝ) ≤ 95*b := by exact_mod_cast w.hd
      linarith only [mul_le_mul_of_nonneg_right hbd (show 0≤(k:ℝ)*log p by positivity)]
    · rw [min_eq_right H]
      refine (mul_le_mul_of_nonneg_right hC w.posH.le).trans ?_
      rw [w.hh]
      linarith
  have H := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdiv)
  have H' : (p:ℝ)^(min (k*b) d) ≤ |(F:ℝ)| := by exact_mod_cast H
  have hlog := log_le_log (by positivity) (H'.trans hsize)
  rw [Real.log_pow,Real.log_mul hS0.ne' (by positivity),log_exp] at hlog
  linarith only [he,hM,hlog]
end Stage78
#print axioms Stage78.Window78.exclude
