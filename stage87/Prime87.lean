import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Finset Nat
namespace Stage87
namespace Cheby

/-! Chebyshev's factorial ratio, estimated directly by Legendre's formula. -/

def U (m : ℕ) := (30*m)! * m !
def V (m : ℕ) := (15*m)! * (10*m)! * (6*m)!

lemma Upos (m : ℕ) : 0 < U m := by
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
lemma Vpos (m : ℕ) : 0 < V m := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

private lemma floorDiv (m d : ℕ) :
    (30*m / d / 2 = 15*m / d) ∧ (30*m / d / 3 = 10*m / d) ∧
    (30*m / d / 5 = 6*m / d) ∧ (30*m / d / 30 = m / d) := by
  simp only [Nat.div_div_eq_div_mul]
  constructor
  · rw [show 30*m = 15*m*2 by omega, Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]
  constructor
  · rw [show 30*m = 10*m*3 by omega, Nat.mul_div_mul_right _ _ (by decide : 0 < 3)]
  constructor
  · rw [show 30*m = 6*m*5 by omega, Nat.mul_div_mul_right _ _ (by decide : 0 < 5)]
  · rw [Nat.mul_comm 30 m, Nat.mul_div_mul_right _ _ (by decide : 0 < 30)]

private lemma floorBound (m d : ℕ) :
    let A := 30*m / d + m/d
    let B := 15*m/d + 10*m/d + 6*m/d
    B ≤ A ∧ A ≤ B + 1 ∧ (5*m < d → d ≤ 30*m → B + 1 ≤ A) := by
  dsimp only
  obtain ⟨h₂,h₃,h₅,h₃₀⟩ := floorDiv m d
  rw [← h₂, ← h₃, ← h₅, ← h₃₀]
  generalize he : 30*m/d = q
  refine ⟨by omega,by omega,?_⟩
  intro hd hd'
  have hq : q < 6 := by
    rw [← he, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have hq' : 1 ≤ q := by rw [← he]; exact Nat.div_pos hd' (by omega)
  omega

private lemma vpSum {p m b : ℕ} [Fact p.Prime] (h : Nat.log p (30*m) < b) :
    padicValNat p (U m) = ∑ i ∈ Ico 1 b, (30*m / p^i + m / p^i) ∧
    padicValNat p (V m) = ∑ i ∈ Ico 1 b, (15*m / p^i + 10*m / p^i + 6*m / p^i) := by
  constructor
  · rw [U, padicValNat.mul (factorial_ne_zero _) (factorial_ne_zero _),
        padicValNat_factorial h, padicValNat_factorial ((Nat.log_mono_right
          (by omega : m ≤ 30*m)).trans_lt h),sum_add_distrib]
  · rw [V, padicValNat.mul (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _))
          (factorial_ne_zero _), padicValNat.mul (factorial_ne_zero _) (factorial_ne_zero _),
        padicValNat_factorial ((Nat.log_mono_right (by omega : 15*m ≤ 30*m)).trans_lt h),
        padicValNat_factorial ((Nat.log_mono_right (by omega : 10*m ≤ 30*m)).trans_lt h),
        padicValNat_factorial ((Nat.log_mono_right (by omega : 6*m ≤ 30*m)).trans_lt h),
        sum_add_distrib, sum_add_distrib]

lemma vpBounds (p m : ℕ) [Fact p.Prime] :
    padicValNat p (V m) ≤ padicValNat p (U m) ∧
    padicValNat p (U m) ≤ padicValNat p (V m) + Nat.log p (30*m) := by
  obtain ⟨hU,hV⟩ := vpSum (Nat.lt_succ_self (Nat.log p (30*m)))
  rw [hU,hV]
  constructor
  · exact sum_le_sum fun i _ => (floorBound m (p^i)).1
  · refine (sum_le_sum (s := Ico 1 (Nat.log p (30*m) + 1))
      (fun i _ => (floorBound m (p^i)).2.1)).trans ?_
    simp [sum_add_distrib, Nat.card_Ico]

lemma vpLarge {p s : ℕ} [Fact p.Prime] (h : Nat.log p (30*s) < 2)
    (h₁ : 5*s < p) (h₂ : p ≤ 30*s) :
    padicValNat p (V s) + 1 ≤ padicValNat p (U s) := by
  obtain ⟨hU,hV⟩ := vpSum h
  rw [hU,hV]
  simpa [show Ico 1 2 = ({1} : Finset ℕ) by decide] using (floorBound s p).2.2 h₁ h₂

def small (m : ℕ) := ∏ p ∈ Icc 1 (Nat.sqrt (30*m)), p ^ Nat.log p (30*m)
def window (n : ℕ) := ∏ p ∈ (Ioc n ((3*n-1)/2)).filter Nat.Prime, p

lemma smallPos (m : ℕ) : 0 < small m := by
  exact prod_pos fun p hp => pow_pos (mem_Icc.mp hp).1 _

lemma windowPos (n : ℕ) : 0 < window n := by
  exact prod_pos fun p hp => (mem_filter.mp hp).2.pos

private lemma smallBound {m : ℕ} (hm : 0 < 30*m) :
    small m ≤ (30*m) ^ Nat.sqrt (30*m) := by
  have he := Finset.prod_le_prod (s := Icc 1 (Nat.sqrt (30*m)))
    (f := fun p => p ^ Nat.log p (30*m)) (g := fun _ => 30*m)
    (fun p _ => Nat.zero_le _) (fun p _ => Nat.pow_log_le_self p hm.ne')
  simpa [small, Nat.card_Icc] using he

lemma mainBound {n m s : ℕ} (hs : 0 < s) (hms : s ≤ m)
    (hn : n ≤ 30*s) (hm : 30*m ≤ (3*n-1)/2) :
    U m * V s ≤ V m * U s * (primorial (5*s) * window n * small m) := by
  have h₀ : 0 < 30*s := by omega
  have h₁ : 0 < 30*m := by omega
  have hp0 := Nat.mul_pos (Nat.mul_pos (primorial_pos (5*s)) (windowPos n)) (smallPos m)
  have hp1 := Nat.mul_pos (Vpos m) (Upos s)
  apply Nat.le_of_dvd (Nat.mul_pos hp1 hp0)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  letI : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_dvd_iff_le (Nat.mul_pos hp1 hp0).ne', padicValNat.mul hp1.ne' hp0.ne',
      padicValNat.mul (Vpos m).ne' (Upos s).ne']
  rw [padicValNat_dvd_iff_le (Nat.mul_pos (Upos m) (Vpos s)).ne',
      padicValNat.mul (Upos m).ne' (Vpos s).ne'] at hpk
  have hm' := (vpBounds p m).2
  have hs' := (vpBounds p s).1
  by_cases hp' : p ≤ Nat.sqrt (30*m)
  · have hd : p ^ Nat.log p (30*m) ∣ primorial (5*s) * window n * small m := by
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun r => r ^ Nat.log r (30*m)) (mem_Icc.mpr ⟨hp.pos,hp'⟩)) _
    rw [padicValNat_dvd_iff_le hp0.ne'] at hd
    omega
  have hlog : Nat.log p (30*m) < 2 := by
    apply Nat.log_lt_of_lt_pow h₁.ne'
    rw [pow_two]
    exact Nat.sqrt_lt.mp (by omega)
  by_cases hpm : 30*m < p
  · have hlog' := Nat.log_lt_of_lt_pow (x := 1) h₁.ne' (by simpa using hpm : 30*m < p ^ 1)
    omega
  by_cases hw : 5*s < p ∧ p ≤ 30*s
  · have hlog' : Nat.log p (30*s) < 2 :=
      (Nat.log_mono_right (by omega : 30*s ≤ 30*m)).trans_lt hlog
    have := vpLarge hlog' hw.1 hw.2
    omega
  have hd : p ∣ primorial (5*s) * window n * small m := by
    apply dvd_mul_of_dvd_left
    by_cases hps : p ≤ 5*s
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id
        (mem_filter.mpr ⟨mem_range.mpr (by omega : p < 5*s+1),hp⟩)) _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(by omega : n < p),(by omega : p ≤ (3*n-1)/2)⟩,hp⟩)) _
  have := one_le_padicValNat_of_dvd hp0.ne' hd
  omega

/-! Bounds with explicit errors for the logarithm of the factorial ratio. -/

private noncomputable def L (k : ℕ) : ℝ := (k : ℝ)*Real.log k - k

lemma logQuot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.log x - Real.log y) ≤ x - y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hy.le
  rwa [mul_sub y (x / y), mul_div_cancel₀ _ hy.ne', mul_one] at h'

private lemma boundsFac (k : ℕ) (hk : 0 < k) :
    L k ≤ Real.log (k ! : ℝ) ∧ Real.log (k ! : ℝ) ≤ L k + Real.log k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [L]
  | succ k h ih =>
    have hk : 0 < (k : ℝ) := by exact_mod_cast h
    have hu : 0 < ((k !) : ℝ) := by exact_mod_cast factorial_pos k
    unfold L at *
    rw [factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity) hu.ne']
    have h₁ := logQuot (show 0 < (k : ℝ)+1 by positivity) hk
    have h₂ := logQuot hk (show 0 < (k : ℝ)+1 by positivity)
    constructor <;> linarith [ih.1, ih.2]

noncomputable def K : ℝ := 30 * Real.log 30 - 15 * Real.log 15 - 10 * Real.log 10 - 6 * Real.log 6

private lemma K_lb : 25 ≤ K := by
  have h₁ : 3 * Real.log 2 ≤ 2 * Real.log 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    exact h
  have h₂ : 2 * Real.log 2 ≤ Real.log 5 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 2) (by norm_num : (2:ℝ)^2 ≤ 5)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15:ℝ) = 3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  rw [K,h30,h15,h10,h6]
  linarith [Real.log_two_gt_d9]

private lemma mainTerm {m : ℕ} (hm : 0 < m) :
    L (30*m) + L m - (L (15*m) + L (10*m) + L (6*m)) = (m:ℝ)*K := by
  unfold L K
  push_cast
  repeat rw [Real.log_mul (by norm_num) (by positivity)]
  ring

lemma boundsRatio {m : ℕ} (hm : 0 < m) :
    (m:ℝ)*K - 3*(Real.log (30*m) + 1) ≤ Real.log (U m) - Real.log (V m) ∧
    Real.log (U m) - Real.log (V m) ≤ (m:ℝ)*K + 2*(Real.log (30*m) + 1) := by
  have hu : Real.log (U m) = Real.log ((30*m)! : ℝ) + Real.log (m ! : ℝ) := by
    rw [U, Nat.cast_mul, Real.log_mul (by exact_mod_cast factorial_ne_zero _)
      (by exact_mod_cast factorial_ne_zero _)]
  have hv : Real.log (V m) = Real.log ((15*m)! : ℝ) + Real.log ((10*m)! : ℝ) +
      Real.log ((6*m)! : ℝ) := by
    rw [V, Nat.cast_mul, Real.log_mul (by exact_mod_cast mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (by exact_mod_cast factorial_ne_zero _), Nat.cast_mul,
      Real.log_mul (by exact_mod_cast factorial_ne_zero _) (by exact_mod_cast factorial_ne_zero _)]
  have hlog (k : ℕ) (hk : 0 < k) (hle : k ≤ 30*m) :
      Real.log k ≤ Real.log (30*m) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hle
  have h30 := boundsFac (30*m) (by omega)
  have h15 := boundsFac (15*m) (by omega)
  have h10 := boundsFac (10*m) (by omega)
  have h6 := boundsFac (6*m) (by omega)
  have h1 := boundsFac m hm
  have hT := mainTerm hm
  have l15 := hlog (15*m) (by omega) (by omega)
  have l10 := hlog (10*m) (by omega) (by omega)
  have l6 := hlog (6*m) (by omega) (by omega)
  have l1 := hlog m hm (by omega)
  push_cast at *
  rw [hu,hv]
  constructor <;> linarith [h30.1,h30.2,h15.1,h15.2,h10.1,h10.2,h6.1,h6.2,h1.1,h1.2]

private lemma errorBound {x : ℕ} (hx : 10^5 ≤ x) :
    5*(Real.log x + 1) + (Nat.sqrt x : ℝ) * Real.log x ≤ (x:ℝ)/20 := by
  let k := Nat.sqrt x
  have hk : 300 ≤ k := by
    by_contra! h
    have := Nat.sqrt_lt.mp h
    omega
  have hl : (300 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (k : ℝ)*(k : ℝ) ≤ x := by exact_mod_cast Nat.sqrt_le x
  have he : (x : ℝ) ≤ ((k : ℝ)+1)^2 := by
    rw [pow_two]
    exact_mod_cast (Nat.lt_succ_sqrt x).le
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hu
  norm_num at hu
  have ha := logQuot (show 0 < (k : ℝ) + 1 by positivity) (show (0:ℝ) < 2 ^ 9 by norm_num)
  rw [Real.log_pow] at ha
  norm_num at ha
  have hb : Real.log x ≤ (k:ℝ)/25 := by linarith [Real.log_two_lt_d9]
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ (k : ℝ) by positivity)
  have hd := mul_le_mul_of_nonneg_left hl (show 0 ≤ (k : ℝ) by positivity)
  change 5*(Real.log x + 1) + (k : ℝ) * Real.log x ≤ (x:ℝ)/20
  linarith

lemma logProd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log ((a*b:ℕ):ℝ) = Real.log a + Real.log b := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma primorialBound (s : ℕ) :
    Real.log (primorial (5*s)) ≤ 7 * (s:ℝ) := by
  have h := Real.log_le_log (show (0:ℝ) < primorial (5*s) by exact_mod_cast primorial_pos _)
    (show (primorial (5*s) : ℝ) ≤ (4:ℝ)^(5*s) by exact_mod_cast primorial_le_4_pow _)
  rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
  push_cast at h
  have h' := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show 0 ≤ (s : ℝ) by positivity)
  linarith

lemma logSmallBound {m : ℕ} (hm : 0 < 30*m) :
    Real.log (small m) ≤ (Nat.sqrt (30*m):ℝ) * Real.log (30*m) := by
  have h := Real.log_le_log (show (0:ℝ) < small m by exact_mod_cast smallPos _)
    (show (small m : ℝ) ≤ (30*(m:ℝ))^Nat.sqrt (30*m) by exact_mod_cast smallBound hm)
  rwa [Real.log_pow] at h

end Cheby
open Cheby

/-- Effective Chebyshev bound for the common prime factors of the cubic approximants.
We round the two factorial arguments towards the interior of the window. -/
theorem log_window_lb {n : ℕ} (hn : 10^5 ≤ n) :
    (n : ℝ) / 10 ≤ Real.log ((∏ p ∈ (Finset.Ioc n ((3*n-1)/2)).filter Nat.Prime, p : ℕ) : ℝ) := by
  let m := (3*n-1)/60
  let s := (n+29)/30
  have hs : 0 < s := by unfold s; omega
  have hm : 0 < m := by unfold m; omega
  have hms : s ≤ m := by unfold s m; omega
  have hl : n ≤ 30*s := by unfold s; omega
  have hu : 30*m ≤ (3*n-1)/2 := by unfold m; omega
  have hx : 10^5 ≤ 30*m := by omega
  have hmain : Real.log ((U m * V s : ℕ) : ℝ) ≤
      Real.log ((V m * U s * (primorial (5*s) * window n * small m) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (Upos m) (Vpos s))
      (by exact_mod_cast mainBound hs hms hl hu)
  have hp := primorial_pos (5*s)
  have hw := windowPos n
  have ha := smallPos m
  rw [logProd (Upos m) (Vpos s), logProd (Nat.mul_pos (Vpos m) (Upos s))
    (Nat.mul_pos (Nat.mul_pos hp hw) ha), logProd (Vpos m) (Upos s),
    logProd (Nat.mul_pos hp hw) ha, logProd hp hw] at hmain
  have hlog : Real.log (30*(s:ℝ)) ≤ Real.log (30*(m:ℝ)) := by
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 30 hms)
  have HE := errorBound hx
  push_cast at HE
  have hK := mul_le_mul_of_nonneg_left K_lb
    (sub_nonneg.mpr (show (s:ℝ) ≤ m by exact_mod_cast hms))
  have hs' : 30*(s:ℝ) ≤ n+29 := by exact_mod_cast (show 30*s ≤ n+29 by unfold s; omega)
  have hm' : 3*(n:ℝ) ≤ 60*m + 60 := by exact_mod_cast (show 3*n ≤ 60*m+60 by unfold m; omega)
  have hn' : (10:ℝ)^5 ≤ n := by exact_mod_cast hn
  change (n:ℝ)/10 ≤ Real.log (window n)
  linarith only [hmain,hlog,HE,hK,hs',hm',hn', (boundsRatio hm).1,
    (boundsRatio hs).2,primorialBound s,logSmallBound (m := m) (by omega)]

#print axioms log_window_lb
end Stage87
