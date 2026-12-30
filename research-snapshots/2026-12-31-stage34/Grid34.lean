import Bridge34
import Reticula30
namespace Cubic850.N32.Corners34
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
noncomputable def mix (p x y : ℝ) : ℝ := (1-p)*x+p*y
noncomputable def Rmix (i : Fin 16) (p : ℝ) : ℝ := mix p (rval i 0:ℝ) (rval i 1:ℝ)
noncomputable def Tmix (i : Fin 16) (v : ℝ) : ℝ := mix v (tval i 0:ℝ) (tval i 1:ℝ)
noncomputable def corners (p v : ℝ) (f : Fin 2 → Fin 2 → ℝ) : ℝ :=
  mix p (mix v (f 0 0) (f 0 1)) (mix v (f 1 0) (f 1 1))

theorem mix_mono {p a b c d : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (h1 : a ≤ c) (h2 : b ≤ d) :
    mix p a b ≤ mix p c d := by
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left h2 hp.1)
theorem corners_mono {p v : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    {f g : Fin 2 → Fin 2 → ℝ} (h : ∀ r t,f r t ≤ g r t) :
    corners p v f ≤ corners p v g :=
  mix_mono hp (mix_mono hv (h 0 0) (h 0 1)) (mix_mono hv (h 1 0) (h 1 1))
theorem low_eq (i : Fin 16) : tval i 0=low i := by rfl
theorem high_eq (i : Fin 16) : tval i 1=high i := by rfl
theorem Tmix_eq (i : Fin 16) (v : ℝ) : Tmix i v=mix v (low i:ℝ) (high i:ℝ) := by rfl
theorem Rmix_eq (i : Fin 16) (p : ℝ) : Rmix i p=mix p 11.69 (rhigh i:ℝ) := by unfold Rmix rval;norm_num

theorem pointT (i : Fin 16) (H : Params i) (k : Fin 7) (j : Fin 4) {y R v : ℝ}
    (hy : y ∈ Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2)) (hv : v ∈ Icc (0:ℝ) 1) :
    scoreR i k j y R (Tmix i v) ≤ mix v (envR i j R (low i) y) (envR i j R (high i) y)+(errT i:ℝ) := by
  let a := (low i:ℝ)
  let b := (high i:ℝ)
  have hab : a < b := (bounds i).2.1
  have hp : 0 ≤ 1-v := sub_nonneg.mpr hv.2
  have HH := semiChord (scoreT_convex i H k j y R hy) (show 0≤(curvatureT i:ℝ) by positivity)
    (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩) (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩) hp hv.1 (show 1-v+v=1 by ring)
  have H₀ := (envList_bound (List.finRange 7) (fun k y => scoreR i k j y R a) y).2 k (by simp)
  have H₁ := (envList_bound (List.finRange 7) (fun k y => scoreR i k j y R b) y).2 k (by simp)
  have HE := mix_mono hv H₀ H₁
  rw [Tmix_eq]
  unfold mix at HE ⊢
  unfold errT
  push_cast
  change _ ≤ (1-v)*envR i j R a y+v*envR i j R b y+(curvatureT i:ℝ)*(b-a)^2/8
  change _ ≤ (1-v)*scoreR i k j y R a+v*scoreR i k j y R b+(curvatureT i:ℝ)*(b-a)^2/8 at HH
  change (1-v)*scoreR i k j y R a+v*scoreR i k j y R b ≤ (1-v)*envR i j R a y+v*envR i j R b y at HE
  change scoreR i k j y R ((1-v)*a+v*b) ≤ _
  linarith only [HH,HE]

theorem score_affine (i : Fin 16) (k : Fin 7) (j : Fin 4) (y T p : ℝ) :
    scoreR i k j y (Rmix i p) T =
      mix p (scoreR i k j y (rval i 0) T) (scoreR i k j y (rval i 1) T) := by
  unfold scoreR Ar Rmix mix
  ring

theorem pointCorners (i : Fin 16) (H : Params i) (k : Fin 7) (j : Fin 4) {y p v : ℝ}
    (hy : y ∈ Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2)) (hp : p ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    scoreR i k j y (Rmix i p) (Tmix i v) ≤
      corners p v (fun r t => envR i j (rval i r) (tval i t) y)+(errT i:ℝ) := by
  rw [score_affine]
  have H₀ := pointT i H k j (R:=(rval i 0:ℝ)) hy hv
  have H₁ := pointT i H k j (R:=(rval i 1:ℝ)) hy hv
  refine (mix_mono hp H₀ H₁).trans ?_
  unfold corners mix
  simp only [low_eq,high_eq]
  apply le_of_eq
  ring

theorem envConvex (i : Fin 16) (H : Params i) (j : Fin 4) (R T : ℝ)
    (hT : T ∈ Icc (low i:ℝ) (high i:ℝ)) :
    ConvexOn ℝ (Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2))
      (fun y => envR i j R T y+(curvatureY i:ℝ)*y^2/2) := by
  apply envList_convex _ _ (by positivity)
  intro k hk
  exact scoreY_convex i H k j R T hT

theorem sumGrid {n : ℕ} (hn : 334 ≤ n) (i : Fin 16) (H : Params i)
    (hcap : 1/(100*n:ℝ) ≤ (cap i:ℝ))
    (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j)) (hi : Function.Injective (fun j => ((l j).val,m j)))
    (R T : ℚ) (hT : (T:ℝ) ∈ Icc (low i:ℝ) (high i:ℝ)) :
    (∑ j,envR i (l j) R T (((m j:ℝ)-(heights n (l j)-1)/2)/(100*n:ℝ)))/(100*n:ℝ) ≤
    ∑ j : Fin 4,((trap i j R T:ℝ)+(errY i j:ℝ)) := by
  let K : ℝ := 100*n
  have hK : 33400 ≤ K := by
    have HN : 334≤(n:ℝ) := by exact_mod_cast hn
    dsimp [K]
    linarith
  have hK0 : 0 < K := by linarith
  have HH := N30.variableTrap (heights n) l m hm hi (fun j => envR i j R T) (fun j => envelope_cont i j R T)
    (fun j => envelope_nonneg i j R T) K hK0
    (fun j => (dq j:ℝ)) (fun _ => (curvatureY i:ℝ)) (heightBound hn)
    (fun _ => by positivity) (fun j => envConvex i H j R T hT) (meshes i) H.2.2.2.2.1
  apply HH.trans
  apply sum_le_sum
  intro j hj
  rw [trap_cast]
  unfold errY
  push_cast
  have hd : 0 ≤ (dq j:ℝ) := by fin_cases j <;> norm_num [dq]
  have hcap' : 1/K ≤ (cap i:ℝ) := hcap
  have hcap0 : 0 ≤ (cap i:ℝ) := (by positivity : 0 ≤ 1/K).trans hcap'
  have hb : (dq j:ℝ)*(curvatureY i:ℝ)/(8*K^2) ≤ (dq j:ℝ)*(curvatureY i:ℝ)*(cap i:ℝ)^2/8 := by
    have H2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1/K) hcap' 2
    have H3 := mul_le_mul_of_nonneg_left H2 (show 0≤(dq j:ℝ)*(curvatureY i:ℝ)/8 by positivity)
    rw [div_pow,one_pow] at H3
    convert H3 using 1 <;> ring
  rw [←add_assoc]
  gcongr

end Cubic850.N32.Corners34
