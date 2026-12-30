import SlabBridge32
namespace Cubic850.N32.Slabs
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000

theorem slabPoint (i : Fin 26) (H : Params i) (k : Fin 7) (j : Fin 4) {y T : ℝ}
    (hy : y ∈ Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2))
    (hT : T ∈ Icc (low i:ℝ) (high i:ℝ)) :
    scoreR i k j y T ≤ envR i j y+(errT i:ℝ) := by
  let a := (low i:ℝ)
  let b := (high i:ℝ)
  have hab : a < b := (bounds i).2.1
  let p := (b-T)/(b-a)
  let q := (T-a)/(b-a)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hT.2) (sub_nonneg.mpr hab.le)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hT.1) (sub_nonneg.mpr hab.le)
  have hs : p+q=1 := by dsimp [p,q];field_simp [sub_ne_zero.mpr hab.ne'] <;> ring
  have E : p*a+q*b=T := by dsimp [p,q];field_simp [sub_ne_zero.mpr hab.ne'] <;> ring
  have HH := semiChord (scoreT_convex i H k j y hy) (show 0≤(curvatureT i:ℝ) by positivity)
    (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩) (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩) hp hq hs
  rw [E] at HH
  have hU := (envList_bound (List.finRange 7)
    (fun k y => max (scoreR i k j y a) (scoreR i k j y b)) y).2 k (by simp)
  have H₁ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hU) hp
  have H₂ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hU) hq
  have H₃ := congrArg (fun z : ℝ => z*envR i j y) hs
  unfold errT
  push_cast
  change _ ≤ envR i j y + (curvatureT i:ℝ)*(b-a)^2/8
  change _ ≤ p*scoreR i k j y a+q*scoreR i k j y b+(curvatureT i:ℝ)*(b-a)^2/8 at HH
  change p*scoreR i k j y a ≤ p*envR i j y at H₁
  change q*scoreR i k j y b ≤ q*envR i j y at H₂
  dsimp at H₃
  linarith only [HH,H₁,H₂,H₃]

theorem envConvex (i : Fin 26) (H : Params i) (j : Fin 4) :
    ConvexOn ℝ (Icc (-(dq j:ℝ)/2) ((dq j:ℝ)/2))
      (fun y => envR i j y+(curvatureY i:ℝ)*y^2/2) := by
  apply envList_convex _ _ (by positivity)
  intro k hk
  have h := (bounds i).2.1.le
  exact semiMax (scoreY_convex i H k j _ ⟨le_rfl,h⟩)
    (scoreY_convex i H k j _ ⟨h,le_rfl⟩)

theorem sumGrid {n : ℕ} (hn : 334 ≤ n) (i : Fin 26) (H : Params i)
    (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
    (hm : ∀ j,m j < heights n (l j)) (hi : Function.Injective (fun j => ((l j).val,m j))) :
    (∑ j,envR i (l j) (((m j:ℝ)-(heights n (l j)-1)/2)/(100*n:ℝ)))/(100*n:ℝ) ≤
    ∑ j : Fin 4,((trap i j:ℝ)+(errY i j:ℝ)) := by
  let K : ℝ := 100*n
  have hK : 33400 ≤ K := by
    have HN : 334≤(n:ℝ) := by exact_mod_cast hn
    dsimp [K]
    linarith
  have hK0 : 0 < K := by linarith
  have HH := N30.variableTrap (heights n) l m hm hi (envR i) (envelope_cont i) (envelope_nonneg i) K hK0
    (fun j => (dq j:ℝ)) (fun _ => (curvatureY i:ℝ)) (heightBound hn)
    (fun _ => by positivity) (envConvex i H) 512 (by decide)
  apply HH.trans
  apply sum_le_sum
  intro j hj
  norm_num only [Nat.cast_ofNat]
  rw [trap_cast]
  unfold errY
  push_cast
  have hd : 0 ≤ (dq j:ℝ) := by fin_cases j <;> norm_num [dq]
  have hb : (dq j:ℝ)*(curvatureY i:ℝ)/(8*K^2) ≤ (dq j:ℝ)*(curvatureY i:ℝ)/(8*(33400:ℝ)^2) := by
    gcongr
  rw [←add_assoc]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_div_assoc]
  gcongr
  rw [sum_div]

end Cubic850.N32.Slabs
