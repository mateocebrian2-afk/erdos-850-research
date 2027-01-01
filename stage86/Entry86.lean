import Gap85

namespace Stage86
open Finset Real Stage85
set_option maxHeartbeats 1500000

variable {p d M E T h K I V W J : ℕ}

private theorem lowerExp86 : 80000000000000000000 ≤ exp 45.97 := by
  have he : 2.718 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h45 : 2.718^45 ≤ exp 45 := by
    have hu := pow_le_pow_left₀ (by norm_num) he 45
    rw [← Real.exp_nat_mul] at hu
    norm_num at hu ⊢
    exact hu
  have h97 : 2.4 ≤ exp 0.97 := by
    have hu := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.97) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hu ⊢
    linarith only [hu]
  rw [show (45.97:ℝ)=45+0.97 by norm_num,exp_add]
  apply le_trans _ (mul_le_mul h45 h97 (by norm_num) (exp_pos _).le)
  norm_num

/-- The scale of both the Taylor cutoff and the perturbation. -/
theorem sixth86 (H : Narrow85 p d M E T) (hh : h=⌈log d⌉₊) :
    200000001*(h:ℝ)^6 < 0.03*d := by
  let x := (log d-45.97)/6
  have hd : 0<(d:ℝ) := by exact_mod_cast H.hd
  have hl := H.lower
  have hceil : (h:ℝ) < log d+1 := by rw [hh]; exact Nat.ceil_lt_add_one (by linarith)
  have hc : (h:ℝ) ≤ 47*exp x := by
    have hm := Real.add_one_le_exp x
    unfold x at *
    linarith only [hm,hceil,hl]
  have he : exp 45.97 * (exp x)^6 = d := by
    rw [←Real.exp_nat_mul,←exp_add,show 45.97+(↑(6:ℕ):ℝ)*x=log d by unfold x;push_cast;ring,
      exp_log hd]
  calc
    _ ≤ 200000001*(47*exp x)^6 := by gcongr
    _ = (200000001*47^6)*(exp x)^6 := by ring
    _ < (0.03*exp 45.97)*(exp x)^6 :=
      mul_lt_mul_of_pos_right (by linarith only [lowerExp86]) (by positivity)
    _ = 0.03*d := by rw [mul_assoc,he]


theorem cutoff86 (H : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (hk : K=⌈200000000*(h:ℝ)^5*log p⌉₊)
    (hv : V=100000*h^2) (hw : W=4*h^2) (hj : J=h*K) :
    (J:ℝ) < 0.03*d*log p ∧ 2*W^2*V<M := by
  have hs := sixth86 H hh
  have hP := H.hpL
  have hl := H.lower
  have h0 : 1 ≤ (h:ℝ) := by
    have hc : log d ≤ (h:ℝ) := by rw [hh]; exact Nat.le_ceil _
    linarith only [hc,hl]
  have hP0 : 0 < log p := by linarith only [hP]
  have hK : (K:ℝ) ≤ 200000001*h^5*log p := by
    have hc : (K:ℝ) < 200000000*h^5*log p+1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h5 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=5) h0) hP0.le
    linarith only [hP,hc,h5]
  constructor
  · rw [hj,Nat.cast_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _))
      (by linarith only [mul_lt_mul_of_pos_right hs hP0])
  · rw [hw,hv]
    have hu : 2*(4*(h:ℝ)^2)^2*(100000*h^2)<M := by
      linarith only [hs,H.mlo,show 0≤(h:ℝ)^6 by positivity]
    exact_mod_cast hu

/-- A positive exponential generating-function bound avoids
    Stirling estimates, even for an index beyond the node. -/
private theorem singleChoose86 (n k : ℕ) {x : ℝ} (hx : 0<x) :
    x^k * n.choose k ≤ exp (n*x) := by
  by_cases hk : k≤n
  · apply le_trans _ (show (x+1)^n ≤ exp (n*x) by
      rw [exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _)
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (f:=fun i => x^i * (n.choose i : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (by omega))
  · simp [Nat.choose_eq_zero_of_lt (by omega : n<k), (exp_pos _).le]

theorem pairChoose86 {X Y i j : ℕ} (hd : 2≤d) (hxy : 4*(X+Y) < d*K)
    (hij : i+j≤K) :
    ((X.choose i:ℝ)*(Y.choose j:ℝ)) ≤ (d:ℝ)^K := by
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  let z := 2/(d:ℝ)
  have hz : 0<z := by unfold z; positivity
  have hz' : z≤1 := (div_le_one (by linarith : 0<(d:ℝ))).mpr hd'
  have hu : (X:ℝ)*z+(Y:ℝ)*z ≤ K*log 2 := by
    have ht : 4*((X:ℝ)+Y)<d*K := by exact_mod_cast hxy
    have hd0 : 0<(d:ℝ) := by linarith
    have hs : ((X:ℝ)+Y)*z ≤ K/2 := by
      unfold z
      field_simp
      linarith only [ht]
    linarith only [hs,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) K),
      Nat.cast_nonneg (α:=ℝ) K]
  apply le_of_mul_le_mul_left _ (pow_pos hz K)
  calc
    _ ≤ z^(i+j) * ((X.choose i:ℝ)*(Y.choose j:ℝ)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz.le hz' hij) (by positivity)
    _ = z^i * (X.choose i:ℝ) * (z^j * (Y.choose j:ℝ)) := by rw [pow_add];ring
    _ ≤ exp (X*z)*exp (Y*z) :=
      mul_le_mul (singleChoose86 _ _ hz) (singleChoose86 _ _ hz) (by positivity) (exp_pos _).le
    _ ≤ exp (K*log 2) := by rw [←exp_add];exact exp_le_exp.mpr hu
    _ = z^K * (d:ℝ)^K := by
      rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),← mul_pow]
      unfold z
      rw [div_mul_cancel₀ _ (by linarith : (d:ℝ)≠0)]


private theorem xCap86 {p : ℕ}
    (hk : K=⌈200000000*(h:ℝ)^5*log p⌉₊)
    (hv : V=100000*h^2) (hw : W=4*h^2) (hj : J=h*K)
    (hi : 300000*h*I ≤ 1001*K) :
    (W:ℝ)*(3.6*I+2*W*V*log p) ≤ 0.07*J := by
  have hn : 300000*(h:ℝ)*I ≤ 1001*K := by exact_mod_cast hi
  have hl : 200000000*(h:ℝ)^5*log p ≤ K := by rw [hk]; exact Nat.le_ceil _
  rw [hw,hv,hj]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) h),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h),
    show (0:ℝ)≤h*(K:ℝ) by positivity]

private theorem xNode86 (H : Narrow85 p d M E T) {r s v : ℕ}
    (hr : r<2*I) (hs : s<2*I) (hv : v<2*W*V) :
    ((M*r+E*v:ℕ):ℝ)*log 2+((M*s+T*v:ℕ):ℝ)*log 3 ≤
      M*(3.6*I+2*W*V*log p) := by
  have hr' : (r:ℝ)<2*I := by exact_mod_cast hr
  have hs' : (s:ℝ)<2*I := by exact_mod_cast hs
  have hv' : (v:ℝ)<2*W*V := by exact_mod_cast hv
  have hP : 0<log p := by linarith only [H.hpL]
  have hsmall : (r:ℝ)*log 2+s*log 3 ≤ 3.6*I := by
    have hu := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r)
    have hw := mul_le_mul_of_nonneg_left Stage78.logThreeUpper78.le (Nat.cast_nonneg (α:=ℝ) s)
    linarith only [hr',hs',hu,hw,Nat.cast_nonneg (α:=ℝ) I]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) M),
    mul_le_mul_of_nonneg_right hv'.le (show 0≤(M:ℝ)*log p by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) H.pos.le]

private theorem split86 (H : Narrow85 p d M E T) (r s v l : ℕ) :
    let X := M*r+E*v
    let Y := M*s+T*v
    let x := (l:ℝ)*(X*log 2+Y*log 3)/M
    let δ := (l:ℝ)*v*(M*log p-E*log 2-T*log 3)/M
    ((2:ℝ)^r*3^s*(p:ℝ)^v)^l=exp (x+δ) := by
  intro X Y x δ
  have hp := H.hp.pos
  have hm := H.hm
  have hpos : 0<((2:ℝ)^r*3^s*(p:ℝ)^v)^l := by positivity
  rw [←Real.log_injOn_pos.eq_iff (show _ ∈ Set.Ioi (0:ℝ) from hpos)
    (show _ ∈ Set.Ioi (0:ℝ) from exp_pos (x+δ)),log_exp,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  unfold x δ X Y
  push_cast
  field_simp
  ring


/-- Exact factorization and all three entry estimates for the plane. -/
theorem entry86 (H : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (hk : K=⌈200000000*(h:ℝ)^5*log p⌉₊) (hv : V=100000*h^2)
    (hw : W=4*h^2) (hj : J=h*K) (hi : 300000*h*I ≤ 1001*K)
    {r s v i j l : ℕ} (hr : r<2*I) (hs : s<2*I) (hv' : v<2*W*V)
    (hl : l<W) (hij : i+j<K) (hxy : 4*(M*r+E*v+(M*s+T*v))<d*K) :
    let X := M*r+E*v
    let Y := M*s+T*v
    let x := (l:ℝ)*(X*log 2+Y*log 3)/M
    let δ := (l:ℝ)*v*(M*log p-E*log 2-T*log 3)/M
    ((2:ℝ)^r*3^s*(p:ℝ)^v)^l=exp (x+δ) ∧
    |(X.choose i:ℝ)*(Y.choose j:ℝ)| ≤ exp J ∧
    (0≤x ∧ x≤0.07*J) ∧ |δ|≤exp (-3*J) := by
  intro X Y x δ
  obtain ⟨hcut,hpert⟩ := cutoff86 H hh hk hv hw hj
  have hm : 0<(M:ℝ) := by exact_mod_cast H.hm
  have hd : 0<(d:ℝ) := by exact_mod_cast H.hd
  have hp : 0<log p := by linarith only [H.hpL]
  refine ⟨split86 H r s v l,?_,⟨?_,?_⟩,?_⟩
  · have hd2 : 2≤d := by
      have := H.lower
      have hd' := Real.log_le_self hd.le
      exact_mod_cast (show (2:ℝ) ≤ d by linarith)
    rw [abs_of_nonneg (by positivity)]
    apply (pairChoose86 hd2 hxy hij.le).trans
    rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow,hj,Nat.cast_mul,mul_comm (h:ℝ)]
    exact mul_le_mul_of_nonneg_left (by rw [hh];exact Nat.le_ceil _) (Nat.cast_nonneg _)
  · unfold x
    positivity
  · apply le_trans _ (xCap86 hk hv hw hj hi)
    have hnode := xNode86 H hr hs hv'
    unfold x X Y
    rw [div_le_iff₀ hm]
    calc
      _ ≤ (W:ℝ)*(M*(3.6*I+2*W*V*log p)) :=
        mul_le_mul (by exact_mod_cast hl.le) hnode (by positivity) (by positivity)
      _ = _ := by ring
  · have hsmall : (l:ℝ)*v ≤ M := by
      exact_mod_cast (show l*v≤M by
        apply (Nat.mul_le_mul hl.le hv'.le).trans
        rw [show W*(2*W*V)=2*W^2*V by ring]
        exact hpert.le)
    have hg := H.pos
    unfold δ
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hm]
    have hu := H.gap.le.trans (exp_le_exp.mpr (show -0.3*(d:ℝ)*log p ≤ -3*J by
      linarith only [hcut,Nat.cast_nonneg (α:=ℝ) J]))
    rw [mul_comm (exp _)]
    exact mul_le_mul hsmall hu hg.le hm.le

end Stage86
#print axioms Stage86.sixth86
#print axioms Stage86.cutoff86
#print axioms Stage86.pairChoose86
#print axioms Stage86.entry86
