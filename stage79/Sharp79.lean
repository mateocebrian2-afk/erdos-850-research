import Growth78

namespace Stage79
open Real
set_option maxHeartbeats 2400000

/- Since 2K ≤ d, the contribution (u-r)m log 2 is absorbed by
   (u-r)m log K when we pass to the upper bound log d ≤ P.
   The remaining power of 2 is at most r(m+1). -/
private theorem sharpQuadratics79 {U R : ℝ} (hu : 11≤U)
    (h₁ : 0.58*U-1≤R) (h₂ : R≤0.58*U+1) :
    U*(U+1)+R^2 ≤ 3*U*R ∧
    0.694/207*(R*(U+1)+R^2) + 1/6*(U-R)*(U+1) +
        (R-1)*R + U*(U+1)*100/587 < U*R := by
  have hu0 : 0≤U := by linarith
  have hsq : (R-0.58*U)^2≤1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have he := mul_le_mul_of_nonneg_right h₁ hu0
  constructor
  · linarith only [hu,he,hsq,mul_le_mul_of_nonneg_right hu hu0]
  · linarith only [hu,h₁,he,hsq,sq_nonneg U,mul_le_mul_of_nonneg_right h₂ hu0]

private theorem sharpBudget79 {U B D M R K : ℝ} (hu : 11≤U) (hb : 6≤B) (hd : U*B≤D)
    (hm : 0≤M) (hr : 2≤R) (hru : R<U) (h₁ : 0.58*U-1≤R) (h₂ : R≤0.58*U+1)
    (hMR : B*R*M ≤ D+B) (hk : K=U*M+R-1) :
    6*K ≤ 3*D ∧
    ((0.694/207*(R*M+R)+1/6*(U-R)*M)*B*U + (R-1)*D + M*B*U^2*100/587)
      < U*D := by
  have hu0 : 0<U := by linarith
  have hb0 : 0<B := by linarith
  have hr0 : 0<R := by linarith
  have hd0 : 0<D := lt_of_lt_of_le (by positivity) hd
  have hk0 : 0<K := by linarith only [hk, hr, mul_nonneg hu0.le hm]
  have hMR' : B*R*M*U ≤ D*(U+1) := by
    linarith only [hd,mul_le_mul_of_nonneg_right hMR hu0.le]
  have h1 : (U*M+R)*B*U*R ≤ (U*(U+1)+R^2)*D := by
    linarith only [mul_le_mul_of_nonneg_right hMR' hu0.le,
      mul_le_mul_of_nonneg_right hd (sq_nonneg R)]
  have h2 : (U-R)*M*B*U*R ≤ (U-R)*(U+1)*D := by
    linarith only [mul_le_mul_of_nonneg_right hMR' (sub_nonneg.mpr hru.le)]
  have h3 : (R*M+R)*B*U*R ≤ (R*(U+1)+R^2)*D := by
    linarith only [mul_le_mul_of_nonneg_right hMR' hr0.le,
      mul_le_mul_of_nonneg_right hd (sq_nonneg R)]
  obtain ⟨hl,hh⟩ := sharpQuadratics79 hu h₁ h₂
  constructor
  · apply le_of_mul_le_mul_right _ (show 0<U*R by positivity)
    have h6 : 6*K ≤ (U*M+R)*B := by
      linarith only [mul_le_mul_of_nonneg_left hb hk0.le,hb,congrArg (fun a : ℝ => a*B) hk]
    linarith only [mul_le_mul_of_nonneg_right h6 (show 0≤U*R by positivity),
      h1, mul_le_mul_of_nonneg_right hl hd0.le]
  · apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [h3,h2,mul_le_mul_of_nonneg_right hMR' hu0.le,
      mul_lt_mul_of_pos_right hh hd0]

private theorem sharpScalar79 {U B D M R K X Y P : ℝ} (hu : 11≤U) (hb : 6≤B) (hd : U*B≤D)
    (hm : 0≤M) (hr : 2≤R) (hru : R<U) (h₁ : 0.58*U-1≤R) (h₂ : R≤0.58*U+1)
    (hMR : B*R*M ≤ D+B) (hk : K=U*M+R-1)
    (hp : 34.5 ≤ P) (hx : U*X ≤ D*P) (hy : 5.87*Y ≤ B*U*P)
    (hdp : log D ≤ P) :
    K < D ∧ K*log 2 + (U-R)*M*log K + (R-1)*X + M*Y < D*P := by
  obtain ⟨hl,hh⟩ := sharpBudget79 hu hb hd hm hr hru h₁ h₂ hMR hk
  have hu0 : 0<U := by linarith
  have hb0 : 0<B := by linarith
  have hp0 : 0<P := by linarith
  have hr0 : 0<R := by linarith
  have hd0 : 0<D := lt_of_lt_of_le (by positivity) hd
  have hk0 : 0<K := by linarith only [hk, hr, mul_nonneg hu0.le hm]
  have hK : log 2 + log K ≤ P := by
    rw [←Real.log_mul (by norm_num) hk0.ne']
    exact le_trans (log_le_log (by positivity) (show 2*K≤D by linarith only [hl])) hdp
  have hBP : 207 ≤ B*P := by
    linarith only [mul_le_mul hb hp (by norm_num) hb0.le]
  have h2 : (R*M+R-1)*log 2 ≤ 0.694/207*(R*M+R)*B*P := by
    have hrm : 0≤R*M+R-1 := by linarith only [hr,mul_nonneg hr0.le hm]
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le hrm,hrm,
      mul_le_mul_of_nonneg_right hBP (show 0≤R*M+R by positivity)]
  have h3 : (U-R)*M*(log 2 + log K) ≤ 1/6*(U-R)*M*B*P := by
    have hh' : 0≤U-R := sub_nonneg.mpr hru.le
    linarith only [mul_le_mul_of_nonneg_left hK (show 0≤(U-R)*M by positivity),
      mul_le_mul_of_nonneg_right hb (show 0≤(U-R)*M*P by positivity)]
  refine ⟨by linarith only [hl,hd0],?_⟩
  apply lt_of_mul_lt_mul_right _ hu0.le
  linarith only [congrArg (fun z : ℝ => z*log 2*U) hk,
    mul_le_mul_of_nonneg_right h2 hu0.le,mul_le_mul_of_nonneg_right h3 hu0.le,
    mul_le_mul_of_nonneg_right hx (show 0≤R-1 by linarith only [hr]),
    mul_le_mul_of_nonneg_right hy (show 0≤M*U by positivity),mul_lt_mul_of_pos_right hh hp0]

/-- The selected rectangle has enough nodes and its full sum bound is
    strictly smaller than p^d on the proposed upper-height region. Here
    X and Y stand for the two logarithmic heights, and P for log p. -/
theorem sharp79 (u b d : ℕ) (X Y P : ℝ) (hu : 11≤u) (hb : 6≤b)
    (hd : (u+2)*b < d) (hp : 34.5 ≤ P) (hx : (u:ℝ)*X ≤ d*P)
    (hy : 5.87*Y ≤ b*(u:ℝ)*P) (hdp : Real.log d ≤ P) :
    let r := 2*((29*u+50)/100)
    let m := ((d+b-1)/b)/r
    let K := u*m+r-1
    2≤r ∧ r<u ∧ d ≤ (r*(m+1)-1)*b ∧ K<d ∧
      (K:ℝ)*Real.log 2 + (((u-r)*m:ℕ):ℝ)*Real.log K + ((r-1:ℕ):ℝ)*X + (m:ℝ)*Y < d*P := by
  intro r m K
  have hr : 2≤r := by unfold r; omega
  have hru : r<u := by unfold r; omega
  have h₁ : 29*u ≤ 50*r+50 := by unfold r; omega
  have h₂ : 50*r ≤ 29*u+50 := by unfold r; omega
  have h1 : 0.58*(u:ℝ)-1 ≤ r := by
    linarith only [show 29*(u:ℝ) ≤ 50*r+50 by exact_mod_cast h₁]
  have h2 : (r:ℝ) ≤ 0.58*(u:ℝ)+1 := by
    linarith only [show 50*(r:ℝ) ≤ 29*u+50 by exact_mod_cast h₂]
  let C := (d+b-1)/b
  have hm : r*m ≤ C := Nat.mul_div_le C r
  have hleft : d ≤ (r*(m+1)-1)*b := by
    have hC : d≤C*b := by
      have hh : d+b-1 < b*(C+1) := Nat.lt_mul_div_succ _ (by omega)
      rw [mul_add,mul_one,mul_comm b C] at hh
      omega
    have hh : C < r*(m+1) := Nat.lt_mul_div_succ _ (by omega)
    exact hC.trans (Nat.mul_le_mul_right _ (by omega))
  have hmr : b*r*m ≤ d+b := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left b hm).trans ((Nat.mul_div_le _ _).trans (by omega))
  have hd' : u*b≤d := by rw [add_mul] at hd; omega
  have hk : (K:ℝ) = (u:ℝ)*m+r-1 := by
    unfold K
    rw [Nat.cast_sub (by omega : 1≤u*m+r)]
    push_cast
    rfl
  have H := sharpScalar79 (U:=u) (B:=b) (D:=d) (M:=m) (R:=r) (K:=K)
      (by exact_mod_cast hu) (by exact_mod_cast hb) (by exact_mod_cast hd')
      (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hru) h1 h2
      (by exact_mod_cast hmr) hk hp hx hy hdp
  refine ⟨hr,hru,hleft,by exact_mod_cast H.1,?_⟩
  rw [Nat.cast_mul,Nat.cast_sub hru.le,Nat.cast_sub (by omega : 1≤r),Nat.cast_one]
  exact H.2

end Stage79
#print axioms Stage79.sharp79
