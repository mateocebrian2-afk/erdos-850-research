import Sharp79

/- The scalar budget of Stage79.FinalTest79 with log d ≤ 3P. -/

namespace Stage89
open Real
set_option maxHeartbeats 2400000

/- A common criterion for both widths. C bounds the cost of log 2,
   E controls the contribution of log (2K), and F bounds Y/(BU P). -/
private theorem smBudget89 {U B D M R K C E F : ℝ} (hu : 9≤U) (hb : 6≤B) (hd : U*B≤D)
    (hm : 0≤M) (hr : 2≤R) (hru : R<U)
    (hMR : B*R*M ≤ D+B) (hk : K=U*M+R-1)
    (hc : 0≤C) (he : 0≤E) (hf : 0≤F)
    (hl : U*(U+1)+R^2 ≤ 3*U*R)
    (hh : C*(R*(U+1)+R^2) + E*(U-R)*(U+1) + (R-1)*R + F*U*(U+1) < U*R) :
    6*K ≤ 3*D ∧
    ((C*(R*M+R)+E*(U-R)*M)*B*U + (R-1)*D + F*M*B*U^2) < U*D := by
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
  constructor
  · apply le_of_mul_le_mul_right _ (show 0<U*R by positivity)
    have h6 : 6*K ≤ (U*M+R)*B := by
      linarith only [mul_le_mul_of_nonneg_left hb hk0.le,hb,congrArg (fun a : ℝ => a*B) hk]
    linarith only [mul_le_mul_of_nonneg_right h6 (show 0≤U*R by positivity),
      h1, mul_le_mul_of_nonneg_right hl hd0.le]
  · apply lt_of_mul_lt_mul_right _ hr0.le
    linarith only [mul_le_mul_of_nonneg_left h3 hc,mul_le_mul_of_nonneg_left h2 he,
      mul_le_mul_of_nonneg_right hMR' (show 0≤F*U by positivity),
      mul_lt_mul_of_pos_right hh hd0]

private theorem smScalar89 {U B D M R K X Y P C E F : ℝ} (hu : 9≤U)
    (hb : 6≤B) (hd : U*B≤D) (hm : 0≤M) (hr : 2≤R) (hru : R<U)
    (hMR : B*R*M ≤ D+B) (hk : K=U*M+R-1) (hp : 10.5 ≤ P)
    (hx : U*X ≤ D*P) (hy : Y ≤ F*B*U*P) (hdp : log D ≤ 3*P)
    (hc : 0≤C) (he : 0≤E) (hf : 0≤F) (hC : 0.694 ≤ C*B*P) (hE : 3 ≤ E*B)
    (hL : U*(U+1)+R^2 ≤ 3*U*R)
    (hH : C*(R*(U+1)+R^2) + E*(U-R)*(U+1) + (R-1)*R + F*U*(U+1) < U*R) :
    K < D ∧ K*log 2 + (U-R)*M*log K + (R-1)*X + M*Y < D*P := by
  obtain ⟨hl,hh⟩ := smBudget89 hu hb hd hm hr hru hMR hk hc he hf hL hH
  have hu0 : 0<U := by linarith
  have hb0 : 0<B := by linarith
  have hp0 : 0<P := by linarith
  have hr0 : 0<R := by linarith
  have hd0 : 0<D := lt_of_lt_of_le (by positivity) hd
  have hk0 : 0<K := by linarith only [hk, hr, mul_nonneg hu0.le hm]
  have hK : log 2 + log K ≤ 3*P := by
    rw [←Real.log_mul (by norm_num) hk0.ne']
    exact le_trans (log_le_log (by positivity) (show 2*K≤D by linarith only [hl])) hdp
  have h2 : (R*M+R-1)*log 2 ≤ C*(R*M+R)*B*P := by
    have hrm : 0≤R*M+R-1 := by linarith only [hr,mul_nonneg hr0.le hm]
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le hrm,hrm,
      mul_le_mul_of_nonneg_right hC (show 0≤R*M+R by positivity)]
  have h3 : (U-R)*M*(log 2 + log K) ≤ E*(U-R)*M*B*P := by
    have hh' : 0≤U-R := sub_nonneg.mpr hru.le
    linarith only [mul_le_mul_of_nonneg_left hK (show 0≤(U-R)*M by positivity),
      mul_le_mul_of_nonneg_right hE (show 0≤(U-R)*M*P by positivity)]
  refine ⟨by linarith only [hl,hd0],?_⟩
  apply lt_of_mul_lt_mul_right _ hu0.le
  linarith only [congrArg (fun z : ℝ => z*log 2*U) hk,
    mul_le_mul_of_nonneg_right h2 hu0.le,mul_le_mul_of_nonneg_right h3 hu0.le,
    mul_le_mul_of_nonneg_right hx (show 0≤R-1 by linarith only [hr]),
    mul_le_mul_of_nonneg_right hy (show 0≤M*U by positivity),mul_lt_mul_of_pos_right hh hp0]

theorem smBound89 (u b d r : ℕ) (X Y P C E F : ℝ)
    (hu : 9≤u) (hb : 6≤b) (hr : 2≤r) (hru : r<u)
    (hd : (u+2)*b < d) (hp : 10.5 ≤ P) (hx : (u:ℝ)*X ≤ d*P)
    (hy : Y ≤ F*b*u*P) (hdp : Real.log d ≤ 3*P)
    (hc : 0≤C) (he : 0≤E) (hf : 0≤F) (hC : 0.694 ≤ C*b*P) (hE : 3 ≤ E*b)
    (hQ : (u:ℝ)*(u+1)+(r:ℝ)^2 ≤ 3*u*(r:ℝ) ∧
      C*(r*((u:ℝ)+1)+(r:ℝ)^2) + E*((u:ℝ)-r)*(u+1) +
        ((r:ℝ)-1)*r + F*u*(u+1) < (u:ℝ)*r) :
    let m := ((d+b-1)/b)/r
    let K := u*m+r-1
    2≤r ∧ r<u ∧ d ≤ (r*(m+1)-1)*b ∧ K<d ∧
      (K:ℝ)*Real.log 2 + (((u-r)*m:ℕ):ℝ)*Real.log K + ((r-1:ℕ):ℝ)*X + (m:ℝ)*Y < d*P := by
  intro m K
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
  have H := smScalar89 (U:=u) (B:=b) (D:=d) (M:=m) (R:=r) (K:=K)
      (by exact_mod_cast hu) (by exact_mod_cast hb) (by exact_mod_cast hd')
      (by positivity) (by exact_mod_cast hr) (by exact_mod_cast hru)
      (by exact_mod_cast hmr) hk hp hx hy hdp hc he hf hC hE hQ.1 hQ.2
  refine ⟨hr,hru,hleft,by exact_mod_cast H.1,?_⟩
  rw [Nat.cast_mul,Nat.cast_sub hru.le,Nat.cast_sub (by omega : 1≤r),Nat.cast_one]
  exact H.2

end Stage89
#print axioms Stage89.smBound89
