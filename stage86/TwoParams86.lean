import Entry86
import Size86

namespace Stage86
open Real Stage85
set_option maxHeartbeats 1900000
variable {p d M E T h H W R V K N J : ℕ}

structure TwoParams86 (p d M h H W R V K N J : ℕ) : Prop where
  hmin : 46≤h
  hH : H=1000*h
  hw : W=5*h
  hv : V=W*(200*H)
  hk : K=R*(200*H)
  hn : N=K*W
  hn' : N=R*V
  hj : 4*J=N
  hp : 0<H
  wp : 50≤W
  rp : 0<R
  vp : 0<V
  kp : 0<K
  np : 0<N
  jp : 100≤J
  size : log N+1≤0.1*J
  rlo : 200*(W:ℝ)*H*log p≤R
  vpr : (V:ℝ)*log p≤R
  rhi : (R:ℝ)≤200.01*W*H*log p
  nhi : (N:ℝ)≤1001000000000*(h:ℝ)^4*log p
  jhi : 3*(J:ℝ)<0.10*d*log p
  wvh : W*V*H<M
  height : (M:ℝ)*(R+1.46*V*log p)<p
  nodes : ∀ {S r v : ℕ}, (S:ℝ)≤1.46*M*log p → r<R → v<V → M*r+S*v<p
  binom : ∀ {S r v : ℕ}, (S:ℝ)≤1.46*M*log p → r<R → v<V → 4*(M*r+S*v)<d*K

private theorem nodeB86 (A : Narrow85 p d M E T)
    (hk : K=R*(200*H)) (hp : 0<H)
    (hv : (V:ℝ)*log p≤R) {S r v : ℕ} (hs : (S:ℝ)≤1.46*M*log p)
    (h1 : r<R) (h2 : v<V) :
    (↑(M*r+S*v) : ℝ)<M*((R:ℝ)+1.46*V*log p) ∧ 4*(M*r+S*v)<d*K := by
  have hm : 0<(M:ℝ) := by exact_mod_cast A.hm
  have hl : (r:ℝ)<R := by exact_mod_cast h1
  have hl' : (v:ℝ)≤V := by exact_mod_cast h2.le
  have he : (↑(M*r+S*v) : ℝ)<M*((R:ℝ)+1.46*V*log p) := by
    push_cast
    linarith only [mul_lt_mul_of_pos_left hl hm,
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) V),
      mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) S)]
  have he' : (M*r+S*v)<3*M*R := by
    have hu : (↑(M*r+S*v) : ℝ)<3*M*R := by
      linarith only [he,mul_le_mul_of_nonneg_left hv hm.le,
        show 0≤(M:ℝ)*R by positivity]
    exact_mod_cast hu
  refine ⟨he,?_⟩
  rw [hk]
  calc
    _ < 4*(3*M*R) := Nat.mul_lt_mul_of_pos_left he' (by norm_num)
    _ = M*(R*12) := by ring
    _ ≤ _ := by have := A.mhi;gcongr;omega

private theorem fourthB86 (A : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (hh46 : 46≤h) : 1001000000000*(h:ℝ)^4 < 0.1*d := by
  have hh' : (46:ℝ) ≤ h := by exact_mod_cast hh46
  have hu := pow_le_pow_left₀ (by norm_num) hh' 2
  linarith only [sixth86 A hh,mul_le_mul_of_nonneg_right hu (show 0≤(h:ℝ)^4 by positivity),
    show (0:ℝ)≤(h:ℝ)^4 by positivity]

private theorem roomB86 (A : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (hH : H=1000*h) (hw : W=5*h) (hv : V=W*(200*H))
    (hr : (R:ℝ)≤200.01*W*H*log p) :
    (M:ℝ)*(R+1.46*V*log p)<p := by
  have hP := A.hpL
  have hp : 1≤log p := by linarith
  have hhP : (h:ℝ)≤log p := by
    have ht : (h:ℝ) < log d+1 := by rw [hh]; exact Nat.ceil_lt_add_one (by linarith only [A.lower])
    linarith only [ht,hP,A.upper]
  have hsum : (R:ℝ)+1.46*V*log p ≤ (log p)^30 := by
    rw [hv,hw,hH]
    rw [hw,hH] at hr
    push_cast at hr ⊢
    calc
      _ ≤ 3000000*(h:ℝ)^2*log p := by
        linarith only [hr, show 0≤(h:ℝ)^2*log p by positivity]
      _ ≤ log p*(log p)^2*log p := by gcongr; linarith only [hP]
      _ = (log p)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hp (by decide)
  apply lt_of_le_of_lt _ (room86 A)
  have hm : (M:ℝ)≤d := by exact_mod_cast A.mhi
  gcongr

/-- The two-logarithm grid can be chosen uniformly for every short
    relation, before choosing its rational bases or its sign. -/
theorem twoParams86 (A : Narrow85 p d M E T) (hh : h=⌈log d⌉₊)
    (hH : H=1000*h) (hw : W=5*h) (hr : R=⌈200*(W:ℝ)*H*log p⌉₊)
    (hv : V=W*(200*H)) (hk : K=R*(200*H)) (hn : N=K*W) (hj : J=N/4) :
    TwoParams86 p d M h H W R V K N J := by
  have hh46 : 46≤h := by
    have hu : log d ≤ h := by rw [hh]; exact Nat.le_ceil _
    by_contra! h46
    have h45 : (h:ℝ) ≤ 45 := by exact_mod_cast (show h≤45 by omega)
    linarith only [A.lower,hu,h45]
  have hP := A.hpL
  have hp0 : 0<log p := by linarith only [hP]
  have hp : 0<H := by omega
  have hwp : 50≤W := by omega
  have hwp' : 0<W := by omega
  have hVp : 0<V := by rw [hv]; positivity
  have hrl : 200*(W:ℝ)*H*log p ≤ R := by rw [hr];exact Nat.le_ceil _
  have hrp : 0<R := by
    exact_mod_cast (show (0:ℝ)<R from lt_of_lt_of_le (by positivity) hrl)
  have hkp : 0<K := by rw [hk]; positivity
  have hnp : 0<N := by rw [hn]; positivity
  have hn' : N=R*V := by rw [hn,hk,hv];ring
  have hj' : 4*J=N := by
    rw [hj,Nat.mul_div_cancel']
    rw [hn,hk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (by decide : 4 ∣ 200) _) _) _
  have hjp : 5000≤J := by
    have h1 : 200000≤K := by
      rw [hk]
      exact (show 200000≤200*H by omega).trans (Nat.le_mul_of_pos_left _ hrp)
    have h2 : K≤N := hn ▸ Nat.le_mul_of_pos_right _ hwp'
    omega
  have hsize := sizeCube86 hjp hnp (by
    rw [←hj',show (3:ℕ)=2+1 by decide,pow_succ]
    exact Nat.mul_le_mul_right J (by nlinarith only [hjp]))
  have hvr : (V:ℝ)*log p≤R := by
    rw [hv]
    push_cast
    linarith only [hrl]
  have hrh : (R:ℝ)≤200.01*W*H*log p := by
    have hu : (R:ℝ)<200*(W:ℝ)*H*log p+1 := by rw [hr];exact Nat.ceil_lt_add_one (by positivity)
    have hh1 : (1:ℝ) ≤ W*H := by exact_mod_cast (show 1≤W*H from Nat.mul_pos hwp' hp)
    linarith only [hu,hP,mul_le_mul_of_nonneg_right hh1 hp0.le]
  have hnh : (N:ℝ)≤1001000000000*(h:ℝ)^4*log p := by
    rw [hn',hv,hw,hH]
    rw [hw,hH] at hrh
    push_cast at hrh ⊢
    linarith only [mul_le_mul_of_nonneg_right hrh (sq_nonneg (h:ℝ)),
      show (0:ℝ)≤(h:ℝ)^4*log p by positivity]
  have h4 := fourthB86 A hh hh46
  have hJ : 3*(J:ℝ)<0.10*d*log p := by
    have he : 4*(J:ℝ)=N := by exact_mod_cast hj'
    linarith only [he,hnh,mul_lt_mul_of_pos_right h4 hp0,Nat.cast_nonneg (α:=ℝ) J]
  have hWV : W*V*H<M := by
    rw [hv,hw,hH]
    have h1 : (5*(h:ℝ))*(5*h*(200*(1000*h)))*(1000*h)<M := by
      linarith only [h4,A.mlo,show (0:ℝ)≤(h:ℝ)^4 by positivity]
    exact_mod_cast h1
  have hroom := roomB86 A hh hH hw hv hrh
  refine ⟨hh46,hH,hw,hv,hk,hn,hn',hj',hp,hwp,hrp,hVp,hkp,hnp,by omega,hsize,
    hrl,hvr,hrh,hnh,hJ,hWV,hroom,?_,?_⟩
  · intro S r v hs h1 h2
    exact_mod_cast (nodeB86 A hk hp hvr hs h1 h2).1.trans hroom
  · intro S r v hs h1 h2
    exact (nodeB86 A hk hp hvr hs h1 h2).2

end Stage86
#print axioms Stage86.twoParams86
