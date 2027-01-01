import Small85
import Boost85
import Upper78
namespace Stage85
open Real Cubic850 Stage78 Stage79 Stage84
set_option maxHeartbeats 2400000

/-- All arithmetic hypotheses of the independent interpolation argument. -/
structure Narrow85 (p d M E T : ℕ) : Prop where
  hp : p.Prime
  hd : 0<d
  hm : 0<M
  he : 0<E
  ht : 0<T
  hpL : 30000000 < log p
  lower : 45.97 < log d
  upper : log d < 0.83*log p
  mlo : 0.99*(d:ℝ) ≤ M
  mhi : M ≤ d
  eb : (E:ℝ)*log 2 ≤ d*log p
  tb : (T:ℝ) ≤ (log d+4)^2 * log p
  pos : 0 < (M:ℝ)*log p-E*log 2-T*log 3
  gap : (M:ℝ)*log p-E*log 2-T*log 3 < exp (-0.3*d*log p)

private theorem bigLog85 {n p : ℕ} (h : 3^n < p) : (n:ℝ)<log p := by
  have H := log_lt_log (by positivity : 0<(3:ℝ)^n)
    (show (3:ℝ)^n<p by exact_mod_cast h)
  rw [Real.log_pow] at H
  have hl : 1 < log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith only [exp_one_lt_d9]
  linarith only [H,mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) n)]

/-- Direct extraction of a positive, exceptionally small real linear form.
    The gap calculation is adapted from Upper78 before its external step. -/
theorem extraction85 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850) (hca : c<a) :
    Narrow85 p d (d-3*b) (3*a-c) (t-3) := by
  have hpmin := small85 h hca
  have hgap := gap79 h hpmin hca
  obtain ⟨k,w,hk,_,_,hw,hbk,_,h45,hw',hdw⟩ := boost85 h hpmin hca
  have hbk' : 3.964*(b:ℝ) < w := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
    linarith only [hbk,mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) b)]
  have heig := degreeByHeight78 h hpmin hca
  have high := inverse84 h hpmin hca
  have hpL : 30000000 < log p := by
    have h' := bigLog85 high.1
    push_cast at h'
    exact h'
  have hdL : (1000000:ℝ)<d := by exact_mod_cast (show 1000000<d by have := high.2.1;omega)
  clear high
  let u : ℕ := 3
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨hr1,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  let X : ℝ := 2^a*(p:ℝ)^b
  let Y : ℝ := 2^c*(p:ℝ)^d
  let T := t-u
  let e := a*u-c
  let M := d-b*u
  let L : ℝ := log Y-log (3^T*X^u)
  let ell : ℝ := (a:ℝ)*log 2/log p+b
  have hpR : (970000000000000:ℝ)<p := by exact_mod_cast hpmin
  have hpl := log_pos (by linarith : (1:ℝ)<p)
  have hX : 0<X := by unfold X; positivity
  have hY : 0<Y := by unfold Y; positivity
  have hX1 : 1≤X := by
    unfold X
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  have hEq : 3^T*(X+1)^u=Y+1 := by
    have hN : 3^(t-u)*(2^a*p^b+1)^u=2^c*p^d+1 := by
      rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t),hy]
    unfold T X Y
    exact_mod_cast hN
  have hG := powGap78 X hX1 u (by omega)
  have h3 : (1:ℝ)≤3^T := one_le_pow₀ (by norm_num)
  have hYlower : 3^T*X^u<Y := by
    have H := mul_lt_mul_of_pos_left hG (by positivity : (0:ℝ)<3^T)
    rw [hEq] at H
    linarith
  have hLp : 0<L := sub_pos.mpr (log_lt_log (by positivity) hYlower)
  have hbu : b*u<d := by
    have H := hbd
    rw [Nat.add_mul,mul_comm u b] at H
    omega
  have hca' : c≤a*u := hca.le.trans (Nat.le_mul_of_pos_right a (by omega))
  have hM : 0<M := by unfold M;omega
  have hlin : L=(M:ℝ)*log p-(e:ℝ)*log 2-(T:ℝ)*log 3 := by
    unfold L X Y M e
    simp only [Real.log_mul (show (2:ℝ)^c≠0 by positivity) (show (p:ℝ)^d≠0 by positivity),
      Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show ((2:ℝ)^a*(p:ℝ)^b)^u≠0 by positivity),
      Real.log_pow,Real.log_mul (show (2:ℝ)^a≠0 by positivity) (show (p:ℝ)^b≠0 by positivity),
      Nat.cast_sub hca',Nat.cast_sub hbu.le,Nat.cast_mul]
    ring
  have hXlog : log X=(a:ℝ)*log 2+(b:ℝ)*log p := by
    unfold X;rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have helleq : ell*log p=log X := by
    rw [hXlog]
    unfold ell
    field_simp
  have hUL : L<(u:ℝ)/X := by
    have hYupper : Y<3^T*(X+1)^u := by rw [hEq];linarith
    have H := log_lt_log hY hYupper
    rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show (X+1)^u≠0 by positivity),Real.log_pow (X+1)] at H
    have hbase : log (3^T*X^u)=log (3^T)+(u:ℝ)*log X := by
      rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show X^u≠0 by positivity),Real.log_pow X]
    have hlog := Real.log_le_sub_one_of_pos (show 0<(X+1)/X by positivity)
    rw [Real.log_div (by positivity) (ne_of_gt hX)] at hlog
    have heq : (X+1)/X-1=1/X := by field_simp; ring
    rw [heq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤u by positivity)
    unfold L
    rw [hbase]
    calc
      _ < (u:ℝ)*(log (X+1)-log X) := by linarith only [H]
      _ ≤ (u:ℝ)*(1/X) := hmul
      _ = (u:ℝ)/X := by ring
  have hupper : log L<(log u / log p-ell)*log p := by
    have H := log_lt_log hLp hUL
    rw [Real.log_div (by positivity) (ne_of_gt hX),←helleq] at H
    rw [sub_mul,div_mul_cancel₀ _ hpl.ne']
    exact H
  have hnonE : 0≤(e:ℝ)*log 2 := by positivity
  have hnonT : 0≤(T:ℝ)*log 3 := by positivity
  have heBound : (e:ℝ)*log 2≤(M:ℝ)*log p := by linarith only [hlin,hLp,hnonT]
  have hu3 : (u:ℝ) = 3 := by norm_num [u]
  have hMd : M≤d := Nat.sub_le _ _
  rw [Nat.mul_comm 3 b, Nat.mul_comm 3 a]
  refine ⟨hp,by omega,hM,by omega,by omega,hpL,h45,hgap,?_,hMd,?_,?_,?_,?_⟩
  · change 0.99*(d:ℝ) ≤ ((d-b*u:ℕ):ℝ)
    rw [Nat.cast_sub hbu.le,Nat.cast_mul,hu3]
    linarith only [hbk',hdw,hdL]
  · exact heBound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMd) hpl.le)
  · have hl3 : 1 < log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith only [exp_one_lt_d9]
    have hT : ((t-3:ℕ):ℝ)≤t := by exact_mod_cast Nat.sub_le _ _
    linarith only [hw,hT,mul_le_mul_of_nonneg_right hw'.le hpl.le,
      mul_le_mul_of_nonneg_left hl3.le (Nat.cast_nonneg (α:=ℝ) t)]
  · rw [←hlin];exact hLp
  · rw [←hlin,←Real.log_lt_iff_lt_exp hLp]
    rw [sub_mul,div_mul_cancel₀ _ hpl.ne',hu3] at hupper
    change (d:ℝ) < 10000 + (1+1/1000000000)*((u:ℝ)*ell) at heig
    rw [hu3] at heig
    have hl : 0.31*(d:ℝ) < ell := by linarith only [heig,hdL]
    have hh : 0.01*(d:ℝ)*log p > log 3 := by
      linarith only [mul_lt_mul_of_pos_right hdL hpl, hpL, logThreeUpper78]
    linarith only [hupper,hh,mul_lt_mul_of_pos_right hl hpl]

/-- Includes positive t and d below the original family thresholds. -/
theorem positive85 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0<b)
    (hd : 0<d) (hr : 0<r) (ht : 0<t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3)
    (hca : c<a) : Narrow85 p d (d-3*b) (3*a-c) (t-3) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hgap,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht (by decide) (by decide) hx hy
  have ht6 : 6<t := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,hdb,_⟩ :=
    positive_core hp hq h5 h11 ha hc hb hb0 hd hr (by decide) (by decide) ht6 hx hy
  exact extraction85 (q:=q) (r:=r)
    ⟨hp,hq,h5,h11,ha,hc,hb,hb0,by omega,hr,by decide,by decide,ht6,hx,hy⟩ hca

end Stage85
#print axioms Stage85.extraction85
#print axioms Stage85.positive85
