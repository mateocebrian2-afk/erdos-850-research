import Threshold89
import Upper78
namespace Stage89
open Real Cubic850 Stage77 Stage78 Stage79 Stage80
set_option maxHeartbeats 2400000

/-- Extract the small positive form for variable u, keeping the factor u
    in the precision test. The expansion of the form follows Gap85. -/
theorem extract89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hl : 46 ≤ log d) (hcost : 2100000000*(⌈log d⌉₊:ℝ)^6*u ≤ d) :
    Narrow89 p d (d-b*u) (a*u-c) (t-u) := by
  have hpL := prime89 H hpmin hca hl
  obtain ⟨_,hprod,htcap⟩ := limits89 H hpmin hca hl
  have hgap := gap79 H hpmin hca
  have heig := degreeByHeight78 H hpmin hca
  have h := H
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
  have hMd : M≤d := Nat.sub_le _ _
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have he := power89 (n:=46) (k:=2) (C:=4) (A:=1000000) (L:=log d)
    (by simpa using hl) (by decide) (by norm_num) (by norm_num) (by norm_num)
  rw [exp_log hd0] at he
  have hdL : 10000000 < (d:ℝ) := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 50)
      (by linarith only [hl] : 50 ≤ log d+4) 2
    linarith only [h',he]
  have hau := Nat.le_mul_of_pos_right a (show 0<u by omega)
  refine ⟨hp,by omega,hM,by omega,by omega,hpL,by linarith only [hl],hgap,?_,hMd,?_,?_,?_,?_⟩
  · rw [Nat.cast_sub hbu.le,Nat.cast_mul]
    linarith only [hprod,he]
  · exact heBound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMd) hpl.le)
  · exact (show ((t-u:ℕ):ℝ) ≤ t by exact_mod_cast Nat.sub_le _ _).trans htcap
  · rw [←hlin]; exact hLp
  · rw [←hlin,←Real.log_lt_iff_lt_exp hLp]
    rw [sub_mul,div_mul_cancel₀ _ hpl.ne'] at hupper
    change (d:ℝ) < 10000 + (1+1/1000000000)*((u:ℝ)*ell) at heig
    have hu0 : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
    have hEll : 2050000000*(⌈log d⌉₊:ℝ)^6 < ell := by
      apply lt_of_mul_lt_mul_left _ hu0.le
      linarith only [heig,hdL,hcost]
    have hud : u ≤ d := (Nat.le_mul_of_pos_left u hb).trans hbu.le
    have hlu : log u < log p := by
      linarith only [log_le_log hu0 (by exact_mod_cast hud : (u:ℝ) ≤ d),hgap,hpl]
    have hhh : 1 ≤ (⌈log d⌉₊:ℝ)^6 := one_le_pow₀ (by
      linarith only [hl,Nat.le_ceil (log d)])
    linarith only [hupper,hlu,hpl,mul_lt_mul_of_pos_right hEll hpl,
      mul_le_mul_of_nonneg_right hhh hpl.le]

end Stage89
#print axioms Stage89.extract89
