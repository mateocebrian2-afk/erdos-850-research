import Plan78
import Windows77
import Exponent75

namespace Stage78
open Real Cubic850 Stage75 Stage77
set_option maxHeartbeats 2000000

/-- Absorption in logarithmic form, without an upper bound on u. -/
theorem absorption78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    50*((c:ℝ)*log 2) ≤ ((t-u:ℕ):ℝ)*log 3 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  obtain ⟨h2,hbd,hsharp⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  have hbd' : b ≤ d := by rw [add_mul] at hbd; omega
  rw [min_eq_left hbd',Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  have h3 : p^(2*b) ≤ 3^(t-u) := by
    rw [Nat.mul_comm 2 b,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have hT : 350 ≤ t-u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<(3:ℕ))).mp
    calc
      _ ≤ 3^(31*(2*b)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ p^(2*b) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left ((by decide : 3^31≤970000000000000).trans hpmin.le) _
      _ ≤ _ := h3
  have h2T := (Nat.pow_le_pow_left h2 50).trans (absorb75 _ hT)
  have H := log_le_log (by positivity : 0<((2:ℝ)^c)^50)
    (show ((2:ℝ)^c)^50≤3^(t-u) by exact_mod_cast h2T)
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at H
  exact_mod_cast H

/-- Transfer a plan to d and to the actual q-height, retaining 49/50 of w. -/
theorem forced78 {p q a b c d t u r : ℕ} {w L : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hw : 0<w) (he : w*log p=(t:ℝ)*log 3) (hL : 1≤L)
    (P : Stage76.feasible76 t w L) :
    (L-1)*w*log p < (u:ℝ)*log q ∧ (L-1)*w + 0.98*w < d := by
  obtain ⟨z,_,_,hz,hl,hy,_⟩ := window77 h hpmin hca
  have H := noPlan77 h hw he hl hL (Or.inl P)
  have hc := absorption78 h hpmin hca
  have hc' : ((t-u:ℕ):ℝ)*log 3 ≤ (t:ℝ)*log 3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t u) (by positivity)
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  rw [mul_assoc, ←he] at H
  constructor
  · linarith only [H,hy,hz,he]
  · apply lt_of_mul_lt_mul_right _ hpl.le
    linarith only [H,hc,hc',he]

theorem growth78 {p q a b c d t u r : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hw : 784 ≤ w) :
    target78 (√w)*log p < (u:ℝ)*log q ∧ target78 (√w) + 0.98*w < d := by
  obtain ⟨z,_,htw,hz,_⟩ := window77 h hpmin hca
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  have hz' : w=z := mul_right_cancel₀ hpl.ne' (he.trans hz.symm)
  rw [←hz'] at htw
  have hL : 1 ≤ 1 + target78 (√w)/w := by
    apply le_add_of_nonneg_right
    unfold target78
    positivity
  have H := forced78 h hpmin hca (by positivity) he hL (plan78 hw htw)
  rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity : w ≠ 0)] at H
  exact H

/-- Superpolynomial growth in b. This does not invoke Matveev. -/
theorem exponential78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : 392≤b) :
    exp (0.835*√(2*(b:ℝ))-3) + 1.96*b < d := by
  obtain ⟨w,hw,_,he,_⟩ := window77 h hpmin hca
  have hw' : 784 ≤ w := by linarith only [hw,show (392:ℝ)≤b by exact_mod_cast hb]
  have H := (growth78 h hpmin hca he hw').2
  have hm : target78 (√(2*(b:ℝ))) ≤ target78 (√w) := by
    unfold target78
    gcongr
  change target78 _ + _ < _
  linarith only [hw,hm,H]

/-- Every solution has a small w or a logarithmic-square bound. -/
theorem logSquare78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    ∃ w : ℝ, w*log p=(t:ℝ)*log 3 ∧ 2*(b:ℝ)≤w ∧
      (w < 784 ∨ w < ((log d+3)/0.835)^2) := by
  obtain ⟨w,hw,_,he,_⟩ := window77 h hpmin hca
  refine ⟨w,he,hw,?_⟩
  rcases lt_or_ge w 784 with H|H
  · exact Or.inl H
  right
  have h' := (growth78 h hpmin hca he H).2
  have hx : exp (0.835*√w-3)<(d:ℝ) := by unfold target78 at h'; linarith
  have hl := log_lt_log (exp_pos _) hx
  rw [log_exp] at hl
  have hsq : √w < (log d+3)/0.835 := (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  have hle := pow_lt_pow_left₀ hsq (sqrt_nonneg w) (by decide : (2:ℕ)≠0)
  rwa [sq_sqrt (by positivity)] at hle

end Stage78
#print axioms Stage78.forced78
#print axioms Stage78.growth78
#print axioms Stage78.exponential78
#print axioms Stage78.logSquare78
