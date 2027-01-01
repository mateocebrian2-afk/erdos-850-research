import Windows77
import Plans77
import Parametros21
import Result76
import Binary77
namespace Stage77
open Stage75 Stage76 Cubic850 Real
set_option maxHeartbeats 3000000

def cut77 (S : ℕ) : ℕ :=
  if S≤168 then 84 else if S≤288 then 96 else if S≤648 then 108 else
  if S≤1080 then 120 else 144

theorem cutBound77 (S : ℕ) (w : ℝ) (hS : S≤2880) (hw : (cut77 S:ℝ)≤w) :
    84≤w ∧ (S:ℝ)≤(multiplier77 w - 1)*w := by
  have h84 : 84≤w := le_trans (by exact_mod_cast
    (show 84≤cut77 S by unfold cut77; split_ifs <;> omega)) hw
  have h2880 : (S:ℝ)≤2880 := by exact_mod_cast hS
  have h1080 : w<144 → (S:ℝ)≤1080 := by
    intro ht
    have H : cut77 S<144 := by exact_mod_cast (hw.trans_lt ht)
    exact_mod_cast (show S≤1080 by unfold cut77 at H; split_ifs at H <;> omega)
  have h648 : w<120 → (S:ℝ)≤648 := by
    intro ht
    have H : cut77 S<120 := by exact_mod_cast (hw.trans_lt ht)
    exact_mod_cast (show S≤648 by unfold cut77 at H; split_ifs at H <;> omega)
  have h288 : w<108 → (S:ℝ)≤288 := by
    intro ht
    have H : cut77 S<108 := by exact_mod_cast (hw.trans_lt ht)
    exact_mod_cast (show S≤288 by unfold cut77 at H; split_ifs at H <;> omega)
  have h168 : w<96 → (S:ℝ)≤168 := by
    intro ht
    have H : cut77 S<96 := by exact_mod_cast (hw.trans_lt ht)
    exact_mod_cast (show S≤168 by unfold cut77 at H; split_ifs at H <;> omega)
  refine ⟨h84,?_⟩
  have ht2 : 84^2 ≤ w^2 := pow_le_pow_left₀ (by norm_num) h84 _
  have ht3 : 84^3 ≤ w^3 := pow_le_pow_left₀ (by norm_num) h84 _
  unfold multiplier77
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · linarith only [ht3,h2880]
  · linarith only [ht2,h2880]
  · linarith only [h3,h2880]
  · linarith only [h4,h2880]
  · linarith only [h5,h1080 (lt_of_not_ge h4)]
  · linarith only [h6,h648 (lt_of_not_ge h5)]
  · linarith only [h7,h288 (lt_of_not_ge h6)]
  · linarith only [h84,h168 (lt_of_not_ge h7)]

theorem cap77 {p q a b c d t u r e : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hh : 2^a≤p^e) (hS : (b+e)*u≤2880) :
    d < cut77 ((b+e)*u) + (b+e)*u := by
  obtain ⟨w,_,htw,he,hl,hy,hq⟩ := window77 h hpmin hca
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hpl := log_pos hp1
  have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^a)
    (by exact_mod_cast hh : (2:ℝ)^a ≤ (p:ℝ)^e)
  rw [Real.log_pow, Real.log_pow] at hlog
  let S := (b+e)*u
  have hq' : (u:ℝ)*log q < S*log p := by
    unfold S
    push_cast
    linarith only [hq,mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) u)]
  by_contra! hgap
  have hdw : (d:ℝ)<w+S := by
    apply (mul_lt_mul_iff_left₀ hpl).mp
    linarith only [hy,hq',show 0≤(c:ℝ)*log 2 by positivity]
  have hw : (cut77 S:ℝ) ≤ w := by
    have hh' : (cut77 S:ℝ) + (S:ℝ) ≤ d := by exact_mod_cast hgap
    linarith only [hdw,hh']
  obtain ⟨h84,hm⟩ := cutBound77 S w hS hw
  have hw0 : 0<w := by linarith only [h84]
  obtain ⟨L,hL,hP⟩ : ∃ L : ℝ, multiplier77 w ≤ L ∧
      (feasible76 t w L ∨ feasible21 t w L) := by
    rcases le_total w 6000 with hlo|hhi
    · obtain ⟨L,hL,hP⟩ := plans77 t w h84 hlo htw
      exact ⟨L,hL,Or.inl hP⟩
    · exact ⟨1+11*w^2,by rw [multiplier77,if_pos (by linarith only [hhi] : 780≤w)],
        Or.inr (grande21 hhi (by linarith only [htw,h84]))⟩
  have hSL : (S:ℝ)≤(L-1)*w :=
    hm.trans (mul_le_mul_of_nonneg_right (by linarith only [hL]) hw0.le)
  have hL1 : 1≤L := by
    by_contra! hh1
    have H := mul_neg_of_neg_of_pos (sub_neg.mpr hh1) hw0
    linarith only [H,hSL,Nat.cast_nonneg (α:=ℝ) S]
  have H := noPlan77 h hw0 he hl hL1 hP
  linarith only [hy,hq',H,mul_le_mul_of_nonneg_right hSL hpl.le,congrArg (fun x : ℝ => L*x) he]

theorem light77 {p q a b c d t u r e j k v : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hheight : 2^a≤p^e) (A B : List ℤ) (hc : lightOK75 u j k v A B=true)
    (hf : (b+e)*j+1 ≤ min (b*(j+k+1)) d)
    (hg : 2*((b+e)*k+1)+d+1 ≤ 2*min (b*(j+k+1)) d + (b+e)*u)
    (hku : u ≤ 2*k) (hd1 : d≤5000) : False := by
  have hsmall := smallC77 h hpmin hca hd1
  obtain ⟨hp,hq,h5,h11,ha,hc3,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,_,_,_,hto,ha5,_⟩ :=
    positive_core hp hq h5 h11 ha hc3 h6 hb (by omega) hr hu ho ht hx hy
  rw [hr1,pow_one] at hx
  have hEven : Even (t-u) := by
    rcases hto with ⟨m,hm⟩
    rcases ho with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  obtain ⟨i,hi⟩ := hEven
  have hT : 3^(t-u)=(3^i)^2 := by rw [hi,←two_mul,Nat.mul_comm 2 i,pow_mul]
  have hE := Stage70.shifted70 p q a b c d t u (by omega) hx hy
  rw [hT] at hE
  have hX : p^b*2^a ≤ p^(b+e) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hheight
  have hZ := lightBound75 hp.one_lt hX hu (by positivity) hsmall hE hg hku
  have hZp : ¬p∣3^i := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow h)
  exact lightCore75 p a b c d u (3^i) e j k v A B hp hpmin hb ha5 hca hheight
    hZ hZp hE hc hf

end Stage77
#print axioms Stage77.cap77
#print axioms Stage77.light77
