import Cap75
import Plans75
namespace Stage75
open Real Stage66 Cubic850
set_option maxHeartbeats 1500000

/-- At fixed S = (b+e)u, choose the lower endpoint allowed by the
rational determinant plans. -/
def cutoff75 (S : ℕ) : ℕ :=
  if S≤30 then 123 else if S≤50 then 129 else if S≤60 then 133 else
  if S≤70 then 135 else max 150 S

theorem feasibleSharp75 {t S : ℕ} {w : ℝ} (hw : (cutoff75 S:ℝ)≤w)
    (hw' : w≤1000) (htw : 31*w≤t) :
    ∃ L : ℝ, 1≤L ∧ (S:ℝ)≤(L-1)*w ∧ feasible21 t w L := by
  have hwS : (S:ℝ)≤w :=
    le_trans (by exact_mod_cast (show S≤cutoff75 S by unfold cutoff75; split_ifs <;> omega)) hw
  rcases le_or_gt 150 w with hw150|hw150
  · refine ⟨2,by norm_num,by linarith only [hwS],?_⟩
    rcases le_total w 156 with h|h
    · exact block150 t w hw150 h htw
    rcases le_total w 184 with h'|h'
    · exact block156 t w h h' htw
    rcases le_total w 195 with h|h
    · exact block184 t w h' h htw
    exact extendedFeasible68 t w h hw' htw
  have hc : cutoff75 S<150 := by exact_mod_cast (show (cutoff75 S:ℝ)<150 from hw.trans_lt hw150)
  have h70 : S≤70 := by unfold cutoff75 at hc; split_ifs at hc <;> omega
  have h70' : (S:ℝ)≤70 := by exact_mod_cast h70
  rcases le_total 141 w with h141|h141
  · exact ⟨211/141,by norm_num,by linarith only [h70',h141],block141 t w h141 hw150.le htw⟩
  by_cases h60 : S≤60
  case neg =>
    have h135 : 135≤w := le_trans (by exact_mod_cast
      (show 135≤cutoff75 S by unfold cutoff75; split_ifs <;> omega)) hw
    exact ⟨41/27,by norm_num,by linarith only [h70',h135],block135 t w h135 h141 htw⟩
  have h60' : (S:ℝ)≤60 := by exact_mod_cast h60
  rcases le_or_gt 133 w with h133|h133
  · exact ⟨193/133,by norm_num,by linarith only [h60',h133],block133 t w h133 h141 htw⟩
  have hc' : cutoff75 S<133 := by exact_mod_cast (show (cutoff75 S:ℝ)<133 from hw.trans_lt h133)
  have h50 : S≤50 := by unfold cutoff75 at hc'; split_ifs at hc' <;> omega
  have h50' : (S:ℝ)≤50 := by exact_mod_cast h50
  rcases le_or_gt 129 w with h129|h129
  · rcases le_total w 130 with h130|h130
    · exact ⟨179/129,by norm_num,by linarith only [h50',h129],block129 t w h129 h130 htw⟩
    exact ⟨18/13,by norm_num,by linarith only [h50',h130],block130 t w h130 h133.le htw⟩
  have hc'' : cutoff75 S<129 := by exact_mod_cast (show (cutoff75 S:ℝ)<129 from hw.trans_lt h129)
  have h30 : S≤30 := by unfold cutoff75 at hc''; split_ifs at hc'' <;> omega
  have h30' : (S:ℝ)≤30 := by exact_mod_cast h30
  have h123 : 123≤w := by simpa [cutoff75,h30] using hw
  rcases le_total w 126 with h126|h126
  · exact ⟨51/41,by norm_num,by linarith only [h30',h123],block123 t w h123 h126 htw⟩
  exact ⟨26/21,by norm_num,by linarith only [h30',h126],block126 t w h126 h133.le htw⟩

theorem adaptiveCap75 {p q a b c d t u r e : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p^e) :
    d < cutoff75 ((b+e)*u) + (b+e)*u := by
  by_contra! hgap
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,hcd,_,hd6,_,_,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  rw [hr1,pow_one] at hx
  have hod : Odd d := Nat.odd_iff.mpr (by omega)
  have h3d : ¬3∣d := by omega
  rcases ternary75 p q c d t u hp hpmin h11 hu hcd hod h3d hy with hsmall | hlarge
  · obtain ⟨w,hdw,hw',htw,he,hYlow,hupper⟩ :=
      capWindow75 p q a b c d t u e hp hpmin hq h11 hu hheight hx hy hsmall
    have hgapR : (cutoff75 ((b+e)*u):ℝ) + (↑((b+e)*u:ℕ):ℝ) ≤ d := by exact_mod_cast hgap
    have hw : (cutoff75 ((b+e)*u):ℝ) ≤ w := by linarith only [hgapR,hdw]
    have hw0 : 0<w := by
      have hh := Nat.cast_nonneg (α:=ℝ) (cutoff75 ((b+e)*u))
      linarith only [hgapR,hdw,hh]
    obtain ⟨L,hL,hS,plan⟩ := feasibleSharp75 hw hw' htw
    have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
    have hupper' : (c:ℝ)*log 2+(d:ℝ)*log p≤L*(t:ℝ)*log 3 := by
      have h1 := mul_le_mul_of_nonneg_right hS hpl.le
      linarith only [hupper,h1,he,congrArg (fun x : ℝ => L*x) he]
    obtain ⟨B,hB,hodd,hCong⟩ := signedLow67 hy hod hp h5
    exact closeLow67 hB hodd h3d hod hcd hCong hw0 h5 (by omega) hL he hYlow hupper' plan
  · have H := largeTernHeight66 p q a b c d t u e hp.one_lt hq.pos hheight hlarge hx hy
    rw [Nat.mul_assoc,Nat.mul_comm u (b+e)] at H
    unfold cutoff75 at hgap
    split_ifs at hgap <;> omega

theorem sharp75 {p q a b c d t u r e : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p^e) :
    d < max 150 ((b+e)*u) + (b+e)*u := by
  have H := adaptiveCap75 h hpmin hheight
  unfold cutoff75 at H
  split_ifs at H <;> omega

theorem cap18u3 {p q a c d t r : ℕ}
    (h : (p,q,a,18,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (_hca : c<a) (hheight : 2^a≤p^12) :
    d < 271 := by
  exact (adaptiveCap75 h hpmin hheight).trans_le (by decide)

theorem cap12u3 {p q a c d t r : ℕ}
    (h : (p,q,a,12,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (_hca : c<a) (hheight : 2^a≤p^8) :
    d < 193 := by
  exact (adaptiveCap75 h hpmin hheight).trans_le (by decide)

theorem cap6u3 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (_hca : c<a) (hheight : 2^a≤p^4) :
    d < 153 := by
  exact (adaptiveCap75 h hpmin hheight).trans_le (by decide)

theorem cap6u5 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,5,r) ∈ Family850)
    (hpmin : 970000000000000<p) (_hca : c<a) (hheight : 2^a≤p^4) :
    d < 179 := by
  exact (adaptiveCap75 h hpmin hheight).trans_le (by decide)

theorem cap6u7 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,7,r) ∈ Family850)
    (hpmin : 970000000000000<p) (_hca : c<a) (hheight : 2^a≤p^4) :
    d < 205 := by
  exact (adaptiveCap75 h hpmin hheight).trans_le (by decide)

end Stage75
#print axioms Stage75.sharp75
#print axioms Stage75.cap12u3
#print axioms Stage75.cap6u3
#print axioms Stage75.cap6u5
#print axioms Stage75.cap6u7
