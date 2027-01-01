import Close76
import Plan76
import Result75
namespace Stage76
open Real Stage66 Stage75 Cubic850
set_option maxHeartbeats 2000000

/-- Uniform height cap in the low-S sector. The only prime threshold
    is the same explicit one as in stage 75. -/
theorem cap76 {p q a b c d t u r e : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p^e)
    (hS : (b+e)*u ≤ 30) : d < 89 + (b+e)*u := by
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
    have hgapR : (89:ℝ) + (↑((b+e)*u:ℕ):ℝ) ≤ d := by exact_mod_cast hgap
    have hw : 89 ≤ w := by linarith only [hgapR,hdw]
    have hw0 : 0<w := by linarith only [hw]
    have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
    have hRatio (L : ℝ) (hs : (↑((b+e)*u:ℕ):ℝ) ≤ (L-1)*w) :
        (c:ℝ)*log 2+(d:ℝ)*log p≤L*(t:ℝ)*log 3 := by
      have h1 := mul_le_mul_of_nonneg_right hs hpl.le
      linarith only [hupper,h1,he,congrArg (fun x : ℝ => L*x) he]
    obtain ⟨B,hB,hodd,hCong⟩ := signedLow67 hy hod hp h5
    rcases le_total w 150 with hw150|hw150
    · have hS' : (↑((b+e)*u:ℕ):ℝ)≤30 := by exact_mod_cast hS
      have hlt := hRatio (119/89) (by linarith only [hS',hw])
      exact close76 hB hodd h3d hod hcd hCong hw0 h5 (by omega) (by norm_num)
        he hYlow hlt (plan76 t w hw hw150 htw)
    · have hcut : (cutoff75 ((b+e)*u):ℝ) ≤ w := by
        rw [cutoff75,if_pos hS]
        push_cast
        linarith only [hw150]
      obtain ⟨L,hL,hs,plan⟩ := feasibleSharp75 hcut hw' htw
      exact closeLow67 hB hodd h3d hod hcd hCong hw0 h5 (by omega) hL he hYlow (hRatio L hs) plan
  · have H := largeTernHeight66 p q a b c d t u e hp.one_lt hq.pos hheight hlarge hx hy
    rw [Nat.mul_assoc,Nat.mul_comm u (b+e)] at H
    omega

theorem cap6u3 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p^4) :
    d < 119 := cap76 h hpmin hheight (by decide)

theorem none76 : remaining75.filter (fun d => decide (d<119)) = [] := by decide +kernel

/-- None of the twelve values survives, even without the lower height. -/
theorem excludeTwelve76 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p^4)
    (hd : d ∈ remaining75) : False := by
  have H : d ∈ remaining75.filter (fun x => decide (x<119)) := List.mem_filter.mpr ⟨hd,decide_eq_true (cap6u3 h hpmin hheight)⟩
  rw [none76] at H
  exact List.not_mem_nil H

/-- Uniform strict lower bound. No exceptional (b,u,d) tuples. -/
theorem inverse76 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(2*b/3) < 2^a := by
  by_contra! hh
  obtain ⟨rfl,rfl,hd,_⟩ := frontier75 h hpmin hca hu15 hh
  exact excludeTwelve76 h hpmin hh hd

theorem exponent76 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    (125*u+147)*b < 75*d := by
  have H := transfer75 h hpmin hca (inverse76 h hpmin hca hu15)
  obtain ⟨h6,_,_⟩ := inputs75 h hca hu15
  obtain ⟨m,rfl⟩ := h6
  rw [show 2*(6*m)/3=4*m by omega] at H
  nlinarith only [H]

end Stage76
#print axioms Stage76.cap76
#print axioms Stage76.excludeTwelve76
#print axioms Stage76.inverse76
#print axioms Stage76.exponent76
