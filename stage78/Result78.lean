import Setup78
import Joint0x78
import Joint1x78
import Joint2x78
import Joint3x78
import Joint4x78
import Joint5x78
import Joint6x78
import Joint7x78

namespace Stage78
open Real Cubic850

theorem cover78 {p b d : ℕ} {y z : ℤ} {x v h : ℝ} (w : Window78 p b d y z x v h) :
    False := by
  rcases le_total x (12.7*h) with h1|h1
  · exact zone0x78 w w.hlo h1
  rcases le_total x (14.6*h) with h2|h2
  · exact zone1x78 w h1 h2
  rcases le_total x (15.665*h) with h3|h3
  · exact zone2x78 w h2 h3
  rcases le_total x (16.4*h) with h4|h4
  · exact zone3x78 w h3 h4
  rcases le_total x (18.3*h) with h5|h5
  · exact zone4x78 w h4 h5
  rcases le_total x (20.6*h) with h6|h6
  · exact zone5x78 w h5 h6
  rcases le_total x (26*h) with h7|h7
  · exact zone6x78 w h6 h7
  exact zone7x78 w h7 (by linarith only [w.hsum,w.hvlo,w.posH])

/-- Eight polynomial identities exclude the full band 6d ≤ 95b.
    No upper height assumption, Matveev or external order computation
    is used beyond the explicit prime threshold. -/
theorem cubic78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu3 : u=3) :
    95*b < 6*d := by
  by_contra! hd
  obtain ⟨y,z,hy,hz,he,h3,h27,hy0,hz0,hlo,hvlo,hsum,hd0⟩ :=
    setup78 h hpmin hca hu3 hd
  obtain ⟨hp,_,_,_,_,_,_,hb,_⟩ := h
  exact cover78 (p:=p) (b:=b) (d:=d) (y:=y) (z:=z)
    (x:=log |(y:ℝ)|) (v:=log |(z:ℝ)|) (h:=(d:ℝ)*log p/95)
    ⟨hp,hpmin,hb,hd,hd0,hy,hz,he,h3,h27,hy0,hz0,rfl,rfl,rfl,hlo,hvlo,hsum⟩

theorem sixCubic78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu3 : u=3) (hb : b=6) :
    97 ≤ d := by
  have H := cubic78 h hpmin hca hu3
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb0,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,_,_,_,hd6,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb0 (by omega) hr hu ho ht hx hy
  omega

end Stage78
#print axioms Stage78.cover78
#print axioms Stage78.cubic78
#print axioms Stage78.sixCubic78
