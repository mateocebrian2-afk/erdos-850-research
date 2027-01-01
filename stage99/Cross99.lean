import Orbit99
import RankDet99
import DetSquare99

/-! The two cross-products u*a and v*d bound both bases and all
exponents. There is no assumed bound on the starts. -/
namespace Stage99
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

theorem positiveCross99 {A B a b c d u v : ℕ} (hA : 1<A) (hc : 0<c)
    (_hu : 0<u) (hv : 0<v) (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    b*c<a*d := by
  have ha : 0<A^a := by positivity
  have hl : B^c≤A^a := by
    have := Nat.mul_le_mul_right (B^c) (Nat.one_lt_pow hv.ne' (by decide : 1<2))
    omega
  have hk : A^b<B^d := by
    rw [hf]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by positivity))
  apply (Nat.pow_lt_pow_iff_right hA).mp
  rw [pow_mul,pow_mul]
  have h := Nat.pow_lt_pow_left hk hc.ne'
  rw [←pow_mul B d c,mul_comm d c,pow_mul B c d] at h
  exact h.trans_le (Nat.pow_le_pow_left hl _)

theorem crossBounds99 {A B a b c d u v N : ℕ}
    (hA : 1<A) (hB : 1<B) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hu : 2≤u) (hv : 2≤v) (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (h1 : A^(min a b) ∣ 2^(v*d)-1) (h2 : B^(min c d) ∣ 2^(u*a)-1)
    (h3 : v*d≤N) (h4 : u*a≤N) :
    b*c<a*d ∧ 4*(a*d)≤N^2 ∧ A<2^N ∧ B<2^N := by
  have bound {t z r : ℕ} (ht : 1<t) (hr : 0<r) (hz : 0<z) (hle : z≤N)
      (hdv : t^r∣2^z-1) : t<2^N := by
    have hh := Nat.one_lt_pow hz.ne' (by decide : 1<2)
    have h := Nat.le_of_dvd (by omega : 0<2^z-1) ((dvd_pow_self t hr.ne').trans hdv)
    exact lt_of_lt_of_le (by omega : t<2^z) (Nat.pow_le_pow_right (by decide) hle)
  refine ⟨positiveCross99 hA hc (by omega) (by omega) he hf,?_,
    bound hA (by omega) (by positivity) h3 h1, bound hB (by omega) (by positivity) h4 h2⟩
  rw [pow_two,show 4*(a*d)=(2*a)*(2*d) by ring]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ hu).trans h4) ((Nat.mul_le_mul_right _ hv).trans h3)

theorem reducedFive99 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : relation99 x y) :
    let t := reducedStep96 x y m
    ∃ X Y A B a b c d u v : ℕ, ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X)) ∧
    1<A ∧ 1<B ∧ A%4=3 ∧ B%4=1 ∧ Nat.Coprime A B ∧
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 2≤u ∧ 2≤v ∧ Odd a ∧ Odd b ∧
    Nat.Coprime a b ∧ Nat.Coprime c d ∧ b*c<a*d ∧
    X=2*A^a ∧ Y=2^(u+1)*A^b ∧ X+2=2^(v+1)*B^c ∧ Y+2=2*B^d ∧
    A^a+1=2^v*B^c ∧ B^d=2^u*A^b+1 ∧ same98 (X+1) (Y+1) ∧
    adjacent98 x y=t*B^(min c d) ∧ adjacent98 (x+1) (y+1)=t*A^(min a b) ∧
    A^(min a b) ∣ 2^(v*d)-1 ∧ B^(min c d) ∣ 2^(u*a)-1 ∧
    (let G := Nat.gcd (X+1) (Y+1)
     let g := flipIndex99 a b c d u v
     8≤g ∧ 2^g ≡ 1 [MOD G] ∧ orbit99 G g (A^2) ∧ orbit99 G g B) := by
  obtain ⟨X,Y,A,B,a,b,c,d,u,v,ho,hA,hB,oA,oB,hab,ha,hb,hc,hd,hu,hv,hab',hcd,
    ex,ey,ex2,ey2,he,hf,h1,h2,h3,_⟩ := rankDet99 hx hxy hm hs hr
  have hh : ∀ i : ℕ, i≤2 → same98 (X+i) (Y+i) :=
    (normalSupport99 ⟨A,B,a,b,c,d,u,v,hA,hB,oA,oB,hab,ha,hb,hc,hd,hu,hv,hab',hcd,
      ex,ey,ex2,ey2,h1⟩).1
  obtain ⟨hA4,oa,ob,hB4,hu2,hv2⟩ := normalSigns99 oA oB hu hcd ex ey ex2 ey2 hh
  obtain ⟨h4,h5,_⟩ := flipOrder99 oA oB oa ob he hf
  exact ⟨X,Y,A,B,a,b,c,d,u,v,ho,hA,hB,hA4,hB4,hab,ha,hb,hc,hd,hu2,hv2,oa,ob,hab',hcd,
    positiveCross99 hA hc hu hv he hf,ex,ey,ex2,ey2,he,hf,h1,h2,h3,h4,h5,
    sharedOrbit99 hA hB oA oB ha hc hu hv hab' hcd ex ey ex2 ey2 hh⟩

end Stage99
