import Align100
import UpperWindow100

/-! Implications for triples. The first statements require no analytic
or Diophantine input. The final statement lists all external inputs. -/
namespace Stage100
open Stage95 Stage96 Stage98 Stage99
set_option maxHeartbeats 2400000

def endpoint100 (x y : ℕ) : Prop :=
  ∃ e : ℕ, 2≤e ∧
    ((x∣y ∧ x+2=2^e*Nat.gcd (x+2) (y+2)) ∨
     (x+2∣y+2 ∧ x=2^e*Nat.gcd x y))

theorem endpointRank100 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : relation99 x y) : endpoint100 x y := by
  obtain ⟨X,Y,A,B,a,b,c,d,u,v,ho,hA,hB,hA4,hB4,hab,_,_,hc,hd,hu,hv,oa,ob,_,hcd,_,
    ex,ey,ex2,ey2,he,hf,_,_,_,_,_,hg,_⟩ := reducedFive99 hx hxy hm hs hr
  have oA := Nat.odd_iff.mpr (by omega : A%2=1)
  have hd2 := (unitIndices100 hA hB hA4 hB4 hab oa ob hc hd hu hv hcd he hf hg).1
  have hdA := (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
    (minusIndex100 hA hB hab oA hB4 hd hf)).trans_lt (Nat.totient_lt A hA)
  have ht := (oppositeLeft100 hA hB hA4 hB4 oa ob hc hd2 hv hcd he hf).1
  rcases aligned100 hA hB oA hB4 oa ob hd2 hdA hu hcd he hf ht ex ey ex2 ey2 with
    ⟨h,_,_,h1,h2⟩|⟨h,_,_,h1,h2⟩
  · rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨v,hv,Or.inl ⟨h1,h2⟩⟩
    omega
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  exact ⟨u,hu,Or.inr ⟨h1,h2⟩⟩

theorem endpointEscape100 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hr : relation99 x y) (hn : ¬endpoint100 x y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  by_contra ht
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  exact hn (endpointRank100 hx hxy hm (matchOfNoEscape96 hxy hd ht) hr)

theorem remaining100 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hr : relation99 x y)
    (hst : stormerOdd100) (hlm : lmn100) (hsq : squarePlus100)
    (hri : ribet100) (hmf : minusFermat100) :
    ∃ X Y A B a b c d u v : ℕ, ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X)) ∧
    1<A ∧ 1<B ∧ A%4=3 ∧ B%4=1 ∧ Nat.Coprime A B ∧
    3≤a ∧ 0<b ∧ 0<c ∧ 3≤d ∧ 2≤u ∧ 2≤v ∧ Odd a ∧ Odd b ∧ Odd c ∧
    X=2*A^a ∧ Y=2^(u+1)*A^b ∧ X+2=2^(v+1)*B^c ∧ Y+2=2*B^d ∧
    A^a+1=2^v*B^c ∧ B^d=2^u*A^b+1 ∧ same98 (X+1) (Y+1) ∧
    Nat.Coprime (a*d) (b*c) ∧ 2*a ∣ B.totient ∧ d ∣ A.totient ∧
    b*c+max (min a b) (min c d)<a*d ∧ 2^v<A ∧ min a b+1<d ∧
    9≤flipIndex99 a b c d u v ∧ Odd (flipIndex99 a b c d u v) ∧
    (∀ r : ℕ, 0<r → (A∣2^(v*r)-1 ↔ d∣r) ∧ (B∣2^(u*r)-1 ↔ a∣r)) ∧
    ((b<a ∧ d<c ∧ b+1<d ∧ (Odd d → d+1<a) ∧ (Even d → b=1)) ∨
     (a<b ∧ c<d ∧ a+1<d ∧ c+1<a ∧ Odd d)) := by
  obtain ⟨X,Y,A,B,a,b,c,d,u,v,ho,hA,hB,hA4,hB4,hab,ha,hb,hc,hd,hu,hv,oa,ob,
    hab',hcd,_,ex,ey,ex2,ey2,he,hf,h1,_,_,ht,hk,hg,_⟩ := reducedFive99 hx hxy hm hs hr
  have oA := Nat.odd_iff.mpr (by omega : A%2=1)
  have oB := Nat.odd_iff.mpr (by omega : B%2=1)
  obtain ⟨hd2,h⟩ := unitIndices100 hA hB hA4 hB4 hab oa ob hc hd hu hv hcd he hf hg
  have ha3 := h hst hlm
  have hidx := minusIndex100 hA hB hab oA hB4 hd hf
  have hdA := (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hidx).trans_lt (Nat.totient_lt A hA)
  obtain ⟨hlt,hclose⟩ := oppositeLeft100 hA hB hA4 hB4 oa ob hc hd2 hv hcd he hf
  have oc := oddRight100 hsq hA hB hB4 ha3 hc hv he
  have hh : ∀ i : ℕ, i≤2 → same98 (X+i) (Y+i) :=
    (normalSupport99 ⟨A,B,a,b,c,d,u,v,hA,hB,oA,oB,hab,ha,hb,hc,hd,by omega,by omega,
      hab',hcd,ex,ey,ex2,ey2,h1⟩).1
  have og : Odd (flipIndex99 a b c d u v) := by
    apply Nat.not_even_iff_odd.mp
    intro heven
    have := (flipParity99 oA oB hc (by omega) hcd ex ey ex2 ey2 hh
      (even_iff_two_dvd.mp heven)).2.2.1
    exact Nat.not_even_iff_odd.mpr oc this
  have := Nat.odd_iff.mp og
  refine ⟨X,Y,A,B,a,b,c,d,u,v,ho,hA,hB,hA4,hB4,hab,ha3,hb,hc,by omega,hu,hv,oa,ob,oc,
    ex,ey,ex2,ey2,he,hf,h1,ribetProducts100 hri hA hB oa ob hd hu hv he hf hab' hcd,
    plusIndex100 hA hB hab oA oB oa he,hidx,
    detGap100 hA hB ha hc hd hu hv he hf ht hk hdA,hlt,hclose,by omega,og,?_,
    direction100 hmf hA hB oA hB4 ha3 ob hd2 hdA hu hab' hcd he hf hlt hclose hk⟩
  intro r hr'
  have hp := exactPeriods100 hA hB oA hB4 oa ob hc hd hab' hcd he hf r hr'
  exact ⟨hp.1,hp.2.1⟩

end Stage100
