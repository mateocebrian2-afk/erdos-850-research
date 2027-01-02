import Recover113

/-! Equivalence for each primitive positive rational step. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

def match113 (u v : ℕ) :=
  ∃ x y : ℕ, 0<x ∧ x<y ∧ (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ∧ v*(y-x)=u*block95 x

theorem data113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ d L n Q H g : ℕ, Test113 u v d L n Q H (g^2) ∧
      x+1=d*g ∧ y+1=n*g ∧
      (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣2*u+v) ∧
      lifts113 u d n Q (g^2) n Q := by
  obtain ⟨g,d,n,H,L,Q,hg,hd,_,hH,hl,_,hcn,_,_,ex,ey,en,ev,eX,eY,eQ,_,_,_,_,hin,hout,hn,hq⟩ :=
    supportAlt112 hx hxy hs hu hv hc he
  have t : Test113 u v d L n Q H (g^2) :=
    ⟨hd,hl,hH,pow_pos hg _,hcn,ev,en,eQ,
      fun p hp h => dvd_pow (hin p hp h) (by decide),hout⟩
  refine ⟨d,L,n,Q,H,g,t,ex,ey,hn,hq,(exact113 hu t).mpr ?_⟩
  rw [←mul_pow,←mul_pow,←ex,←ey,←eX,←eY]
  constructor <;> ring

theorem main113 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) :
    match113 u v ↔ ∃ d L n Q H g a b : ℕ, Test113 u v d L n Q H (g^2) ∧
      (∀ p : ℕ, p.Prime → p∣n → p∣u-v+(v-u)) ∧
      (∀ p : ℕ, p.Prime → p∣Q → p∣2*u+v) ∧
      a∣n ∧ b∣Q ∧ d^2*g^2≤a*b ∧ L*H<a*b ∧ lifts113 u d n Q (g^2) a b := by
  constructor
  · rintro ⟨x,y,hx,hxy,hs,he⟩
    obtain ⟨d,L,n,Q,H,g,t,_,_,hn,hq,hl⟩ := data113 hx hxy hs hu hv hc he
    obtain ⟨_,hb,hc'⟩ := budget113 hu t
    exact ⟨d,L,n,Q,H,g,n,Q,t,hn,hq,dvd_refl _,dvd_refl _,hb.le,hc',hl⟩
  rintro ⟨d,L,n,Q,H,g,a,b,t,_,_,ha,hb,h1,h2,hl⟩
  have hf : lifts113 u d n Q (g^2) n Q := by
    by_contra hn
    rcases partial113 hu t ha hb hl hn with h|h
    · exact h.not_ge h1
    exact h2.not_ge h
  obtain ⟨x,y,hx,hxy,_,_,hs,he⟩ := recover113 hu t hf
  exact ⟨x,y,hx,hxy,hs,he⟩

end Stage113
