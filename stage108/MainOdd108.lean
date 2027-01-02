import ResidueOdd108
import RankOdd108
import BudgetOdd108

/-! An exceptional odd step forces a square K, the modulus 48,
and a lower bound on both endpoint rises growing with K. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1900000

theorem exceptionalOdd108 {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    T%48=3 ∧ (∀ p : ℕ, p.Prime → p∣K → p%8=1 ∨ p%8=7) ∧
    (∃ w Z : ℕ, K=w^2 ∧ x+1=w*Z ∧ w.Coprime Z) ∧
    ∀ n : ℕ, 2^(n+2)≤K →
      K^(n+1)<(y+1)/(x+1) ∧ K^n<(x+1)^2 ∧ (x+2)*(2+2*T)^n<y+2 ∧
      ∀ u v : ℕ, y∣x^(u+1) → y+2∣(x+2)^(v+1) →
        n<u ∧ n<v ∧ n*(u+v)<u*v := by
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨B,hb,hB,he,_⟩ := central107 hx hxy hs hm ht
  have heq : 2*B+K=(K+2)*(x+1)^2 := by rw [hT] at he;omega
  have hk : 0<K := by omega
  have hkb : K<B := by
    have := Nat.mul_le_mul_left (K+2) (show 4≤(x+1)^2 by nlinarith)
    omega
  have hh : ∃ q a b : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ B=q^b := by
    rcases hc with ⟨h3,hn⟩|⟨p,a,hp,ha,hk'⟩
    · rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hn
      exact rankOdd108 hx hxy hs hd ht hT ho h3 hB hn
    obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
    obtain ⟨_,_,_,b,_,hB'⟩ := oddCenter107 hx hxy hs hm ht ho hq hp ha (by rwa [←hk'])
    have hbb := Nat.mul_left_cancel (show 0<x+1 by omega) (hB.symm.trans hB')
    exact ⟨p,a,b,hp.one_lt,ha,(Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rwa [←hk',←hbb]),hk',hbb⟩
  obtain ⟨q,a,b,hq,ha,hab,hk',rfl⟩ := hh
  obtain ⟨⟨w,Z,hw,hz,hcop,_⟩,hp⟩ := splitOdd108 hq ha hab hk' (by omega) heq
  have h48 := modulusOdd108 hw hp
  refine ⟨by omega,hp,⟨w,Z,hw,hz,hcop⟩,?_⟩
  intro n hn
  obtain ⟨hsides,hpow⟩ := sidesOdd108 hx hxy ht hT hk' hq (by omega) ha (by omega) hB hn
  rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  refine ⟨hpow,?_,hsides,fun _ _ hu hv =>
    harmonicOdd108 hx hxy ht (hm 0 (by decide)) (hm 2 (by decide)) hsides hu hv⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=K)
  rw [←pow_succ']
  have hk2 : 2≤K := (by norm_num : 2≤2^2).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 2≤n+2)).trans hn)
  linarith only [hpow,heq,Nat.mul_le_mul_right ((x+1)^2) hk2,hk]

theorem fullOdd108 {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (h3 : ¬3∣K) (h48 : T%48≠3) :
    freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T := by
  by_contra hn
  exact h48 (exceptionalOdd108 hx hxy hs hd ht hT ho (Or.inl ⟨h3,hn⟩)).1
end Stage108
