import BaseOdd109

/-! Extract an unchanged odd endpoint prime unless the power base is 1+3·2^u. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 1900000

/-- Local constraints used by the independent residue sieve. -/
def localOdd109 (q K B p : ℕ) : Prop :=
  (p∣q → p%8=1 ∨ p%8=7) ∧
  ∃ z : ℕ, z<p ∧ (2*B+K)%p=((K+2)*z^2)%p ∧
    ((z*B)^2%p=1 → z^2%p=1) ∧ (z^2%p=1 → p∣K+3)

private theorem sideOdd109 {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (t+1)^2%p=1 ↔ p∣t*(t+2) := by
  rw [show (t+1)^2=t*(t+2)+1 by ring]
  have h : 1%p=1 := Nat.mod_eq_of_lt hp.one_lt
  calc
    _ ↔ 1 ≡ t*(t+2)+1 [MOD p] := by unfold Nat.ModEq;rw [h,eq_comm]
    _ ↔ _ := by
      rw [Nat.modEq_iff_dvd' (Nat.le_add_left _ _),Nat.add_sub_cancel]

theorem fixedEndpointOdd109 {x y T K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=T*block95 x) (hT : T=K+2) (ho : ¬2∣T)
    (hc : (¬3∣K ∧ ¬freeSix107 (y/x) ((y+2)/(x+2)) (T+1) ((y+1)/(x+1)) K T)
      ∨ (∃ p a : ℕ, p.Prime ∧ 0<a ∧ K=p^a)) :
    (∃ i p : ℕ, (i=0 ∨ i=2) ∧ p.Prime ∧ p≠2 ∧ p∣x+i ∧
      ¬p∣T+1 ∧ (y+i).factorization p=(x+i).factorization p) ∨
    (∃ q a b u : ℕ, 1<q ∧ 0<a ∧ a<b ∧ K=q^a ∧ (y+1)/(x+1)=q^b ∧
      Odd b ∧ (q%5=2 ∨ q%5=3) ∧ q=3*2^u+1 ∧ 3∣x+1 ∧
      (K%5=1 ∨ K%5=4) ∧ 9∣2*q^b+K ∧
      ∀ p : ℕ, p.Prime → p≠2 → localOdd109 q K (q^b) p) := by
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
  by_cases hn : ∀ p : ℕ, p.Prime → p≠2 → p∣x*(x+2) → p∣K+3
  · have hk5 : ¬5∣K := by intro hf;have := hp 5 Nat.prime_five hf;omega
    have hb5 : ¬5∣q^b := by
      intro hf
      exact hk5 (hk'.symm ▸ dvd_pow (Nat.prime_five.dvd_of_dvd_pow hf) ha.ne')
    have h5 := nonsquareOdd109 hw hk5 hb5 heq hn
    obtain ⟨hbodd,hq5,u,hu⟩ := thinOdd109 hq hk' heq (by omega) h5 hn
    have h3 : 3∣x+1 := by
      by_contra hf
      have hh := hn 3 Nat.prime_three (by decide)
        (Nat.prime_three.dvd_mul.mpr (by omega))
      omega
    right
    rw [hB,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
    refine ⟨q,a,b,u,hq,ha,hab,hk',rfl,hbodd,hq5,hu,h3,?_,?_,?_⟩
    · have h : K%5=0 ∨ K%5=1 ∨ K%5=4 := by
        rw [hw,pow_two,Nat.mul_mod]
        have := Nat.mod_lt w (by decide : 0<5)
        generalize w%5=r at *
        interval_cases r <;> decide
      omega
    · rw [heq]
      exact dvd_mul_of_dvd_right (show 3^2∣(x+1)^2 from pow_dvd_pow_of_dvd h3 _) _
    intro p hpp hp2
    have hz' : (x+1)%p ≡ x+1 [MOD p] := Nat.mod_mod _ _
    have hy' := (hz'.mul_right (q^b)).pow 2
    rw [←hB] at hy'
    refine ⟨fun h => hp p hpp (by rw [hk'];exact dvd_pow h ha.ne'),(x+1)%p,
      Nat.mod_lt _ hpp.pos,?_,?_,?_⟩
    · rw [heq]
      exact ((hz'.pow 2).mul_left (K+2)).symm
    · intro hy1
      rw [show ((x+1)%p*q^b)^2%p=(y+1)^2%p from hy',sideOdd109 hpp] at hy1
      rw [show ((x+1)%p)^2%p=(x+1)^2%p from hz'.pow 2,sideOdd109 hpp]
      exact hpp.dvd_mul.mpr ((hpp.dvd_mul.mp hy1).imp
        (hs 0 (by decide) p hpp).mpr (hs 2 (by decide) p hpp).mpr)
    · rw [show ((x+1)%p)^2%p=(x+1)^2%p from hz'.pow 2,sideOdd109 hpp]
      exact hn p hpp hp2
  left
  push_neg at hn
  obtain ⟨p,hpp,hp2,hph,hpe⟩ := hn
  have hpt : ¬p∣T+1 := by rwa [show T+1=K+3 by omega]
  obtain ⟨A,C,ha',hc',_,hA,hC,_,_,hsA,hsC⟩ := rowsSymbol107 hx hxy hs hm ht
  rcases hpp.dvd_mul.mp hph with hpx|hpx
  · refine ⟨0,p,Or.inl rfl,hpp,hp2,hpx,hpt,?_⟩
    rw [add_zero,add_zero,hA,Nat.factorization_mul hx.ne' (by omega : A≠0),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
        (show ¬p∣A from fun h => hpt (hsA p hpp h).2),add_zero]
  refine ⟨2,p,Or.inr rfl,hpp,hp2,hpx,hpt,?_⟩
  rw [hC,Nat.factorization_mul (by omega : x+2≠0) (by omega : C≠0),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (show ¬p∣C from fun h => hpt (hsC p hpp h).2),add_zero]

end Stage109
