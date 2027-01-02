import ReducedEdge108

/-! A two-coefficient support test, with no restriction on the support size. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2600000

theorem compressEdge108 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) :
    let M := (y/x)*((y+2)/(x+2))
    let B := (y+1)/(x+1)
    ∃ G U V Z : ℕ, G=(t+1).gcd (x*(x+2)) ∧ t+1=G*U ∧ x*(x+2)=G*V ∧ U.Coprime V ∧
      4*M=G*Z ∧
      (∀ d : ℕ, d∣G → (d∣Z ↔ 4*U ≡ 3*V [MOD d])) ∧
      (∀ d : ℕ, d∣(x+1)^2 → (d∣2*B ↔ d∣U+3*V)) ∧
      (∀ l : ℕ, l.Prime → l∣M/G.gcd M → 4*U ≡ 3*V [MOD l]) ∧
      (∀ l : ℕ, l.Prime → l∣B → l∣U+3*V) ∧
      (t+1∣M → U∣(x-1)*(x+3) ∧ ∃ n : ℕ, U=3^n) ∧
      4*U≠3*V ∧ 2*(4*(U:ℤ)-3*V)+(x:ℤ)*(x+2)*(8*(U:ℤ)-V)≠0 ∧
      ∃ p q r : ℕ, p≠q ∧ p≠r ∧ q≠r ∧
        rise106 x y 0 p 4 ∧ rise106 x y 1 q 6 ∧ rise106 x y 2 r 4 ∧
        (rise106 x y 0 p 6 ∨ rise106 x y 2 r 6) ∧
        (let a := x.factorization p
         let b := (x+2).factorization r
         let k := (x+1).factorization q
         let F := 4*(U:ℤ)-3*V
         (p:ℤ)^a*(r:ℤ)^b ∣ F ∧
         (p:ℤ)^(2*a)*(r:ℤ)^(2*b) ∣ 2*F+(x:ℤ)*(x+2)*(8*(U:ℤ)-V) ∧
         q^(2*k)∣U+3*V ∧ U+3*V ≡ (2*U+V)*(x+1)^2 [MOD q^(4*k)]) := by
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  obtain ⟨G,U,V,hG,hu,_,hg,hE,hH,hc⟩ := normalizeEdge108 (t:=t) hx
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨A,C,hA,hC,_,ha,hc',h0,h2,hs0,hs2⟩ := rowsSymbol107 hx hxy hs hm ht
  obtain ⟨B,hB,hb,h1,hs1⟩ := central107 hx hxy hs hm ht
  obtain ⟨Z,hz,he,hb'⟩ := identityEdge108 hE hH h0 h2 h1
  obtain ⟨p,q,r,hpq,hpr,hqr,hp,hq,hr,hor⟩ := noLoss106 hx hxy hs hd
  obtain ⟨hf,hf'⟩ := pairEdge108 hx hxy ht hE hH hp hr hpr
  obtain ⟨hq0,hq1⟩ := liftCenterEdge108 (by omega : 0<B) hb hb' hq
  have hq2 := (pow_dvd_pow q (show 2≤2*(x+1).factorization q by
    have := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
    omega)).trans hq0
  have hsg (l : ℕ) (hl : l.Prime) (hlm : l∣A*C) : l∣G := by
    rw [hg]
    rcases hl.dvd_mul.mp hlm with hl'|hl'
    · obtain ⟨h0a,h0b⟩ := hs0 l hl hl'
      exact Nat.dvd_gcd h0b (dvd_mul_of_dvd_left h0a _)
    obtain ⟨h2a,h2b⟩ := hs2 l hl hl'
    exact Nat.dvd_gcd h2b (dvd_mul_of_dvd_right h2a _)
  have heA : y/x=A := by rw [ha,Nat.mul_div_cancel_left _ hx]
  have heB : (y+1)/(x+1)=B := by rw [hb,Nat.mul_div_cancel_left _ (by omega : 0<x+1)]
  have heC : (y+2)/(x+2)=C := by rw [hc',Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  dsimp only
  rw [heA,heB,heC]
  refine ⟨G,U,V,Z,hg,hE,hH,hc,hz,fun _ h => divisorEdge108 he h,
    fun _ h => divisorCenterEdge108 hH hb' h,?_,?_,smoothEdge108 hx6 hG hu hE hH hc h0 h2 hsg,
    nonzeroEdge108 hc hq.1 hq2,barrierEdge108 hx6 hH hc hu,p,q,r,hpq,hpr,hqr,hp,hq,hr,hor,
    hf,hf',hq0,hq1⟩
  · intro l hl hl'
    have hld := hl'.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right G (A*C)))
    exact (divisorEdge108 he (hsg l hl hld)).mp (excessEdge108 (by positivity) hl hz hl')
  intro l hl hl'
  exact (divisorCenterEdge108 hH hb' (dvd_pow (hs1 l hl hl') (by decide))).mp
    (dvd_mul_of_dvd_right hl' _)

end Stage108
