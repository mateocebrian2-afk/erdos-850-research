import SizeGap115
import EvenOrder115

/-! A common period on the two endpoint moduli. Quantitative bounds
including the possible losses at 2 or 3. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2300000

theorem dataGap115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    let n := num112 x y 1
    let d := den112 x y 1
    let N := num112 x y 0*num112 x y 2
    let F := N.gcd (n-d)
    let C := n.gcd (u-v+(v-u))
    let A := restGap115 n (u-v+(v-u))
    let B := restGap115 N (2*u+v)
    let R := restGap115 N (n-d)
    let T := R.gcd (2*n+d)
    ∃ g H : ℕ, x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧
      6≤g ∧ 0<H ∧ 0<N ∧ d<n ∧ n.Coprime N ∧
      (∀ p : ℕ, p.Prime → p∣N → p∣n-d) ∧
      F=N.gcd H ∧ C=n.gcd (g^2) ∧ R=B*T ∧
      (∀ p : ℕ, p.Prime → p∣T → p=3) ∧
      (3<T → 3∣n-d ∧ ¬9∣n-d) ∧
      u*(n+d)*g^2<2*N ∧ u^2*g^2*(H/F)<2*R ∧ u^2*(g^2/C)*(H/F)<4*A*B := by
  obtain ⟨g,d,n,H,L,Q,hg,hd,hdn,hH,hl,hQ,hcn,_,_,ex,ey,en,ev,eX,eY,eQ,_,eg,_,_,hin,hout,_⟩ :=
    supportAlt112 hx hxy hs hu hv hc he
  obtain ⟨hn',hd',eN⟩ := bridgeReverse114 hx hxy hs hu hv hc he hg hd hH hcn ex ey ev eX eY
  dsimp only
  rw [←hn',←hd']
  let N := num112 x y 0*num112 x y 2
  change Q=N ∨ Q=2*N at eN
  have hnN : n.Coprime N := by
    rw [hn']
    exact (separate112 hx hxy hs (by decide : 1≤2) (by decide : 0≤2) (by decide)).1.mul_right
      (separate112 hx hxy hs (by decide : 1≤2) (by decide : 2≤2) (by decide)).1
  have huN : u.Coprime N := (unitReverse114 hx hxy hs hu hv hc he (by decide : 0≤2)).mul_right
    (unitReverse114 hx hxy hs hu hv hc he (by decide : 2≤2))
  have hun : u.Coprime n := hn' ▸ unitReverse114 hx hxy hs hu hv hc he (by decide : 1≤2)
  have heq : n-d=u*H := by omega
  have hp (p : ℕ) (hpp : p.Prime) (hpN : p∣N) : p∣n-d := by
    have hh : N∣Q := eN.elim (fun h => h ▸ dvd_refl _) (fun h => by rw [h];exact dvd_mul_left _ _)
    rw [heq]
    exact dvd_mul_of_dvd_right (hout p hpp (Or.inr (hpN.trans hh))) _
  have hN : 0<N := by omega
  have h6 := sixDual113 hx hxy hs hg ex (fun p h h' => hin p h (Or.inl h'))
  have hF : N.gcd (n-d)=N.gcd H := by
    rw [heq,Nat.gcd_comm N,huN.gcd_mul_left_cancel,Nat.gcd_comm]
  have hC : n.gcd (u-v+(v-u))=n.gcd (g^2) := by
    have hh : (u*d^2)*g^2+v*1 ≡ u*1 [MOD n] := by
      rw [mul_one,mul_one,eg]
      simpa only [zero_add] using (dvd_mul_left n L).modEq_zero_nat.add_right u
    rw [Nat.gcd_comm n,Nat.gcd_comm n,
      gcdReverse114 (hun.mul_left (hcn.pow_left 2)) (Nat.coprime_one_left _) hh]
  obtain ⟨hT,hpT,h9⟩ := stripGap115 hdn hN hnN hp
  have hE := (centerReverse114 hx hxy hs hu hv hc he (m:=N) (dvd_refl _)).2.1
  rw [←hn',←hd',Nat.gcd_comm _ N,Nat.gcd_comm _ N] at hE
  rw [hE,hF] at hT
  have hq : u*(n+d)*g^2<2*N := by omega
  obtain ⟨hR,h1,h2⟩ := sizeGap115 hN hu hd hH hg en hq hF hT (Nat.gcd_dvd_right _ _) hC
  rw [←hF] at h1 h2
  exact ⟨g,H,ex,ey,en,h6,hH,hN,hdn,hnN,hp,hF,hC,hR,hpT,h9,hq,h1,h2⟩

end Stage115
