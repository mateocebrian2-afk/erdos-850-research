import JoinGap115

/-! Every match forces two simultaneous lower bounds. The endpoint
excess and the central order together realize a large exact index. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2300000

theorem mainGap115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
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
    ∃ k g H : ℕ, 0<k ∧ (∀ f : ℕ, n^f ≡ d^f [MOD N] ↔ k∣f) ∧
      R=Nat.lcm B k ∧ (Odd N ∨ 4∣n-d → k=R) ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ 6≤g ∧
      18*u^2<R ∧ (¬3∣n-d ∨ 9∣n-d → 6*u^2<B) ∧
      u^2*g^2*(H/F)<2*R ∧
      u^2*(g^2/C)*(H/F)<4*A*B ∧ u^2*(g^2/C)*(H/F)<2*A*k := by
  intro n d N F C A B R
  obtain ⟨g,H,ex,ey,en,h6,hH,hN,hdn,hnN,hp,hF,hC,hR,_,h9,hq,h1,h2⟩ :=
    dataGap115 hx hxy hs hu hv hc he
  obtain ⟨k,hk,hper,hRk,hs',hdv⟩ := joinGap115 hN hdn hnN hp hR
  change F=N.gcd H at hF
  change C=n.gcd (g^2) at hC
  change R=B*(R.gcd (2*n+d)) at hR
  change u^2*g^2*(H/F)<2*R at h1
  have hf : 0<F := Nat.gcd_pos_of_pos_left _ hN
  have hfd : F∣H := by rw [hF];exact Nat.gcd_dvd_right _ _
  have hcg : C∣g^2 := by rw [hC];exact Nat.gcd_dvd_right _ _
  have eA : C*A=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eR : F*R=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hHf : 0<H/F := Nat.div_pos (Nat.le_of_dvd hH hfd) hf
  have h18 : 18*u^2<R := by
    have hg2 : 36≤g^2 := Nat.pow_le_pow_left h6 2
    have hh := (Nat.mul_le_mul_left (u^2) hg2).trans_lt
      ((Nat.le_mul_of_pos_right _ hHf).trans_lt h1)
    omega
  refine ⟨k,g,H,hk,hper,hRk,hs',ex,ey,en,h6,h18,?_,h1,h2,?_⟩
  · intro h
    have ht : R.gcd (2*n+d) ≤ 3 := by
      by_contra! hgt
      obtain ⟨h3,h9'⟩ := h9 hgt
      exact h.elim (fun h => h h3) (fun h => h9' h)
    have hh := Nat.mul_le_mul_left B ht
    omega
  have hn : 0<n+d := by change d<n at hdn;omega
  have hkr := Nat.le_of_dvd (Nat.mul_pos hk hn) hdv
  have hq' : u*g^2<2*F*k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=n+d)
    calc
      _ = u*(n+d)*g^2 := by ring
      _ < 2*N := hq
      _ = 2*F*R := by rw [←eR,mul_assoc]
      _ ≤ 2*F*(k*(n+d)) := Nat.mul_le_mul_left _ hkr
      _ = _ := by ring
  have hnd : u*H≤n := by change n=d+u*H at en;omega
  apply Nat.lt_of_mul_lt_mul_left (a:=C*F)
  calc
    _ = u*H*(u*g^2) := by
      conv => rhs;rw [←Nat.mul_div_cancel' hfd,←Nat.mul_div_cancel' hcg]
      ring
    _ < u*H*(2*F*k) := Nat.mul_lt_mul_of_pos_left hq' (Nat.mul_pos hu hH)
    _ ≤ n*(2*F*k) := Nat.mul_le_mul_right _ hnd
    _ = _ := by rw [←eA];ring

end Stage115
