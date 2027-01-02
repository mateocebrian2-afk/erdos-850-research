import PowerGap116

/-! Simultaneous congruences at an exterior modulus. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

theorem outerGap116 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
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
      R=Nat.lcm B k ∧ x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ 6≤g ∧
      ∀ M : ℕ, M.Coprime (pool114 u v) → M∣y-x →
        M∣g*(H/F) ∧ M*M.gcd (x+1)∣(g^2/C)*(H/F) ∧
        u^2*M*g<2*R ∧ 3*u^2*M<R ∧
        u^2*M*M.gcd (x+1)<4*A*B ∧ u^2*M*M.gcd (x+1)<2*A*k := by
  intro n d N F C A B R
  obtain ⟨k,g,H,hk,hper,hR,_,ex,ey,en,h6,_,_,h1,h2,h3⟩ :=
    mainGap115 hx hxy hs hu hv hc he
  change x+1=d*g at ex
  change y+1=n*g at ey
  change n=d+u*H at en
  obtain ⟨g',H',ex',_,en',_,hH,_,_,_,_,hF,hC,_⟩ := dataGap115 hx hxy hs hu hv hc he
  have hd : 0<d := (row112 hx hxy hs hu hv hc he (by decide : 1≤2)).1
  have hgv : g=g' := Nat.mul_left_cancel hd (ex.symm.trans ex')
  have hHv : H=H' := Nat.mul_left_cancel hu (Nat.add_left_cancel (en.symm.trans en'))
  subst g' H'
  change F=N.gcd H at hF
  change C=n.gcd (g^2) at hC
  have hcg : C∣g^2 := by rw [hC];exact Nat.gcd_dvd_right _ _
  have hfd : F∣H := by rw [hF];exact Nat.gcd_dvd_right _ _
  have hE := (centerReverse114 hx hxy hs hu hv hc he (m:=N) (dvd_refl _)).2.1
  have hfe : F∣2*u+v := by
    have hh : F∣((n-d)*(2*n+d)).gcd N := Nat.dvd_gcd
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) (Nat.gcd_dvd_left _ _)
    change ((n-d)*(2*n+d)).gcd N=(2*u+v).gcd N at hE
    rw [hE] at hh
    exact hh.trans (Nat.gcd_dvd_left _ _)
  have hcD : C∣u-v+(v-u) := Nat.gcd_dvd_right _ _
  have hg : 0<g := by omega
  have hp : 0<g^2 := by positivity
  have hgC := Nat.div_pos (Nat.le_of_dvd hp hcg) (Nat.pos_of_dvd_of_pos hcg hp)
  have hHF := Nat.div_pos (Nat.le_of_dvd hH hfd) (Nat.pos_of_dvd_of_pos hfd hH)
  have ed : y-x=u*(g*H) := by
    apply Nat.add_right_cancel (m:=1)
    have h : y+1=x+1+u*(g*H) := by rw [ex,ey,en];ring
    omega
  refine ⟨k,g,H,hk,hper,hR,ex,ey,en,h6,?_⟩
  intro M hm hM
  unfold pool114 at hm
  simp only [Nat.coprime_mul_iff_right] at hm
  obtain ⟨⟨⟨hmu,hmv⟩,hmD⟩,hmE⟩ := hm
  have hmF := hmE.of_dvd_right hfe
  have hmC := hmD.of_dvd_right hcD
  have hmg : M∣g*(H/F) := by
    apply hmF.dvd_of_dvd_mul_left
    rw [mul_left_comm,Nat.mul_div_cancel' hfd]
    apply hmu.dvd_of_dvd_mul_left
    rwa [←ed]
  let s := M.gcd (x+1)
  have hsm : s∣M := Nat.gcd_dvd_left _ _
  have hsg : s∣g := by
    have hdv : d∣v := (row112 hx hxy hs hu hv hc he (by decide : 1≤2)).2.2.2.2.2.1
    apply ((hmv.of_dvd_left hsm).of_dvd_right hdv).dvd_of_dvd_mul_left
    rw [←ex]
    exact Nat.gcd_dvd_right _ _
  have hms : M*s∣(g^2/C)*(H/F) := by
    apply (hmC.mul_left (hmC.of_dvd_left hsm)).dvd_of_dvd_mul_left
    rw [←mul_assoc,Nat.mul_div_cancel' hcg,sq,mul_assoc,mul_comm g]
    exact Nat.mul_dvd_mul hmg hsg
  have hms' : u^2*M*s ≤ u^2*(g^2/C)*(H/F) := by
    rw [mul_assoc,mul_assoc (u^2) (g^2/C)]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hgC hHF) hms)
  have hm' : u^2*M*g<2*R := by
    calc
      _ ≤ u^2*(g*(H/F))*g := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hg hHF) hmg))
      _ = u^2*g^2*(H/F) := by ring
      _ < 2*R := h1
  refine ⟨hmg,hms,hm',?_,hms'.trans_lt h2,hms'.trans_lt h3⟩
  have hh := (Nat.mul_le_mul_left (u^2*M) h6).trans_lt hm'
  rw [mul_assoc]
  omega

end Stage116
