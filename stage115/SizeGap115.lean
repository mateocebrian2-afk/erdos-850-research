import StripGap115

/-! A quadratic lower bound for the full endpoint period and a
simultaneous size inequality for the two excesses. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2300000

theorem sizeGap115 {n d u N g H E D T : ℕ} (hN : 0<N) (hu : 0<u)
    (hd : 0<d) (_hH : 0<H) (hg : 0<g)
    (en : n=d+u*H) (eq : u*(n+d)*g^2<2*N)
    (hF : N.gcd (n-d)=N.gcd H) (hT : N.gcd E=N.gcd H*T)
    (hT' : T∣2*n+d) (hC : n.gcd D=n.gcd (g^2)) :
    let F := N.gcd H
    let C := n.gcd D
    let A := restGap115 n D
    let B := restGap115 N E
    let R := restGap115 N (n-d)
    R=B*T ∧ u^2*g^2*(H/F)<2*R ∧
    u^2*(g^2/C)*(H/F)<4*A*B := by
  intro F C A B R
  have hn : 0<n := by omega
  have hf : 0<F := Nat.gcd_pos_of_pos_left _ hN
  have hfn : F∣N := Nat.gcd_dvd_left _ _
  have hfd : F∣H := Nat.gcd_dvd_right _ _
  have hcg : C∣g^2 := by unfold C;rw [hC];exact Nat.gcd_dvd_right _ _
  have eA : C*A=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eB : F*T*B=N := by
    change N.gcd H*T*(N/N.gcd E)=N
    rw [←hT,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have eR : F*R=N := by
    unfold R restGap115
    rw [hF]
    exact Nat.mul_div_cancel' hfn
  refine ⟨Nat.eq_of_mul_eq_mul_left hf (by rw [eR,←eB];ring),?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=F)
    rw [←mul_assoc,mul_comm F,mul_assoc,Nat.mul_div_cancel' hfd,
      mul_left_comm F, eR]
    have h : u*H<n+d := by omega
    calc
      _ = u*(u*H)*g^2 := by ring
      _ < u*(n+d)*g^2 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h hu)
        (by positivity)
      _ < _ := eq
  have ht := Nat.le_of_dvd (show 0<2*n+d by omega) hT'
  have step : u*H*T<2*n*(n+d) := by
    calc
      _ ≤ u*H*(2*n+d) := Nat.mul_le_mul_left _ ht
      _ < n*(2*n+d) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ _ := by nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a:=C*F*T)
  calc
    _ = u*(u*H*T)*g^2 := by
      conv => rhs;rw [←Nat.mul_div_cancel' hfd,←Nat.mul_div_cancel' hcg]
      ring
    _ < u*(2*n*(n+d))*g^2 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left step hu) (by positivity)
    _ = 2*n*(u*(n+d)*g^2) := by ring
    _ < 2*n*(2*N) := Nat.mul_lt_mul_of_pos_left eq (by positivity)
    _ = _ := by rw [←eA,←eB];ring

end Stage115
