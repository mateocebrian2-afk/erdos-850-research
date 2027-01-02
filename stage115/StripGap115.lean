import Main114

/-! Exact correction for the endpoint gcd. All of its extra prime
divisors must be equal to three. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2300000

def restGap115 (a b : ℕ) := a / a.gcd b

theorem stripGap115 {n d N : ℕ} (hn : d<n) (hN : 0<N)
    (hcn : n.Coprime N)
    (hs : ∀ p : ℕ, p.Prime → p∣N → p∣n-d) :
    let F := N.gcd (n-d)
    let T := (restGap115 N (n-d)).gcd (2*n+d)
    N.gcd ((n-d)*(2*n+d))=F*T ∧
    (∀ p : ℕ, p.Prime → p∣T → p=3) ∧
    (3<T → 3∣n-d ∧ ¬9∣n-d) := by
  intro F T
  have hf : 0<F := Nat.gcd_pos_of_pos_left _ hN
  have hfn : F∣N := Nat.gcd_dvd_left _ _
  have hfd : F∣n-d := Nat.gcd_dvd_right _ _
  have hco : (N/F).Coprime ((n-d)/F) := Nat.coprime_div_gcd_div_gcd hf
  have hTN : T∣N :=
    (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hfn)
  have ht : 0<T := Nat.pos_of_dvd_of_pos hTN hN
  have hT : T∣2*n+d := Nat.gcd_dvd_right _ _
  have hg : (n-d).gcd T ∣ 3 := by
    let r := (n-d).gcd T
    have hr : r∣3*n := by
      rw [show 3*n=(n-d)+(2*n+d) by omega]
      exact dvd_add (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hT)
    exact (hcn.of_dvd_right ((Nat.gcd_dvd_right _ _).trans hTN)).symm.dvd_of_dvd_mul_right hr
  have hp (p : ℕ) (h : p.Prime) (hd : p∣T) : p=3 :=
    (Nat.prime_dvd_prime_iff_eq h Nat.prime_three).mp
      ((Nat.dvd_gcd (hs p h (hd.trans hTN)) hd).trans hg)
  refine ⟨?_,hp,?_⟩
  · have hh := Nat.gcd_mul_left F (N/F) (((n-d)/F)*(2*n+d))
    rw [Nat.mul_div_cancel' hfn,←mul_assoc,Nat.mul_div_cancel' hfd,
      Nat.gcd_comm (N/F),hco.symm.gcd_mul_left_cancel,Nat.gcd_comm (2*n+d)] at hh
    exact hh
  intro hgt
  obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd (show T≠1 by omega)
  rw [hp p hp' hpd] at hpd
  refine ⟨hs 3 Nat.prime_three (hpd.trans hTN),?_⟩
  intro hd
  obtain ⟨a,ha⟩ := hpd
  have ha1 : a≠1 := by omega
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ha1
  have hqt : q∣T := by rw [ha];exact dvd_mul_of_dvd_right hqa 3
  rw [hp q hq hqt] at hqa
  have ht9 : 9∣T := by rw [ha];exact Nat.mul_dvd_mul (dvd_refl 3) hqa
  exact (show ¬9∣(3:ℕ) by decide) ((Nat.dvd_gcd hd ht9).trans hg)

end Stage115
