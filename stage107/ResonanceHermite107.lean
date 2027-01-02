import BoundHermite107

/-! The only possible zero of a local coefficient would give three
polynomial quotients with a small-prime obstruction at one of the rows. -/
namespace Stage107
open Stage95 Stage96 Stage98 Stage106
set_option maxHeartbeats 2400000

theorem nonzeroHermite107 {x y L r : ℕ} (hx : 2≤x)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i)
    (hL : 0<L)
    (he : L*(2*(y+1)+3*(x+1)^5)=r*(block95 x)^2+L*(5*(x+1)^3)) :
    4*r≠15*L := by
  intro h
  have hh : 8*(y+1)+12*(x+1)^5=15*(block95 x)^2+20*(x+1)^3 := by
    apply Nat.eq_of_mul_eq_mul_left hL
    linarith only [he,congrArg (· * (block95 x)^2) h]
  obtain ⟨i,hi,h3,h4⟩ : ∃ i : ℕ, i≤2 ∧ ¬3∣x+i ∧ ¬4∣y+i := by
    by_cases h0 : ¬3∣x+0 ∧ ¬4∣y+0
    · exact ⟨0,by decide,h0⟩
    by_cases h1 : ¬3∣x+1 ∧ ¬4∣y+1
    · exact ⟨1,by decide,h1⟩
    exact ⟨2,by decide,by omega,by omega⟩
  unfold block95 at hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
  have h2 : 0≤k^2 := by positivity
  have h3' : 0≤k^3 := by positivity
  have h4' : 0≤k^4 := by positivity
  have h1 : 0≤k := by omega
  specialize hs i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · let c := 15*k^3 + 168*k^2 + 627*k + 782
    have hc : 40<c := by unfold c; omega
    apply boundHermite107 (by decide : 0<3) hs h3 h4 hc _ (by decide : 80∣240)
    · intro d hd ha hb
      have ha' := dvd_add (dvd_mul_of_dvd_left ha (15*(2+k)+78)) (dvd_mul_of_dvd_left hb 27)
      apply (Nat.dvd_add_right ha').mp
      convert hd using 1
      unfold c
      ring
    unfold c
    linarith only [hh]
  · let c := 15*k^4 + 168*k^3 + 672*k^2 + 1136*k + 696
    have hc : 40<c := by unfold c; omega
    apply boundHermite107 (by decide : 0<2) hs h3 h4 hc _ (by decide : 15∣240)
    · intro d hd ha hb
      let X := 2+k+1
      have ha' := dvd_add (dvd_mul_of_dvd_left ha (15*X^2)) (dvd_mul_of_dvd_left hb 4)
      apply (Nat.dvd_add_right ha').mp
      convert dvd_add hd (dvd_mul_of_dvd_left ha (12*X+30)) using 1
      unfold X c
      ring
    unfold c
    linarith only [hh]
  let c := 15*k^4 + 138*k^3 + 471*k^2 + 704*k + 392
  have hc : 40<c := by unfold c; omega
  apply boundHermite107 (by decide : 0<2) hs h3 h4 hc _ (by decide : 120∣240)
  · intro d hd ha hb
    let Z := 2+k+2
    have ha' := dvd_mul_of_dvd_left ha (15*Z^2+255)
    apply (Nat.dvd_add_right ha').mp
    convert dvd_add (dvd_add hd (dvd_mul_of_dvd_left ha (102*Z)))
      (dvd_mul_of_dvd_left hb 56) using 1
    unfold Z c
    ring
  unfold c
  linarith only [hh]

end Stage107
