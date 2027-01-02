import Lift105

/-! Local forms at the three positions and pairwise coprimality
of the upper multiplicity excesses above three. -/
namespace Stage105
open Stage95
set_option maxHeartbeats 1500000

theorem factorLift105 {x y i : ℕ} (hx : 6≤x) (hxy : x<y) (hi : i≤2) :
    ∃ h : ℕ, (h+5=(x+i)^2 ∨ h=(x+i)^2+5*(x+i)+5 ∨ h+5*(x+i)=(x+i)^2+5 ∨ h+(x+i)^2=5) ∧
      form105 (x+1) (y+1) = (x+i)^3*h+(y+i)*(5*(x+1)^2-1) := by
  have hh : ∃ h : ℕ, (h+5=(x+i)^2 ∨ h=(x+i)^2+5*(x+i)+5 ∨ h+5*(x+i)=(x+i)^2+5 ∨ h+(x+i)^2=5) ∧
      (x+1)^5+5*(x+1)^2*(y+1)+(y+i) =
        (x+i)^3*h+(y+i)*(5*(x+1)^2)+(5*(x+1)^3+(y+1)) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact ⟨_,Or.inr (Or.inl rfl),by ring⟩
    · obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le (show 5≤(x+1)^2 by nlinarith)
      refine ⟨h,Or.inl (by omega),?_⟩
      linarith only [congrArg ((x+1)^3 * ·) hh]
    obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le (show 5*(x+2)≤(x+2)^2+5 by nlinarith)
    refine ⟨h,Or.inr (Or.inr (Or.inl (by omega))),?_⟩
    linarith only [congrArg ((x+2)^3 * ·) hh]
  obtain ⟨h,hh,he⟩ := hh
  refine ⟨h,hh,?_⟩
  have hu : 1≤5*(x+1)^2 := by nlinarith
  have hv := congrArg ((y+i) * ·) (Nat.sub_add_cancel hu)
  dsimp only at hv
  rw [mul_add,mul_one] at hv
  have hp : 0<y+i := by omega
  unfold form105
  omega

theorem pairExcess105 {x y : ℕ} (hxy : x<y) (hm : upperRad95 y∣y-x) :
    (part95 y x 3).Coprime (part95 (y+1) (x+1) 3) ∧
    (part95 y x 3 * part95 (y+1) (x+1) 3).Coprime (part95 (y+2) (x+2) 3) := by
  have hd (i : ℕ) : part95 (y+i) (x+i) 3 ∣ y+i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have he (i : ℕ) (hi : i≤2) (h : 2∣part95 (y+i) (x+i) 3) : 4∣y+i := by
    have hu := h.trans (hd i)
    have hv := (upperInclusion95 hxy).mpr hm i hi 2 Nat.prime_two hu
    have hg := Nat.dvd_gcd hu (hv.trans (dvd_pow_self _ (by decide : 3≠0)))
    have hh := mul_dvd_mul h hg
    unfold part95 at hh
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hh
    exact hh
  have adj (i : ℕ) : (part95 (y+i) (x+i) 3).Coprime (part95 (y+(i+1)) (x+(i+1)) 3) :=
    Nat.Coprime.of_dvd (hd i) (hd (i+1))
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+i)))
  refine ⟨adj 0,Nat.Coprime.mul_left ?_ (adj 1)⟩
  apply Nat.coprime_of_dvd
  intro p hp h0 h2
  have hv : p∣y := h0.trans (hd 0)
  have hh : p∣2 := (Nat.dvd_add_right hv).mp (h2.trans (hd 2))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
  have := he 0 (by decide) h0
  have := he 2 (by decide) h2
  omega
end Stage105
#print axioms Stage105.factorLift105
#print axioms Stage105.pairExcess105
