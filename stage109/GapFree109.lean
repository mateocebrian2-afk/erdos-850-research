import SplitFree109
namespace Stage109
set_option maxHeartbeats 1300000

theorem gapFree109 {x t G U V m D Q d : ℕ} (hD : 0<D)
    (hE : t+1=G*U) (hm : U+3*V=(x+1)*m) (hq : 2≤Q) (hqm : Q∣m)
    (hqx : Q∣x+1) (hm2 : 2≤m) (hm3 : m<3*U) (hc : U.Coprime V)
    (hm' : G*m=3*(x+1)+d) (hgu : G*U=d*(x+1)+3) (hu : U≤D) :
    x+1<9*D^2 ∨ (t=3*(x+1)+2 ∧ Q=3 ∧ 3∣x+1) := by
  by_cases hx : x+1<9*D^2
  · exact Or.inl hx
  right
  have he : (d*m)*(x+1)+3*m=(3*U)*(x+1)+d*U := by
    linarith only [congrArg (m* ·) hgu,congrArg (U* ·) hm']
  have hDD : D≤D^2 := by nlinarith only [hD]
  have huX : U<x+1 := by omega
  have hd : d<3*U := by
    by_contra! h
    linarith only [he,Nat.mul_le_mul_right d (le_of_lt huX),
      Nat.mul_le_mul_right (x+1) h,Nat.mul_le_mul_right (d*(x+1)) hm2,hm2]
  have hdu : d*U<x+1 := by linarith only [hx,Nat.mul_le_mul hd.le hu,Nat.mul_le_mul_right D hu]
  have h3m : 3*m<x+1 := by omega
  have hdU : 3*m=d*U := by
    have := congrArg (·%(x+1)) he
    simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hdu,
      Nat.mod_eq_of_lt h3m] using this
  have hdm : d*m=3*U := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<x+1 by omega)
    omega
  have hmu : m=U := by
    rcases lt_trichotomy m U with h|h|h
    · linarith only [hdm,hdU,h,Nat.mul_le_mul_left d h.le]
    · exact h
    linarith only [hdm,hdU,h,Nat.mul_le_mul_left d h.le]
  have hd3 : d=3 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<U by omega)
    rw [←hdU,hmu]
  have hu3 : U∣3 := hc.dvd_of_dvd_mul_right
    ((Nat.dvd_add_right (dvd_refl U)).mp (by rw [hm,hmu];exact dvd_mul_left _ _))
  have hq3 := (Nat.dvd_prime Nat.prime_three).mp (hqm.trans (by rw [hmu];exact hu3 : m∣3))
  rw [hd3] at hgu
  have hqeq : Q=3 := hq3.resolve_left (by omega)
  rw [hqeq] at hqx
  exact ⟨by omega,hqeq,hqx⟩
end Stage109
