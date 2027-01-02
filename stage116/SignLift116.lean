import OddLift116

/-! For an integral step u=D+1, the central sign condition is exactly
membership of minus one in the simultaneous prime image. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

def centerLift116 (D m : ℕ) :=
  ∃ n : ℕ, supported114 D n ∧ n ≡ 1 [MOD D+1] ∧ m∣n+D

theorem deepLift116 {D m : ℕ} (hD : 0<D) (hm : Odd m) (hc : D.Coprime m) :
    centerLift116 D m ↔
      ∀ h B : ℕ, ∃ n : ℕ, supported114 D n ∧ D^B∣n ∧
        n ≡ 1 [MOD D+1] ∧ m^h∣n+D := by
  constructor
  · rintro ⟨n,hs,he,hd⟩ h B
    have hh : D^2 ≡ 1 [MOD D+1] := by
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (show 1≤D^2 from pow_pos hD _)).mpr
      exact ⟨D-1,by
        have h1 := Nat.sub_add_cancel hD
        conv => lhs;lhs;lhs;rw [←h1]
        conv => rhs;lhs;lhs;rw [←h1]
        rw [show (D-1+1)^2=(D-1+1+1)*(D-1)+1 by ring,Nat.add_sub_cancel]⟩
    obtain ⟨j,hj,h1,h2⟩ := oddLift116 hm hc he hh hd h B
    refine ⟨_,⟨Nat.mul_pos (pow_pos hs.1 _) (pow_pos hD _),?_⟩,
      dvd_mul_of_dvd_right (pow_dvd_pow D (by omega)) _,h1,h2⟩
    intro p hp hpn
    rcases hp.dvd_mul.mp hpn with h|h
    · exact hs.2 _ hp (hp.dvd_of_dvd_pow h)
    exact hp.dvd_of_dvd_pow h
  intro hh
  obtain ⟨n,hs,_,he,hd⟩ := hh 1 1
  exact ⟨n,hs,he,by simpa only [pow_one] using hd⟩

theorem signLift116 {D m : ℕ} (hD : 0<D) (hm : 0<m)
    (hc : D.Coprime m) (hu : (D+1).Coprime m) :
    centerLift116 D m ↔ (-1 : (ZMod ((D+1)*m))ˣ) ∈ image114 ((D+1)*m) D := by
  let M := (D+1)*m
  have hM : 0<M := Nat.mul_pos (by omega) hm
  have hco : D.Coprime M := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right D)).mul_right hc
  constructor
  · rintro ⟨n,hs,he,hd⟩
    have hn : n.Coprime M := by
      apply Nat.coprime_of_dvd
      intro p hp hpn hpm
      exact hp.not_dvd_one (hco.gcd_eq_one ▸ Nat.dvd_gcd (hs.2 p hp hpn) hpm)
    have hmd : M∣n+D := hu.mul_dvd_of_dvd_of_dvd
      (((he.add_right D).dvd_iff (dvd_refl _)).mpr (by rw [add_comm])) hd
    obtain ⟨w,hw,ew⟩ := intoImage114 hs hn
    obtain ⟨v,hv,ev⟩ := intoImage114 (g:=D) ⟨hD,fun _ _ h => h⟩ hco
    have hw' : (-1 : (ZMod M)ˣ)*v=w := by
      apply Units.ext
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hmd
      rw [Nat.cast_add] at hh
      rw [Units.val_mul,ew,ev]
      simpa using (eq_neg_of_add_eq_zero_left hh).symm
    rw [show (-1 : (ZMod M)ˣ)=w/v from (by rw [←hw',mul_div_cancel_right])]
    exact (image114 _ _).div_mem hw hv
  intro hh
  obtain ⟨a,hs,_,he⟩ := fromImage114 hM hh
  have ha : M∣a+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,←he]
    simp
  have hd : M∣D*a+D := by
    simpa only [mul_add,mul_one] using dvd_mul_of_dvd_right ha D
  refine ⟨D*a,⟨Nat.mul_pos hD hs.1,fun p hp h => (hp.dvd_mul.mp h).elim id (hs.2 p hp)⟩,
    ?_,(dvd_mul_left _ _).trans hd⟩
  apply Nat.ModEq.add_right_cancel' D
  rw [add_comm 1]
  exact ((dvd_mul_right _ _).trans hd).modEq_zero_nat.trans (dvd_refl _).modEq_zero_nat.symm

end Stage116
