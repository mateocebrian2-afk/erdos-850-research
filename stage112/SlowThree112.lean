import FourThree112

/-! A central quotient with at most two excess binary digits leaves
a finite list for each normalized step. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem slowThree112 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : y+1∣4*(x+1)^3) :
    ∃ k : ℕ, 124≤k ∧ 4*(x+1)^3=(y+1)*k ∧ (4∣k ∨ 1159≤k) ∧
      ∀ p : ℕ, p.Prime → p∣x*(x+2) → p∣k-4 := by
  by_cases hd' : y+1∣(x+1)^3
  · obtain ⟨k,hk,hk31,hpall⟩ := smallCenter111 hx hxy hs hd'
    refine ⟨4*k,by omega,by rw [hk];ring,Or.inl (dvd_mul_right _ _),?_⟩
    intro p hp hpx
    rw [show 4*k-4=4*(k-1) by omega]
    exact dvd_mul_of_dvd_right (hpall p hp hpx) _
  have hx2 : 2∣x+1 := by
    by_contra h2
    have h2y := mt (hs 1 (by decide) 2 Nat.prime_two).mpr h2
    have hc : Nat.Coprime 4 (y+1) := (Nat.prime_two.coprime_iff_not_dvd.mpr h2y).pow_left 2
    exact hd' (hc.symm.dvd_of_dvd_mul_left hd)
  obtain ⟨k,hk⟩ := hd
  have hk4 : k≠4 := by
    intro h
    rw [h,mul_comm (y+1)] at hk
    exact hd' ⟨1,by simpa using Nat.eq_of_mul_eq_mul_left (by decide : 0<4) hk⟩
  let d := k-4+(4-k)
  have hd0 : 0<d := by unfold d;omega
  have hpall (p : ℕ) (hp : p.Prime) (hpx : p∣x*(x+2)) : p∣d := by
    have hpd : p∣y-x := by
      rcases hp.dvd_mul.mp hpx with h|h
      · exact Nat.dvd_sub ((hs 0 (by decide) p hp).mp h) h
      rw [show y-x=y+2-(x+2) by omega]
      exact Nat.dvd_sub ((hs 2 (by decide) p hp).mp h) h
    have hpy : ¬p∣y+1 := by
      intro hh
      have hh' := (hs 1 (by decide) p hp).mpr hh
      apply hp.not_dvd_one
      rcases hp.dvd_mul.mp hpx with h|h
      · simpa using Nat.dvd_sub hh' h
      simpa using Nat.dvd_sub h hh'
    have hP : p∣4*(x*(x+2)*(x+1)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpx _) _
    have hD := dvd_mul_of_dvd_right hpd 4
    have he : (y+1)*k+4*(y-x)=4*(x*(x+2)*(x+1))+(y+1)*4 := by
      linarith only [hk,show y-x+x=y by omega]
    have h1 := Nat.dvd_sub hP hD
    have h2 := Nat.dvd_sub hD hP
    have hkd : p∣(y+1)*d := by
      unfold d
      rw [mul_add,Nat.mul_sub,Nat.mul_sub]
      apply dvd_add
      · rwa [show (y+1)*k-(y+1)*4=4*(x*(x+2)*(x+1))-4*(y-x) by omega]
      rwa [show (y+1)*4-(y+1)*k=4*(y-x)-4*(x*(x+2)*(x+1)) by omega]
    exact (hp.dvd_mul.mp hkd).resolve_left hpy
  have hbig := (fourThree112 hx hxy hs hx2 hd0 hpall).1
  have hkl : 1159≤k := by unfold d at hbig;omega
  exact ⟨k,by omega,hk,Or.inr hkl,by rwa [show k-4=d by unfold d;omega]⟩

end Stage112
