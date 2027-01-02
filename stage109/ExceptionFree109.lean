import Main108
namespace Stage109
open Stage95 Stage98 Stage106
set_option maxHeartbeats 1300000

theorem exceptionFree109 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=t*block95 x)
    (h3 : 3∣x+1) (he : t=3*(x+1)+2) : False := by
  let L := 3*x^2+2*x+1
  have heq : 2*(y+2)=(x+2)^2*L := by
    unfold block95 at ht
    rw [he] at ht
    unfold L
    linarith only [ht,show y-x+x=y by omega]
  have hl : 1<L := by unfold L; nlinarith
  obtain ⟨p,hp,hpl,hx2⟩ : ∃ p : ℕ, p.Prime ∧ p∣L ∧ p∣x+2 := by
    by_cases h : 2∣x
    · obtain ⟨p,hp,hpl⟩ := Nat.exists_prime_and_dvd (by omega : L≠1)
      refine ⟨p,hp,hpl,?_⟩
      have hp2 : p∣2*(y+2) := by rw [heq];exact dvd_mul_of_dvd_right hpl _
      rcases hp.dvd_mul.mp hp2 with h'|h'
      · exact h'.trans (by omega)
      exact (hs 2 (by decide) p hp).mpr h'
    have hh : Odd x := Nat.odd_iff.mpr (by omega)
    obtain ⟨k,hk⟩ := hh
    let N := 6*k^2+8*k+3
    have hl' : L=2*N := by unfold L N;rw [hk];ring
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show N≠1 by unfold N;omega)
    refine ⟨p,hp,by rw [hl'];exact dvd_mul_of_dvd_right hpn _,(hs 2 (by decide) p hp).mpr ?_⟩
    have hy : y+2=(x+2)^2*N := by rw [hl'] at heq;linarith only [heq]
    rw [hy]
    exact dvd_mul_of_dvd_right hpn _
  have h9 : p∣9 := by
    have he' : L+10*(x+2)=3*(x+2)^2+9 := by unfold L;ring
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hx2 (by decide : 2≠0)) 3)).mp
      (by rw [←he'];exact dvd_add hpl (dvd_mul_of_dvd_right hx2 10))
  have h3' := hp.dvd_of_dvd_pow (show p∣3^2 from h9)
  have he' := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3'
  rw [he'] at hx2
  omega
end Stage109
