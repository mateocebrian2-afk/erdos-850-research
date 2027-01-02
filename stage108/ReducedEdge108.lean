import PairEdge108
import ObstructionFixed107

/-! Any multiplier beyond x(x+2) in the endpoint shift which still
divides AC must be a power of three. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 1700000

theorem nonzeroEdge108 {U V q : ℕ} (hc : U.Coprime V)
    (hq : q.Prime) (hd : q^2∣U+3*V) : 4*U≠3*V := by
  intro h
  have hu : U∣3 := hc.dvd_of_dvd_mul_right (by rw [←h];exact dvd_mul_left _ _)
  have hv : V∣4 := hc.symm.dvd_of_dvd_mul_right (by rw [h];exact dvd_mul_left _ _)
  have h1 := Nat.le_of_dvd (by decide : 0<3) hu
  have h2 := Nat.le_of_dvd (by decide : 0<4) hv
  have h3 : U≠0 := by intro h0;rw [h0] at hu;omega
  have h4 : U+3*V=15 := by omega
  rw [h4] at hd
  have h5 := Nat.le_of_dvd (by decide : 0<15) hd
  have h6 : q≤3 := by nlinarith
  have h7 := hq.two_le
  interval_cases q <;> norm_num at hd

theorem barrierEdge108 {x U V G : ℕ} (hx : 6≤x)
    (hH : x*(x+2)=G*V) (hc : U.Coprime V) (hu : 0<U) :
    2*(4*(U:ℤ)-3*V)+(x:ℤ)*(x+2)*(8*(U:ℤ)-V)≠0 := by
  intro h
  have he : x*(x+2)*(8*U)+8*U=x*(x+2)*V+6*V := by
    exact_mod_cast (show (x:ℤ)*(x+2)*(8*U)+8*U=(x:ℤ)*(x+2)*V+6*V by linarith only [h])
  rw [hH] at he
  have hd : V∣8*U := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left V G) (8*U))).mp
    rw [he]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hv := Nat.le_of_dvd (by decide : 0<8) (hc.symm.dvd_of_dvd_mul_right hd)
  have h0 : 48≤G*V := by rw [←hH];nlinarith
  by_cases hh : 8*U=V
  · rw [hh] at he
    omega
  have h1 := Nat.mul_le_mul_left (G*V) (show V+1≤8*U by omega)
  rw [mul_add,mul_one] at h1
  omega

theorem smoothEdge108 {x t G U V A C : ℕ} (hx : 6≤x) (hG : 0<G)
    (hu : 0<U) (hE : t+1=G*U) (hH : x*(x+2)=G*V) (hc : U.Coprime V)
    (ha : 2*A=2+t*(x+1)*(x+2)) (hb : 2*C=2+t*(x+1)*x)
    (hs : ∀ p : ℕ, p.Prime → p∣A*C → p∣G)
    (hd : t+1∣A*C) : U∣(x-1)*(x+3) ∧ ∃ n : ℕ, U=3^n := by
  have hh := productFixed107 hx ha (by rw [mul_right_comm t];exact hb) hd
  rw [show (x-1)*x*(x+2)*(x+3)=x*(x+2)*((x-1)*(x+3)) by ring,hH,hE,mul_assoc] at hh
  have hm := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hG hh)
  refine ⟨hm,?_⟩
  by_cases h : U=1
  · exact ⟨0,by omega⟩
  have h1 (p : ℕ) (hp : p.Prime) (hdp : p∣U) : p=3 := by
    have hg := hs p hp (hdp.trans ((dvd_mul_left U G).trans (hE ▸ hd)))
    have hh := hg.trans (dvd_mul_right G V)
    have he : G*V=(x-1)*(x+3)+3 := by
      rw [←hH]
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hx
      rw [hk,show 6+k-1=5+k by omega]
      ring
    rw [he] at hh
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((Nat.dvd_add_right (hdp.trans hm)).mp hh)
  obtain ⟨n,_,hn⟩ := pureSupport98 (by omega : 1<U) h1
  exact ⟨n,hn⟩

end Stage108
