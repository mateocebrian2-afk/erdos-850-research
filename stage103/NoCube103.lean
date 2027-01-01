import Spread99

/-! No three consecutive upper entries divide the corresponding lower cubes.
The support of the lower block can be arbitrary. -/
namespace Stage103
set_option maxHeartbeats 1300000

private theorem closeCubes103 {a b c d : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤a+2)
    (hd : 0<d) (ht : d^3 < 2*(a*b*c))
    (h1 : a.Coprime b) (h2 : a.Coprime c) (h3 : b.Coprime c)
    (e1 : a∣d^3) (e2 : b∣d^3) (e3 : c∣d^3) : False := by
  have hh := (h2.mul_left h3).mul_dvd_of_dvd_of_dvd (h1.mul_dvd_of_dvd_of_dvd e1 e2) e3
  have he := (Nat.eq_of_dvd_of_lt_two_mul (by positivity) hh ht).symm
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd a (b*c)) from Nat.isUnit_iff.mpr (h1.mul_right h2).gcd_eq_one)
    (show a*(b*c)=d^3 by rw [←mul_assoc]; exact he)
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd b (a*c)) from Nat.isUnit_iff.mpr (h1.symm.mul_right h3).gcd_eq_one)
    (show b*(a*c)=d^3 by rw [←mul_assoc,mul_comm b a]; exact he)
  have hu0 : 0<u := by by_contra! h; rw [show u=0 by omega] at hu; omega
  have huv : u<v := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have h := Nat.pow_le_pow_left (show u+1≤v by omega) 3
  have hi : u^3+2 < (u+1)^3 := by nlinarith
  omega

private theorem coprimeHalf103 {a b : ℕ} (hc : a+2=b ∨ a=b+2)
    (hh : b%4=2) : a.Coprime (b/2) := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have hm := hy.trans (Nat.div_dvd_of_dvd (by omega : 2∣b))
  have hp2 : p∣2 := by
    rcases hc with h|h
    · rw [←h] at hm
      exact (Nat.dvd_add_right hx).mp hm
    rw [h] at hx
    exact (Nat.dvd_add_right hm).mp hx
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  omega

theorem noCube103 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (h : ∀ i : ℕ, i≤2 → y+i ∣ (x+i)^3) : False := by
  let d := y-x
  have hd : 0<d := by unfold d; omega
  have hlt : d<y := by unfold d; omega
  have ht : d^3 < y*(y+1)*(y+2) := by
    have := Nat.pow_lt_pow_left hlt (by decide : 3≠0)
    nlinarith
  have aux (i : ℕ) (hi : i≤2) : y+i∣d^3 := by
    apply (Nat.dvd_add_right (h i hi)).mp
    rw [show y+i=x+i+d by unfold d; omega]
    exact (by decide : Odd 3).nat_add_dvd_pow_add_pow (x+i) d
  have hd0 : y∣d^3 := aux 0 (by decide)
  have hd1 := aux 1 (by decide)
  have hd2 := aux 2 (by decide)
  have next (z : ℕ) : z.Coprime (z+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have h01 := next y
  have h12 : (y+1).Coprime (y+2) := next (y+1)
  rcases Nat.even_or_odd y with he|ho
  · by_cases h4 : y%4=0
    · have hdo := Nat.div_dvd_of_dvd (by omega : 2∣y+2)
      have ht' : d^3 < 2*(y*(y+1)*((y+2)/2)) := by
        rw [mul_left_comm 2,show 2*((y+2)/2)=y+2 by omega]
        exact ht
      exact closeCubes103 (by omega) (by omega) (by omega) hd ht' h01
        (coprimeHalf103 (Or.inl (by omega)) (by omega))
        (h12.of_dvd_right hdo) hd0 hd1 (hdo.trans hd2)
    rw [Nat.even_iff] at he
    have hdo := Nat.div_dvd_of_dvd (by omega : 2∣y)
    have ht' : d^3 < 2*((y+1)*(y+2)*(y/2)) := by
      rw [mul_left_comm 2,show 2*(y/2)=y by omega,mul_comm _ y,←mul_assoc]
      exact ht
    exact closeCubes103 (by omega) (by omega) (by omega) hd ht' h12
      (h01.symm.of_dvd_right hdo) (coprimeHalf103 (Or.inr rfl) (by omega))
      hd1 hd2 (hdo.trans hd0)
  have h02 := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
  have hh := (h02.mul_left h12).mul_dvd_of_dvd_of_dvd (h01.mul_dvd_of_dvd_of_dvd hd0 hd1) hd2
  exact (not_le_of_gt ht) (Nat.le_of_dvd (by positivity) hh)
end Stage103
