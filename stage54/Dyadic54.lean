import Std
namespace Stage54
/-- Additional necessary divisibility from the already established
    structural facts a≥5 odd, gcd(a,B)=1, A∣B, and 2^(a−2)∣E. -/
def req54 (A : Nat) : Nat := if A%5=0 then (if A%7=0 then 64 else 32) else 8

theorem notFive (a B A : Nat) (hg : a.gcd B=1) (hA : A∣B) (h5 : 5∣A) : a≠5 := by
  intro h
  subst a
  have H := Nat.dvd_gcd (Nat.dvd_refl 5) (Nat.dvd_trans h5 hA)
  rw [hg] at H
  have H' := Nat.le_of_dvd (by decide : 0<1) H
  omega

theorem notSeven (a B A : Nat) (hg : a.gcd B=1) (hA : A∣B) (h7 : 7∣A) : a≠7 := by
  intro h
  subst a
  have H := Nat.dvd_gcd (Nat.dvd_refl 7) (Nat.dvd_trans h7 hA)
  rw [hg] at H
  have H' := Nat.le_of_dvd (by decide : 0<1) H
  omega

theorem reqDiv54 (A B a E : Nat) (ha : 5≤a) (hodd : a%2=1)
    (hg : a.gcd B=1) (hA : A∣B) (hE : 2^(a-2)∣E) : req54 A∣E := by
  unfold req54
  split
  · rename_i h5
    have hne5 := notFive a B A hg hA (Nat.dvd_of_mod_eq_zero h5)
    split
    · rename_i h7
      have hne7 := notSeven a B A hg hA (Nat.dvd_of_mod_eq_zero h7)
      have hle : 6≤a-2 := by omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) hE
    · have hle : 5≤a-2 := by omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) hE
  · have hle : 3≤a-2 := by omega
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) hE
end Stage54
#print axioms Stage54.reqDiv54
