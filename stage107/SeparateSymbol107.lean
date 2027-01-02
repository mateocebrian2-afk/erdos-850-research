import CentralSymbol107

/-! Separate three products whose supports are contained in pairwise
coprime integers E, K and J. -/
namespace Stage107
set_option maxHeartbeats 1500000

private theorem cancelSymbol107 {a b c d : ℕ} (h : a*b=c*d)
    (had : a.Coprime d) (hcb : c.Coprime b) (ha : 0<a) :
    a=c ∧ b=d := by
  have he : a=c := by
    apply Nat.dvd_antisymm
    · exact had.dvd_of_dvd_mul_right (by rw [←h]; exact dvd_mul_right _ _)
    exact hcb.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _)
  rw [←he] at h
  exact ⟨he,Nat.eq_of_mul_eq_mul_left ha h⟩

private theorem coprimeSymbol107 {a e b : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣e)
    (hc : e.Coprime b) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hh := Nat.dvd_gcd (hs p hp hpa) hpb
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

theorem separateSymbol107 {A C E B K J i j k l m n r s u v w z : ℕ}
    (ha : 0<A) (hc : 0<C) (he : 0<E) (hb : 0<B) (hk : 0<K)
    (hsA : ∀ p : ℕ, p.Prime → p∣A → p∣E)
    (hsC : ∀ p : ℕ, p.Prime → p∣C → p∣E)
    (hsB : ∀ p : ℕ, p.Prime → p∣B → p∣K)
    (hEK : E.Coprime K) (hEJ : E.Coprime J) (hKJ : K.Coprime J)
    (h : A^i*C^j*E^k*B^l*K^m*J^n=A^r*C^s*E^u*B^v*K^w*J^z) :
    A^i*C^j*E^k=A^r*C^s*E^u ∧ B^l*K^m=B^v*K^w ∧ J^n=J^z := by
  have left (i j k : ℕ) {d : ℕ} (hh : E.Coprime d) :
      (A^i*C^j*E^k).Coprime d :=
    (((coprimeSymbol107 hsA hh).pow_left i).mul_left
      ((coprimeSymbol107 hsC hh).pow_left j)).mul_left (hh.pow_left k)
  have right (l m : ℕ) {d : ℕ} (hh : K.Coprime d) :
      (B^l*K^m).Coprime d :=
    ((coprimeSymbol107 hsB hh).pow_left l).mul_left (hh.pow_left m)
  have cross (i j k l m n : ℕ) :
      (A^i*C^j*E^k).Coprime (B^l*K^m*J^n) :=
    left i j k ((right l m hEK.symm).symm.mul_right (hEJ.pow_right n))
  rw [mul_assoc (A^i*C^j*E^k),mul_assoc (A^i*C^j*E^k),
    mul_assoc (A^r*C^s*E^u),mul_assoc (A^r*C^s*E^u)] at h
  obtain ⟨h1,h2⟩ := cancelSymbol107 h (cross _ _ _ _ _ _) (cross _ _ _ _ _ _) (by positivity)
  exact ⟨h1,cancelSymbol107 h2 (right _ _ (hKJ.pow_right _))
    (right _ _ (hKJ.pow_right _)) (by positivity)⟩

end Stage107

