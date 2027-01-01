import Project84

namespace Stage84

/-- A common prime factor of e and the modulus must divide δ by the
    first congruence. The second congruence rules out every such factor. -/
theorem projectUnit84 {D B e δ L : ℕ}
    (hd : D*e ≡ δ [MOD L]) (hb : B*e ≡ 1 [MOD δ]) : e.Coprime L := by
  rw [Nat.mul_comm B e] at hb
  have hc := Nat.coprime_of_mul_modEq_one B hb
  have hg : Nat.gcd e L ∣ Nat.gcd (D*e) L :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_mul_left e D))
      (Nat.gcd_dvd_right _ _)
  rw [hd.gcd_eq] at hg
  exact (hc.coprime_dvd_left (Nat.gcd_dvd_left e L)).eq_one_of_dvd
    (hg.trans (Nat.gcd_dvd_left _ _))

/-- Divide both exponents by their gcd before choosing the common
    multiplier. This preserves the exact cross-product identity, and
    the normalized second exponent gains no prime factors of the period. -/
theorem primitive84 {m d : ℕ} (hm : 0<m) (_hd : 0<d) (ho : d%2=1) (ht : d%3≠0) :
    ∃ δ D0 B0 : ℕ, δ ∈ [1,5,7,11,35,55,77,385] ∧ m*D0=d*B0 ∧
      D0 ≡ δ [MOD 887040] ∧ B0 ≡ 1 [MOD δ] ∧ Nat.gcd B0 887040 ∣ (m / Nat.gcd m d) := by
  let g := Nat.gcd m d
  let B := m/g
  let D := d/g
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hcop : B.Coprime D :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d hm)
  have hDd : D ∣ d := Nat.div_dvd_of_dvd hgd
  have h2 : D%2=1 := by
    have h : ¬2∣D := fun h => by have := h.trans hDd; omega
    omega
  have h3 : D%3≠0 := by
    intro he
    have := (Nat.dvd_iff_mod_eq_zero.mpr he).trans hDd
    omega
  obtain ⟨δ,e,hlist,_,_,he,hb⟩ := project84 hcop h2 h3
  have hD := he.of_dvd (by decide : 887040 ∣ 5322240)
  have hc := projectUnit84 hD hb
  refine ⟨δ,D*e,B*e,hlist,?_,hD,hb,?_⟩
  · have hEq : m*D=d*B := by
      have hd' : g*D=d := Nat.mul_div_cancel' hgd
      have hm' : g*B=m := Nat.mul_div_cancel' hgm
      rw [←hm', ←hd', Nat.mul_assoc,Nat.mul_assoc, Nat.mul_comm B D]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, hEq]
  · rw [hc.gcd_mul_right_cancel B]
    exact Nat.gcd_dvd_left _ _

end Stage84
#print axioms Stage84.projectUnit84
#print axioms Stage84.primitive84
