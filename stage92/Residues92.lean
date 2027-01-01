import Product91

namespace Stage92

/-- If the residues of h and 2h both lie strictly between K and q−K,
    neither signed shift of size one or two can occur for A*k modulo q. -/
theorem avoid92 {A q h K k d : ℕ} (hq : 2 ≤ q) (hk : k≤K) (hd : d=1 ∨ d=2)
    (inv : (A%q)*h%q=1) (u : K < h % q) (u' : h % q + K < q)
    (v : K < (2*h)%q) (v' : (2*h)%q + K < q)
    (hf : q ∣ A*k+d ∨ A*k ≡ d [MOD q]) : False := by
  have ha : A*h ≡ 1 [MOD q] := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < q)]
    rwa [Nat.mod_mul_mod] at inv
  have hm : k ≡ A*k*h [MOD q] := by
    simpa only [one_mul,mul_right_comm A h] using ha.symm.mul_right k
  have hr : K < (d*h)%q ∧ (d*h)%q + K < q := by
    rcases hd with rfl|rfl
    · rw [one_mul]
      exact ⟨u,u'⟩
    exact ⟨v,v'⟩
  rcases hf with hf|hf
  · have hh := hf.modEq_zero_nat.mul_right h
    rw [add_mul,zero_mul] at hh
    have H := (hm.add (Nat.mod_modEq (d*h) q)).trans hh
    have := H.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have H := (hm.trans (hf.mul_right h)).trans (Nat.mod_modEq (d*h) q).symm
  have := H.eq_of_lt_of_lt (by omega) (by omega)
  omega

end Stage92
#print axioms Stage92.avoid92
