import FractionDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

private theorem transferPowDescent119 {m q i j : ℕ} (h : q.Coprime m)
    (he : i ≡ j [MOD m.totient]) : q^i ≡ q^j [MOD m] := by
  have H (a b : ℕ) (hab : a≤b) (hh : a ≡ b [MOD m.totient]) : q^a ≡ q^b [MOD m] := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hab).mp hh
    have hz := ((Nat.ModEq.pow_totient h).pow k).mul_left (q^a)
    rw [←pow_mul,←hk,←pow_add,Nat.add_sub_of_le hab,one_pow,mul_one] at hz
    exact hz.symm
  exact (le_total i j).elim (fun h => H i j h he) (fun h => (H j i h he.symm).symm)

theorem unitDescent119 {m : ℕ} {S : primes118} {a : values118}
    {e : signedExps118} {w : exps118} {i : Fin 3}
    (hu : ∀ q ∈ S i, Nat.Coprime q m)
    (he : ∀ q ∈ S i, e i q ≡ (w i q:ℤ) [ZMOD (m.totient:ℤ)]) :
    term118 S a (posDescent119 e) i ≡
      term118 S a w i * denDescent119 S e i [MOD m] := by
  unfold term118 denDescent119 mon118
  rw [mul_assoc, ←Finset.prod_mul_distrib]
  apply Nat.ModEq.mul_left
  rw [←ZMod.natCast_eq_natCast_iff]
  push_cast
  apply Finset.prod_congr rfl
  intro q hq
  have hh : posDescent119 e i q ≡ w i q + negDescent119 e i q [MOD m.totient] := by
    rw [←Int.natCast_modEq_iff,Nat.cast_add]
    have hw := (he q hq).add_right (negDescent119 e i q:ℤ)
    unfold posDescent119 negDescent119 at *
    rwa [show e i q+((-e i q).toNat:ℤ)=((e i q).toNat:ℤ) by omega] at hw
  have hr := transferPowDescent119 (hu q hq) hh
  rw [pow_add,←ZMod.natCast_eq_natCast_iff] at hr
  push_cast at hr
  exact hr

end Stage119
