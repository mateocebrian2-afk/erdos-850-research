import PositiveDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem seedDescent119 {B L : ℕ} {S : primes118} {c d : values118}
    {E : ℕ → exps118} {e : signedExps118}
    (hs : disjoint118 S) (hB : 0<B) (hL : 0<L) (hd : B.totient∣L)
    (hc : ∀ i p, compatibleProfile118 (fun m => E m i p))
    (hr : followsDescent119 S E L e)
    (hb : ∀ i, ∀ p ∈ S i, (B:ℤ) ≤ e i p) (i : Fin 3) :
    term118 S (fun j => c j*d j) (posDescent119 e) i ≡ valueProfile118 S c d E B i [MOD B] := by
  unfold term118 valueProfile118 evalProfile118
  apply Nat.ModEq.mul_left
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 := Nat.totient_pos.mpr hB
  have hh : posDescent119 e i p ≡ E B.totient i p [MOD B.totient] := by
    have hh := (hc i p).2 _ _ hp0 hL hd
    apply Nat.ModEq.trans _ hh
    rw [←Int.natCast_modEq_iff]
    unfold posDescent119
    have hpos := hb i p hp
    rw [Int.toNat_of_nonneg (by omega : 0≤e i p)]
    exact (hr i p hp).of_dvd (by exact_mod_cast hd)
  have he : posDescent119 e i p ≡ E B.totient i p + B*B.totient [MOD B.totient] := by
    apply hh.trans
    simpa only [add_zero] using ((dvd_mul_left B.totient B).modEq_zero_nat.symm.add_left (E B.totient i p))
  have hz := hb i p hp
  have h := powerProfile118 ((hs.1 i).2 p hp) hB (by unfold posDescent119;omega)
    ((Nat.le_mul_of_pos_right B hp0).trans (Nat.le_add_left _ _)) he
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast at h
  exact h

def conicDescent119 (u v : ℕ) (S : primes118) (a : values118) (e : signedExps118) :=
  let T := signedTerm118 S a e
  T 0*T 2 = T 1^2 + u*T 1 + (u:ℚ)*v

theorem curveDescent119 {u v : ℕ} {S : primes118} {a : values118} {e : signedExps118}
    (he : ∀ i, ∀ p ∈ S i, 0 ≤ e i p)
    (hl : exactDescent119 u S a e) (hq : conicDescent119 u v S a e) (M : ℕ) :
    curveProfile118 u v M (term118 S a (posDescent119 e)) := by
  let T := signedTerm118 S a e
  have hh : T 0^2+T 2^2+4*u*v = 2*T 0*T 2+4*u*(T 1+u) := by
    change T 0+T 2 = 2*T 1+2*u at hl
    change T 0*T 2 = T 1^2+u*T 1+(u:ℚ)*v at hq
    linear_combination (T 0+T 2+2*T 1+2*u)*hl-4*hq
  unfold T at hh
  unfold exactDescent119 at hl
  simp only [termDescent119 he] at hl hh
  constructor <;> unfold Nat.ModEq <;> apply congrArg (fun x : ℕ => x%M)
  · exact_mod_cast hl
  · exact_mod_cast hh

end Stage119
