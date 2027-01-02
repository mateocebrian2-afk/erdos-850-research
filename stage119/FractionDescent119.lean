import Skolem118

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

def posDescent119 (e : signedExps118) : exps118 := fun i q => (e i q).toNat
def negDescent119 (e : signedExps118) : exps118 := fun i q => (-e i q).toNat
def denDescent119 (S : primes118) (e : signedExps118) (i : Fin 3) :=
  mon118 (S i) (negDescent119 e i)

def exactDescent119 (u : ℕ) (S : primes118) (a : values118) (e : signedExps118) :=
  signedTerm118 S a e 0 + signedTerm118 S a e 2 = 2*signedTerm118 S a e 1 + 2*(u:ℚ)

theorem fractionDescent119 {S : primes118} (hs : disjoint118 S) (a : values118)
    (e : signedExps118) (i : Fin 3) :
    signedTerm118 S a e i * denDescent119 S e i = term118 S a (posDescent119 e) i := by
  unfold signedTerm118 denDescent119 term118 mon118
  push_cast
  rw [mul_assoc, ←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast ((hs.1 i).2 p hp).ne_zero
  unfold posDescent119 negDescent119
  rw [←zpow_natCast,←zpow_natCast,←zpow_add₀ hp0]
  congr 1
  omega

theorem clearDescent119 {u : ℕ} {S : primes118} {a : values118} {e : signedExps118}
    (hs : disjoint118 S) (he : exactDescent119 u S a e) :
    let X := term118 S a (posDescent119 e)
    let Y := denDescent119 S e
    X 0*(Y 1*Y 2) + X 2*(Y 0*Y 1) = 2*(X 1*(Y 0*Y 2)) + 2*u*(Y 0*Y 1*Y 2) := by
  intro X Y
  have hf (i) : (X i : ℚ)=signedTerm118 S a e i * Y i := (fractionDescent119 hs a e i).symm
  apply Nat.cast_injective (R:=ℚ)
  push_cast
  rw [hf,hf,hf]
  unfold exactDescent119 at he
  linear_combination ((Y 0:ℚ)*Y 1*Y 2)*he

end Stage119
