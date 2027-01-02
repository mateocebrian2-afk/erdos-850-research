import RecoverDescent119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

def seedSizeDescent119 (u v : ℕ) := 2*u*(v*pool114 u v)

def heightDescent119 (u v : ℕ) (a : values118) :=
  seedSizeDescent119 u v + ∑ i, 2*a i

def strideDescent119 (u v : ℕ) (a : values118) :=
  (seedSizeDescent119 u v).totient * ((pool114 u v)^(heightDescent119 u v a)).totient

theorem stridePositiveDescent119 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (a : values118) : 0<strideDescent119 u v a := by
  have hp0 : 0<pool114 u v := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  exact Nat.mul_pos (Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hu)
    (Nat.mul_pos hv hp0))) (Nat.totient_pos.mpr (pow_pos hp0 _))

theorem mainDescent119 {u v z L : ℕ} {f : triple116 u v}
    {S : primes118} {c d : values118} {E : ℕ → exps118} {e : signedExps118}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (h : seedProfile118 f S c d E z) (hs : disjoint118 S)
    (hl : allShifts118 u S (fun i => c i*d i) E)
    (hL : 0<L) (hd : strideDescent119 u v (fun i => c i*d i)∣L)
    (hr : followsDescent119 S E L e)
    (he : exactDescent119 u S (fun i => c i*d i) e)
    (hq : conicDescent119 u v S (fun i => c i*d i) e) :
    match113 u v := by
  let a := fun i => c i*d i
  let B := seedSizeDescent119 u v
  let H := heightDescent119 u v a
  have hp0 : 0<pool114 u v := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  have hB : 0<B := Nat.mul_pos (Nat.mul_pos (by decide) hu) (Nat.mul_pos hv hp0)
  have ha (i : Fin 3) : 0<a i := Nat.mul_pos (h.1 i).1 (h.1 i).2.2.1.1
  have hh : largeDescent119 S a H B := by
    intro i p hp
    apply Nat.add_le_add_left
    have hpos : 0<2*a i := Nat.mul_pos (by decide) (ha i)
    exact (Nat.lt_two_pow_self (n:=(2*a i).factorization p)).le.trans
      ((Nat.pow_le_pow_left ((hs.1 i).2 p hp).two_le _).trans
      ((Nat.le_of_dvd hpos (Nat.ordProj_dvd (2*a i) p)).trans
      (Finset.single_le_sum (f:=fun i => 2*a i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))))
  have hdiv (i : Fin 3) (p : ℕ) (hp : p∈S i) : (p^H).totient∣L := by
    have hpP := ((h.1 i).2.2.2.2 p hp).2.1.trans (baseDvd114 _ _ _)
    exact (Nat.totient_dvd_of_dvd (pow_dvd_pow_of_dvd hpP H)).trans
      ((dvd_mul_left _ _).trans hd)
  have hb := positiveDescent119 hs ha hB hh hL hdiv h.2.2.1 hl he hr
  apply recoverDescent119 (y:=posDescent119 e) hu hv hc hne h
  · exact seedDescent119 hs hB hL ((dvd_mul_right _ _).trans hd) h.2.2.1 hr hb
  exact curveDescent119 (fun i p hp => (Int.natCast_nonneg B).trans (hb i p hp)) he hq

end Stage119
