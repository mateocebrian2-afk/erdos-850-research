import Std
namespace Stage61
set_option maxHeartbeats 0

private theorem squareShift61 (j : Nat) : (4+j)^2≤2^(4+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
      let n := 4+j
      have hn : 4≤n := by dsimp [n];omega
      have hm := Nat.mul_le_mul_left n (show 3≤n by omega)
      have hs : (n+1)^2≤2*n^2 := by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one]
        omega
      change (n+1)^2≤2^(n+1)
      rw [Nat.pow_succ]
      exact Nat.le_trans hs (by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_right 2 ih)

theorem squareLePowTwo61 (k : Nat) (hk : 4≤k) : k^2≤2^k := by
  have H := squareShift61 (k-4)
  rwa [show 4+(k-4)=k by omega] at H

/-- Elementary absolute comparison, requiring no real logarithms, Matveev,
    or upper bound for q. In either orientation d and therefore D=d/g are
    sufficiently small to recover D from one base-q digit. -/
theorem inverseDsmall61 (p q b c d t u : Nat)
    (hp : 5≤p) (hb : 6≤b) (hq : p^b<q)
    (ht : t<2*p) (hu : 2*u<t)
    (heq : 2^c*p^d+1=3^t*q^u) : 3*d<q := by
  let k := q/(4*p)
  have hp0 : 0<p := by omega
  have hp6 : p^6<q := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hp0 hb) hq
  have hp4 : 32≤p^4 := by
    exact Nat.le_trans (by decide : 32≤5^4) (Nat.pow_le_pow_left hp 4)
  have h32 : 32*p^2≤p^6 := by
    rw [show (6:Nat)=4+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ hp4
  have hk : 8*p≤k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<4*p)).mpr
    have H : (8*p)*(4*p)=32*p^2 := by grind
    rw [H]
    exact Nat.le_trans h32 (Nat.le_of_lt hp6)
  have hdiv : 4*p*k≤q := by
    dsimp [k]; exact Nat.mul_div_le _ _
  have hqUpper : q<4*p*(k+1) := by
    have H := Nat.mod_add_div q (4*p)
    have H' := Nat.mod_lt q (by omega : 0<4*p)
    change q%(4*p)+(4*p)*k=q at H
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hkk : 4*p*(k+1)≤k^2 := by
    have h1 := Nat.mul_le_mul_left (4*p) (show k+1≤2*k by omega)
    have he : 4*p*(2*k)=(8*p)*k := by grind
    rw [he] at h1
    exact Nat.le_trans h1 (by simpa [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Nat.mul_le_mul_right k hk)
  have hq2 : q≤2^k := Nat.le_trans (Nat.le_trans (Nat.le_of_lt hqUpper) hkk) (squareLePowTwo61 k (by omega))
  have hu' : u≤p := by omega
  have hqpos : 0<q := by omega
  have hqPow : q^u≤p^(k*p) := by
    calc
      _ ≤ q^p := Nat.pow_le_pow_right hqpos hu'
      _ ≤ (2^k)^p := Nat.pow_le_pow_left hq2 p
      _ = 2^(k*p) := (Nat.pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left (by omega : 2≤p) _
  have h3 : 3^t≤p^(2*p) := Nat.le_trans (Nat.pow_le_pow_left (by omega : 3≤p) t)
    (Nat.pow_le_pow_right hp0 (Nat.le_of_lt ht))
  have hpd : p^d≤3^t*q^u := by
    have h2 : 1≤2^c := Nat.pow_pos (by decide)
    have H := Nat.mul_le_mul_right (p^d) h2
    rw [Nat.one_mul] at H
    omega
  have hprod := Nat.mul_le_mul h3 hqPow
  rw [←Nat.pow_add] at hprod
  have hD : d≤2*p+k*p := (Nat.pow_le_pow_iff_right (by omega : 1<p)).mp (Nat.le_trans hpd hprod)
  have hk6 : 7*p≤k*p := Nat.mul_le_mul_right p (show 7≤k by omega)
  have he : 4*p*k=4*(k*p) := by grind
  rw [he] at hdiv
  omega

theorem normalizedDsmall61 (p q b c d t u D : Nat)
    (hp : 5≤p) (hb : 6≤b) (hq : p^b<q)
    (ht : t<2*p) (hu : 2*u<t)
    (heq : 2^c*p^d+1=3^t*q^u) (hD : D≤d) : 3*D<q := by
  have H := inverseDsmall61 p q b c d t u hp hb hq ht hu heq
  omega

#print axioms Stage61.squareLePowTwo61
#print axioms Stage61.inverseDsmall61
#print axioms Stage61.normalizedDsmall61
end Stage61
