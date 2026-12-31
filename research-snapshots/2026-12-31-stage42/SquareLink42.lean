import Gap42
namespace Erdos850.N42
set_option maxHeartbeats 1500000

/-- Connect the polynomial gap with the original prime-power equations
    in the parity-matched region. All parity and size hypotheses explicit. -/
theorem excludeEvenMatched {u a b c d t p q : ℕ}
    (hu : u=5 ∨ u=7) (hp : 101≤p) (hb : 1≤b) (hd : 1≤d)
    (ht : 3^(u+2*t)<q)
    (H1 : 2^(2*a+1)*p^(2*b)+1=3*q)
    (H2 : 2^(2*c+1)*p^(2*d)+1=3^(u+2*t)*q^u) : False := by
  let X : ℤ := 2^a*(p:ℤ)^b
  let W : ℤ := 2^c*(p:ℤ)^d
  let N : ℤ := 3^t
  have hpI : 101≤(p:ℤ) := by exact_mod_cast hp
  have hX : 1≤X := by
    have H : 0<(p:ℤ) := by omega
    have H' : 0<X := by dsimp [X]; positivity
    omega
  have hW : 0≤W := by dsimp [W]; positivity
  have hN : 1≤N := by
    have H : 0<N := by dsimp [N]; positivity
    omega
  have hpX : (p:ℤ)∣X := by
    dsimp [X]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl (p:ℤ)) (by omega)) _
  have hpW : (p:ℤ)∣W := by
    dsimp [W]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl (p:ℤ)) (by omega)) _
  have E1 : 2*X^2+1=3*(q:ℤ) := by
    have H : (2:ℤ)^(2*a+1)*(p:ℤ)^(2*b)+1=3*(q:ℤ) := by exact_mod_cast H1
    dsimp [X]
    rw [pow_add,pow_one,Nat.mul_comm 2 a,pow_mul,Nat.mul_comm 2 b,pow_mul] at H
    linear_combination H
  have E2 : 2*W^2+1=N^2*(2*X^2+1)^u := by
    have H : (2:ℤ)^(2*c+1)*(p:ℤ)^(2*d)+1=3^(u+2*t)*(q:ℤ)^u := by exact_mod_cast H2
    rw [E1,mul_pow]
    dsimp [W,N]
    rw [pow_add,pow_one,Nat.mul_comm 2 c,pow_mul,Nat.mul_comm 2 d,pow_mul,
      pow_add,Nat.mul_comm 2 t,pow_mul] at H
    linear_combination H
  have hNX : N≤X := by
    have htI : (3:ℤ)^(u+2*t)<(q:ℤ) := by exact_mod_cast ht
    have ht' : N^2≤(3:ℤ)^(u+2*t) := by
      dsimp [N]
      rw [←pow_mul,Nat.mul_comm t 2]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have Hq : (q:ℤ)≤X^2 := by
      have H : 1≤X^2 := one_le_pow₀ hX
      linarith
    have H : N^2<X^2 := lt_of_lt_of_le (lt_of_le_of_lt ht' htI) Hq
    nlinarith
  rcases hu with rfl|rfl
  · exact square5 hpI hX hN hNX hW hpX hpW E2
  · exact square7 hpI hX hN hNX hW hpX hpW E2

private theorem squareMod3 (z : ℕ) : (z^2+1)%3≠0 := by
  rw [Nat.add_mod,Nat.pow_mod]
  have H := Nat.mod_lt z (by decide : 0<3)
  have E : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases E with h|h|h <;> rw [h] <;> decide

/-- An even prime exponent on the left forces the exponent of two odd,
    whenever the expression is divisible by three. -/
theorem oddTwoExponent {a b p : ℕ} (H : 3∣2^a*p^(2*b)+1) : a%2=1 := by
  by_contra hn
  have E : a%2=0 := by omega
  have A : a=2*(a/2) := by omega
  have F : 2^a*p^(2*b)=(2^(a/2)*p^b)^2 := by
    conv_lhs => rw [A,Nat.mul_comm 2 (a/2),pow_mul,Nat.mul_comm 2 b,pow_mul,←mul_pow]
  rw [F] at H
  exact squareMod3 _ (Nat.mod_eq_zero_of_dvd H)

/-- If both two-exponents are at least two, u=5 or 7, then t is
    necessarily odd. This uses only residues modulo four. -/
theorem oddT {a b c d t u p q : ℕ} (hu : u=5 ∨ u=7) (ha : 2≤a) (hc : 2≤c)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) : t%2=1 := by
  have A : 4∣(2:ℕ)^a*p^b := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha) _
  have C : 4∣(2:ℕ)^c*p^d := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hc) _
  have E1 := congrArg (fun x : ℕ => x%4) H1
  have E2 := congrArg (fun x : ℕ => x%4) H2
  change (2^a*p^b+1)%4=(3*q)%4 at E1
  change (2^c*p^d+1)%4=(3^t*q^u)%4 at E2
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd A] at E1
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd C] at E2
  have hQ : q%4=3 := by omega
  have hQu : q^u%4=3 := by
    rw [Nat.pow_mod,hQ]
    rcases hu with rfl|rfl <;> decide
  by_contra hn
  have Ht : t=2*(t/2) := by omega
  have F : 3^t=(3^(t/2):ℕ)^2 := by
    conv_lhs => rw [Ht,Nat.mul_comm 2 (t/2),pow_mul]
  rw [Nat.mul_mod, hQu,F,Nat.pow_mod] at E2
  have H := Nat.mod_lt (3^(t/2)) (by decide : 0<4)
  have E : 3^(t/2)%4=0 ∨ 3^(t/2)%4=1 ∨ 3^(t/2)%4=2 ∨ 3^(t/2)%4=3 := by omega
  rcases E with h|h|h|h <;> rw [h] at E2 <;> norm_num at E2

/-- Original-system exclusion for even b and d, in the large descending
    region. No external theorem and no upper bound on p or c. -/
theorem excludeEvenOriginal {u a b c d t p q : ℕ}
    (hu : u=5 ∨ u=7) (hp : 101≤p) (hb : 2≤b) (hd : 2≤d)
    (ha : 2≤a) (hc : 2≤c) (ht : u≤t) (htq : 3^t<q)
    (hbe : b%2=0) (hde : d%2=0)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) : False := by
  have B : b=2*(b/2) := by omega
  have D : d=2*(d/2) := by omega
  have Ha : a%2=1 := oddTwoExponent (b:=b/2) (by rw [←B,H1]; exact dvd_mul_right _ _)
  have Hc : c%2=1 := oddTwoExponent (b:=d/2) (by
    rw [←D,H2]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl 3) (by omega)) _)
  have A : a=2*(a/2)+1 := by omega
  have C : c=2*(c/2)+1 := by omega
  have Ht := oddT hu ha hc H1 H2
  have T : t=u+2*((t-u)/2) := by rcases hu with rfl|rfl <;> omega
  apply excludeEvenMatched (u:=u) (a:=a/2) (b:=b/2) (c:=c/2) (d:=d/2)
    (t:=(t-u)/2) (p:=p) (q:=q) hu hp (by omega) (by omega)
  · rwa [←T]
  · rwa [←A,←B]
  · rwa [←C,←D,←T]

end Erdos850.N42
#print axioms Erdos850.N42.excludeEvenMatched

#print axioms Erdos850.N42.excludeEvenOriginal
