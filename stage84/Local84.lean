import Normalize83

namespace Stage84
set_option maxHeartbeats 1300000

/-- A zero image of p implies the first alternative. In the second one
    both factors with projectively reduced exponents must be nonzero.
    No restriction is imposed on the image of q. -/
def Local84 (M A D B R U : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → 5≤l → l≤500000 → l-1 ∣ M →
    (3:ZMod l)^U=1 ∨ ∃ y : ZMod l, y≠0 ∧ 3^U*(1+2^A*y^6)^3-1≠0 ∧
      (3^U*(1+2^A*y^6)^3-1)^(6*B) = 2^(6*R)*y^(6*D)

theorem small84 {l n : ℕ} (hn : 0<n) (hlt : n<l) : (n:ZMod l) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn hlt

theorem modPower84 {l M : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (hl : l-1 ∣ M) (n : ℕ) : x^(n%M)=x^n := by
  obtain ⟨j,hj⟩ := hl
  have H : x^M=1 := by rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  calc
    x^(n%M) = x^(n%M+M*(n/M)) := by rw [pow_add,pow_mul,H,one_pow,mul_one]
    _ = x^n := by rw [Nat.mod_add_div]

theorem sixPower84 {l M i j : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (hl : l-1 ∣ M) (h6 : 6∣M) (he : i ≡ j [MOD M/6]) :
    x^(6*i)=x^(6*j) := by
  have h := he.mul_left' 6
  rw [Nat.mul_div_cancel' h6] at h
  rw [←modPower84 hx hl (6*i),←modPower84 hx hl (6*j), h]

/-- At a projective pair (D,B) the two powers of p cancel and the
    remaining exponent of 2 is specified by R. -/
theorem balance84 {l M c j d m D B R : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (h2 : (2:ZMod l)≠0) (hl : l-1∣M) (h6 : 6∣M)
    (hd : m*D ≡ d*B [MOD M/6]) (hr : R+j*D ≡ c*B [MOD M/6]) :
    (2^c*x^d)^(6*B) = 2^(6*R)*(2^j*x^m)^(6*D) := by
  have ht := sixPower84 h2 hl h6 hr
  have hp := sixPower84 hx hl h6 hd
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←mul_assoc ((2:ZMod l)^(6*R)),←pow_add,
      show 6*R+j*(6*D)=6*(R+j*D) by ring, show c*(6*B)=6*(c*B) by ring,
      show m*(6*D)=6*(m*D) by ring, show d*(6*B)=6*(d*B) by ring,ht,hp]

-- In both theorems the explicit positivity of M is convenient for users
-- of the finite sieve. The field identities themselves also hold at M = 0.
set_option linter.unusedVariables false in
/-- Reduce the simultaneous equations at every auxiliary prime. No lower
    bound on p is needed because an auxiliary prime may equal p or q. -/
theorem local84 {p q a c d t m M D0 B0 D B R : ℕ}
    (h1 : 2^a*p^(6*m)+1=3*q) (h2 : 2^c*p^d+1=3^t*q^3)
    (ht : 3≤t) (hm : 0<m) (hd : 0<d) (he : m*D0=d*B0)
    (hD : D0 ≡ D [MOD M/6]) (hB : B0 ≡ B [MOD M/6])
    (hR : R+(a/6)*D ≡ c*B [MOD M/6]) (hM : 0<M) (h6 : 6∣M) :
    Local84 M (a%6) D B R ((t-3)%M) := by
  have hproj : m*D ≡ d*B [MOD M/6] := by
    refine (hD.symm.mul_left m).trans ?_
    rw [he]
    exact hB.mul_left d
  rw [add_comm] at h1
  intro l hl hl5 _ hdiv
  letI : Fact l.Prime := ⟨hl⟩
  have htwo : (2:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<2) (by omega : 2<l)
  have hthree : (3:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<3) (by omega : 3<l)
  let y := (2:ZMod l)^(a/6)*(p:ZMod l)^m
  have hx : (1:ZMod l)+2^a*(p:ZMod l)^(6*m)=3*q := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) h1
  have hX : 1+2^(a%6)*y^6=3*q := by
    unfold y
    rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add,mul_comm (a/6),Nat.mod_add_div,
        mul_comm m 6]
    exact hx
  have hY : (2:ZMod l)^c*p^d+1=3^t*(q:ZMod l)^3 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) h2
  have hz : 3^((t-3)%M)*(1+2^(a%6)*y^6)^3-1 = 2^c*(p:ZMod l)^d := by
    rw [modPower84 hthree hdiv,hX,mul_pow,←mul_assoc,←pow_add,
        Nat.sub_add_cancel ht,←hY,add_sub_cancel_right]
  by_cases hp : (p:ZMod l)=0
  · left
    have hy : y=0 := by unfold y; rw [hp,zero_pow hm.ne',mul_zero]
    simpa only [hy,zero_pow (by decide : 6≠0),mul_zero,add_zero,one_pow,mul_one,
      hp,zero_pow hd.ne', sub_eq_zero] using hz
  · right
    refine ⟨y,mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp),?_⟩
    rw [hz]
    exact ⟨mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp),
      balance84 hp htwo hdiv h6 hproj hR⟩

set_option linter.unusedVariables false in
/-- Reduction to any earlier modulus preserves the same field witness.
    D is fixed throughout a projective chart. -/
theorem reduceLocal84 {M N A D B R U : ℕ} (hM : 0<M) (h6 : 6∣M)
    (hmn : M∣N) (hl : Local84 N A D B R U) :
    Local84 M A D (B%(M/6)) (R%(M/6)) (U%M) := by
  intro l hp h5 hmax hdiv
  letI : Fact l.Prime := ⟨hp⟩
  have htwo : (2:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<2) (by omega : 2<l)
  have hthree : (3:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<3) (by omega : 3<l)
  rw [modPower84 hthree hdiv]
  rcases hl l hp h5 hmax (hdiv.trans hmn) with hh|⟨y,hy,hz,he⟩
  · exact Or.inl hh
  · refine Or.inr ⟨y,hy,hz,?_⟩
    rw [sixPower84 hz hdiv h6 (show B%(M/6) ≡ B [MOD M/6] from Nat.mod_mod _ _),
        sixPower84 htwo hdiv h6 (show R%(M/6) ≡ R [MOD M/6] from Nat.mod_mod _ _)]
    exact he

end Stage84
#print axioms Stage84.local84
#print axioms Stage84.reduceLocal84
