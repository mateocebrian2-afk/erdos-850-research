import Local84

namespace Stage84
set_option maxHeartbeats 1300000

/-- Neither prime can vanish in any of the chosen fields. -/
def Good84 (M A D B R U : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → 5≤l → l≤500000 → l-1 ∣ M →
    ∃ y : ZMod l, y≠0 ∧ 1+2^A*y^6≠0 ∧ 3^U*(1+2^A*y^6)^3-1≠0 ∧
      (3^U*(1+2^A*y^6)^3-1)^(6*B) = 2^(6*R)*y^(6*D)

private theorem bigPrime84 {p l : ℕ} (hp : p.Prime) (hpmin : 500000<p)
    (h5 : 5≤l) (hlmax : l≤500000) : (p:ZMod l)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro hd
  rcases hp.eq_one_or_self_of_dvd l hd with h|h <;> omega

set_option linter.unusedVariables false in
/-- Under the lower bounds on both primes the normalized first equation
    is nonzero and the second one yields a nonzero bracket. -/
theorem good84 {p q a c d t m M D0 B0 D B R : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpmin : 500000<p) (hqmin : 500000<q)
    (h1 : 2^a*p^(6*m)+1=3*q) (h2 : 2^c*p^d+1=3^t*q^3)
    (ht : 3≤t) (hm : 0<m) (hd : 0<d) (he : m*D0=d*B0)
    (hD : D0 ≡ D [MOD M/6]) (hB : B0 ≡ B [MOD M/6])
    (hR : R+(a/6)*D ≡ c*B [MOD M/6]) (hM : 0<M) (h6 : 6∣M) :
    Good84 M (a%6) D B R ((t-3)%M) := by
  have hproj : m*D ≡ d*B [MOD M/6] := by
    refine (hD.symm.mul_left m).trans ?_
    rw [he]
    exact hB.mul_left d
  rw [add_comm] at h1
  intro l hl hl5 hmax hdiv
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
  have hp0 := bigPrime84 hp hpmin hl5 hmax
  have hq0 := bigPrime84 hq hqmin hl5 hmax
  refine ⟨y,mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp0),?_,?_⟩
  · rw [hX]
    exact mul_ne_zero hthree hq0
  · rw [hz]
    exact ⟨mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp0),
      balance84 hp0 htwo hdiv h6 hproj hR⟩

set_option linter.unusedVariables false in
/-- Reduction to any earlier modulus preserves the same field witness.
    D is fixed throughout a projective chart. -/
theorem reduceGood84 {M N A D B R U : ℕ} (hM : 0<M) (h6 : 6∣M)
    (hmn : M∣N) (hl : Good84 N A D B R U) :
    Good84 M A D (B%(M/6)) (R%(M/6)) (U%M) := by
  intro l hp h5 hmax hdiv
  letI : Fact l.Prime := ⟨hp⟩
  have htwo : (2:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<2) (by omega : 2<l)
  have hthree : (3:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<3) (by omega : 3<l)
  rw [modPower84 hthree hdiv]
  obtain ⟨y,hy,hx,hz,he⟩ := hl l hp h5 hmax (hdiv.trans hmn)
  refine ⟨y,hy,hx,hz,?_⟩
  rw [sixPower84 hz hdiv h6 (show B%(M/6) ≡ B [MOD M/6] from Nat.mod_mod _ _),
      sixPower84 htwo hdiv h6 (show R%(M/6) ≡ R [MOD M/6] from Nat.mod_mod _ _)]
  exact he

theorem goodToLocal84 {M A D B R U : ℕ} (h : Good84 M A D B R U) :
    Local84 M A D B R U := by
  intro l hp h5 hmax hdiv
  obtain ⟨y,hy,_,hz,he⟩ := h l hp h5 hmax hdiv
  exact Or.inr ⟨y,hy,hz,he⟩

end Stage84
#print axioms Stage84.good84
#print axioms Stage84.reduceGood84
#print axioms Stage84.goodToLocal84
