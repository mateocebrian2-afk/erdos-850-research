import Nonzero84
import Primes84

namespace Stage84
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- Each inspected successor of a divisor is out of range, listed,
    or has an explicit proper divisor. -/
private def accounted84 (n : ℕ) : Bool :=
  decide (n<5 ∨ 500000<n) || primes84.contains n ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,83,89,
      101,109,131,163,211] : List ℕ).any (fun d => decide (1<d ∧ d<n ∧ d∣n))

private theorem accountedPrime84 {l : ℕ} (hp : l.Prime) (h5 : 5≤l) (hmax : l≤500000)
    (hh : accounted84 l = true) : l ∈ primes84 := by
  simp only [accounted84,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    List.any_eq_true] at hh
  rcases hh with (h|h)|⟨d,_,h1,h2,h3⟩
  · omega
  · exact h
  · rcases hp.eq_one_or_self_of_dvd d h3 with h|h <;> omega

set_option maxHeartbeats 0 in
private theorem smallDivisor84 {s : ℕ} (hs : s∣1330560) (hlt : s<1155) :
    accounted84 (s+1) = true ∧ accounted84 (1330560/s+1) = true := by
  have hall : (List.range 1155).all (fun k =>
    decide (k∣1330560 → accounted84 (k+1)=true ∧ accounted84 (1330560/k+1)=true)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall s (List.mem_range.mpr hlt)) hs

/-- Every possible characteristic in Good84 for this period occurs in the
    table. Each divisor pair has a member below 1155. -/
theorem primeListed84 {l : ℕ} (hp : l.Prime) (h5 : 5≤l) (hmax : l≤500000)
    (hdiv : l-1 ∣ 1330560) : l ∈ primes84 := by
  apply accountedPrime84 hp h5 hmax
  by_cases hh : l-1<1155
  · simpa only [Nat.sub_add_cancel (by omega : 1≤l)] using (smallDivisor84 hdiv hh).1
  let s := 1330560/(l-1)
  have he : s*(l-1) = 1330560 := Nat.div_mul_cancel hdiv
  have hs : s∣1330560 := ⟨l-1,he.symm⟩
  have hpos : 0<s := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
    contradiction
  have hlt : s<1155 := by
    by_contra! h
    have H := Nat.mul_le_mul h (le_of_not_gt hh)
    rw [he] at H
    omega
  have hq : 1330560/s=l-1 := Nat.div_eq_of_eq_mul_right hpos he.symm
  simpa only [hq,Nat.sub_add_cancel (by omega : 1≤l)] using (smallDivisor84 hs hlt).2

set_option linter.unusedVariables false in
/-- For p only the listed characteristics must be excluded. -/
theorem goodWithout84 {p q a c d t m D0 B0 D B R : ℕ}
    (hp : p.Prime) (hq : q.Prime) (havoid : p ∉ primes84) (hqmin : 500000<q)
    (h1 : 2^a*p^(6*m)+1=3*q) (h2 : 2^c*p^d+1=3^t*q^3)
    (ht : 3≤t) (hm : 0<m) (hd : 0<d) (he : m*D0=d*B0)
    (hD : D0 ≡ D [MOD 1330560/6]) (hB : B0 ≡ B [MOD 1330560/6])
    (hR : R+(a/6)*D ≡ c*B [MOD 1330560/6]) :
    Good84 1330560 (a%6) D B R ((t-3)%1330560) := by
  have hproj : m*D ≡ d*B [MOD 1330560/6] := by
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
  have hz : 3^((t-3)%1330560)*(1+2^(a%6)*y^6)^3-1 = 2^c*(p:ZMod l)^d := by
    rw [modPower84 hthree hdiv,hX,mul_pow,←mul_assoc,←pow_add,
        Nat.sub_add_cancel ht,←hY,add_sub_cancel_right]
  have hp0 : (p:ZMod l)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hv
    have hlp := (Nat.prime_dvd_prime_iff_eq hl hp).mp hv
    exact havoid (hlp ▸ primeListed84 hl hl5 hmax hdiv)
  have hq0 : (q:ZMod l)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hv
    have := (Nat.prime_dvd_prime_iff_eq hl hq).mp hv
    omega
  refine ⟨y,mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp0),?_,?_⟩
  · rw [hX]
    exact mul_ne_zero hthree hq0
  · rw [hz]
    exact ⟨mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp0),
      balance84 hp0 htwo hdiv (by decide) hproj hR⟩

end Stage84
#print axioms Stage84.primeListed84
#print axioms Stage84.goodWithout84
