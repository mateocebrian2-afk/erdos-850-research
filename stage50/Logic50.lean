import Std
namespace Stage50

/-- All sixteen surviving roots have A divisible by 5040.  Their chart
    condition A|B and gcd(a,B)=1 excludes a=5,...,10 without any fixed-a sieve. -/
theorem dyadicWeak (a B E : Nat) (ha : 5≤a) (hB : 5040∣B)
    (hcop : Nat.gcd a B=1) (hE : 2^(a-2)∣E) :
    11≤a ∧ 512∣E ∧ 64∣E := by
  let g := Nat.gcd a 5040
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gB : g∣B := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hB
  have gg := Nat.dvd_gcd gd gB
  rw [hcop] at gg
  have g1 : Nat.gcd a 5040=1 := Nat.dvd_one.mp gg
  have h11 : 11≤a := by
    by_cases ht : a<11
    · have hc : a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
      rcases hc with h|h|h|h|h|h <;> subst a <;> contradiction
    · omega
  have he : a-2=9+(a-11) := by omega
  rw [he,Nat.pow_add] at hE
  have hd : 512∣E := Nat.dvd_trans (show 512∣2^9*2^(a-11) from Nat.dvd_mul_right _ _) hE
  exact ⟨h11,hd,Nat.dvd_trans (by decide : 64∣512) hd⟩

/-- Only the primes 2,3,5,7 in a projected divisor are needed. -/
theorem dyadicWeak210 (a B E : Nat) (ha : 5≤a) (hB : 210∣B)
    (hcop : Nat.gcd a B=1) (hE : 2^(a-2)∣E) :
    11≤a ∧ 512∣E ∧ 64∣E := by
  let g := Nat.gcd a 210
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gB : g∣B := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hB
  have gg := Nat.dvd_gcd gd gB
  rw [hcop] at gg
  have g1 : Nat.gcd a 210=1 := Nat.dvd_one.mp gg
  have h11 : 11≤a := by
    by_cases ht : a<11
    · have hc : a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
      rcases hc with h|h|h|h|h|h <;> subst a <;> contradiction
    · omega
  have he : a-2=9+(a-11) := by omega
  rw [he,Nat.pow_add] at hE
  have hd : 512∣E := Nat.dvd_trans (show 512∣2^9*2^(a-11) from Nat.dvd_mul_right _ _) hE
  exact ⟨h11,hd,Nat.dvd_trans (by decide : 64∣512) hd⟩

/-- Bézout cancellation of normalized chart labels. If beta is a unit modulo
    r, two representatives of D/beta give the same label modulo r. -/
theorem affineLabel (beta r z z' D U V x y : Int)
    (hbez : x*beta+y*r=1)
    (h1 : beta*z-D=r*U) (h2 : beta*z'-D=r*V) :
    ∃ W : Int, z'-z=r*W := by
  refine ⟨x*(V-U)+y*(z'-z),?_⟩
  have h : beta*(z'-z)=r*(V-U) := by grind
  grind

/-- Under a growing chart beta = k*beta', the child label reduces to k*z. -/
theorem growingLabel (beta r z z' D U V x y k : Int)
    (hbez : x*beta+y*r=1)
    (h1 : (k*beta)*z-D=r*U) (h2 : beta*z'-D=r*V) :
    ∃ W : Int, z'-k*z=r*W := by
  refine ⟨x*(V-U)+y*(z'-k*z),?_⟩
  have h : beta*(z'-k*z)=r*(V-U) := by grind
  grind

/-- A unit period permits reducing exponents to their residues.
    No primality or external number-theoretic theorem is introduced here. -/
theorem powerPeriod (x r n l : Nat) (hl : 1<l)
    (hp : x^r % l=1) : x^n % l=x^(n%r)%l := by
  have h : n=n%r+r*(n/r) := (Nat.mod_add_div n r).symm
  calc
    x^n % l = x^(n%r+r*(n/r))%l := congrArg (fun k => x^k%l) h
    _ = (x^(n%r)*(x^r)^(n/r))%l := by rw [Nat.pow_add,Nat.pow_mul]
    _ = x^(n%r)%l := by
      have hpow : (x^r)^(n/r)%l=1 := by
        rw [Nat.pow_mod (x^r),hp]; simp [Nat.mod_eq_of_lt hl]
      rw [Nat.mul_mod,hpow]; simp

theorem powerCongruent (x r n m l : Nat) (hl : 1<l)
    (hp : x^r%l=1) (h : n%r=m%r) : x^n%l=x^m%l := by
  rw [powerPeriod x r n l hl hp,powerPeriod x r m l hl hp,h]

/-- The projective local equality follows directly from the two exponent
    congruences and the supplied unit periods for 2 and p. -/
theorem localIdentity (p a b c d A S J r l : Nat)
    (hl : 1<l) (h2 : 2^r%l=1) (hp : p^r%l=1)
    (h1 : (d*A)%r=(b*S)%r) (h2' : (c*A)%r=(J+a*S)%r) :
    (2^c*p^d)^A%l=(2^J*(2^a*p^b)^S)%l := by
  have hP := powerCongruent p r (d*A) (b*S) l hl hp h1
  have hQ := powerCongruent 2 r (c*A) (J+a*S) l hl h2 h2'
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  rw [←Nat.mul_assoc,←Nat.pow_add]
  calc
    _ = (2^(c*A)%l * (p^(d*A)%l))%l := Nat.mul_mod _ _ _
    _ = (2^(J+a*S)%l * (p^(b*S)%l))%l := by rw [hP,hQ]
    _ = _ := (Nat.mul_mod _ _ _).symm

/-- A prime dividing the projected determinant residue divides the true
    determinant, without any division by the exponent gcd. -/
theorem determinantDiv (R S b d a c J l U V W x y : Int)
    (hbez : x*R+y*S=1)
    (hb : b*S-d*R=l*U)
    (hj : J+S*a-R*c=l*V)
    (hJ : J=l*W) : ∃ K : Int, b*c-a*d=l*K := by
  refine ⟨x*(b*(W-V)+a*U)+y*(c*U+d*(W-V)), ?_⟩
  grind

/-- Exact gcd scaling. For a fresh prime k, gcd(beta,k) is either 1 or k. -/
theorem gcdGrowth (A beta r k : Nat) (hc : beta.Coprime r) :
    Nat.gcd (A*beta) (A*r*k)=A*Nat.gcd beta k := by
  rw [Nat.mul_assoc, Nat.gcd_mul_left, Nat.gcd_comm beta (r*k),
      hc.symm.gcd_mul_left_cancel k, Nat.gcd_comm k beta]

/-- Every label reducing to z modulo r has a unique base-r digit. -/
theorem affineDigit (z z' r k : Nat) (hr : 0<r)
    (hz : z'%r=z) (hb : z'<k*r) :
    ∃ i : Nat, i<k ∧ z'=z+i*r := by
  refine ⟨z'/r,(Nat.div_lt_iff_lt_mul hr).mpr hb,?_⟩
  have H := Nat.mod_add_div z' r
  rw [hz,Nat.mul_comm] at H
  exact H.symm

end Stage50
#print axioms Stage50.dyadicWeak
#print axioms Stage50.affineLabel
#print axioms Stage50.growingLabel
#print axioms Stage50.powerPeriod
#print axioms Stage50.powerCongruent
#print axioms Stage50.localIdentity
#print axioms Stage50.determinantDiv

#print axioms Stage50.gcdGrowth
#print axioms Stage50.affineDigit

#print axioms Stage50.dyadicWeak210
