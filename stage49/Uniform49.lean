import Std
namespace Stage49

/-- The projective relation fixes the residue of the unknown a modulo the
    common divisor G = gcd(A,l-1). The log equation then forces the x orbit. -/
theorem orbitLog (G S J a h i U V x y : Int)
    (hbez : x*S+y*G=1) (ha : J+S*a=G*U)
    (hi : S*i+J*h=G*V) : ∃ K : Int, i-a*h=G*K := by
  refine ⟨x*(V-U*h)+y*(i-a*h), ?_⟩
  have he : S*(i-a*h)=G*(V-U*h) := by grind
  grind

/-- If all affine children are excluded, coverage forces a growing child.
    This implication is independent of the other prime projections. -/
theorem forcedDivisor (A B k A' : Nat)
    (hg : A'=A*k) (hdiv : A'∣B) : k∣B := by
  rw [hg] at hdiv
  exact Nat.dvd_trans (Nat.dvd_mul_left k A) hdiv

theorem combineIndependent (A B k l : Nat)
    (ha : A∣B) (hk : k∣B) (hl : l∣B)
    (hak : A.Coprime k) (hal : A.Coprime l) (hkl : k.Coprime l) :
    (A*k*l)∣B := by
  have h1 := hak.mul_dvd_of_dvd_of_dvd ha hk
  exact (hal.mul_left hkl).mul_dvd_of_dvd_of_dvd h1 hl

/-- A product of mandatory coprime factors larger than the cap is impossible. -/
theorem capContradiction (B P : Nat) (hB : 0<B) (hcap : B<1000000000000)
    (hp : P∣B) (hP : 1000000000000≤P) : False := by
  have h := Nat.le_of_dvd hB hp
  omega

theorem min17 (A B : Nat)
    (hA : A=2162160 ∨ A=2882880 ∨ A=4324320 ∨ A=8648640)
    (hB : 0<B) (hdiv : A*17∣B) : 36756720≤B ∧ 12252240∣B := by
  have h1 := Nat.le_of_dvd hB hdiv
  have h2 : 12252240∣A*17 := by
    rcases hA with h|h|h|h <;> rw [h] <;> decide
  constructor
  · rcases hA with h|h|h|h <;> rw [h] at h1 <;> omega
  · exact Nat.dvd_trans h2 hdiv

end Stage49
#print axioms Stage49.orbitLog
#print axioms Stage49.forcedDivisor
#print axioms Stage49.combineIndependent
#print axioms Stage49.capContradiction
#print axioms Stage49.min17
