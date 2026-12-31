import Std
namespace Stage47

theorem powFirst (x : Int) (n : Nat) :
    ∃ K : Int, (1+x)^n=1+(n:Int)*x+x^2*K := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K+(n:Int)+x*K, ?_⟩
    rw [Int.pow_succ,hK]
    simp only [Int.natCast_succ]
    grind

/-- The normalized binary logarithm of 3 stabilizes modulo 64.
    Here a=n+7. -/
theorem log3Stable (n : Nat) :
    ∃ K : Int, (3:Int)^(2^(n+5))=1+(2:Int)^(n+7)*(61+64*K) := by
  induction n with
  | zero => exact ⟨226198753521, by decide⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    let L : Int := 61+64*K
    refine ⟨K+(2:Int)^n*L^2, ?_⟩
    have he : 2^(n+1+5)=(2^(n+5):Nat)+2^(n+5) := by
      rw [show n+1+5=n+5+1 by omega,Nat.pow_succ, Nat.mul_two]
    have hp : (2:Int)^(n+1+7) = (2:Int)^(n+7)*2 := by
      rw [show n+1+7=n+7+1 by omega,Int.pow_succ]
    have hp' : (2:Int)^(n+7) = 128*(2:Int)^n := by
      rw [Int.pow_add, show (2:Int)^7=128 by decide, Int.mul_comm]
    rw [he,Int.pow_add,hK,hp,hp']
    dsimp [L]
    grind

/-- First-order expansion with the coefficient 61 known modulo 64. -/
theorem exp3 (P F K : Int) (k : Nat) (hP : P=128*F) :
    ∃ V : Int, (1+P*(61+64*K))^k=1+P*(61*(k:Int)+64*V) := by
  obtain ⟨W,hW⟩ := powFirst (P*(61+64*K)) k
  refine ⟨K*(k:Int)+2*F*(61+64*K)^2*W, ?_⟩
  rw [hW,hP]
  grind

/-- Uniform first-order expansion of (1+2^a p^b)^u when p^b≡1 mod 64. -/
theorem exp2 (P F H : Int) (u : Nat) (hP : P=128*F) :
    ∃ V : Int, (1+P*(1+64*H))^u=1+P*((u:Int)+64*V) := by
  obtain ⟨W,hW⟩ := powFirst (P*(1+64*H)) u
  refine ⟨H*(u:Int)+2*F*(1+64*H)^2*W, ?_⟩
  rw [hW,hP]
  grind

/-- Combining the two expansions: if the product is 1 mod 64P,
    the normalized binary exponent k satisfies 61k+u≡0 mod 64. -/
theorem normalized (P F k u V W H : Int) (hP : P=128*F) (hne : P≠0)
    (h : (1+P*(61*k+64*V))*(1+P*(u+64*W))=1+64*P*H) :
    ∃ K : Int, 61*k+u=64*K := by
  let K := H-V-W-2*F*(61*k+64*V)*(u+64*W)
  refine ⟨K, ?_⟩
  have he : P*(61*k+u-64*K)=0 := by
    dsimp [K]
    grind
  have hz := (Int.mul_eq_zero.mp he).resolve_left hne
  omega

theorem invert61 (k u K : Int) (h : 61*k+u=64*K) :
    ∃ v : Int, k+21*u=64*v := by
  exact ⟨21*K-20*k, by grind⟩

theorem residues (k u K : Int) (hu : u=5 ∨ u=7) (h : 61*k+u=64*K) :
    (u=5 ∧ k%64=23) ∨ (u=7 ∧ k%64=45) := by
  obtain ⟨V,hV⟩ := invert61 k u K h
  rcases hu with rfl|rfl
  · left; refine ⟨rfl,?_⟩; omega
  · right; refine ⟨rfl,?_⟩; omega
theorem powMul (x : Int) (a k : Nat) : x^(a*k)=(x^a)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,Int.pow_add,ih,Int.pow_succ]

/-- End-to-end uniform dyadic congruence, in variables n=a−7 and k=E/2^(a−2).
    U is the odd-prime power p^b, H witnesses U≡1 (mod 64), and the
    right side represents c≥a+6. -/
theorem uniform (n k u : Nat) (U H V : Int)
    (hu : (u:Int)=5 ∨ (u:Int)=7) (hU : U=1+64*H)
    (h : (3:Int)^(2^(n+5)*k)*(1+(2:Int)^(n+7)*U)^u =
          1+64*(2:Int)^(n+7)*V) :
    ((u:Int)=5 ∧ (k:Int)%64=23) ∨ ((u:Int)=7 ∧ (k:Int)%64=45) := by
  obtain ⟨K,hK⟩ := log3Stable n
  have hP : (2:Int)^(n+7)=128*(2:Int)^n := by
    rw [Int.pow_add, show (2:Int)^7=128 by decide, Int.mul_comm]
  obtain ⟨V1,hV1⟩ := exp3 ((2:Int)^(n+7)) ((2:Int)^n) K k hP
  obtain ⟨V2,hV2⟩ := exp2 ((2:Int)^(n+7)) ((2:Int)^n) H u hP
  rw [powMul,hK,hU,hV1,hV2] at h
  have hn : (2:Int)^(n+7)≠0 := Int.pow_ne_zero (by decide)
  obtain ⟨W,hW⟩ := normalized ((2:Int)^(n+7)) ((2:Int)^n) (k:Int) (u:Int) V1 V2 V hP hn h
  exact residues (k:Int) (u:Int) W hu hW

end Stage47
#print axioms Stage47.log3Stable
#print axioms Stage47.exp3
#print axioms Stage47.exp2
#print axioms Stage47.normalized
#print axioms Stage47.invert61
#print axioms Stage47.residues

#print axioms Stage47.powMul
#print axioms Stage47.uniform
