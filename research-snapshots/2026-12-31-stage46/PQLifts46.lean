import Std
namespace Stage46

/-- The projective determinant condition forces divisibility of the
    true determinant by any modulus dividing the projected J. -/
theorem detMultiple (R S b d a c J l U V W x y : Int)
    (hbez : x*R+y*S=1)
    (hb : b*S-d*R=l*U)
    (hj : J+S*a-R*c=l*V)
    (hJ : J=l*W) :
    ∃ K : Int, b*c-a*d=l*K := by
  refine ⟨x*(b*(W-V)+a*U)+y*(c*U+d*(W-V)), ?_⟩
  grind

/-- If 2Δ divides q−1, any local divisor of Δ forces q≡1 and X≡2. -/
theorem qAtOne (l K H q X : Int)
    (hq : q-1=2*(l*K)*H) (hX : X+1=3*q) :
    ∃ T : Int, X-2=l*T := by
  exact ⟨6*K*H, by grind⟩

theorem powPlusFirst (x : Int) (n : Nat) :
    ∃ K : Int, (1+x)^n=1+(n:Int)*x+x^2*K := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K+(n:Int)+x*K, ?_⟩
    rw [Int.pow_succ,hK]
    simp only [Int.natCast_succ]
    grind

/-- Normalized p-side expansion. In the application P=p^d, H=p^(b−d),
    U=2^a, V=2^c, C=3^(t−u), C−1=P*Q. This is stronger than H|V−Q. -/
theorem pNormalized (P H U C V Q : Int) (n : Nat)
    (hP : P≠0) (hC : C=1+P*Q)
    (hh : P*V+1=C*(1+P*H*U)^n) :
    ∃ W : Int, V-Q=H*((n:Int)*U+P*W) := by
  obtain ⟨K,hK⟩ := powPlusFirst (P*H*U) n
  rw [hK] at hh
  let W := (n:Int)*U*Q+C*H*U^2*K
  refine ⟨W, ?_⟩
  have he : P*(V-Q-H*((n:Int)*U+P*W))=0 := by
    dsimp [W]
    grind
  have hz : V-Q-H*((n:Int)*U+P*W)=0 := (Int.mul_eq_zero.mp he).resolve_left hP
  omega

/-- Normalized first q-side congruence. Z=2^J, W=3, Q=(Z+1)/q.
    The hypothesis encodes the exact q² congruence supplied by the two equations. -/
theorem qFirst (q Z Q W T : Int) (D : Nat)
    (hq : q≠0) (hZ : Z=q*Q-1)
    (hh : Z*(1-q*W)^D+1=q^2*T) :
    ∃ L : Int, Q+(D:Int)*W=q*L := by
  obtain ⟨K,hK⟩ := powPlusFirst (-(q*W)) D
  have hK' : (1-q*W)^D=1-(D:Int)*(q*W)+(q*W)^2*K := by
    have he : 1-q*W=1+(-(q*W)) := by omega
    rw [he,hK]
    grind
  rw [hK'] at hh
  let L := T+(D:Int)*W*Q-Z*W^2*K
  refine ⟨L, ?_⟩
  have he : q*(Q+(D:Int)*W-q*L)=0 := by
    dsimp [L]
    grind
  have hz : Q+(D:Int)*W-q*L=0 := (Int.mul_eq_zero.mp he).resolve_left hq
  omega

/-- Denominator-free second-order binomial expansion. -/
theorem powPlusSecond (x : Int) (n : Nat) :
    ∃ K : Int, 2*(1+x)^n=2+2*(n:Int)*x+(n:Int)*((n:Int)-1)*x^2+x^3*K := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K*(1+x)+(n:Int)*((n:Int)-1), ?_⟩
    rw [Int.pow_succ,←Int.mul_assoc,hK]
    simp only [Int.natCast_succ]
    grind

/-- The second normalized q-side congruence, valid when the original
    congruence is available modulo q³.  With W=3 this gives the coefficient
    9 D(D+1). -/
theorem qSecond (q Z Q W T : Int) (D : Nat)
    (hq : q≠0) (hZ : Z=q*Q-1)
    (hh : Z*(1-q*W)^D+1=q^3*T) :
    ∃ L : Int, 2*Q+2*(D:Int)*W+(D:Int)*((D:Int)+1)*W^2*q=q^2*L := by
  have hh2 : Z*(1-q*W)^D+1=q^2*(q*T) := by rw [hh]; grind
  obtain ⟨K,hK⟩ := qFirst q Z Q W (q*T) D hq hZ hh2
  obtain ⟨P,hP⟩ := powPlusSecond (-(q*W)) D
  have hP' : 2*(1-q*W)^D=2-2*(D:Int)*(q*W)+(D:Int)*((D:Int)-1)*(q*W)^2-(q*W)^3*P := by
    have he : 1-q*W=1+(-(q*W)) := by omega
    rw [he,hP]
    grind
  have hhh : Z*(2*(1-q*W)^D)+2=2*q^3*T := by grind
  rw [hP'] at hhh
  let L := 2*T+2*(D:Int)*W*K-(D:Int)*((D:Int)-1)*W^2*Q+Z*W^3*P
  refine ⟨L, ?_⟩
  have hQ : Q=q*K-(D:Int)*W := by omega
  have heq : q*(2*Q+2*(D:Int)*W+(D:Int)*((D:Int)+1)*W^2*q-q^2*L) =
      Z*(2-2*(D:Int)*(q*W)+(D:Int)*((D:Int)-1)*(q*W)^2-(q*W)^3*P)+2-2*q^3*T := by
    dsimp [L]
    rw [hZ,hQ]
    clear hh hh2 hP hP' hhh hK hZ hQ hq L
    grind
  have he : q*(2*Q+2*(D:Int)*W+(D:Int)*((D:Int)+1)*W^2*q-q^2*L)=0 :=
    heq.trans (by omega)
  have hz := (Int.mul_eq_zero.mp he).resolve_left hq
  omega

theorem unitAfterNormalize (p P H U W n Q V L : Int)
    (hP : P=p*L) (h : V-Q=H*(n*U+P*W))
    (hn : ¬∃ K : Int, n*U=p*K) :
    ¬∃ K : Int, n*U+P*W=p*K := by
  intro hK
  obtain ⟨K,hK⟩ := hK
  exact hn ⟨K-L*W, by grind⟩

theorem qRecover (q Q D L : Int) (h : Q+3*D=q*L)
    (hD : 0≤3*D) (hlt : 3*D<q) : (-Q)%q=3*D := by
  have he : -Q=3*D+q*(-L) := by grind
  rw [he]
  simp [Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt hD hlt]

end Stage46
#print axioms Stage46.detMultiple
#print axioms Stage46.qAtOne
#print axioms Stage46.powPlusFirst
#print axioms Stage46.pNormalized
#print axioms Stage46.qFirst

#print axioms Stage46.powPlusSecond
#print axioms Stage46.qSecond

#print axioms Stage46.unitAfterNormalize
#print axioms Stage46.qRecover
