import Std
namespace Stage61
set_option maxHeartbeats 0

/-- Elementary binomial expansions, as in Stage46, proved over Int. -/
theorem firstExpansion61 (x : Int) (n : Nat) :
    ∃ K : Int, (1+x)^n=1+(n:Int)*x+x^2*K := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K+(n:Int)+x*K, ?_⟩
    rw [Int.pow_succ,hK]
    simp only [Int.natCast_succ]
    grind

theorem secondExpansion61 (x : Int) (n : Nat) :
    ∃ K : Int, 2*(1+x)^n=2+2*(n:Int)*x+(n:Int)*((n:Int)-1)*x^2+x^3*K := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K*(1+x)+(n:Int)*((n:Int)-1), ?_⟩
    rw [Int.pow_succ,←Int.mul_assoc,hK]
    simp only [Int.natCast_succ]
    grind

theorem powAdd61 (x : Int) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ,ih,Int.mul_assoc]

theorem powMul61 (x : Int) (m n : Nat) : x^(m*n)=(x^m)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,powAdd61,Int.pow_succ,ih]

theorem mulPow61 (x y : Int) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ,Int.pow_succ,ih]
    ac_rfl

theorem evenNegPow61 (x : Int) (n : Nat) (hn : 2∣n) : (-x)^n=x^n := by
  obtain ⟨k,hk⟩ := hn
  rw [hk,powMul61 (-x),powMul61 x]
  have h : (-x)^2=x^2 := by grind
  rw [h]

theorem oddNegPow61 (x : Int) (n : Nat) (hn : n%2=1) : (-x)^n=-(x^n) := by
  have he : n=2*(n/2)+1 := by omega
  rw [he,Int.pow_succ,Int.pow_succ,evenNegPow61 x (2*(n/2)) (Nat.dvd_mul_right 2 _)]
  grind

/-- For the inverse orientation J=aD-cB is nonnegative.  The identity
    is exact, with no assumption that the first exponents are small. -/
theorem inverseMixedIdentity61 (p : Int) (a b c d B D J : Nat)
    (hJ : J+c*B=a*D) (hBD : d*B=b*D) :
    (2:Int)^J*((2:Int)^c*p^d)^B=((2:Int)^a*p^b)^D := by
  rw [mulPow61 (2^c) (p^d) B,mulPow61 (2^a) (p^b) D,
    ←powMul61 2 c B,←powMul61 p d B,←powMul61 2 a D,←powMul61 p b D,
    ←Int.mul_assoc,←powAdd61,hJ,hBD]

/-- Inverse q-side relation: Z=2^J, b/g=B even, d/g=D odd.
    The second equation gives the exact divisibility by q^u without any
    inverse of a residue and without requiring 3^t<q². -/
theorem inverseQRelation61 (q Z W X Y : Int) (B D u : Nat)
    (hB : 2∣B) (hD : D%2=1)
    (hX : X=3*q-1) (hY : Y=W*q^u-1)
    (he : Z*Y^B=X^D) : ∃ T : Int, Z+(1-3*q)^D=q^u*T := by
  have hy : Y=-(1-W*q^u) := by omega
  have hx : X=-(1-3*q) := by omega
  rw [hy,hx,evenNegPow61 _ _ hB,oddNegPow61 _ _ hD] at he
  obtain ⟨K,hK⟩ := firstExpansion61 (-(W*q^u)) B
  have he' : (1-W*q^u)^B=1-(B:Int)*(W*q^u)+(W*q^u)^2*K := by
    have H : 1-W*q^u=1+(-(W*q^u)) := by omega
    rw [H,hK]
    grind
  rw [he'] at he
  refine ⟨Z*((B:Int)*W-W^2*q^u*K),?_⟩
  grind

theorem inverseQFirst61 (q Z Q W T : Int) (D : Nat)
    (hq : q≠0) (hZ : Z=q*Q-1)
    (hh : Z+(1-q*W)^D=q^2*T) :
    ∃ L : Int, Q-(D:Int)*W=q*L := by
  obtain ⟨K,hK⟩ := firstExpansion61 (-(q*W)) D
  have hhK : (1-q*W)^D=1-(D:Int)*(q*W)+(q*W)^2*K := by
    have H : 1-q*W=1+(-(q*W)) := by omega
    rw [H,hK];grind
  rw [hhK,hZ] at hh
  refine ⟨T-W^2*K,?_⟩
  have hz : q*(Q-(D:Int)*W-q*(T-W^2*K))=0 := by grind
  have := (Int.mul_eq_zero.mp hz).resolve_left hq
  omega

/-- Opposite sign and D(D−1), rather than D(D+1), in the inverse orientation. -/
theorem inverseQSecond61 (q Z Q W T : Int) (D : Nat)
    (hq : q≠0) (hZ : Z=q*Q-1)
    (hh : Z+(1-q*W)^D=q^3*T) :
    ∃ L : Int, 2*Q-2*(D:Int)*W+(D:Int)*((D:Int)-1)*W^2*q=q^2*L := by
  obtain ⟨K,hK⟩ := secondExpansion61 (-(q*W)) D
  have hhK : 2*(1-q*W)^D=2-2*(D:Int)*(q*W)+(D:Int)*((D:Int)-1)*(q*W)^2-(q*W)^3*K := by
    have H : 1-q*W=1+(-(q*W)) := by omega
    rw [H,hK];grind
  have H : 2*Z+2*(1-q*W)^D=2*q^3*T := by grind
  rw [hhK,hZ] at H
  refine ⟨2*T+W^3*K,?_⟩
  have hz : q*(2*Q-2*(D:Int)*W+(D:Int)*((D:Int)-1)*W^2*q-q^2*(2*T+W^3*K))=0 := by grind
  have := (Int.mul_eq_zero.mp hz).resolve_left hq
  omega

theorem recoverD61 (q Q D L : Int) (he : Q-3*D=q*L)
    (hD : 0≤3*D) (hlt : 3*D<q) : Q%q=3*D := by
  have H : Q=3*D+q*L := by omega
  rw [H]
  simp [Int.add_emod,Int.mul_emod,Int.emod_eq_of_lt hD hlt]

/-- Inverse p-side first normalized expansion. P=p^b, H=p^(d-b),
    U=2^a, V=2^c, C=3^(t-u).  It constrains Q=(C−1)/P. -/
theorem inversePNormalized61 (P H U C V Q : Int) (n : Nat)
    (hP : P≠0) (hC : C=1+P*Q)
    (hh : P*H*V+1=C*(1+P*U)^n) :
    ∃ W : Int, H*V=Q+(n:Int)*U+P*W := by
  obtain ⟨K,hK⟩ := firstExpansion61 (P*U) n
  rw [hK] at hh
  let W := (n:Int)*U*Q+C*U^2*K
  refine ⟨W,?_⟩
  have he : P*(H*V-Q-(n:Int)*U-P*W)=0 := by dsimp [W];grind
  have := (Int.mul_eq_zero.mp he).resolve_left hP
  omega

theorem inversePFirst61 (P H U C V Q A : Int) (n : Nat)
    (hP : P≠0) (hC : C=1+P*Q) (hH : H=P*A)
    (hh : P*H*V+1=C*(1+P*U)^n) :
    ∃ W : Int, Q+(n:Int)*U=P*W := by
  obtain ⟨K,hK⟩ := inversePNormalized61 P H U C V Q n hP hC hh
  exact ⟨A*V-K,by grind⟩

/-- With d≥3b one obtains a second normalized p-adic digit.
    All identities are division-free and remain valid for every n. -/
theorem inversePSecond61 (P H U C V Q A : Int) (n : Nat)
    (hP : P≠0) (hC : C=1+P*Q) (hH : H=P^2*A)
    (hh : P*H*V+1=C*(1+P*U)^n) :
    ∃ W : Int, 2*Q+2*(n:Int)*U-(n:Int)*((n:Int)+1)*U^2*P=P^2*W := by
  have hH' : H=P*(P*A) := by grind
  obtain ⟨R,hR⟩ := inversePFirst61 P H U C V Q (P*A) n hP hC hH' hh
  obtain ⟨K,hK⟩ := secondExpansion61 (P*U) n
  have hExpanded : 2*(P*H*V+1)=C*(2*(1+P*U)^n) := by grind
  rw [hK] at hExpanded
  let W := 2*A*V-2*(n:Int)*U*R-Q*(n:Int)*((n:Int)-1)*U^2-C*U^3*K
  refine ⟨W,?_⟩
  have hQ : Q=P*R-(n:Int)*U := by omega
  have he : P*(2*Q+2*(n:Int)*U-(n:Int)*((n:Int)+1)*U^2*P-P^2*W)=
      C*(2+2*(n:Int)*(P*U)+(n:Int)*((n:Int)-1)*(P*U)^2+(P*U)^3*K)-2*(P*H*V+1) := by
    dsimp [W]
    rw [hH,hC,hQ]
    clear hh hH' hR hK hExpanded hQ hC hH hP W
    grind
  have hz : P*(2*Q+2*(n:Int)*U-(n:Int)*((n:Int)+1)*U^2*P-P^2*W)=0 :=
    he.trans (by omega)
  have := (Int.mul_eq_zero.mp hz).resolve_left hP
  omega

#print axioms Stage61.inverseMixedIdentity61
#print axioms Stage61.inverseQRelation61
#print axioms Stage61.inverseQFirst61
#print axioms Stage61.inverseQSecond61
#print axioms Stage61.recoverD61
#print axioms Stage61.inversePNormalized61
#print axioms Stage61.inversePFirst61
#print axioms Stage61.inversePSecond61
end Stage61
