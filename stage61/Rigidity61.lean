import InverseBridge61
namespace Stage61
set_option maxHeartbeats 0

/-- A nonzero normalized digit shows exact first-power divisibility. -/
theorem noSquare61 (q Z Q : Int) (hq : q≠0)
    (hZ : Z=q*Q-1) (hQ : Q%q≠0) : ¬ q^2∣Z+1 := by
  intro h
  obtain ⟨K,hK⟩ := h
  rw [hZ] at hK
  have H : q*(Q-q*K)=0 := by grind
  have hQ' : Q=q*K := by
    have := (Int.mul_eq_zero.mp H).resolve_left hq
    omega
  apply hQ
  rw [hQ']
  simp

/-- If q is odd and a particular exponent J gives 2^J=-1 mod q
    but not mod q², q cannot be a base-two Wieferich prime.
    The proof in fact uses only that q is odd, not primality. -/
theorem noWieferich61 (q J : Nat) (Q : Int) (hq : 1<q) (hodd : q%2=1)
    (hZ : (2:Int)^J=(q:Int)*Q-1) (hQ : Q%(q:Int)≠0) :
    ¬ (q:Int)^2∣(2:Int)^(q-1)-1 := by
  intro h
  obtain ⟨K,hK⟩ := h
  let n := q-1
  have hn : 2∣n := Nat.dvd_of_mod_eq_zero (by dsimp [n];omega)
  have hbase : (2:Int)^n=1+(q:Int)^2*K := by dsimp [n];omega
  obtain ⟨R,hR⟩ := firstExpansion61 ((q:Int)^2*K) J
  have hW : ((2:Int)^J)^n=1+(q:Int)^2*((J:Int)*K+(q:Int)^2*K^2*R) := by
    rw [←powMul61,Nat.mul_comm, powMul61,hbase,hR]
    grind
  have hm : (q:Int)*Q-1=-(1-(q:Int)*Q) := by omega
  rw [hZ,hm,evenNegPow61 _ _ hn] at hW
  obtain ⟨S,hS⟩ := firstExpansion61 (-((q:Int)*Q)) n
  have hS' : (1-(q:Int)*Q)^n=1-(n:Int)*(q:Int)*Q+((q:Int)*Q)^2*S := by
    have E : 1-(q:Int)*Q=1+(-((q:Int)*Q)) := by omega
    rw [E,hS];grind
  rw [hS'] at hW
  let L := Q^2*S-((J:Int)*K+(q:Int)^2*K^2*R)
  have he : (q:Int)*((n:Int)*Q-(q:Int)*L)=0 := by dsimp [L];grind
  have hnQ : (n:Int)*Q=(q:Int)*L := by
    have := (Int.mul_eq_zero.mp he).resolve_left (by omega : (q:Int)≠0)
    omega
  have hnint : (n:Int)=(q:Int)-1 := by dsimp [n];omega
  rw [hnint] at hnQ
  have hdiv : Q=(q:Int)*(Q-L) := by grind
  apply hQ
  rw [hdiv]
  simp

/-- Full q-side non-Wieferich restriction from the original inverse
    equations, with the same normalized determinant hypotheses. -/
theorem inverseRigidity61 (p q a b c d t u B D J : Nat)
    (hp : 5≤p) (hb : 6≤b) (hq : p^b<q) (hqodd : q%2=1)
    (ht : t<2*p) (htu : 2*u<t) (hu3 : 3≤u)
    (hB : 2∣B) (hDodd : D%2=1) (hDle : D≤d)
    (hJ : J+c*B=a*D) (hrel : d*B=b*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ¬ (q:Int)^2∣(2:Int)^J+1 ∧ ¬ (q:Int)^2∣(2:Int)^(q-1)-1 := by
  obtain ⟨Q,L,hZ,hQ,hL⟩ := inverseQOriginal61 p q a b c d t u B D J hp hb hq ht htu hu3 hB hDodd hDle hJ hrel hx hy
  have hQ0 : Q%(q:Int)≠0 := by rw [hQ];omega
  have hq1 : 1<q := by
    have H := Nat.pow_le_pow_right (by omega : 0<p) (show 1≤b by omega)
    rw [Nat.pow_one] at H
    omega
  exact ⟨noSquare61 (q:Int) ((2:Int)^J) Q (by omega) hZ hQ0,
    noWieferich61 q J Q hq1 hqodd hZ hQ0⟩

#print axioms Stage61.noSquare61
#print axioms Stage61.noWieferich61
#print axioms Stage61.inverseRigidity61
end Stage61
