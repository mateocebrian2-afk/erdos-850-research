import HalfPolynomial70
namespace Stage70
open Finset
set_option maxHeartbeats 0

def altSum70 (f : Nat→Int) (n : Nat) : Int :=
  ∑ j ∈ range n, (-1:Int)^j*f j

theorem signedBounds70 (f : Nat→Int) (n : Nat) (hf0 : 0<f 0)
    (hmono : ∀ j<n, f j<f (j+1)) :
    0<(-1:Int)^n*altSum70 f (n+1) ∧ (-1:Int)^n*altSum70 f (n+1)≤f n := by
  induction n with
  | zero =>
    simp [altSum70,hf0]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (fun j hj => hmono j (by omega))
    have hsq : (-1:Int)^n*(-1:Int)^n=1 := by
      rw [←pow_add,show n+n=2*n by omega,pow_mul]
      norm_num
    have H : (-1:Int)^(n+1)*altSum70 f (n+2) =
        f (n+1)-(-1:Int)^n*altSum70 f (n+1) := by
      rw [show altSum70 f (n+2)=altSum70 f (n+1)+(-1:Int)^(n+1)*f (n+1) by
        unfold altSum70; rw [show n+2=n+1+1 by omega,Finset.sum_range_succ]]
      rw [pow_succ]
      calc
        _ = ((-1:Int)^n*(-1:Int)^n)*f (n+1)-(-1:Int)^n*altSum70 f (n+1) := by ring
        _ = _ := by rw [hsq,one_mul]
    rw [H]
    have hm := hmono n (by omega)
    omega


/-- Any omitted coefficient is divisible by the corresponding power. -/
theorem halfTailDiff70 (u m k : Nat) (x : Int) (hk : k≤m) :
    x^k∣halfTail70 u m x-halfTail70 u k x := by
  unfold halfTail70
  rw [show m=k+(m-k) by omega,Finset.sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro j hj
  rw [pow_add x]
  exact ⟨(-1:Int)^(k+j)*(halfCoeff70 u (k+j):Int)*x^j,by ring⟩

theorem halfIdentity70 (u k : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤10) :
    x^k∣(1+x)^u*(halfTail70 u k x)^2-(scale70:Int)^2 := by
  obtain ⟨R,H⟩ := fullHalf70 u x hu
  obtain ⟨W,HW⟩ := halfTailDiff70 u 10 k x hk
  have he : x^10=x^k*x^(10-k) := by rw [←pow_add,Nat.add_sub_cancel' hk]
  have HW' : halfTail70 u 10 x=halfTail70 u k x+x^k*W := by linarith only [HW]
  rw [HW',he] at H
  refine ⟨x^(10-k)*R-(1+x)^u*(2*halfTail70 u k x*W+x^k*W^2),?_⟩
  linear_combination H

theorem halfSquaredCong70 (P U Z : Int) (u k : Nat) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : k≤10)
    (h : P^k∣Z^2*(1+P*U)^u-1) :
    P^k∣((scale70:Int)*Z)^2-(halfTail70 u k (P*U))^2 := by
  obtain ⟨R,HR⟩ := halfIdentity70 u k (P*U) hu hk
  obtain ⟨V,HV⟩ := h
  rw [mul_pow] at HR
  refine ⟨(halfTail70 u k (P*U))^2*V-Z^2*U^k*R,?_⟩
  linear_combination (halfTail70 u k (P*U))^2*HV-Z^2*HR

theorem halfConstMod70 (u k : Nat) (x : Int) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hk : 0<k) :
    x∣halfTail70 u k x-(scale70:Int) := by
  have H := halfTailDiff70 u k 1 x (by omega)
  simpa [halfTail70,halfConst70 u hu] using H

/-- Sign and absolute magnitude of the scaled half-inverse truncation. -/
theorem halfBounds70 (p b U u k : Nat) (hp : 970000000000000<p)
    (hU : 0<U) (hUp : U≤p) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hk : 0<k) (hk10 : k≤10) (hkb : k≤b) :
    let S := halfTail70 u k (((p^b:Nat):Int)*(U:Int))
    let sign := (-1:Int)^(k-1)
    0 < sign*S ∧ 2*(sign*S)<((p^b:Nat):Int)^k := by
  dsimp only
  let P := p^b
  let C := fun j : Nat => halfCoeff70 u j*U^j
  let f := fun j : Nat => (C j:Int)*(P:Int)^j
  have hPpos : 0<P := by unfold P;positivity
  have hf0 : 0<f 0 := by simp [f,C,halfConst70 u hu,scale70]
  have hcoef (j : Nat) (hj : j<k) : 2*C j<P := by
    have H := (halfCoeffBound70 u j hu (by omega)).2
    have H1 : U^j≤p^(b-1) := (Nat.pow_le_pow_left hUp _).trans
      (Nat.pow_le_pow_right (by omega : 0<p) (by omega))
    have H2 : (2*halfCoeff70 u j)*U^j<p*p^(b-1) :=
      Nat.mul_lt_mul_of_lt_of_le (H.trans hp) H1 (by positivity)
    unfold C P
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)] at H2
    simpa [mul_assoc] using H2
  have hposC (j : Nat) (hj : j<k) : 0<C j := by
    unfold C
    exact Nat.mul_pos (halfCoeffBound70 u j hu (by omega)).1 (pow_pos hU _)
  have hmono : ∀ j<k-1, f j<f (j+1) := by
    intro j hj
    have hc : (C j:Int)<P := by exact_mod_cast (show C j<P by have H := hcoef j (by omega);omega)
    have H := mul_lt_mul_of_pos_right hc (show 0<(P:Int)^j by positivity)
    have H1 : (1:Int)≤C (j+1) := by exact_mod_cast hposC (j+1) (by omega)
    have H2 := mul_le_mul_of_nonneg_right H1 (show (0:Int)≤(P:Int)^(j+1) by positivity)
    dsimp [f]
    rw [pow_succ] at H2 ⊢
    nlinarith only [H,H2]
  obtain ⟨H1,H2⟩ := signedBounds70 f (k-1) hf0 hmono
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at H1 H2
  have he : halfTail70 u k ((P:Int)*(U:Int))=altSum70 f k := by
    unfold halfTail70 altSum70
    apply Finset.sum_congr rfl
    intro j hj
    unfold f C
    push_cast
    rw [mul_pow]
    ring
  change _ ∧ 2*((-1:Int)^(k-1)*halfTail70 u k ((P:Int)*(U:Int)))<(P:Int)^k
  rw [he]
  refine ⟨H1,?_⟩
  have HH : (2:Int)*(C (k-1):Int)<P := by exact_mod_cast hcoef (k-1) (by omega)
  have hmul := mul_lt_mul_of_pos_right HH (show 0<(P:Int)^(k-1) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left H2 (show (0:Int)≤2 by decide)
  dsimp [f] at hmul2
  rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)] at hmul
  linarith only [hmul,hmul2]

#print axioms Stage70.halfIdentity70
#print axioms Stage70.halfSquaredCong70
#print axioms Stage70.halfBounds70
end Stage70

