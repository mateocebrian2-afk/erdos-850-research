import Cancela31
namespace Cubic850.N31
open Finset Matrix Real Momentos26 N30
variable {N W : ℕ} {S : Fin W → ℕ}
set_option maxHeartbeats 1500000

/-- Upper dual on the same point set as the arithmetic dual. The
horizontal maximizer is independent of the moment assignment.
Combining them pointwise permits exact cancellation of any chosen U. -/
theorem jointEnvelope
    (e : Ix (N:=N) (S:=S)) (σ τ : Equiv.Perm (Fin N))
    (M : Finset ℕ) (z w x U E : Fin N → ℝ)
    (s v : Fin W → ℝ) (c : ℕ → ℝ) (lam : Fin W → ℕ → ℝ)
    (hc : ∀ d ∈ M,0 < c d)
    (hE : ∀ (k h : Fin W) j,(k.val:ℝ)*w j+(h.val:ℝ)*x j+s k+v h+
      (∑ d ∈ M,lam k d*cheb d (z j))-U j ≤ E j) :
    (∑ j,((e (σ j)).1.val:ℝ)*w j)+(∑ j,((e (τ j)).1.val:ℝ)*x j)
      -(∑ k,∑ d ∈ M,c d*(blockSum e σ (fun j => cheb d (z j)) k)^2)-
      (∑ j,U j) ≤ (∑ j,E j)-(∑ k,(S k:ℝ)*s k)-(∑ k,(S k:ℝ)*v k)+
        (∑ k,∑ d ∈ M,(lam k d)^2/(4*c d)) := by
  have H := dualMoment e σ M z c lam hc
  have HE := sum_le_sum (s:=(univ : Finset (Fin N))) (fun j _ => hE (e (σ j)).1 (e (τ j)).1 j)
  simp only [sum_add_distrib,sum_sub_distrib] at HE
  rw [offsetSum e σ s,offsetSum e τ v] at HE
  linarith only [H,HE]

/-- Joint logarithmic upper bound, with no extremal vertical
transport cost, and the arbitrary shared pointwise potential U already
subtracted. -/
theorem jointLogUpper
    (e : Ix (N:=N) (S:=S)) (a : Fin N → ℕ) (x z h U E : Fin N → ℝ)
    (M : Finset ℕ) (τ : Equiv.Perm (Fin N)) (hW : 0 < W)
    (hx : ∀ j,x j ≠ 0) {r v : ℝ} (hr : 0 < r) (hr' : r < 1) (hv : 0 < v)
    (hz : ∀ j,-1 ≤ z j ∧ z j ≤ 1) (ha : ∀ i j,(a j:ℝ)-a i=v*(z j-z i))
    (hd : (inter e a x).det ≠ 0) (hM : ∀ d ∈ M,0 < d)
    (s t : Fin W → ℝ) (lam : Fin W → ℕ → ℝ)
    (hE : ∀ (k l : Fin W) j,(k.val:ℝ)*log |x j|+(l.val:ℝ)*h j+s k+t l+
      (∑ d ∈ M,lam k d*cheb d (z j))-U j ≤ E j) :
    log |(inter e a x).det|+(∑ j,((e (τ j)).1.val:ℝ)*h j)-(∑ j,U j) ≤
      (N:ℝ)*log W+
      (∑ k : Fin W, ((S k:ℝ)*((S k:ℝ)-1)/2*(log v-log 2-log r)
        -(S k:ℝ)*log (1-r)-∑ f : Fin (S k),log (f.val.factorial:ℝ)))+
      (∑ j,E j)-(∑ k,(S k:ℝ)*s k)-(∑ k,(S k:ℝ)*t k)+
      (∑ k,∑ d ∈ M,(lam k d)^2/(4*(r^d/(d:ℝ)))) := by
  let c (d : ℕ) := r^d/(d:ℝ)
  have hc : ∀ d ∈ M,0 < c d := by
    intro d hd
    exact div_pos (pow_pos hr _) (by exact_mod_cast hM d hd)
  let F : ℝ := ∑ k : Fin W, ((S k:ℝ)*((S k:ℝ)-1)/2*(log v-log 2-log r)
        -(S k:ℝ)*log (1-r)-∑ f : Fin (S k),log (f.val.factorial:ℝ))
  let C : ℝ := (∑ j,E j)-(∑ k,(S k:ℝ)*s k)-(∑ k,(S k:ℝ)*t k)+
      (∑ k,∑ d ∈ M,(lam k d)^2/(4*c d))
  let R : ℝ := F+C+(∑ j,U j)-(∑ j,((e (τ j)).1.val:ℝ)*h j)
  have hR (σ : Equiv.Perm (Fin N)) :
      (∑ j, ((e (σ j)).1.val:ℝ)*log |x j|) +
      (∑ k : Fin W, ((S k:ℝ)*((S k:ℝ)-1)/2*(log v-log 2-log r)
        -(S k:ℝ)*log (1-r)-(∑ d ∈ M, r^d/(d:ℝ)*(blockSum e σ (fun j => cheb d (z j)) k)^2)
        - ∑ f : Fin (S k),log (f.val.factorial:ℝ))) ≤ R := by
    have H := jointEnvelope e σ τ M z (fun j => log |x j|) h U E s t c lam hc hE
    dsimp [c] at H
    dsimp [R,F,C,c]
    simp only [sum_sub_distrib] at *
    linarith only [H]
  have H := cotaGeneralM e a x z M hW hx hr hr' hv hz ha hd R hR
  dsimp [R,F,C,c] at H
  linarith only [H]

/-- A direct contradictory criterion for any seven-block minor. In
particular, the two envelopes may be combined BEFORE summing over the
selected lattice, so its missing points are charged only once. -/
theorem jointWindowCriterion {n t c0 : ℕ} (e : Index7 n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (B : ℤ)
    (hn : 339 ≤ n) (hc : 1152*n ≤ c0) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (hB : B ≠ 0) (ho : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c0])
    (hd : (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0)
    (d : ℕ) (s : Fin 7 → ℝ) (lam3 : Fin 7 → Fin 3 → ℝ) (U : Id7 n → ℝ)
    (hU : ∀ k j,U j ≤ (k.val:ℝ)*(shifts n (l j)+m j)+s k+lam3 k (N29.residue3 (fun j => (l j).val) j))
    (z E : Id7 n → ℝ) (D : Finset ℕ) {r v : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hv : 0 < v)
    (hz : ∀ j,-1 ≤ z j ∧ z j ≤ 1)
    (ha : ∀ i j,((t*(l j).val+15*(shifts n (l j)+m j):ℕ):ℝ)-
        ((t*(l i).val+15*(shifts n (l i)+m i):ℕ):ℝ)=v*(z j-z i))
    (hD : ∀ d ∈ D,0 < d) (sA sH : Fin 7 → ℝ) (lam : Fin 7 → ℕ → ℝ)
    (hE : ∀ (k k' : Fin 7) j,(k.val:ℝ)*log |(B:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j)|+
        (k'.val:ℝ)*((l j).val:ℝ)*log |(B:ℝ)|+sA k+sH k'+
        (∑ d ∈ D,lam k d*cheb d (z j))-U j*log 3 ≤ E j) :
    43.952*(100*n:ℝ)^2*log 2+0.292*(100*n:ℝ)^2*log 5 <
      (700*n:ℝ)*log 7+
      (∑ k : Fin 7, ((sizes n k:ℝ)*((sizes n k:ℝ)-1)/2*(log v-log 2-log r)
        -(sizes n k:ℝ)*log (1-r)-∑ f : Fin (sizes n k),log (f.val.factorial:ℝ)))+
      (∑ j,E j)-(∑ k,(sizes n k:ℝ)*sA k)-(∑ k,(sizes n k:ℝ)*sH k)+
      (∑ k,∑ d ∈ D,(lam k d)^2/(4*(r^d/(d:ℝ))))+
      ((∑ k,(sizes n k:ℝ)*s k)+(∑ k,∑ v,(lam3 k v)^2/(2*(1+N29.geom 3 d)))+
      (1+N29.geom 3 d+2*d)*(700*n:ℝ)/2+
      ((∑ k,(sizes n k:ℝ)^2)-(700*n:ℝ))/4+1)*log 3 := by
  obtain ⟨τ,hmax,H⟩ := coupledWindow15 e l m B hn hc hm hi hB ho hcon hd d s lam3 U hU
  let L : Id7 n → ℕ := fun j => (l j).val
  let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
  let x : Id7 n → ℝ := fun j => (B:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j)
  have hx : ∀ j,x j ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Int.cast_ne_zero.mpr hB))) (by positivity)
  have hd' : (inter e (fun j => t*L j+15*M j) x).det ≠ 0 := by
    have hc' : ((N27.mat B t 15 e L M).det:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    rw [clearDenom ℝ hB] at hc'
    exact right_ne_zero_of_mul hc'
  have Hup := jointLogUpper e (fun j => t*L j+15*M j) x z
    (fun j => (L j:ℝ)*log |(B:ℝ)|) (fun j => U j*log 3) E D τ (by decide)
    hx hr hr' hv hz ha hd' hD sA sH lam (by
      intro k k' j
      dsimp [x,L,M]
      simpa only [mul_assoc] using hE k k' j)
  have HL : (∑ j,((e (τ j)).1.val:ℝ)*((L j:ℝ)*log |(B:ℝ)|)) =
      (dotAny e L τ:ℝ)*log |(B:ℝ)| := by
    unfold dotAny
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  rw [HL,←sum_mul] at Hup
  change _ < log |(inter e (fun j => t*L j+15*M j) x).det| +
    (dotAny e L τ:ℝ)*log |(B:ℝ)| at H
  push_cast at H Hup
  norm_num only [Nat.cast_ofNat] at Hup
  linarith only [H,Hup]

end Cubic850.N31
#print axioms Cubic850.N31.jointEnvelope
#print axioms Cubic850.N31.jointLogUpper
#print axioms Cubic850.N31.jointWindowCriterion
