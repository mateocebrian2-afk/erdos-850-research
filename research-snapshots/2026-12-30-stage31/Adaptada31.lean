import Variable31
namespace Cubic850.N31
open Finset Matrix Real N30 Momentos26
set_option maxHeartbeats 1500000
/-- The lower bound on the unnormalized real determinant after coupling:
there is no minimum transport term anywhere in the conclusion. -/
theorem coupledWindowVariable15 {n t c : ℕ} (e : Index7 n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (B : ℤ)
    (hn : 339 ≤ n) (hc : 1152*n ≤ c) (hcU : c < 1152*(n+1)) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (hB : B ≠ 0) (ho : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (hd : (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0)
    (d : ℕ) (s : Fin 7 → ℝ) (lam : Fin 7 → Fin 3 → ℝ) (U : Id7 n → ℝ)
    (hU : ∀ k j,U j ≤ (k.val:ℝ)*(shifts n (l j)+m j)+s k+lam k (N29.residue3 (fun j => (l j).val) j)) :
    let L : Id7 n → ℕ := fun j => (l j).val
    let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
    let C : ℝ := (∑ j,U j)-(∑ k,(sizes n k:ℝ)*s k)-
      (∑ k,∑ v,(lam k v)^2/(2*(1+N29.geom 3 d)))-
      (1+N29.geom 3 d+2*d)*(700*n:ℝ)/2-
      ((∑ k,(sizes n k:ℝ)^2)-(700*n:ℝ))/4-1
    ∃ (τ : Equiv.Perm (Id7 n)),
      (∀ σ,dotAny e L σ ≤ dotAny e L τ) ∧
      (43.952*(100*n:ℝ)^2+1.245*(100*n:ℝ)*((c:ℝ)-1152*n))*log 2 + C*log 3 + 0.292*(100*n:ℝ)^2*log 5 <
      log |(inter e (fun j => t*L j+15*M j)
        (fun j => (B:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j))).det| +
        (dotAny e L τ:ℝ)*log |(B:ℝ)| := by
  intro L M C
  obtain ⟨τ,υ,D,hmax,hmin,hD,hmat,habs,h2,h3,h5,hlo⟩ :=
    sevenWindowArithmetic e l m B hn hc hm hi hB ho hcon hd
  let a := (∑ j,L j*6)-dotAny e L τ
  let b := dotAny e M υ
  have ha (σ : Equiv.Perm (Id7 n)) : a ≤ N27.L L (fun j => (e (σ j)).1) := by
    have hh := dotTotal e L σ
    have h := hmax σ
    change dotAny e L σ ≤ dotAny e L τ at h
    change _ + dotAny e L σ = ∑ j,L j*6 at hh
    dsimp [a]
    omega
  have hb (σ : Equiv.Perm (Id7 n)) : b ≤ N27.P M (fun j => (e (σ j)).1) := hmin σ
  obtain ⟨D',hD',hD0,hv⟩ := coupledPrime3 (t:=t) (u:=15) (by decide) B hB e L M a b ha hb hd d s lam U (by simpa [L,M,Nat.cast_add] using hU)
  have hEq : D = D' := by
    apply mul_left_cancel₀ (a:=B^a*(-3:ℤ)^b) (mul_ne_zero (pow_ne_zero _ hB) (by positivity))
    exact hmat.symm.trans hD'
  rw [←hEq] at hv
  have hv' : C-(b:ℝ) < padicValNat 3 D.natAbs := by
    dsimp [C]
    push_cast at hv
    linarith only [hv]
  obtain ⟨A,Z,hdiv,hbin⟩ := binaryWindowVariable7 ho hcon e L M hn hc hcU
  rw [hmat] at hdiv
  have hZ : Odd (B^a*(-3:ℤ)^b) := ho.pow.mul ((show Odd (-3:ℤ) by exact ⟨-2,by norm_num⟩).pow)
  have h2' := hbin.trans (normalizedBinaryVal hZ hD hdiv)
  exact ⟨τ,hmax,cancelLog hD (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) habs h2' hv' h5⟩

/-- Fully numerical lower bound for the real determinant with the
maximum horizontal exponent retained, but no minimum vertical exponent. -/
theorem quantitativeVariable15 {n t c : ℕ} (e : Index7 n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (B : ℤ)
    (hn : 339 ≤ n) (hc : 1152*n ≤ c) (hcU : c < 1152*(n+1)) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (hB : B ≠ 0) (ho : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (hd : (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0) :
    let L : Id7 n → ℕ := fun j => (l j).val
    let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
    ∃ (τ : Equiv.Perm (Id7 n)),
      (∀ σ,dotAny e L σ ≤ dotAny e L τ) ∧
      (100*n:ℝ)^2*(43.952*log 2 + 16.284*log 3 + 0.292*log 5)+1.245*(100*n:ℝ)*((c:ℝ)-1152*n)*log 2 <
      log |(inter e (fun j => t*L j+15*M j)
        (fun j => (B:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j))).det| +
        (dotAny e L τ:ℝ)*log |(B:ℝ)| := by
  intro L M
  obtain ⟨τ,hmax,H⟩ := coupledWindowVariable15 e l m B hn hc hcU hm hi hB ho hcon hd
    8 (sraw n) (lraw n) (Uraw n l m) (Uraw_le hn l m)
  have Hp := mul_le_mul_of_nonneg_right (coupledCoefficient hn l m hm hi)
    (log_nonneg (by norm_num : (1:ℝ)≤3))
  refine ⟨τ,hmax,?_⟩
  norm_num at H Hp ⊢
  linarith only [H,Hp]

theorem preparedVariable15 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) :
    let n := c/1152
    ∃ (B : ℤ) (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
      (τ : Equiv.Perm (Id7 n)),
      339 ≤ n ∧ 1152*n ≤ c ∧
      (B=(q:ℤ) ∨ B=-(q:ℤ)) ∧ (∀ j,m j < heights n (l j)) ∧
      Function.Injective (fun j => ((l j).val,m j)) ∧
      (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0 ∧
      (∀ σ,dotAny e (fun j => (l j).val) σ ≤ dotAny e (fun j => (l j).val) τ) ∧
      (100*n:ℝ)^2*(43.952*log 2+16.284*log 3+0.292*log 5)+1.245*(100*n:ℝ)*((c:ℝ)-1152*n)*log 2 <
        log |(inter e (fun j => t*(l j).val+15*(shifts n (l j)+m j))
          (fun j => (B:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j))).det| +
          (dotAny e (fun j => (l j).val) τ:ℝ)*log q := by
  intro n
  obtain ⟨hc,htu,hz,B,w,hB,ho,hcon,hw,he⟩ := s.altos26 (by decide)
  have hc' : 390780 < c := by have := s.grande.2;have := s.mil.2.1;omega
  have hn : 339 ≤ n := by dsimp [n];omega
  have hc'' : 1152*n ≤ c := by dsimp [n];omega
  have hcU : c < 1152*(n+1) := by dsimp [n];omega
  have hB0 : B ≠ 0 := by rcases hB with rfl|rfl <;> simp [s.hq.ne_zero]
  have hBabs : |(B:ℝ)| = (q:ℝ) := by rcases hB with rfl|rfl <;> simp
  obtain ⟨e⟩ := index7 n
  have hn0 : 0 < n := by omega
  obtain ⟨hj,hca⟩ := heightsCard hn0
  obtain ⟨l,m,hm,hi,hd⟩ := variableMinor hB0 htu (by decide : 4≤15) (sizesPos hn0)
    (heights n) (shifts n) hj hca e
  obtain ⟨τ,hmax,H⟩ := quantitativeVariable15 e l m B hn hc'' hcU hm hi hB0 ho hcon hd
  rw [hBabs] at H
  exact ⟨B,e,l,m,τ,hn,hc'',hB,hm,hi,hd,hmax,H⟩

end Cubic850.N31
#print axioms Cubic850.N31.coupledWindowVariable15
#print axioms Cubic850.N31.preparedVariable15
