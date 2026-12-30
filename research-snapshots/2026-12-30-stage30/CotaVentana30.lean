import EnergiaVentana30
import Acopla30
namespace Cubic850.N30
open Finset Matrix Real N13V
set_option maxHeartbeats 1500000

/-- The odd normalization never consumes the binary valuation. -/
theorem normalizedBinaryVal {s z : ℕ} {Z D : ℤ} (hz : Odd Z) (hD : D ≠ 0)
    (hd : (2:ℤ)^s ∣ (2:ℤ)^z*(Z*D)) :
    (s:ℝ)-z ≤ padicValNat 2 D.natAbs := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hh : ¬ (2:ℤ) ∣ Z := fun h =>
    (Int.not_even_iff_odd.mpr hz) (even_iff_two_dvd.mpr h)
  have hc : Nat.Coprime 2 Z.natAbs :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr (by simpa using hh))
  have he := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl] at he
  rw [mul_left_comm] at he
  have h2 := (hc.pow_left s).dvd_of_dvd_mul_left he
  have hD' := Int.natAbs_ne_zero.mpr hD
  have hk := (padicValNat_dvd_iff_le (mul_ne_zero (show (2:ℕ)^z ≠ 0 by positivity) hD')).mp h2
  rw [padicValNat.mul (by positivity : (2:ℕ)^z ≠ 0) hD',padicValNat.pow z (by decide : (2:ℕ) ≠ 0),padicValNat_self,mul_one] at hk
  have hk' : (s:ℝ) ≤ z+padicValNat 2 D.natAbs := by exact_mod_cast hk
  linarith

/-- All three prime gains apply simultaneously to one integer after
independent extremal normalizations in the two coordinates. -/
theorem sevenWindowArithmetic {n t c : ℕ} (e : Index7 n) (l : Id7 n → Fin 4)
    (m : Id7 n → ℕ) (B : ℤ)
    (hn : 339 ≤ n) (hc : 1152*n ≤ c) (hm : ∀ j,m j < heights n (l j))
    (hi : Function.Injective (fun j => ((l j).val,m j))) (hB : B ≠ 0) (ho : Odd B)
    (hcon : B^15*(-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (hd : (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0) :
    let L : Id7 n → ℕ := fun j => (l j).val
    let M : Id7 n → ℕ := fun j => shifts n (l j)+m j
    ∃ (τ υ : Equiv.Perm (Id7 n)) (D : ℤ),
      (∀ σ,dotAny e L σ ≤ dotAny e L τ) ∧ (∀ σ,dotAny e M υ ≤ dotAny e M σ) ∧ D ≠ 0 ∧
      (N27.mat B t 15 e L M).det = B^((∑ j,L j*6)-dotAny e L τ)*(-3:ℤ)^(dotAny e M υ)*D ∧
      |(D:ℝ)| = |(Momentos26.inter e (fun j => t*L j+15*M j)
        (fun j => (B:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j))).det| *|(B:ℝ)|^(dotAny e L τ)/3^(dotAny e M υ) ∧
      43.952*(100*n:ℝ)^2 ≤ padicValNat 2 D.natAbs ∧
      0.124*(100*n:ℝ)^2 ≤ padicValNat 3 D.natAbs ∧
      0.292*(100*n:ℝ)^2 ≤ padicValNat 5 D.natAbs ∧
      44.825*(100*n:ℝ)^2*log 2 ≤ log |(D:ℝ)| := by
  intro L M
  classical
  have hn0 : 0 < 700*n := by omega
  haveI : Nonempty (Id7 n) := ⟨⟨0,hn0⟩⟩
  obtain ⟨τ,_,hτ⟩ := Finset.exists_max_image univ (dotAny e L) univ_nonempty
  obtain ⟨υ,_,hυ⟩ := Finset.exists_min_image univ (dotAny e M) univ_nonempty
  let a := (∑ j,L j*6)-dotAny e L τ
  let b := dotAny e M υ
  have ha (σ : Equiv.Perm (Id7 n)) : a ≤ N27.L L (fun j => (e (σ j)).1) := by
    have hh := dotTotal e L σ
    have hh' := hτ σ (mem_univ _)
    change _ + dotAny e L σ = ∑ j,L j*6 at hh
    dsimp [a]
    omega
  have hb (σ : Equiv.Perm (Id7 n)) : b ≤ N27.P M (fun j => (e (σ j)).1) := by
    exact hυ σ (mem_univ _)
  obtain ⟨D,hD,hD0,h3,h5⟩ := sevenPrimes e l m B hn hm hi hB a b ha hb hd
  obtain ⟨s,z,hd',hlo⟩ := binaryWindow7 ho hcon e L M hn hc
  rw [hD] at hd'
  have hZ : Odd (B^a*(-3:ℤ)^b) := ho.pow.mul ((show Odd (-3:ℤ) by exact ⟨-2,by norm_num⟩).pow)
  have hv := hlo.trans (normalizedBinaryVal hZ hD0 hd')
  refine ⟨τ,υ,D,fun σ => hτ σ (mem_univ _),fun σ => hυ σ (mem_univ _),hD0,hD,?_,hv,h3,h5,?_⟩
  · have hh := congrArg (fun z : ℤ => |(z:ℝ)|) hD
    dsimp only at hh
    rw [clearDenom ℝ hB] at hh
    push_cast at hh
    simp only [abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)] at hh
    have ht : dotAny e L τ ≤ ∑ j,L j*6 := by have := dotTotal e L τ; change _ + _ = ∑ j,L j*6 at this;omega
    have hpos : 0 < |(B:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
    rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (a := |(B:ℝ)|^a) (by positivity)
    rw [show ∀ x y z : ℝ,x*(y*z)=x*z*y by intros;ring,←hh,
        mul_comm |(Momentos26.inter e (fun j => t*L j+15*M j)
        (fun j => (B:ℝ)⁻¹^(L j)*(-3:ℝ)^(M j))).det|,
        ←mul_assoc (|(B:ℝ)|^a),←pow_add]
    dsimp [a]
    rw [Nat.sub_add_cancel ht]
    rfl
  · have hcomb := combine35 hZ hD0 hd'
    have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hl3 := mul_le_mul_of_nonneg_right ratioLog20.1 (show 0 ≤ (padicValNat 3 D.natAbs:ℝ) by positivity)
    have hl5 := mul_le_mul_of_nonneg_right log5Lower (show 0 ≤ (padicValNat 5 D.natAbs:ℝ) by positivity)
    have hv3 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1.584*log 2 by positivity)
    have hv5 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2.32*log 2 by positivity)
    have hv2 := mul_le_mul_of_nonneg_right hlo h2
    have hnn : 0 ≤ (100*n:ℝ)^2*log 2 := by positivity
    norm_num only [Nat.cast_ofNat] at hcomb
    linarith! only [hcomb,hl3,hl5,hv3,hv5,hv2,hnn]

/-- Unconditional supply of a seven-block, four-column normalized minor
for every hypothetical solution in the descending u=15 branch. -/
theorem preparedWindow15 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 15) :
    let n := c/1152
    ∃ (B : ℤ) (e : Index7 n) (l : Id7 n → Fin 4) (m : Id7 n → ℕ)
      (τ υ : Equiv.Perm (Id7 n)),
      339 ≤ n ∧ 1152*n ≤ c ∧
      (B=(q:ℤ) ∨ B=-(q:ℤ)) ∧ (∀ j,m j < heights n (l j)) ∧
      Function.Injective (fun j => ((l j).val,m j)) ∧
      (N27.mat B t 15 e (fun j => (l j).val) (fun j => shifts n (l j)+m j)).det ≠ 0 ∧
      (∀ σ,dotAny e (fun j => (l j).val) σ ≤ dotAny e (fun j => (l j).val) τ) ∧
      (∀ σ,dotAny e (fun j => shifts n (l j)+m j) υ ≤ dotAny e (fun j => shifts n (l j)+m j) σ) ∧
      44.825*(100*n:ℝ)^2*log 2 ≤
        log (|(Momentos26.inter e (fun j => t*(l j).val+15*(shifts n (l j)+m j))
          (fun j => (B:ℝ)⁻¹^((l j).val)*(-3:ℝ)^(shifts n (l j)+m j))).det| *
          (q:ℝ)^(dotAny e (fun j => (l j).val) τ)/3^(dotAny e (fun j => shifts n (l j)+m j) υ)) := by
  intro n
  obtain ⟨hc,htu,hz,B,w,hB,ho,hcon,hw,he⟩ := s.altos26 (by decide)
  have hc' : 390780 < c := by have := s.grande.2;have := s.mil.2.1;omega
  have hn : 339 ≤ n := by dsimp [n];omega
  have hc'' : 1152*n ≤ c := by dsimp [n];omega
  have hB0 : B ≠ 0 := by rcases hB with rfl|rfl <;> simp [s.hq.ne_zero]
  have hBabs : |(B:ℝ)| = (q:ℝ) := by rcases hB with rfl|rfl <;> simp
  obtain ⟨e⟩ := index7 n
  have hn0 : 0 < n := by omega
  obtain ⟨hj,hca⟩ := heightsCard hn0
  obtain ⟨l,m,hm,hi,hd⟩ := variableMinor hB0 htu (by decide : 4≤15) (sizesPos hn0)
    (heights n) (shifts n) hj hca e
  obtain ⟨τ,υ,D,hmax,hmin,hD,hmat,habs,h2,h3,h5,hlo⟩ := sevenWindowArithmetic e l m B hn hc'' hm hi hB0 ho hcon hd
  rw [hBabs] at habs
  rw [habs] at hlo
  exact ⟨B,e,l,m,τ,υ,hn,hc'',hB,hm,hi,hd,hmax,hmin,hlo⟩

end Cubic850.N30
#print axioms Cubic850.N30.sevenWindowArithmetic
#print axioms Cubic850.N30.preparedWindow15

#print axioms Cubic850.N30.normalizedBinaryVal
