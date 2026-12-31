import Reduction41
namespace Erdos850.N42
open Real
set_option maxHeartbeats 2000000

/-- Exact reduction to a fixed polynomial of degree u. -/
theorem exactReduction {u t q p d c : ℕ} (H : 2^c*p^d+1=3^t*q^u) :
    2^c*p^d+1=3^(t%u)*(3^(t/u)*q)^u := by
  rwa [mul_pow,←pow_mul,←mul_assoc,←pow_add,mul_comm (t/u) u,Nat.mod_add_div]

/-- Specializations of the explicit constants in Theorem 2.2 and
    Proposition 4.3 of Bérczes et al., arXiv:2310.09704.
    K = Q, S = {infinity,2}, and the coefficient 2^c has S-norm one. -/
def expConstant (u r : ℕ) : ℝ :=
  (4:ℝ)^(24*u^2)*(10*(u:ℝ)^2*2)^(76*u)*
    ((3:ℝ)^r)^(12*u)*(2:ℝ)^(u^2)

def heightConstant (u r d : ℕ) : ℝ :=
  (12*(u:ℝ))^(28*d^3*u^3)*
    ((3:ℝ)^r)^(8*d^2*u^3)*(2:ℝ)^(3*d^2*u^2)

/-- External literature input, explicitly a hypothesis, NOT a Lean axiom. -/
def SuperellipticInputs : Prop :=
  ∀ (u r d c p Y : ℕ), (u=5 ∨ u=7) → r<u → 3≤d → 3≤p →
    Odd p → 0<Y → 2^c*p^d+1=3^r*Y^u →
    (d:ℝ)≤2*expConstant u r*Real.log (expConstant u r) ∧
    Real.log (Y:ℝ)≤heightConstant u r d

private theorem base3Bound {r : ℕ} (hr : r≤6) : (3:ℝ)^r≤(2:ℝ)^10 := by
  calc
    _ ≤ (3:ℝ)^6 := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ _ := by norm_num

theorem expConstant_bound {u r : ℕ} (hu : u=5 ∨ u=7) (hr : r<u) :
    expConstant u r ≤ (2:ℝ)^9000 := by
  have hr6 : r≤6 := by omega
  have hu7 : u≤7 := by omega
  have huR : (u:ℝ)≤7 := by exact_mod_cast hu7
  have A : (4:ℝ)^(24*u^2)≤(2:ℝ)^2352 := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    rcases hu with rfl|rfl <;> decide
  have B : (10*(u:ℝ)^2*2)^(76*u)≤(2:ℝ)^5320 := by
    have B0 : 10*(u:ℝ)^2*2≤(2:ℝ)^10 := by
      rcases hu with rfl|rfl <;> norm_num
    calc
      _ ≤ ((2:ℝ)^10)^(76*u) := pow_le_pow_left₀ (by positivity) B0 _
      _ ≤ _ := by rw [←pow_mul]; apply pow_le_pow_right₀ (by norm_num); omega
  have C : ((3:ℝ)^r)^(12*u)≤(2:ℝ)^840 := by
    calc
      _ ≤ ((2:ℝ)^10)^(12*u) := pow_le_pow_left₀ (by positivity) (base3Bound hr6) _
      _ ≤ _ := by rw [←pow_mul]; apply pow_le_pow_right₀ (by norm_num); omega
  have D : (2:ℝ)^(u^2)≤(2:ℝ)^49 := by
    apply pow_le_pow_right₀ (by norm_num)
    rcases hu with rfl|rfl <;> decide
  calc
    _ ≤ (2:ℝ)^2352*2^5320*2^840*2^49 := by
      unfold expConstant
      gcongr
    _ = (2:ℝ)^8561 := by rw [←pow_add,←pow_add,←pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)

theorem heightConstant_bound {u r d : ℕ} (hu : u=5 ∨ u=7) (hr : r<u)
    (hd : 1≤d) : heightConstant u r d ≤ (2:ℝ)^(100000*d^3) := by
  have hr6 : r≤6 := by omega
  have A0 : 12*(u:ℝ)≤(2:ℝ)^7 := by rcases hu with rfl|rfl <;> norm_num
  have A : (12*(u:ℝ))^(28*d^3*u^3)≤(2:ℝ)^(67228*d^3) := by
    calc
      _ ≤ ((2:ℝ)^7)^(28*d^3*u^3) := pow_le_pow_left₀ (by positivity) A0 _
      _ ≤ _ := by
        rw [←pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        rcases hu with rfl|rfl <;> simp only [Nat.reducePow] <;> omega
  have B : ((3:ℝ)^r)^(8*d^2*u^3)≤(2:ℝ)^(27440*d^2) := by
    calc
      _ ≤ ((2:ℝ)^10)^(8*d^2*u^3) := pow_le_pow_left₀ (by positivity) (base3Bound hr6) _
      _ ≤ _ := by
        rw [←pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        rcases hu with rfl|rfl <;> simp only [Nat.reducePow] <;> omega
  have C : (2:ℝ)^(3*d^2*u^2)≤(2:ℝ)^(147*d^2) := by
    apply pow_le_pow_right₀ (by norm_num)
    rcases hu with rfl|rfl <;> simp only [Nat.reducePow] <;> omega
  have hd23 : d^2≤d^3 := pow_le_pow_right₀ hd (by decide)
  calc
    _ ≤ (2:ℝ)^(67228*d^3)*2^(27440*d^2)*2^(147*d^2) := by
      unfold heightConstant
      gcongr
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega

theorem dBound {u r d : ℕ} (hu : u=5 ∨ u=7) (hr : r<u)
    (hd : 3≤d) (H : (d:ℝ)≤2*expConstant u r*Real.log (expConstant u r)) :
    (d:ℝ)≤(2:ℝ)^9015 := by
  have hu0 : 0<u := by omega
  have hCpos : 0<expConstant u r := by
    unfold expConstant
    have : (0:ℝ)<u := by exact_mod_cast hu0
    positivity
  have hC := expConstant_bound hu hr
  have hlog := Real.log_le_log hCpos hC
  rw [Real.log_pow] at hlog
  have hl2 : Real.log 2≤1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at H
    exact H
  have hlog' : Real.log (expConstant u r)≤(2:ℝ)^14 := by
    norm_num at hlog ⊢
    linarith
  have hl0 : 0≤Real.log (expConstant u r) := by
    by_contra! h
    have Hneg := mul_neg_of_pos_of_neg (by positivity : 0<2*expConstant u r) h
    have hd0 : (0:ℝ)≤d := by positivity
    linarith
  calc
    _ ≤ _ := H
    _ ≤ 2*(2:ℝ)^9000*2^14 := by gcongr
    _ = (2:ℝ)^1*2^9000*2^14 := by simp
    _ = (2:ℝ)^9015 := by rw [←pow_add,←pow_add]

/-- The arithmetic consequence of the height bound, directly in terms of c. -/
theorem cBoundFromHeight {u r d c p Y : ℕ}
    (hu : u=5 ∨ u=7) (hr : r<u) (hp : 3≤p) (hY : 0<Y)
    (H : 2^c*p^d+1=3^r*Y^u)
    (hheight : Real.log (Y:ℝ)≤(2:ℝ)^(100000*d^3)) :
    (c:ℝ)≤64*(2:ℝ)^(100000*d^3) := by
  have hP : 1≤p^d := one_le_pow₀ (by omega : 1≤p)
  have hle : (2:ℕ)^c≤3^r*Y^u := by
    have HM := Nat.mul_le_mul_left (2^c) hP
    simp only [Nat.mul_one] at HM
    omega
  have hleR : (2:ℝ)^c≤(3:ℝ)^r*(Y:ℝ)^u := by exact_mod_cast hle
  have H := Real.log_le_log (by positivity : 0<(2:ℝ)^c) hleR
  have hYR : (0:ℝ)<Y := by exact_mod_cast hY
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at H
  have hlog2 : (1/2:ℝ)<Real.log 2 := by
    have H := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹) (by norm_num : (2:ℝ)⁻¹≠1)
    rw [Real.log_inv] at H
    norm_num at H
    linarith
  have hlog3 : Real.log 3≤2 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    norm_num at H
    exact H
  have hr6 : r≤6 := by omega
  have hu7 : u≤7 := by omega
  have hrR : (r:ℝ)≤6 := by exact_mod_cast hr6
  have huR : (u:ℝ)≤7 := by exact_mod_cast hu7
  have O : 1≤(2:ℝ)^(100000*d^3) := one_le_pow₀ (by norm_num)
  have R : (r:ℝ)*Real.log 3≤12 := by
    calc
      _ ≤ (r:ℝ)*2 := mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ ≤ _ := by linarith
  have U : (u:ℝ)*Real.log (Y:ℝ)≤7*(2:ℝ)^(100000*d^3) := by
    calc
      _ ≤ (u:ℝ)*(2:ℝ)^(100000*d^3) := mul_le_mul_of_nonneg_left hheight (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right huR (by positivity)
  have C : (c:ℝ)*(1/2)≤(c:ℝ)*Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  linarith

/-- Exact equations imply the two numerical caps, under the explicitly
    disclosed literature input. This theorem uses no custom axioms. -/
theorem effectiveCaps (external : SuperellipticInputs)
    {u t d c p q : ℕ} (hu : u=5 ∨ u=7) (hd : 3≤d) (hp : 3≤p)
    (hpo : Odd p) (hq : 0<q) (H : 2^c*p^d+1=3^t*q^u) :
    (d:ℝ)≤(2:ℝ)^9015 ∧ (c:ℝ)≤64*(2:ℝ)^(100000*d^3) := by
  have hr : t%u<u := Nat.mod_lt _ (by omega)
  have hY : 0<3^(t/u)*q := by positivity
  have E := exactReduction H
  obtain ⟨Hexp,Hheight⟩ := external u (t%u) d c p (3^(t/u)*q) hu hr hd hp hpo hY E
  exact ⟨dBound hu hr hd Hexp,
    cBoundFromHeight hu hr hp hY E (Hheight.trans (heightConstant_bound hu hr (by omega)))⟩

/-- Uniform cap in logarithmic form, avoiding an enormous explicit numeral.
    Equivalently, c < 2^(2^28000). -/
theorem uniformLogCap {d c : ℕ} (hc : 0<c)
    (hd : (d:ℝ)≤(2:ℝ)^9015)
    (H : (c:ℝ)≤64*(2:ℝ)^(100000*d^3)) :
    Real.log (c:ℝ) < (2:ℝ)^28000 * Real.log 2 := by
  have hcR : (0:ℝ)<c := by exact_mod_cast hc
  have L := Real.log_le_log hcR H
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at L
  have E : Real.log (64:ℝ)=6*Real.log 2 := by
    calc
      _ = Real.log ((2:ℝ)^6) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [E] at L
  push_cast at L
  have D3 : (d:ℝ)^3≤(2:ℝ)^27045 := by
    calc
      _ ≤ ((2:ℝ)^9015)^3 := pow_le_pow_left₀ (by positivity) hd _
      _ = _ := by rw [←pow_mul]
  have Q : 100000*(d:ℝ)^3≤(2:ℝ)^27062 := by
    calc
      _ ≤ (2:ℝ)^17 * (2:ℝ)^27045 := by
        gcongr
        norm_num
      _ = _ := by rw [←pow_add]
  have E' : 6+(2:ℝ)^27062 < (2:ℝ)^28000 := by
    have H1 : (6:ℝ)<2^27062 :=
      lt_of_lt_of_le (by norm_num : (6:ℝ)<2^3)
        (pow_le_pow_right₀ (by norm_num) (by decide : 3≤27062))
    calc
      _ < (2:ℝ)^27062+2^27062 := add_lt_add_right H1 _
      _ = (2:ℝ)^27063 := by
        rw [show (27063:ℕ)=27062+1 by decide,pow_add,pow_one]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ (6+100000*(d:ℝ)^3)*Real.log 2 := by linarith
    _ < _ := mul_lt_mul_of_pos_right (lt_of_le_of_lt (add_le_add_left Q 6) E') hl2

theorem effectiveUniform (external : SuperellipticInputs)
    {u t d c p q : ℕ} (hu : u=5 ∨ u=7) (hd : 3≤d) (hp : 3≤p)
    (hpo : Odd p) (hq : 0<q) (hc : 0<c) (H : 2^c*p^d+1=3^t*q^u) :
    (d:ℝ)≤(2:ℝ)^9015 ∧ Real.log (c:ℝ) < (2:ℝ)^28000*Real.log 2 := by
  obtain ⟨D,C⟩ := effectiveCaps external hu hd hp hpo hq H
  exact ⟨D,uniformLogCap hc D C⟩

end Erdos850.N42
#print axioms Erdos850.N42.expConstant_bound
#print axioms Erdos850.N42.heightConstant_bound
#print axioms Erdos850.N42.effectiveCaps

#print axioms Erdos850.N42.effectiveUniform
