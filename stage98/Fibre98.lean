import Moves97

/-! Upper-entry multiplier sets. No shift or exponent is fixed in advance. -/
namespace Stage98
open Stage95 Stage96 Stage97
set_option maxHeartbeats 1500000

def supported98 (b A : ℕ) : Prop :=
  0<A ∧ ∀ p : ℕ, p.Prime → p∣A → p∣b

def local98 (F b u : ℕ) : Prop :=
  0<u ∧ ∃ A : ℕ, supported98 b A ∧ A + step97 F b*u = top97 F b

noncomputable def fibre98 (F b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range b).filter (local98 F b)

theorem localEntry98 {F b u : ℕ} (_hb : 0<b) (hf : 0<F) :
    local98 F b u ↔ 0<u ∧ F*u<b ∧ supported98 b (b-F*u) := by
  let G := F.gcd b
  have hg : 0<G := Nat.gcd_pos_of_pos_left b hf
  have hB : G * top97 F b=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hL : G * step97 F b=F := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  constructor
  · rintro ⟨hu,A,⟨ha,hs⟩,he⟩
    have H := congrArg (G*·) he
    dsimp only at H
    rw [Nat.mul_add,←mul_assoc G (step97 F b),hL,hB] at H
    have := Nat.mul_pos hg ha
    refine ⟨hu,by omega,by omega,?_⟩
    intro p hp hd
    rw [show b-F*u=G*A by omega] at hd
    exact (hp.dvd_mul.mp hd).elim (fun h => h.trans (Nat.gcd_dvd_right F b)) (hs p hp)
  · rintro ⟨hu,hl,ha,hs⟩
    have hd : G∣b-F*u := Nat.dvd_sub (Nat.gcd_dvd_right F b)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left F b) _)
    obtain ⟨A,hA⟩ := hd
    refine ⟨hu,A,⟨Nat.pos_of_mul_pos_left (hA ▸ ha),fun p hp h => hs p hp ?_⟩,?_⟩
    · rw [hA]
      exact dvd_mul_of_dvd_right h _
    apply Nat.mul_left_cancel hg
    rw [Nat.mul_add,←mul_assoc G (step97 F b),hL,hB,←hA]
    omega

theorem memFibre98 {F b u : ℕ} (hb : 0<b) (hf : 0<F) :
    u∈fibre98 F b ↔ local98 F b u := by
  classical
  unfold fibre98
  rw [Finset.mem_filter,Finset.mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hf) (((localEntry98 hb hf).mp h).2.1)

def match98 (x y : ℕ) : Prop :=
  0<x ∧ x<y ∧ ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)

def common98 (y F u : ℕ) : Prop :=
  ∀ i : ℕ, i≤2 → u∈fibre98 F (y+i)

theorem toCommon98 {x y F u : ℕ} (h : match98 x y) (hf : 0<F) (hg : y-x=F*u) :
    common98 y F u := by
  obtain ⟨hx,hxy,hs⟩ := h
  intro i hi
  have hb : 0<y+i := by omega
  rw [memFibre98 hb hf,localEntry98 hb hf,show y+i-F*u=x+i by omega]
  exact ⟨Nat.pos_of_mul_pos_left (by omega : 0<F*u),by omega,by omega,fun p hp => (hs i hi p hp).mp⟩

theorem fromCommon98 {y F u : ℕ} (hy : 0<y) (hf : 0<F) (hr : upperRad95 y∣F)
    (h : common98 y F u) : match98 (y-F*u) y ∧ y-(y-F*u)=F*u := by
  have h0 := h 0 (by decide)
  rw [Nat.add_zero,memFibre98 hy hf,localEntry98 hy hf] at h0
  have := Nat.mul_pos hf h0.1
  have hl := h0.2.1
  have he : y-(y-F*u)=F*u := by omega
  have hxy : y-F*u<y := by omega
  refine ⟨⟨by omega,hxy,?_⟩,he⟩
  intro i hi p hp
  have hb : 0<y+i := by omega
  have hu := h i hi
  rw [memFibre98 hb hf,localEntry98 hb hf,show y+i-F*u=y-F*u+i by omega] at hu
  exact ⟨hu.2.2.2 p hp,((upperInclusion95 hxy).mpr
    (by rw [he]; exact dvd_mul_of_dvd_left hr u)) i hi p hp⟩

theorem radPos98 {y : ℕ} (hy : 0<y) : 0<upperRad95 y :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd (y*(y+1)*(y+2))) (by positivity)

theorem commonIff98 {y : ℕ} (hy : 0<y) :
    (∃ x, match98 x y) ↔ ∃ u, common98 y (upperRad95 y) u := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,he⟩ := (upperInclusion95 h.2.1).mp (fun i hi p hp => (h.2.2 i hi p hp).mpr)
    exact ⟨u,toCommon98 h (radPos98 hy) he⟩
  rintro ⟨u,h⟩
  exact ⟨_,(fromCommon98 hy (radPos98 hy) (dvd_refl _) h).1⟩

end Stage98
