import Div85
import Nodes85

namespace Stage85

/-- Eliminate one coefficient of an integral relation while retaining
    the exact three-way gcd, including when a coefficient is negative. -/
private theorem relationFactor85 {M E T : ℕ} {α β γ : ℤ}
    (hr : α*E + β*T = γ*M) :
    Nat.gcd M T ∣ Nat.gcd M (Nat.gcd E T)*α.natAbs := by
  let G := Nat.gcd M T
  have hm : (G:ℤ) ∣ M := by exact_mod_cast (Nat.gcd_dvd_left M T)
  have ht : (G:ℤ) ∣ T := by exact_mod_cast (Nat.gcd_dvd_right M T)
  have he : (G:ℤ) ∣ α*E := by
    rw [show α*(E:ℤ) = γ*M - β*T by rw [←hr,add_sub_cancel_right]]
    exact dvd_sub (dvd_mul_of_dvd_right hm γ) (dvd_mul_of_dvd_right ht β)
  have hd : G ∣ E*α.natAbs := by
    obtain ⟨k,hk⟩ := he
    have H := congrArg Int.natAbs hk
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at H
    exact ⟨k.natAbs, (Nat.mul_comm E α.natAbs).trans H⟩
  have hg := Nat.dvd_gcd (dvd_mul_right G α.natAbs) hd
  rw [Nat.gcd_mul_right] at hg
  rw [Nat.gcd_comm E T,←Nat.gcd_assoc]
  exact hg

/-- Select S = T when α is nonzero and S = E otherwise. The height of
    γ is immaterial. The surviving factor is bounded by the coefficient
    used in the reduction to two logarithms. -/
theorem relationGcd85 {p d M E T H : ℕ} (h : Narrow85 p d M E T)
    {α β γ : ℤ} (hr : α*E + β*T = γ*M)
    (hpos : 0 < max α.natAbs β.natAbs) (hb : max α.natAbs β.natAbs ≤ H) :
    Nat.gcd M (if α = 0 then E else T) ≤ 3*H := by
  have hg := gcd85 h
  have hp := Nat.gcd_pos_of_pos_left (Nat.gcd E T) h.hm
  by_cases ha : α = 0
  · rw [if_pos ha]
    have hz : α.natAbs = 0 := by simp [ha]
    have hβ : 0 < β.natAbs := by omega
    have hh := relationFactor85 (M:=M) (E:=T) (T:=E) (α:=β) (β:=α) (γ:=γ)
      ((add_comm _ _).trans hr)
    rw [Nat.gcd_comm T E] at hh
    exact (Nat.le_of_dvd (Nat.mul_pos hp hβ) hh).trans (Nat.mul_le_mul hg (by omega))
  · rw [if_neg ha]
    have hα := Int.natAbs_pos.mpr ha
    exact (Nat.le_of_dvd (Nat.mul_pos hp hα) (relationFactor85 hr)).trans
      (Nat.mul_le_mul hg (by omega))

/-- The gap bound required by the block projection follows directly
    from 600 H² < M for J₀ = 200 H. -/
theorem relationNodes85 {p d M E T H R : ℕ} (h : Narrow85 p d M E T)
    {α β γ : ℤ} (hr : α*E + β*T = γ*M)
    (hpos : 0 < max α.natAbs β.natAbs) (hb : max α.natAbs β.natAbs ≤ H)
    (hs : 600*H^2 < M) (B : ℕ) :
    let S := if α = 0 then E else T
    Function.Injective (fun x : Fin R × Fin (200*H) => M*x.1.val+S*(B+x.2.val)) := by
  dsimp only
  apply blockNodes85 B
  exact (Nat.mul_le_mul_right (200*H) (relationGcd85 h hr hpos hb)).trans_lt
    (by rw [show 3*H*(200*H) = 600*H^2 by ring];exact hs)

open Real

/-- The actual scale in the two-logarithm construction always fits.
    The inequality holds already with the elementary estimate exp 1 > 2. -/
theorem relationScale85 {p d M E T : ℕ} (h : Narrow85 p d M E T) :
    600*(1000*⌈log d⌉₊)^2 < M := by
  let x := (log d-45)/2
  have hd : 0<(d:ℝ) := by exact_mod_cast h.hd
  have hl := h.lower
  have hceil : (⌈log d⌉₊:ℝ) < log d+1 := Nat.ceil_lt_add_one (by linarith only [hl])
  have h1 := add_one_le_exp x
  have hbound : (⌈log d⌉₊:ℝ) ≤ 46*exp x := by
    unfold x at *
    linarith only [h1,hceil,hl]
  have h45 : (2:ℝ)^45 ≤ exp 45 := by
    have hu : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num) hu 45
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  have he : exp 45 * (exp x)^2 = d := by
    rw [←Real.exp_nat_mul,←exp_add,show 45+(↑(2:ℕ):ℝ)*x=log d by unfold x;push_cast;ring,
      exp_log hd]
  have hgap : (600:ℝ)*(1000*(⌈log d⌉₊:ℝ))^2 < M := by
    calc
      _ ≤ 600*(1000*(46*exp x))^2 := by gcongr
      _ = (600*(1000*46)^2)*(exp x)^2 := by ring
      _ < (0.99*exp 45)*(exp x)^2 := mul_lt_mul_of_pos_right
        (by linarith only [h45]) (by positivity)
      _ = 0.99*d := by rw [mul_assoc,he]
      _ ≤ _ := h.mlo
  exact_mod_cast hgap

/-- At the prescribed dimensions the projected nodes are pairwise
    distinct on each translated block of 200 H consecutive layers. -/
theorem shortBlock85 {p d M E T R : ℕ} (h : Narrow85 p d M E T)
    {α β γ : ℤ} (hr : α*E + β*T = γ*M)
    (hpos : 0 < max α.natAbs β.natAbs) (hb : max α.natAbs β.natAbs ≤ 1000*⌈log d⌉₊)
    (B : ℕ) :
    let S := if α = 0 then E else T
    let H := 1000*⌈log d⌉₊
    Function.Injective (fun x : Fin R × Fin (200*H) => M*x.1.val+S*(B+x.2.val)) :=
  relationNodes85 h hr hpos hb (relationScale85 h) B

end Stage85
#print axioms Stage85.relationGcd85
#print axioms Stage85.relationNodes85
#print axioms Stage85.relationScale85
#print axioms Stage85.shortBlock85
