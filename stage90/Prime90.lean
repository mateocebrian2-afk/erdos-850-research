import Wheel90
import Lower87
import Tables83

namespace Stage90
open Cubic850 Stage83 Real
set_option maxHeartbeats 1500000

/-- The coprimality prescreen removes only composite candidates.
    Compute the cubic remainder only for survivors of the square test. -/
private theorem table17_90 : screen90 12200 = true := by native_decide

theorem cube17_90 {p : ℕ} (h0 : 40000 ≤ p) (h1 : p < 24440000) (hp : p.Prime) :
    ¬ p^3 ∣ 3^(p-1)-1 := by
  have hw : Nat.gcd p (3*5*7*11*13*17*19*23*29*31*37*41*43) = 1 := by
    have hc : ∀ k : ℕ, 0 < k → k ≤ 43 → p.Coprime k := by
      intro k hkl hku
      apply hp.coprime_iff_not_dvd.mpr
      intro hh
      have := Nat.le_of_dvd hkl hh
      omega
    change p.Coprime _
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact hc _ (by decide) (by decide)
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  have hh := List.all_eq_true.mp table17_90 ((i-20000)/1000) (List.mem_range.mpr (by omega))
  have hk := List.all_eq_true.mp hh ((i-20000)%1000) (List.mem_range.mpr (by omega))
  rw [show 2*(1000*((i-20000)/1000)+(i-20000)%1000)+40001 = p by omega] at hk
  intro hd
  have hg := Nat.one_lt_pow (by omega : p-1 ≠ 0) (by decide : 1 < 3)
  have hrem : ∀ n : ℕ, 2≤n → n≤3 → 3^(p-1) % (p^n) = 1 := by
    intro n hn h3
    have he := (Nat.modEq_iff_dvd' hg.le).mpr ((Nat.pow_dvd_pow p h3).trans hd)
    have hpn : 1 < p^n := Nat.one_lt_pow (by omega) (by omega)
    change 1 % p^n = _ at he
    rw [Nat.mod_eq_of_lt hpn] at he
    exact he.symm
  simp [wheel90,hw,powTabEq83,hrem 2 le_rfl (by decide),hrem 3 (by decide) le_rfl] at hk

/-- The order bound at w < 6250 forces a large base, independently
    of the orientation of a and c. -/
theorem floor17_90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) {w : ℝ} (hw : w < 6250)
    (he : w*log p=(t:ℝ)*log 3) : 24440000 ≤ p := by
  have hp40 := Stage87.floor87 H hw he
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hdiv,hndiv⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hnd : ¬ p∣t-u := by
    intro hh
    have hl := (hdiv hh).2.2.2
    have hlt : p^6250 < 3^t := hl.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hlog := log_lt_log (by positivity : 0<(p:ℝ)^6250)
      (by exact_mod_cast hlt : (p:ℝ)^6250<3^t)
    rw [Real.log_pow,Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog,he,mul_lt_mul_of_pos_right hw hpl]
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! hsmall
  have hp6 := Nat.le_of_dvd hb h6
  have hg := Nat.one_lt_pow (by omega : p-1 ≠ 0) (by decide : 1 < 3)
  have hval := (hndiv hnd).1
  exact cube17_90 hp40 hsmall hp
    ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))

theorem logFloor17_90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) {w : ℝ} (hw : w < 6250)
    (he : w*log p=(t:ℝ)*log 3) : 17 ≤ log p := by
  have hp := floor17_90 H hw he
  have h1 : exp 1 ≤ 2.719 := by linarith only [Real.exp_one_lt_d9]
  have h2 := pow_le_pow_left₀ (exp_pos 1).le h1 17
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0<p by omega))).mpr
    (by linarith only [h2,show (24440000:ℝ) ≤ p by exact_mod_cast hp])

end Stage90
#print axioms Stage90.floor17_90
#print axioms Stage90.logFloor17_90
