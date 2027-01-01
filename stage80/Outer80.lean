import Binary80
import Finer80

namespace Stage80
open Cubic850 Stage77 Stage78 Stage79 Real
set_option maxHeartbeats 2400000

/-- This restriction for small d does not use a logarithmic forms hypothesis. -/
theorem smallDegree80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hd : d≤68340000) : (t:ℝ)*log 3 < 784*log p := by
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  rw [←he]
  apply mul_lt_mul_of_pos_right _ hp0
  by_contra! hw
  have h28 : 28 ≤ √w :=
    (le_sqrt (by norm_num) (by linarith only [hw])).mpr (by linarith only [hw])
  have ht : 68340000 ≤ target78 (√w) := by
    calc
      (68340000:ℝ) ≤ 2.7^20 := by norm_num
      _ ≤ (exp 1)^20 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [exp_one_gt_d9]) _
      _ ≤ target78 (√w) := by
        rw [←Real.exp_nat_mul,target78,exp_le_exp]
        push_cast
        linarith only [h28]
  linarith only [ht,(growth78 h hpmin hca he hw).2,hw,show (d:ℝ)≤68340000 by exact_mod_cast hd]

theorem outer80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    b≤324 ∧ b*u≤6834 ∧ u≤1139 ∧ d<690000000000000 ∧
    (t:ℝ)*log 3 < 1248*log p ∧ (d≤68340000 → (t:ℝ)*log 3 < 784*log p) ∧
    (b≥12 → b*u≤5802) := by
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  have hw := (limits80 h hpmin hca he hm).1
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  have ht : (t:ℝ)*log 3 < 1248*log p := by
    rw [←he]
    exact mul_lt_mul_of_pos_right hw hp0
  have hbu : b*u<6840 := by
    have H : (b:ℝ)*u < 6840 := by
      apply lt_of_mul_lt_mul_right _ hp0.le
      linarith only [product79 h hpmin hca,ht,hp0]
    exact_mod_cast H
  obtain ⟨_,_,hd,_⟩ := starting80 h hpmin hca hm
  obtain ⟨h6,hb⟩ : 6 ∣ b ∧ 0 < b := by
    obtain ⟨_,_,_,_,_,_,h6,hb,_⟩ := h
    exact ⟨h6,hb⟩
  have h6u : 6 ∣ b*u := dvd_mul_of_dvd_left h6 u
  have h6b := Nat.mul_le_mul_right u (Nat.le_of_dvd hb h6)
  refine ⟨binary80 h hpmin hca hm,by omega,by omega,hd,ht,smallDegree80 h hpmin hca,?_⟩
  intro hb12
  have H : (b:ℝ)*u < 5808 := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [productTwelve79 h hpmin hca hb12,ht,hp0]
  have H' : b*u<5808 := by exact_mod_cast H
  omega

def cutoff80 (u : ℕ) : ℕ :=
  if u≤3 then 864 else if u≤5 then 900 else if u≤7 then 940 else if u≤21 then 1000
  else if u≤61 then 1040 else if u≤123 then 1080 else 1110

theorem multiplier80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p)
    (hu : u≤185) :
    ∃ k : ℕ, 0<k ∧ t-u=Nat.gcd (t-u) (p-1)*k ∧ Nat.Coprime k u ∧ 2*b*k<cutoff80 u := by
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  obtain ⟨_,_,_,h21,h5,h3,_⟩ := limits80 h hpmin hca he hm
  obtain ⟨h7,h61,h123,h211,_⟩ := finer80 h hpmin hca he hm (by omega)
  obtain ⟨k,hk,hg,hc,hbound⟩ := quotient79 h hpmin hca
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hu3,_⟩ := h
  have hw : w < (cutoff80 u:ℝ) := by
    unfold cutoff80
    split_ifs <;> push_cast
    · exact h3 (by omega)
    · exact h5 (by omega)
    · exact h7 (by omega)
    · exact h21 (by omega)
    · exact h61 (by omega)
    · exact h123 (by omega)
    · exact h211 (by omega)
  have hp0 : 0<log p := by linarith only [primeLog79 hpmin]
  rw [←he] at hbound
  have H : 2*(b:ℝ)*k < w := lt_of_mul_lt_mul_right hbound hp0.le
  exact ⟨k,hk,hg,hc,by exact_mod_cast H.trans hw⟩

end Stage80
#print axioms Stage80.smallDegree80
#print axioms Stage80.outer80
#print axioms Stage80.multiplier80
