import PersistMix114
import Depth114
import Mathlib.FieldTheory.Finite.Basic

/-! A single lower residue. The coordinates are all the maximal prime
powers of u D E. Every pair of coordinates works for all three rows. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 4096

def U114 : ℕ := 4046325
def M114 : ℕ := pool114 U114 1
def X114 : ℕ := 55763258743130518350
def T114 (i : ℕ) := target114 (X114-1) U114 1 i

def oddCoords114 (s : ℕ) :=
  s=3 ∨ s=25 ∨ s=53951 ∨ s=47 ∨ s=21523 ∨ s=7 ∨ s=71 ∨ s=19 ∨ s=857

def endpoints114 (s : ℕ) :=
  ∃ i j k l : ℕ, 0 < i ∧ 0<j ∧ 0<k ∧ 0<l ∧
    7^i*71^j ≡ T114 0 [MOD s] ∧ 19^k*857^l ≡ T114 2 [MOD s]

theorem factorsSharp114 :
    M114=4*3*25*53951*47*21523*7*71*19*857 ∧
    (T114 0).gcd M114=7*71 ∧ (T114 1).gcd M114=4046324 ∧
    (T114 2).gcd M114=19*857 ∧ 4046324=4*47*21523 := by decide

private theorem fixedSharp114 {a b t : ℕ} (_ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (hd : a∣t) (ht : t ≡ 1 [MOD b]) :
    ∃ k : ℕ, 0<k ∧ a^k ≡ t [MOD a*b] := by
  have hk := Nat.totient_pos.mpr hb
  refine ⟨_,hk,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨?_,(Nat.ModEq.pow_totient hc).trans ht.symm⟩⟩
  exact (dvd_pow_self a hk.ne').modEq_zero_nat.trans hd.modEq_zero_nat.symm

theorem centerSharp114 : ∃ h : ℕ, 0<h ∧ 4046324^h ≡ T114 1 [MOD M114] := by
  rw [show M114=4046324*32745496057575 by decide]
  exact fixedSharp114 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem oddSharp114 : endpoints114 (M114/4) := by
  obtain ⟨i,hi,he⟩ := fixedSharp114 (a:=7*71) (b:=66649339330820475) (t:=T114 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨j,hj,hf⟩ := fixedSharp114 (a:=19*857) (b:=2034313188443025) (t:=T114 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [mul_pow] at he hf
  exact ⟨i,i,j,j,hi,hi,hj,hj,he,hf⟩

theorem mixSharp114 {s : ℕ} (hs : oddCoords114 s) : endpoints114 (4*s) := by
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,2,1,2,by decide⟩
  · exact ⟨4,5,5,2,by decide⟩
  · exact ⟨372,241,131,384,by decide⟩
  · exact ⟨2,1,7,1,by decide⟩
  · exact ⟨99,244,273,6,by decide⟩
  · exact ⟨1,2,1,1,by decide⟩
  · exact ⟨1,2,7,1,by decide⟩
  · exact ⟨5,6,1,1,by decide⟩
  · exact ⟨4,41,1,1,by decide⟩

private theorem reduceSharp114 {m s : ℕ} (hm : endpoints114 m) (hs : s∣m) :
    endpoints114 s := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,he,hf⟩ := hm
  exact ⟨i,j,k,l,hi,hj,hk,hl,he.of_dvd hs,hf.of_dvd hs⟩

theorem pairsSharp114 {s t : ℕ} (hs : s=4 ∨ oddCoords114 s) (ht : t=4 ∨ oddCoords114 t) :
    ∃ m : ℕ, s∣m ∧ t∣m ∧ endpoints114 m ∧ ∃ h : ℕ, 0<h ∧ 4046324^h ≡ T114 1 [MOD m] := by
  have hd {l : ℕ} (h : oddCoords114 l) : l∣M114/4 ∧ 4*l∣M114 := by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨h,hh,he⟩ := centerSharp114
  rcases hs with rfl|hs <;> rcases ht with rfl|ht
  · exact ⟨4,dvd_refl _,dvd_refl _,reduceSharp114 (mixSharp114 (s:=3) (by left;rfl))
      (by decide),h,hh,he.of_dvd (by decide)⟩
  · exact ⟨4*t,dvd_mul_right _ _,dvd_mul_left _ _,mixSharp114 ht,h,hh,he.of_dvd (hd ht).2⟩
  · exact ⟨4*s,dvd_mul_left _ _,dvd_mul_right _ _,mixSharp114 hs,h,hh,he.of_dvd (hd hs).2⟩
  exact ⟨M114/4,(hd hs).1,(hd ht).1,oddSharp114,h,hh,he.of_dvd (by decide)⟩

end Stage114
