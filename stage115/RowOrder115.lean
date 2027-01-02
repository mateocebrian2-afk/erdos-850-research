import BaseOrder115

/-! Any odd divisor of one numerator imposes exactly the same order
on both other rows. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

theorem rowOrder115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} (hi : i≤2) (hj : j≤2) (hne : i≠j) (hm : m∣num112 x y i) (ho : Odd m) :
    let A := num112 x y j
    let B := den112 x y j
    (A-B).gcd m=(y-x).gcd m ∧
    ∀ f : ℕ, A^f ≡ B^f [MOD m] ↔ m∣f*(y-x) := by
  intro A B
  obtain ⟨_,hBA,_,hdx,_,_,heq,_⟩ := row112 hx hxy hs hu hv hc he hj
  have hc1 : (x+j).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hxj hpm
    have hxi := (support112 hx hxy hs hu hv hc he hi hp (hpm.trans hm)).1
    have hp2 := (shared106 hi hj hne hp hxi hxj).1
    subst p
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpm)
  have hc2 : B.Coprime m := hc1.of_dvd_left hdx
  have hc3 : A.Coprime m := (separate112 hx hxy hs hi hj hne).1.symm.of_dvd_right hm
  have hu' : (x+j)*(A-B)=(y-x)*B := by
    unfold A B
    rw [Nat.mul_sub,heq,←Nat.sub_mul,show y+j-(x+j)=y-x by omega]
  have hg : (A-B).gcd m=(y-x).gcd m := by
    rw [←hc1.gcd_mul_left_cancel,hu',hc2.gcd_mul_right_cancel]
  have ht (p : ℕ) (hp : p.Prime) (hpm : p∣m) : A ≡ B [MOD p] := by
    have hp2 : p≠2 := by rintro rfl;exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpm)
    exact crossRow112 hx hxy hs hu hv hc he hj hi hne.symm hp hp2
      (dvd_mul_of_dvd_left (hpm.trans hm) _)
  exact ⟨hg,fun f => (lteOrder115 ho hBA hc3 ht f).trans (swapOrder115 hg f)⟩

theorem pairOrder115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hm : m∣num112 x y i) (ho : Odd m) (f : ℕ) :
    (num112 x y j*num112 x y k)^f ≡ (den112 x y j*den112 x y k)^f [MOD m] ↔
      m∣f*base114 u v i := by
  have ht {l : ℕ} (hl : l≤2) (hil : i≠l) (p : ℕ) (hp : p.Prime) (hpm : p∣m) :
      num112 x y l ≡ den112 x y l [MOD p] := by
    have hp2 : p≠2 := by rintro rfl;exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpm)
    exact crossRow112 hx hxy hs hu hv hc he hl hi hil.symm hp hp2
      (dvd_mul_of_dvd_left (hpm.trans hm) _)
  have hc3 := ((separate112 hx hxy hs hi hj hij).1.symm.mul_left
    (separate112 hx hxy hs hi hk hik).1.symm).of_dvd_right hm
  obtain ⟨hdj,hnj,_⟩ := row112 hx hxy hs hu hv hc he hj
  obtain ⟨_,hnk,_⟩ := row112 hx hxy hs hu hv hc he hk
  have hlt := Nat.mul_lt_mul_of_pos_left hnk hdj |>.trans_le (Nat.mul_le_mul_right _ hnj.le)
  rw [lteOrder115 ho hlt hc3 (fun p hp h => (ht hj hij p hp h).mul (ht hk hik p hp h))]
  apply swapOrder115
  have hh := (pairReverse114 hx hxy hs hu hv hc he hi hj hk hij hik hjk hm).2
  have h2 : (if i=1 then 1 else 2).Coprime m := by
    split_ifs
    · exact Nat.coprime_one_left _
    exact Nat.coprime_two_left.mpr ho
  rw [h2.gcd_mul_left_cancel] at hh
  exact hh

end Stage115
