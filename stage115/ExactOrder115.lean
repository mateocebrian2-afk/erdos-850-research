import UnitsOrder115

/-! The two complementary unit ratios generate the same subgroup.
At even modulus the result includes an explicit principal-unit condition. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

def goodOrder115 (m x y j : ℕ) := Odd m ∨ 4∣y-x ∧ Odd (x+j)

theorem exactOrder115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j m : ℕ} [NeZero m] (hi : i≤2) (hj : j≤2) (hne : i≠j)
    (hm : m∣num112 x y i) (ho : goodOrder115 m x y j) :
    let A := num112 x y j
    let B := den112 x y j
    let g := m.gcd (y-x)
    (∃ z : (ZMod m)ˣ, unitOrder115 z A B) ∧
    ∀ z : (ZMod m)ˣ, unitOrder115 z A B →
      principalOrder115 g z ∧ (∀ f : ℕ, z^f=1 ↔ m/g∣f) ∧
      ∀ w : (ZMod m)ˣ, principalOrder115 g w ↔ ∃ e : ℕ, e<m/g ∧ z^e=w := by
  intro A B g
  obtain ⟨_,hBA,_,hdx,_,_,heq,_⟩ := row112 hx hxy hs hu hv hc he hj
  have hc1 : (x+j).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hxj hpm
    have hxi := (support112 hx hxy hs hu hv hc he hi hp (hpm.trans hm)).1
    have hp2 := (shared106 hi hj hne hp hxi hxj).1
    subst p
    rcases ho with h|h
    · exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hpm)
    exact (Nat.not_even_iff_odd.mpr h.2) (even_iff_two_dvd.mpr hxj)
  have hc2 : B.Coprime m := hc1.of_dvd_left hdx
  have hc3 : A.Coprime m := (separate112 hx hxy hs hi hj hne).1.symm.of_dvd_right hm
  have hu' : (x+j)*(A-B)=(y-x)*B := by
    unfold A B
    rw [Nat.mul_sub,heq,←Nat.sub_mul,show y+j-(x+j)=y-x by omega]
  have hg : m.gcd (A-B)=g := by
    unfold g
    rw [Nat.gcd_comm m _,Nat.gcd_comm m _,←hc1.gcd_mul_left_cancel,hu',hc2.gcd_mul_right_cancel]
  have ht (p : ℕ) (hp : p.Prime) (hpm : p∣m) : A ≡ B [MOD p] := by
    have hxi := (support112 hx hxy hs hu hv hc he hi hp (hpm.trans hm)).1
    have hd : p∣y-x := by
      rw [show y-x=y+i-(x+i) by omega]
      exact Nat.dvd_sub ((hs i hi p hp).mp hxi) hxi
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hBA.le]
    exact (Nat.dvd_gcd hpm hd).trans (show g∣A-B by rw [←hg];exact Nat.gcd_dvd_right _ _)
  have hl : ∀ f : ℕ, A^f ≡ B^f [MOD m] ↔ m∣f*(A-B) := by
    rcases ho with h|⟨h4,hodd⟩
    · exact lteOrder115 h hBA hc3 ht
    have hh : Nat.Coprime 4 (x+j) := (Nat.coprime_two_left.mpr hodd).pow_left 2
    exact evenOrder115 (hh.dvd_of_dvd_mul_left (by rw [hu'];exact dvd_mul_of_dvd_left h4 _))
      hBA hc3 ht
  refine ⟨ratioOrder115 hc3 hc2,fun z hz => ?_⟩
  obtain ⟨h1,h2⟩ := unitsOrder115 hBA hc2 hz
  have h3 := principalImageOrder115 hBA hc2 hz hl
  rw [hg] at h1 h3
  exact ⟨h1,fun f => by rw [h2,hl,periodOrder115 (Nat.pos_of_ne_zero (NeZero.ne _)),hg],h3⟩

end Stage115
