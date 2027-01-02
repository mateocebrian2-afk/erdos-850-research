import SameOrder115

/-! Exact relation between the two complementary generators at a
joint odd modulus. Their product records the defect from inversion. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

theorem mainOrder115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} [NeZero m] (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (hm : m∣num112 x y i) (ho : Odd m)
    {z w : (ZMod m)ˣ} (hz : unitOrder115 z (num112 x y j) (den112 x y j))
    (hw : unitOrder115 w (num112 x y k) (den112 x y k)) :
    let L := m/m.gcd (y-x)
    let R := m/m.gcd (base114 u v i)
    ∃ e : ℕ, e<L ∧ e.Coprime L ∧ z^e=w ∧ L/L.gcd (e+1)=R ∧
      ∀ f : ℕ, (z*w)^f=1 ↔ R∣f := by
  intro L R
  obtain ⟨e,he1,he2,he3⟩ := (sameOrder115 hx hxy hs hu hv hc he hi hj hk hij hik hm
    (Or.inl ho) (Or.inl ho) hz hw).1
  have ht := ((exactOrder115 hx hxy hs hu hv hc he hi hj hij hm (Or.inl ho)).2 z hz).2.1
  have hd {l : ℕ} (hl : l≤2) (hil : i≠l) : (den112 x y l).Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpl hpm
    have hxi := (support112 hx hxy hs hu hv hc he hi hp (hpm.trans hm)).1
    have hxl := hpl.trans (row112 hx hxy hs hu hv hc he hl).2.2.2.1
    have hp2 := (shared106 hi hl hil hp hxi hxl).1
    subst p
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpm)
  have heq : unitOrder115 (z*w) (num112 x y j*num112 x y k) (den112 x y j*den112 x y k) := by
    unfold unitOrder115 at hz hw ⊢
    rw [Units.val_mul,Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,hz,hw]
  obtain ⟨hdj,hnj,_⟩ := row112 hx hxy hs hu hv hc he hj
  obtain ⟨_,hnk,_⟩ := row112 hx hxy hs hu hv hc he hk
  have hlt := Nat.mul_lt_mul_of_pos_left hnk hdj |>.trans_le (Nat.mul_le_mul_right _ hnj.le)
  have hu' := (unitsOrder115 hlt ((hd hj hij).mul_left (hd hk hik)) heq).2
  have hR (f : ℕ) : (z*w)^f=1 ↔ R∣f :=
    (hu' f).trans ((pairOrder115 hx hxy hs hu hv hc he hi hj hk hij hik hjk hm ho f).trans
      (periodOrder115 (Nat.pos_of_ne_zero (NeZero.ne _)) f))
  refine ⟨e,he1,he2,he3,?_,hR⟩
  have hL : 0<L := lt_of_le_of_lt (Nat.zero_le _) he1
  have hh (f : ℕ) : L/L.gcd (e+1)∣f ↔ R∣f := by
    rw [←periodOrder115 hL,←hR,←he3,mul_comm z,←pow_succ,←pow_mul,mul_comm (e+1)]
    exact (ht _).symm
  exact Nat.dvd_antisymm ((hh _).mpr (dvd_refl _)) ((hh _).mp (dvd_refl _))

end Stage115
