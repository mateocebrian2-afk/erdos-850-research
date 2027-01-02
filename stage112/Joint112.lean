import Step112
import MainThree112

/-! Any active central prime simultaneously fixes the first nonzero
digit of both endpoint quadratics, with opposite signs. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem crossRow112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {i j p : ℕ} (hi : i≤2) (hj : j≤2)
    (hne : i≠j) (hp : p.Prime) (hp2 : p≠2) (hd : p∣num112 x y j * den112 x y j) :
    num112 x y i ≡ den112 x y i [MOD p] := by
  have hpj : p∣x+j := by
    rcases hp.dvd_mul.mp hd with hn|hd'
    · exact (support112 hx hxy hs hu hv hc he hj hp hn).1
    exact hd'.trans (row112 hx hxy hs hu hv hc he hj).2.2.2.1
  have hpi : ¬p∣x+i := fun h => hp2 (shared106 hi hj hne hp h hpj).1
  have hdxy : p∣y-x := by
    rw [show y-x=y+j-(x+j) by omega]
    exact Nat.dvd_sub ((hs j hj p hp).mp hpj) hpj
  have hxyi : y+i ≡ x+i [MOD p] :=
    ((Nat.modEq_iff_dvd' (show x+i≤y+i by omega)).mpr
      (by rwa [show y+i-(x+i)=y-x by omega])).symm
  obtain ⟨_,_,_,_,_,_,h,_,_⟩ := row112 hx hxy hs hu hv hc he hi
  apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hpi)
  rw [h]
  exact hxyi.mul_right _

theorem digits112 {x u v p a z : ℕ}
    (hp : p.Prime) (ha : 0<a) (hx : x+1=p^a*z) (hz : ¬p∣z) (hu : ¬p∣u) :
    let A := poly112 x u v 0
    let C := poly112 x u v 2
    A ≡ v+u*(x+1) [MOD p^(2*a)] ∧ C+u*(x+1) ≡ v [MOD p^(2*a)] ∧
    (∀ i : ℕ, i=0 ∨ i=2 → (poly112 x u v i ≡ v [MOD p^a]) ∧
       ¬poly112 x u v i ≡ v [MOD p^(a+1)]) := by
  intro A C
  have hpX : p^a∣x+1 := ⟨z,hx⟩
  have huX : p^a∣u*(x+1) := dvd_mul_of_dvd_right hpX _
  have hx2 : p^(2*a)∣u*(x+1)^2 := by
    rw [mul_comm 2,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpX _) _
  have hh : u*(x+1)^2 ≡ 0 [MOD p^(2*a)] := hx2.modEq_zero_nat
  have hA : A ≡ v+u*(x+1) [MOD p^(2*a)] := by
    rw [show A=u*(x+1)^2+(v+u*(x+1)) by unfold A;norm_num [poly112];ring]
    simpa only [zero_add] using hh.add_right (v+u*(x+1))
  have hC : C+u*(x+1) ≡ v [MOD p^(2*a)] := by
    rw [show C+u*(x+1)=u*(x+1)^2+v by unfold C;norm_num [poly112];ring]
    simpa only [zero_add] using hh.add_right v
  have hn : ¬p^(a+1)∣u*(x+1) := by
    rw [hx,pow_succ,mul_left_comm]
    intro h
    exact hz ((hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h)).resolve_left hu)
  have hlo : v+u*(x+1) ≡ v [MOD p^a] := by
    simpa only [add_zero] using huX.modEq_zero_nat.add_left v
  have hnot : ¬v+u*(x+1) ≡ v [MOD p^(a+1)] := by
    intro h
    have := (Nat.modEq_iff_dvd' (Nat.le_add_right v _)).mp h.symm
    rw [Nat.add_sub_cancel_left] at this
    exact hn this
  refine ⟨hA,hC,?_⟩
  rintro i (rfl|rfl)
  · refine ⟨(hA.of_dvd (pow_dvd_pow _ (by omega : a≤2*a))).trans hlo,?_⟩
    exact fun h => hnot ((hA.of_dvd (pow_dvd_pow _ (by omega : a+1≤2*a))).symm.trans h)
  constructor
  · have hh' := (hC.of_dvd (pow_dvd_pow _ (by omega : a≤2*a))).trans hlo.symm
    exact Nat.ModEq.add_right_cancel' _ hh'
  intro h
  exact hnot ((h.symm.add_right _).trans (hC.of_dvd (pow_dvd_pow _ (by omega : a+1≤2*a))))

end Stage112
