import Depth114
import Certificate114
import TripleSharp114
import VerticalReverse114

/-! A necessary sieve at every precision, and an exact sieve at
sufficient precision. Only the last result uses a logarithmic input. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

theorem allDepth114 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hm : match113 u v) : u≠v ∧ ∀ M : ℕ, 0<M → pool114 u v∣M →
      ∃ z : ℕ, z<v*M ∧ layer114 u v M z := by
  obtain ⟨x,y,hx,hxy,hs,he⟩ := hm
  refine ⟨(cube111 hx hxy hs hu hv he).1,?_⟩
  intro M hM hd
  exact ⟨x%(v*M),Nat.mod_lt _ (Nat.mul_pos hv hM),
    layer114_of_match hx hxy hs hu hv hc he hM hd (by simp [Nat.ModEq])⟩

def candidate114 (u v x h : ℕ) : Prop :=
  0<x ∧ x+u*block95 x/v+2<2^h ∧ layer114 u v ((pool114 u v)^h) x

theorem recover114 {u v x h : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hne : u≠v) (ha : candidate114 u v x h) : match113 u v := by
  obtain ⟨hx,hh,hl⟩ := ha
  let y := x+u*block95 x/v
  have he : v*(y-x)=u*block95 x := by
    unfold y
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel' (dvd_mul_of_dvd_right hl.1 _)]
  have hxy : x<y := by
    have hp : 0<u*block95 x := by unfold block95;positivity
    rw [←he] at hp
    exact Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_left hp)
  exact ⟨x,y,hx,hxy,(depth114 hx hxy hu hv hc hne he hh).mpr hl,he⟩

theorem main114 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) :
    match113 u v ↔ u≠v ∧ ∃ x h : ℕ, candidate114 u v x h := by
  constructor
  · rintro ⟨x,y,hx,hxy,hs,he⟩
    have hne := (cube111 hx hxy hs hu hv he).1
    have hy : x+u*block95 x/v=y := by
      rw [←he,Nat.mul_div_cancel_left _ hv,Nat.add_sub_of_le hxy.le]
    have hh := Nat.lt_two_pow_self (n:=y+2)
    exact ⟨hne,x,y+2,hx,by rw [hy];exact hh,(depth114 hx hxy hu hv hc hne he hh).mp hs⟩
  rintro ⟨hne,x,h,ha⟩
  exact recover114 hu hv hc hne ha

theorem finite114 (hlog : logInput113) {u v : ℕ} (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) :
    match113 u v ↔ u≠v ∧ ∃ x : ℕ, candidate114 u v x (bits113 (2*u+v)) := by
  constructor
  · rintro ⟨x,y,hx,hxy,hs,he⟩
    have hne := (cube111 hx hxy hs hu hv he).1
    have hy : x+u*block95 x/v=y := by
      rw [←he,Nat.mul_div_cancel_left _ hv,Nat.add_sub_of_le hxy.le]
    have hh := height113 hlog hx hxy hs hu hv hc he
    exact ⟨hne,x,hx,by rw [hy];exact hh,(depth114 hx hxy hu hv hc hne he hh).mp hs⟩
  rintro ⟨hne,x,ha⟩
  exact recover114 hu hv hc hne ha

end Stage114
