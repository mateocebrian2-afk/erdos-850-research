import Heavy96
import Span99
import Index99
import GapRank98

/-! A bound on products below the modulus given by both determinants. -/
namespace Stage99
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1500000

theorem areaPos99 {x y p q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ha : 0<a) (hc : 0<c)
    (he : x+1=p^a*q^b) (hf : y+1=p^c*q^d) :
    0<area99 a b c d := by
  by_contra! h
  unfold area99 at h
  have hh : (a:ℤ)*d=c*b := by omega
  have hn : a*d=c*b := by exact_mod_cast hh
  apply rankTwo98 hx hxy hs (by decide : 1≤2) hc ha
  rw [he,hf,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    mul_comm b c,←hn,mul_comm d a,mul_comm c a]

theorem centerBound99 {x y p q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : x+1=p^a*q^b) (hf : y+1=p^c*q^d)
    {S : Finset ℕ} (hz : ∀ z∈S, z<span99 x y ∧ ∃ i j : ℕ, z=p^i*q^j) :
    S.card≤2*area99 a b c d := by
  obtain ⟨hl,hr,hu⟩ := spanRows99 hxy
  have hD := areaPos99 hx hxy hs ha hc he hf
  have har : area99 (a*2) (b*2) (a+c) (b+d) = 2*area99 a b c d := by
    unfold area99
    rw [show (↑(a*2:ℕ):ℤ)*↑(b+d:ℕ)-(↑(a+c:ℕ):ℤ)*↑(b*2:ℕ) =
        2*((a:ℤ)*d-(c:ℤ)*b) by push_cast; ring,Int.natAbs_mul]
    rfl
  rw [he,mul_pow,←pow_mul,←pow_mul] at hl
  rw [he,hf,mul_mul_mul_comm,←pow_add,←pow_add] at hr
  have hp : p∣x+1 := by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _
  have hq : q∣x+1 := by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self q hb.ne') _
  rw [←har]
  exact indexBound99 (by omega) (hu.of_dvd_left hp) (hu.of_dvd_left hq) hl hr (by omega) hz

theorem centerEscape99 {x y m p q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : x+1=p^a*q^b) (hf : y+1=p^c*q^d)
    {S : Finset ℕ}
    (hz : ∀ z∈S, (reducedStep96 x y m)^2*z <
        edge96 x * adjacent98 x y * adjacent98 (x+1) (y+1) ∧ ∃ i j : ℕ, z=p^i*q^j)
    (hl : 2*area99 a b c d<S.card) :
    ∃ r : ℕ, r.Prime ∧ r∣tail95 x y 1 ∧ ¬r∣m*upperRad95 y := by
  rw [←hm]
  by_contra hn
  have hd : upperRad95 y∣y-x := by rw [hm]; exact dvd_mul_left _ _
  have hs := matchOfNoEscape96 hxy hd hn
  apply (not_lt_of_ge (centerBound99 hx hxy hs ha hb hc he hf (S:=S) ?_)) hl
  intro z h
  obtain ⟨hl',hu⟩ := hz z h
  rw [←spanDet99 hx hxy hm] at hl'
  exact ⟨Nat.lt_of_mul_lt_mul_left hl',hu⟩

end Stage99
