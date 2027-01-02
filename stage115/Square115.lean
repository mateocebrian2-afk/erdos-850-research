import Transmit115
import BaseOrder115

/-! When a transfer works on both endpoints, the central target and
the endpoint product are prescribed at twice the precision. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem square115 {u v x m : ℕ} (hm0 : 0<m)
    (h0 : poly112 x u v 0 ≡ v [MOD m]) (h2 : poly112 x u v 2 ≡ v [MOD m]) :
    let t := m/m.gcd (2*u)
    t∣x+1 ∧ poly112 x u v 1 + u ≡ v [MOD t^2] ∧
      poly112 x u v 0 + poly112 x u v 2 ≡ 2*v [MOD t^2] ∧
      poly112 x u v 0 * poly112 x u v 2 ≡ v^2 [MOD t^2] := by
  intro t
  have he : poly112 x u v 0=poly112 x u v 2+2*u*(x+1) := by
    norm_num [poly112];ring
  have hm : m∣2*u*(x+1) := by
    rw [he] at h0
    exact Nat.modEq_zero_iff_dvd.mp (h2.add_left_cancel (by simpa only [add_zero] using h0))
  have ht : t∣x+1 := by
    exact (periodOrder115 (a:=2*u) hm0 (x+1)).mp (by rwa [mul_comm])
  have hh := pow_dvd_pow_of_dvd ht 2
  have add (a b : ℕ) : (x+1)^2*a+b ≡ b [MOD t^2] := by
    simpa only [zero_add] using (dvd_mul_of_dvd_left hh a).modEq_zero_nat.add_right b
  refine ⟨ht,?_,?_,?_⟩
  · rw [show poly112 x u v 1 + u=(x+1)^2*u+v by norm_num [poly112];ring]
    exact add _ _
  · rw [show poly112 x u v 0 + poly112 x u v 2=(x+1)^2*(2*u)+2*v by norm_num [poly112];ring]
    exact add _ _
  rw [show poly112 x u v 0 * poly112 x u v 2=(x+1)^2*(u^2*x*(x+2)+2*u*v)+v^2 by
    norm_num [poly112];ring]
  exact add _ _

theorem squareMatch115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {m : ℕ} (hm : 0<m)
    (h0 : num112 x y 0 ≡ den112 x y 0 [MOD m])
    (h2 : num112 x y 2 ≡ den112 x y 2 [MOD m]) :
    let t := m/m.gcd (2*u)
    let Z := fun i => (v/den112 x y i)*num112 x y i
    t∣x+1 ∧ Z 1 + u ≡ v [MOD t^2] ∧ Z 0 + Z 2 ≡ 2*v [MOD t^2] ∧
      Z 0 * Z 2 ≡ v^2 [MOD t^2] := by
  intro t Z
  have hz (i : ℕ) (hi : i≤2) : Z i=poly112 x u v i ∧ (v/den112 x y i)*den112 x y i=v := by
    obtain ⟨_,_,_,_,_,hd,_,h,_⟩ := row112 hx hxy hs hu hv hc he hi
    exact ⟨h,Nat.div_mul_cancel hd⟩
  have get (i : ℕ) (hi : i≤2) (h : num112 x y i ≡ den112 x y i [MOD m]) :
      poly112 x u v i ≡ v [MOD m] := by
    obtain ⟨h1,h2'⟩ := hz i hi
    rw [←h1]
    exact (h.mul_left (v/den112 x y i)).trans (by rw [h2'])
  rw [(hz 0 (by decide)).1,(hz 1 (by decide)).1,(hz 2 (by decide)).1]
  exact square115 hm (get _ (by decide) h0) (get _ (by decide) h2)

end Stage115
