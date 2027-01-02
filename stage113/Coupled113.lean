import Block113
import FiniteDual113
import ExactSlow113
import Finite113

/-! Tests for an arbitrary height. In the first direction the two
witnesses are distinct when the center is even. The reverse direction
can use any transfer at the same divisor of the normalized numerator. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem two113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {q a z s r t : ℕ} (hq : q.Prime) (ha : 0<a)
    (hxq : x+1=q^a*z) (hz : ¬q∣z) (huq : ¬q∣u)
    (hsu : s∣u) (hf : follows113 s (q^(a+1)) r t) :
    ∃ p l : ℕ, p.Prime ∧ l.Prime ∧ p∣v*(2*u+v) ∧ l∣v*(2*u+v) ∧
      (p=l → p=2 ∧ 2∣x) ∧ ¬paired113 s (q^(a+1)) r t p ∧
      ¬paired113 s (q^(a+1)) r t l := by
  obtain ⟨p,hp,_,hpx,hv1,h1⟩ :=
    endpoint113 hx hxy hs hu hv hc he hq ha hxq hz huq (i:=0) (Or.inl rfl) hsu hf
  obtain ⟨l,hl,_,hlx,hv2,h2⟩ :=
    endpoint113 hx hxy hs hu hv hc he hq ha hxq hz huq (i:=2) (Or.inr rfl) hsu hf
  refine ⟨p,l,hp,hl,hv1,hv2,?_,h1,h2⟩
  rintro rfl
  have hp2 := (shared106 (by decide : 0≤2) (by decide : 2≤2) (by decide) hp hpx hlx).1
  exact ⟨hp2,by rwa [←hp2]⟩

theorem reverse113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ q a : ℕ, q.Prime ∧ 0<a ∧ q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧
      ∀ s r t : ℕ, s∣u → follows113 s (q^(a+1)) r t →
      ∃ p : ℕ, p.Prime ∧ p∣v*(u-v+(v-u)) ∧ p∣x+1 ∧ ¬paired113 s (q^(a+1)) r t p := by
  obtain ⟨d,L,n,q,a,hd,_,hdn,ev,_,hcn,ey,hn,_,_,hq,_,ha,hE,hE',hm,hxq,_⟩ :=
    dualAlt112 hx hxy hs hu hv hc he
  refine ⟨q,a,hq,ha,hE,hE',?_⟩
  intro s r t hsu hf
  have hns := hm.of_dvd (hsu.trans (dvd_mul_right u (q^a)))
  have hnm : ¬n ≡ d [MOD q^(a+1)] := fun h =>
    hxq ((Nat.modEq_iff_dvd' hdn.le).mp h.symm)
  obtain ⟨p,hp,hpd,hb⟩ := transfer113 (hd.trans hdn) hd hf hns hnm
  have hpx : p∣x+1 := by
    rcases hp.dvd_mul.mp hpd with h|h
    · have hpy : p∣(y+1)*d := by rw [ey];exact dvd_mul_of_dvd_right h _
      exact (hs 1 (by decide) p hp).mpr ((hp.dvd_mul.mp hpy).resolve_right (fun h' =>
        hp.not_dvd_one (by simpa only [hcn.gcd_eq_one] using Nat.dvd_gcd h' h)))
    have hpx : p∣(x+1)*n := by rw [←ey];exact dvd_mul_of_dvd_right h _
    exact (hp.dvd_mul.mp hpx).resolve_right (fun h' =>
      hp.not_dvd_one (by simpa only [hcn.gcd_eq_one] using Nat.dvd_gcd h h'))
  refine ⟨p,hp,?_,hpx,hb⟩
  rcases hp.dvd_mul.mp hpd with h|h
  · exact dvd_mul_of_dvd_right (hn p hp h) _
  exact dvd_mul_of_dvd_left (h.trans (show d∣v from ⟨L,ev⟩)) _

end Stage113
