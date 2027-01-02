import MainOdd110
import SizeThree110
import BlocksThree109
import Mathlib.FieldTheory.Finite.Basic

/-! A simultaneous period budget for the two endpoints of an odd step. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

/-- Full part of an endpoint prime to the step parameter E. -/
def fixedOdd111 (E u : ℕ) := u / Nat.gcd u (E^u)

def modOdd111 (E u : ℕ) := Nat.lcm 4 (Nat.gcd E u)

def perOdd111 (E u b : ℕ) := b.gcd (modOdd111 E u).totient

theorem periodPairOdd111 {E x b : ℕ} (he : 0<E) (h4 : 4∣E) :
    perOdd111 E x b * perOdd111 E (x+2) b ≤ 8*E := by
  let m := modOdd111 E x
  let n := modOdd111 E (x+2)
  have hl : m.lcm n ∣ E :=
    Nat.lcm_dvd (Nat.lcm_dvd h4 (Nat.gcd_dvd_left _ _))
      (Nat.lcm_dvd h4 (Nat.gcd_dvd_left _ _))
  have hg : m.gcd n ∣ 8 := by
    have hu : ∀ u, modOdd111 E u ∣ 4*u := fun u =>
      Nat.lcm_dvd (dvd_mul_right _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
    have h := Nat.dvd_sub ((Nat.gcd_dvd_right m n).trans (hu (x+2)))
      ((Nat.gcd_dvd_left m n).trans (hu x))
    rwa [show 4*(x+2)-4*x=8 by omega] at h
  have hd : ∀ u, perOdd111 E u b ≤ modOdd111 E u := by
    intro u
    exact (Nat.gcd_le_right _ (Nat.totient_pos.mpr
      (Nat.lcm_pos (by decide) (Nat.gcd_pos_of_pos_left _ he)))).trans (Nat.totient_le _)
  apply (Nat.mul_le_mul (hd x) (hd (x+2))).trans
  change m*n ≤ 8*E
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.le_of_dvd (by decide) hg) (Nat.le_of_dvd he hl)

theorem periodEndpointOdd111 {E u q b : ℕ} (he : 0<E) (hu : 0<u)
    (hq : 1<q) (hb : 0<b) (h4 : 4∣q^b-1) (hd : u∣q^b-1) :
    let d := perOdd111 E u b
    0<d ∧ d∣b ∧ u∣(q^d-1)*(2*(b/d))*fixedOdd111 E u ∧
    u≤q^d*(2*b)*fixedOdd111 E u := by
  intro d
  let m := modOdd111 E u
  have hm : m∣q^b-1 := Nat.lcm_dvd h4 ((Nat.gcd_dvd_right _ _).trans hd)
  have hqb := Nat.one_lt_pow hb.ne' hq
  have hc : q.Coprime m :=
    Nat.Coprime.of_dvd_right hm (Nat.Coprime.of_dvd_left (dvd_pow_self _ hb.ne')
      ((Nat.coprime_self_sub_right hqb.le).mpr (Nat.coprime_one_right _)))
  have ht := (Nat.modEq_iff_dvd' (Nat.pow_pos (by omega : 0<q))).mp
    (Nat.ModEq.pow_totient hc).symm
  have hm' : m∣q^d-1 := by
    change m∣q^(b.gcd m.totient)-1
    rw [←Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hm ht
  have hpos : 0<d := Nat.gcd_pos_of_pos_left _ hb
  have hdb : d∣b := Nat.gcd_dvd_left _ _
  have hr := Nat.div_pos (Nat.le_of_dvd hb hdb) hpos
  obtain ⟨hw,hw',hf,hs,_⟩ := supportThree110 hu he
  have hl := liftThree109 hw (Nat.one_lt_pow hpos.ne' hq) hr
    (fun p hp h => (Nat.dvd_gcd (hs p hp h) (h.trans hw')).trans
      ((Nat.dvd_lcm_right _ _).trans hm'))
    (fun _ => (Nat.dvd_lcm_left _ _).trans hm')
    (by rw [←pow_mul,Nat.mul_div_cancel' hdb]; exact hw'.trans hd)
  have hv : u∣(q^d-1)*(2*(b/d))*fixedOdd111 E u := by
    have hv := Nat.mul_dvd_mul_right hl (fixedOdd111 E u)
    change Nat.gcd u (E^u) * (u / Nat.gcd u (E^u)) = u at hf
    rw [show Nat.gcd u (E^u) * fixedOdd111 E u = u from hf] at hv
    exact hv
  refine ⟨hpos,hdb,hv,?_⟩
  have hf' : 0<fixedOdd111 E u := Nat.div_pos (Nat.le_of_dvd hu hw') hw
  have hqd := Nat.one_lt_pow hpos.ne' hq
  have hqd' : 0<q^d-1 := by omega
  apply (Nat.le_of_dvd (by positivity) hv).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _)
    (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)))

private theorem cutOdd111 {b : ℕ} (h : 32≤b) : 144*b^4≤2^b := by
  induction b, h using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h1 := Nat.pow_le_pow_left (show 16*(b+1)≤17*b by omega) 4
    rw [pow_succ 2]
    linarith only [h1,ih,(show 0≤b^4 by positivity)]

theorem expEndpointOdd111 {q b a x u l : ℕ} (hq : 1<q) (hb : 32≤b)
    (ha : 4≤q^a) (hx : 0<x) (hu : x≤u) (hd : u ∣ q^b-1) (h4 : 4∣q^b-1)
    (he : 2*q^b+q^a=(q^a+2)*(x+1)^2) (hf : fixedOdd111 (q^a+3) u ≤ q^l) :
    b < 2*a + 4*l + 4*perOdd111 (q^a+3) u b := by
  let d := perOdd111 (q^a+3) u b
  have hu' := (periodEndpointOdd111 (by omega : 0<q^a+3) (by omega) hq
    (by omega) h4 hd).2.2.2
  have ht : x≤q^d*(2*b)*q^l := hu.trans (hu'.trans (Nat.mul_le_mul_left _ hf))
  have hs : q^b < 3*q^a*x^2 := by
    have hh := Nat.pow_le_pow_left (show x+1≤2*x by omega) 2
    have h1 := Nat.mul_le_mul (show 2*(q^a+2)≤3*q^a by omega) hh
    linarith only [he,h1,ha]
  have hs' : q^b < 12*b^2*q^(a+2*l+2*d) := by
    apply hs.trans_le
    apply (Nat.mul_le_mul_left (3*q^a) (Nat.pow_le_pow_left ht 2)).trans
    rw [pow_add,pow_add,mul_comm 2 l,mul_comm 2 d,pow_mul,pow_mul]
    exact le_of_eq (by ring)
  have ht' := (cutOdd111 hb).trans (Nat.pow_le_pow_left (show 2≤q by omega) b)
  apply (Nat.pow_lt_pow_iff_right hq).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=q^b)
  calc
    _ < (12*b^2*q^(a+2*l+2*d))^2 := by
      rw [←pow_two]
      exact Nat.pow_lt_pow_left hs' (by decide)
    _ = 144*b^4*(q^(a+2*l+2*d))^2 := by ring
    _ ≤ q^b*(q^(a+2*l+2*d))^2 := Nat.mul_le_mul_right _ ht'
    _ = _ := by rw [←pow_mul]; congr 2; unfold d; ring

theorem exponentBudgetOdd111 {q b a x : ℕ} (hq : 1<q) (hb : 0<b)
    (ha : 4≤q^a) (hx : 0<x) (he : 2*q^b+q^a=(q^a+2)*(x+1)^2)
    (hr : q^a%48=1) :
    let E := q^a+3
    ∀ l r : ℕ, fixedOdd111 E x ≤ q^l → fixedOdd111 E (x+2) ≤ q^r →
      (b-(2*a+4*l)) * (b-(2*a+4*r)) ≤ 128*E := by
  intro E l r hl hr'
  have he' : 0<E := by unfold E; omega
  by_cases hb' : 32≤b
  · have hn : 2∣x := by
      by_contra hn
      obtain ⟨j,hj⟩ : 2∣x+1 := by omega
      rw [hj] at he
      have h := show 2∣(q^a+2)*(2*j)^2 from (dvd_pow (dvd_mul_right _ _) (by decide : 2≠0)).trans
        (dvd_mul_left _ _)
      rw [←he] at h
      omega
    obtain ⟨j,hj⟩ := hn
    have hg : q^b-1 = (q^a+2)*2*j*(j+1) := by
      rw [hj] at he
      have := show q^b=(q^a+2)*2*j*(j+1)+1 by linarith only [he]
      omega
    have h4 : 4∣q^b-1 := by
      rw [hg,show (q^a+2)*2*j*(j+1)=2*2*((q^a+2)*(j*(j+1))/2) from by
        have h : 2∣(q^a+2)*(j*(j+1)) := by
          apply dvd_mul_of_dvd_right
          rcases (show 2∣j ∨ 2∣j+1 by omega) with h|h
          · exact dvd_mul_of_dvd_left h _
          · exact dvd_mul_of_dvd_right h _
        rw [mul_assoc 2 2, Nat.mul_div_cancel' h]; ring]
      exact dvd_mul_right _ _
    have hd : x∣q^b-1 := ⟨(q^a+2)*(j+1),by rw [hj,hg];ring⟩
    have hd' : x+2∣q^b-1 := ⟨(q^a+2)*j,by rw [hj,hg];ring⟩
    have h0 := expEndpointOdd111 hq hb' ha hx (le_refl _) hd h4 he hl
    have h2 := expEndpointOdd111 hq hb' ha hx (by omega) hd' h4 he hr'
    have hE : 4∣E := by unfold E; omega
    apply (Nat.mul_le_mul (show b-(2*a+4*l)≤4*perOdd111 E x b by unfold E;omega)
      (show b-(2*a+4*r)≤4*perOdd111 E (x+2) b by unfold E;omega)).trans
    linarith only [periodPairOdd111 (x:=x) (b:=b) he' hE]
  apply (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
  unfold E
  have := Nat.mul_le_mul (show b≤31 by omega) (show b≤31 by omega)
  omega
end Stage111
