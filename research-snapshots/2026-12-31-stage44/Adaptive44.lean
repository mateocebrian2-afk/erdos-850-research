import Recover44
import Sieve44

namespace Erdos850.N44
set_option maxHeartbeats 1500000

/-- A projective chart stores the gcd of the first primitive coordinate
    with the modulus, and the slope label after dividing by that gcd. -/
structure Chart (B D m : ℕ) where
  A : ℕ
  r : ℕ
  v : ℕ
  z : ℕ
  hA : A = B.gcd m
  hApos : 0<A
  hB : B=A*v
  hm : m=A*r
  hvr : v.Coprime r
  hzlt : z<r
  hz : v*z ≡ D [MOD r]

theorem chartExists {B D m : ℕ} (hm : 0<m) (hc : Nat.Coprime B D) :
    Nonempty (Chart B D m) := by
  obtain ⟨hA,hAB,hAm,hvr,z,hzlt,hz,_⟩ := chart hm hc
  exact ⟨⟨B.gcd m,m/(B.gcd m),B/(B.gcd m),z,rfl,hA,
    (Nat.mul_div_cancel' hAB).symm,(Nat.mul_div_cancel' hAm).symm,hvr,hzlt,hz⟩⟩

/-- On multiplying the modulus by a prime k, there are at most k+1
    projective children: the k affine lifts and one gcd-changing lift.
    The gcd-changing lift can be discarded immediately if A*k≥H. -/
theorem chartStep {B D m k : ℕ} (hk : k.Prime)
    (C : Chart B D m) (C' : Chart B D (m*k)) :
    (C'.A=C.A ∧ C'.r=C.r*k ∧
      ∃ i<k, C'.z=C.z+i*C.r) ∨
    (C'.A=C.A*k ∧ C'.r=C.r ∧ C'.z=(k*C.z)%C.r) := by
  have ha : C.A ∣ C'.A := by
    rw [C.hA,C'.hA]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
  have hb : C'.A ∣ C.A*k := by
    rw [C.hA,C'.hA,←Nat.gcd_mul_right]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _)
  obtain ⟨w,hw⟩ := ha
  have hwk : w∣k := by
    rw [hw] at hb
    exact (Nat.mul_dvd_mul_iff_left C.hApos).mp hb
  rcases (Nat.dvd_prime hk).mp hwk with h|h
  · have hA' : C'.A=C.A := by simpa [h] using hw
    have hr' : C'.r=C.r*k := by
      apply Nat.eq_of_mul_eq_mul_left C.hApos
      calc
        C.A*C'.r = C'.A*C'.r := by rw [hA']
        _ = m*k := C'.hm.symm
        _ = (C.A*C.r)*k := congrArg (fun x => x*k) C.hm
        _ = C.A*(C.r*k) := by ring
    have hv' : C'.v=C.v := by
      apply Nat.eq_of_mul_eq_mul_left C.hApos
      rw [←hA',←C'.hB,hA',←C.hB]
    have hz' : C.v*C'.z ≡ D [MOD C.r] := by
      rw [←hv']
      exact C'.hz.of_dvd (by rw [hr']; exact dvd_mul_right _ _)
    have hzz := Nat.ModEq.cancel_left_of_coprime C.hvr.symm.gcd_eq_one (hz'.trans C.hz.symm)
    have hzmod : C'.z%C.r=C.z := by
      change C'.z%C.r=C.z%C.r at hzz
      exact hzz.trans (Nat.mod_eq_of_lt C.hzlt)
    obtain ⟨i,hi,hie⟩ := liftDigit (J:=C'.z) (by have := C.hzlt; omega : 0<C.r) hk.pos
    have hlt : C'.z<C.r*k := by rw [←hr']; exact C'.hzlt
    rw [Nat.mod_eq_of_lt hlt,hzmod] at hie
    exact Or.inl ⟨hA',hr',i,hi,hie⟩
  · have hA' : C'.A=C.A*k := by simpa [h] using hw
    have hr' : C'.r=C.r := by
      apply Nat.eq_of_mul_eq_mul_left C.hApos
      apply Nat.eq_of_mul_eq_mul_right hk.pos
      calc
        C.A*C'.r*k = C'.A*C'.r := by rw [hA']; ring
        _ = m*k := C'.hm.symm
        _ = C.A*C.r*k := congrArg (fun x => x*k) C.hm
    have hv' : C.v=k*C'.v := by
      apply Nat.eq_of_mul_eq_mul_left C.hApos
      calc
        C.A*C.v = B := C.hB.symm
        _ = C'.A*C'.v := C'.hB
        _ = C.A*(k*C'.v) := by rw [hA',mul_assoc]
    have hzc : C'.v*C'.z ≡ D [MOD C.r] := by simpa [hr'] using C'.hz
    have hz : C'.v*(k*C.z) ≡ D [MOD C.r] := by
      rw [show C'.v*(k*C.z)=C.v*C.z by rw [hv']; ring]
      exact C.hz
    have hc : C'.v.Coprime C.r := by simpa [hr'] using C'.hvr
    have hzz := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one (hzc.trans hz.symm)
    have hlt : C'.z<C.r := by simpa [hr'] using C'.hzlt
    exact Or.inr ⟨hA',hr',(Nat.mod_eq_of_lt hlt).symm.trans hzz⟩

theorem chartPrune {B D m : ℕ} (C : Chart B D m) (hD : 0<D) (hDB : D<B)
    (hcap : B<H) : C.A<H := by
  have hB : C.A∣B := by rw [C.hA]; exact Nat.gcd_dvd_left _ _
  exact (Nat.le_of_dvd (by omega) hB).trans_lt hcap

theorem chartRecover {B D m : ℕ} (C : Chart B D m) (hD : 0<D) (hDB : D<B)
    (hcap : B<H) (hco : B.Coprime D) (hm : 2*H*H<m) :
    ∃ n : ℕ, (((C.v*C.z/C.r:ℕ):ℚ)/C.v) = ((C.z:ℝ)/C.r).convergent n ∧
      D=(C.v*C.z)%C.r ∧ (((C.v*C.z/C.r:ℕ):ℚ)/C.v).den=C.v := by
  have hv : 0<C.v := by
    by_contra! h
    have : C.v=0 := by omega
    have h := C.hB
    rw [this,mul_zero] at h
    omega
  exact convergentChart C.hB C.hm C.hApos (by have := C.hzlt; omega : 0<C.r) hv hD hDB hcap hm hco C.hz.symm

/-- Attach the reconstruction to the weighted Matveev cap of Stage 43.
    The one external literature input is explicit. No bound on c is used. -/
theorem capChart {p q a b c d t u : ℕ}
    (weighted : Erdos850.N43.MatveevExact)
    (hu : u=5 ∨ u=7) (hp : p.Prime) (hp101 : 101≤p)
    (ha : 2≤a) (hb : 1≤b) (hd : 0<d) (hdb : d<b)
    (ht : u<t) (htp : t<2*p) (htq : 3^t<q)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u) :
    let B := b/(b.gcd d)
    let D := d/(b.gcd d)
    ∃ C : Chart B D extendedPeriod, C.A<H ∧
      ∃ n : ℕ, (((C.v*C.z/C.r:ℕ):ℚ)/C.v) = ((C.z:ℝ)/C.r).convergent n ∧
        D=(C.v*C.z)%C.r ∧ (((C.v*C.z/C.r:ℕ):ℚ)/C.v).den=C.v := by
  dsimp only
  let g := b.gcd d
  let B := b/g
  let D := d/g
  have hcap : b<H := Erdos850.N43.boundB (Erdos850.N43.roundMatveev weighted)
    hu hp hp101 ha hb hdb ht htp htq H1 H2
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hd
  have hD : 0<D := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg
  have hBg : g*B=b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hDg : g*D=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hDB : D<B := by apply (Nat.mul_lt_mul_left hg).mp; rwa [hDg,hBg]
  have hB : B<H := (Nat.div_le_self _ _).trans_lt hcap
  have hco : B.Coprime D := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨C⟩ := chartExists (B:=B) (D:=D) (m:=extendedPeriod) (by decide) hco
  exact ⟨C,chartPrune C hD hDB hB,chartRecover C hD hDB hB hco periodChoice.1⟩

end Erdos850.N44
#print axioms Erdos850.N44.chartStep
#print axioms Erdos850.N44.chartRecover
#print axioms Erdos850.N44.capChart
