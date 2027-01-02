import HeightHermite107

/-! Raise the three linear conditions to twice the lower multiplicity
for every rise beyond four, including at the prime 2. -/
namespace Stage107
open Stage95 Stage96 Stage98 Stage106
set_option maxHeartbeats 2300000

def slopeHermite107 (i L r : ℕ) : ℤ :=
  if i=0 then 12*(r:ℤ)-25*L else if i=1 then 5*(L:ℤ) else -12*(r:ℤ)-25*L

private theorem jetsHermite107 {x y L r i : ℕ} (hi : i≤2)
    (he : L*(2*(y+1)+3*(x+1)^5)=r*(block95 x)^2+L*(5*(x+1)^3)) :
    let a : ℤ := x+i
    ∃ B : ℤ, 2*(L:ℤ)*(y+i)=a^2*(coefficientHermite107 i L r+
        a*slopeHermite107 i L r + a^2*B) := by
  unfold block95 at he
  have he' : (L:ℤ)*(2*(y+1)+3*(x+1)^5)=r*((x:ℤ)*(x+1)*(x+2))^2+L*(5*((x:ℤ)+1)^3) := by
    exact_mod_cast he
  let J (a : ℤ) := -3*(L:ℤ)*a+a^2*r
  interval_cases i
  · let a : ℤ := x
    refine ⟨J a-15*L+6*a*r+13*r,?_⟩
    norm_num [coefficientHermite107,slopeHermite107,J,a]
    linarith only [he']
  · let a : ℤ := (x:ℤ)+1
    refine ⟨J a-2*r,?_⟩
    norm_num [coefficientHermite107,slopeHermite107,J,a]
    linarith only [he']
  let a : ℤ := (x:ℤ)+2
  refine ⟨J a+15*L-6*a*r+13*r,?_⟩
  norm_num [coefficientHermite107,slopeHermite107,J,a]
  linarith only [he']

private theorem jetDivHermite107 {a b L p : ℕ} {C J B : ℤ}
    (ha : 0<a) (hb : 0<b) (hl : 0<L) (hp : p.Prime)
    (hv : 4*a.factorization p < b.factorization p)
    (he : 2*(L:ℤ)*b=(a:ℤ)^2*(C+a*J+(a:ℤ)^2*B)) :
    (p:ℤ)^(a.factorization p)∣C ∧ (p:ℤ)^(2*a.factorization p)∣C+a*J := by
  let F : ℤ := C+a*J+(a:ℤ)^2*B
  have hh : 2*L*b=a^2*F.natAbs := by
    simpa [Int.natAbs_mul,Int.natAbs_pow,F] using congrArg Int.natAbs he
  have hfn : F.natAbs≠0 := by
    intro h
    rw [h,mul_zero] at hh
    exact (by positivity : 0<2*L*b).ne' hh
  have hu : 4*a.factorization p ≤ (a^2*F.natAbs).factorization p := by
    rw [←hh,Nat.factorization_mul (by positivity) hb.ne',Finsupp.add_apply]
    omega
  rw [Nat.factorization_mul (by positivity) hfn,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hu
  have hd : (p:ℤ)^(2*a.factorization p)∣F := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow,Int.natAbs_natCast]
    exact (hp.pow_dvd_iff_le_factorization hfn).mpr (by omega)
  have ha' : (p:ℤ)^(a.factorization p)∣(a:ℤ) := by
    exact_mod_cast (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_refl _)
  have ha2 : (p:ℤ)^(2*a.factorization p)∣(a:ℤ)^2 := by
    rw [mul_comm 2,pow_mul]
    exact pow_dvd_pow_of_dvd ha' 2
  have h := (dvd_add_left (dvd_mul_of_dvd_left ha2 B)).mp hd
  refine ⟨(dvd_add_left (dvd_mul_of_dvd_left ha' J)).mp ?_,h⟩
  exact (pow_dvd_pow (p:ℤ) (by omega : a.factorization p ≤ 2*a.factorization p)).trans h

theorem liftsHermite107 {x y T : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=T*block95 x) :
    ∃ L r : ℕ, 0<L ∧ 0<r ∧ r.Coprime L ∧ L∣block95 x ∧
      L*(T+3*(x+1)^2-2)=r*block95 x ∧ 4*r≠15*L ∧
      (∀ i d : ℕ, i≤2 → d∣x+i → d.Coprime 2 →
        (d∣part95 (y+i) (x+i) 2 ↔ (d:ℤ)∣coefficientHermite107 i L r)) ∧
      ∀ i p : ℕ, i≤2 → p.Prime → 4*(x+i).factorization p < (y+i).factorization p →
        let k := (x+i).factorization p
        (p:ℤ)^k∣coefficientHermite107 i L r ∧
        (p:ℤ)^(2*k)∣coefficientHermite107 i L r + (x+i:ℕ)*slopeHermite107 i L r := by
  obtain ⟨L,r,hL,hr,hc,hd,hf,he⟩ := normalizedHermite107 hx hxy ht
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  refine ⟨L,r,hL,hr,hc,hd,hf,nonzeroHermite107 (by omega)
    (fun i hi p hp => (hs i hi p hp).mpr) hL he,
    fun i d hi hd ho => localHermite107 hx hi hc he hd ho,?_⟩
  intro i p hi hp hv
  obtain ⟨B,hB⟩ := jetsHermite107 hi he
  dsimp only at hB ⊢
  apply jetDivHermite107 (B:=B) (by omega : 0<x+i) (by omega : 0<y+i) hL hp hv
  push_cast
  exact hB

end Stage107
