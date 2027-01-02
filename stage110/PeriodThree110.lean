import EqualThree110
import ShortThree110
import Mathlib.Data.Nat.Log

/-! A single pair of short exponents controls both the high prime powers
and the part of the central entry supported on K. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2200000

private theorem unitThree110 {A X t z : ℕ} (h : 2*A=2+t*X*z)
    (h2 : 2∣t*z) : 1 ≡ A [MOD X] := by
  obtain ⟨k,hk⟩ := h2
  rw [mul_right_comm t X z,hk] at h
  rw [show A=1+X*k by linarith only [h]]
  simpa only [add_zero] using (dvd_mul_right X k).zero_modEq_nat.add_left 1

private theorem sizeThree110 {A X t z : ℕ} (hx : 0<X) (ht : t≤2*X) (hz : z≤2*X)
    (h : 2*A=2+t*X*z) : A≤8*X^3 := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_right X ht) hz
  linarith only [h,hh,show 0<X^3 by positivity]

theorem periodThree110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    let M := (t+1)/3
    let L := Nat.log 2 (8*(x+1)^3)
    ∃ a c u v : ℕ, 0<a ∧ 0<c ∧ 0<u ∧ 0<v ∧ a≤L ∧ c≤L ∧
      2^(u+v)≤M ∧ u*c≠v*a ∧ x+1∣M^(a*c)-1 ∧
      (∀ W : ℕ, W∣x+1 → (∀ p : ℕ, p.Prime → p∣W → p∣K) → W∣(M-1)*(2*(a*c))) ∧
      (∀ G : ℕ, G∣x+1 → (∀ p : ℕ, p.Prime → p∣G →
        2*(x+1).factorization p≤((y+1)/(x+1)).factorization p) →
        3*(u*c) ≡ 3*(v*a) [MOD G]) := by
  let M := (t+1)/3
  obtain ⟨hm,hm3,h10,hz,hkX,_,_,_,hf,_⟩ := large108 hx hxy hs hd ht hred h3 h9 hn
  change t+1=3*M at hm
  change 10≤M at h10
  have hm1 : 1<M := by omega
  have htX : t≤2*(x+1) := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have htpos : 0<t := by omega
  have hx6 := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  obtain ⟨A,C,U,V,m,n,d,ha,hc,hu,hv,hdpos,hprod,hu',hv',hea,hec⟩ :=
    blocksThree109 hx hxy hs hd ht hred h3 hm hm3 hn
  obtain ⟨a,u,hap,hup,hal,hul,hau⟩ := shortThree110 ha hu hdpos hu'
  obtain ⟨c,v,hcp,hvp,hcl,hvl,hcv⟩ := shortThree110 hc hv hdpos hv'
  have heq : A^(u*c)*C^(v*a)=M^(a*c) := by
    rw [hprod,mul_pow,pow_mul U,hau,mul_comm a c,pow_mul V,hcv,pow_mul,pow_mul]
  have h2 : 2∣t ∨ 2∣x := by
    by_cases h : 2∣M
    · have := h.trans hz
      have hh : ¬2∣x → ¬2∣x*(x+2) := by
        intro h0 h'
        rcases Nat.prime_two.dvd_mul.mp h' with hh|hh <;> omega
      omega
    omega
  have hA := unitThree110 hea (h2.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right (by omega) _))
  have hC := unitThree110 hec (h2.elim (fun h => dvd_mul_of_dvd_left h _)
    (fun h => dvd_mul_of_dvd_right h _))
  have hmod : 1 ≡ M^(a*c) [MOD x+1] := by
    rw [←heq]
    simpa only [one_pow,one_mul] using ((hA.pow (u*c)).mul (hC.pow (v*a)))
  have hdiv := (Nat.modEq_iff_dvd' (Nat.one_lt_pow (by positivity : a*c≠0) hm1).le).mp hmod
  obtain ⟨A',C',_,_,hac,hAy,hCy,hA',hC',_⟩ :=
    rowsSymbol107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  have heA : A'=A := by omega
  have heC : C'=C := by omega
  subst A' C'
  refine ⟨a,c,u,v,hap,hcp,hup,hvp,?_,?_,?_,?_,hdiv,?_,?_⟩
  · exact Nat.le_log_of_pow_le (by decide : 1<2)
      (hal.trans (sizeThree110 (by omega) htX (by omega) hea))
  · exact Nat.le_log_of_pow_le (by decide : 1<2)
      (hcl.trans (sizeThree110 (by omega) htX (by omega) hec))
  · change 2^(u+v)≤M; rw [pow_add,hprod];exact Nat.mul_le_mul hul hvl
  · exact unequalThree110 hx6 htpos htX hm hm1 hea hec hac (by positivity) heq
  · intro W hw hk
    have hw0 := Nat.pos_of_dvd_of_pos hw (by omega)
    apply liftThree109 hw0 hm1 (by positivity) _ _ (hw.trans hdiv)
    · intro p hp h
      have hpk := hk p hp h
      by_cases h3p : p=3
      · subst p
        change M%3=1 at hm3
        omega
      apply (hp.dvd_mul.mp (show p∣3*(M-1) from ?_)).resolve_left
        (fun he => h3p ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp he))
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩
      · rw [show 3*(M-1)=2*K by omega];exact dvd_mul_of_dvd_right hpk 2
      rw [show 3*(M-1)=K by omega];exact hpk
    intro h
    have := hk 2 Nat.prime_two h
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  intro G hg hp
  obtain ⟨B,hb,hBy,heb,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hBy,Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hp
  apply highThree110 (by omega) (by omega : 0<B) hm heb _ _ heq
    (Nat.pos_of_dvd_of_pos hg (by omega)) hg hp
  · linarith only [hAy,hBy]
  linarith only [hCy,hBy]

end Stage110
