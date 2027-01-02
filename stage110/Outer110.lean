import Height110
import Local110
import Relation110

/-! The two endpoint quotients are large and have disjoint support from E. -/
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

def rest110 (a E : ℕ) := a / a.gcd (2*E)

theorem restDvd110 {a E : ℕ} : rest110 a E ∣ a := by
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem restPair110 {a E p : ℕ} (hpa : p∣rest110 a E) :
    2*p∣a ∨ p≠2 := by
  by_cases h : p=2
  · have hh : 2∣a := h ▸ (hpa.trans restDvd110)
    have hg : 2∣a.gcd (2*E) := Nat.dvd_gcd hh (dvd_mul_right _ _)
    have := mul_dvd_mul hg hpa
    unfold rest110 at this
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at this
    exact Or.inl this
  exact Or.inr h

theorem restCoprime110 {a A E r : ℕ} (ha : 0<a) (hA : 0<A) (he : 0<E)
    (heq : 2*A=2*E+a*r)
    (hval : ∀ p : ℕ, p.Prime → p∣A → E.factorization p<A.factorization p) :
    (rest110 a E).Coprime E := by
  have hh := retained110 ha hA he heq hval
  apply Nat.coprime_of_dvd
  intro p hp hpf hpe
  have hd : p∣A := by
    rcases restPair110 hpf with h|h
    · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      rw [heq]
      exact dvd_add (mul_dvd_mul (dvd_refl _) hpe) (dvd_mul_of_dvd_left h _)
    apply (hp.dvd_mul.mp (show p∣2*A by
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hpe _) (dvd_mul_of_dvd_left (hpf.trans restDvd110) _))).resolve_left
    exact mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
  have h1 := Nat.dvd_gcd hpf hd
  rw [show (rest110 a E).gcd A=1 from hh] at h1
  exact hp.not_dvd_one h1

theorem outer110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    1<rest110 x (t+1) ∧ 1<rest110 (x+2) (t+1) ∧
    (rest110 x (t+1)).Coprime (t+1) ∧ (rest110 (x+2) (t+1)).Coprime (t+1) := by
  obtain ⟨b,N,hN,hNx⟩ := height110 hx hxy hs hd ht hred hX hk3 hn
  refine ⟨width110 (by omega) hN (by omega) hNx,width110 (by omega) hN (by omega) (by omega),?_⟩
  obtain ⟨f,M,m,n,d,hm3,hm,hpos,hrel⟩ := relation110 hx hxy hs hd ht hred hX hk3 hn
  obtain ⟨A,C,ha,hc,hac,hA,hC,hea,hec,hsa,hsc⟩ :=
    rowsSymbol107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hC,Nat.mul_div_cancel_left _ (by omega : 0<x+2),hA,Nat.mul_div_cancel_left _ hx] at hrel
  have hmE : M≤t+1 := Nat.le_of_dvd (by omega) (by rw [hm];exact dvd_mul_left _ _)
  have ht0 : 0<t := Nat.pos_of_mul_pos_right (b:=block95 x) (by omega)
  have h6 := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  have hma : M<A := by
    linarith only [hmE,hea,Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*(x+2) by nlinarith only [h6]) ht0]
  have hmc : M<C := by
    linarith only [hmE,hec,Nat.mul_lt_mul_of_pos_left (show 2<(x+1)*x by nlinarith only [h6]) ht0]
  constructor
  · apply restCoprime110 (r:=t*(x+3)) hx (by omega : 0<A) (by omega) (by linarith only [hea])
    intro p hp hpa
    apply strict110 hma (by omega) (by omega) hac hm hpos hrel hp hpa
    have := (hsa p hp hpa).1
    rintro rfl
    omega
  apply restCoprime110 (r:=t*(x-1)) (by omega) (by omega : 0<C) (by omega)
    (by linarith only [hec,congrArg (t*(x+2)* ·) (show x-1+1=x by omega)])
  intro p hp hpc
  rw [mul_comm] at hrel
  apply strict110 hmc (by omega) (by omega) hac.symm hm hpos hrel hp hpc
  have := (hsc p hp hpc).1
  rintro rfl
  omega
end Stage110
