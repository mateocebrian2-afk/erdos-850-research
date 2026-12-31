import Arithmetic55
import Good59
namespace Stage60
open Stage55
set_option maxHeartbeats 0

def crt60 (a r n k inv : Nat) : Nat := a+n*((r+k-a%k)*inv%k)

/-- The selected CRT representative uses one residue digit modulo k. -/
theorem crtCong60 (a r n k inv : Nat) (hn : 0<n) (hk : 1<k)
    (ha : a<n) (hr : r<k) (hinv : n*inv%k=1) :
    crt60 a r n k inv<n*k ∧ crt60 a r n k inv%n=a ∧ crt60 a r n k inv%k=r := by
  let d := (r+k-a%k)*inv%k
  have hd : d<k := Nat.mod_lt _ (by omega)
  have hbound := Nat.mul_le_mul_left n (show d+1≤k by omega)
  have hN : a+n*d<n*k := by rw [Nat.mul_add,Nat.mul_one] at hbound;omega
  have hdelta : (n*d)%k=(r+k-a%k)%k := by
    unfold d
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_comm n (r+k-a%k),Nat.mul_assoc,
      Nat.mul_mod (r+k-a%k),hinv,Nat.mul_one,Nat.mod_mod]
  have hsum : a%k+(r+k-a%k)=r+k := by
    have := Nat.mod_lt a (by omega : 0<k)
    omega
  unfold crt60
  change a+n*d<n*k ∧ (a+n*d)%n=a ∧ (a+n*d)%k=r
  refine ⟨hN,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mod a (n*d) k,hdelta]
    have H := Nat.add_mod (a%k) (r+k-a%k) k
    rw [Nat.mod_mod,hsum,Nat.add_mod_right,Nat.mod_eq_of_lt hr] at H
    exact H.symm

/-- Adding an equal residue modulo k is cancellable, without any field assumption. -/
theorem cancelMod60 (a b c k : Nat) (hk : 0<k)
    (h : (a+b)%k=(a+c)%k) : b%k=c%k := by
  have ha := Nat.mod_lt a hk
  have hb := Nat.mod_lt b hk
  have hc := Nat.mod_lt c hk
  rw [Nat.add_mod a b k,Nat.add_mod a c k] at h
  by_cases h1 : a%k+b%k<k
  · rw [Nat.mod_eq_of_lt h1] at h
    by_cases h2 : a%k+c%k<k
    · rw [Nat.mod_eq_of_lt h2] at h;omega
    · have h2' : k≤a%k+c%k := by omega
      have hh : a%k+c%k-k<k := by omega
      rw [Nat.mod_eq_sub_mod h2',Nat.mod_eq_of_lt hh] at h;omega
  · have h1' : k≤a%k+b%k := by omega
    have hh : a%k+b%k-k<k := by omega
    rw [Nat.mod_eq_sub_mod h1',Nat.mod_eq_of_lt hh] at h
    by_cases h2 : a%k+c%k<k
    · rw [Nat.mod_eq_of_lt h2] at h;omega
    · have h2' : k≤a%k+c%k := by omega
      have hh' : a%k+c%k-k<k := by omega
      rw [Nat.mod_eq_sub_mod h2',Nat.mod_eq_of_lt hh'] at h;omega

/-- Exact uniqueness of the CRT digit selected by the prefix-mask algorithm. -/
theorem crtUnique60 (x a r n k inv : Nat) (hn : 0<n) (hk : 1<k)
    (hx : x<n*k) (ha : a<n) (hr : r<k) (hinv : n*inv%k=1)
    (hxn : x%n=a) (hxk : x%k=r) : x=crt60 a r n k inv := by
  let d := (r+k-a%k)*inv%k
  have hd : d<k := Nat.mod_lt _ (by omega)
  have hq : x/n<k := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm];exact hx)
  have hX : x=a+n*(x/n) := by rw [←hxn,Nat.mod_add_div]
  have hC := (crtCong60 a r n k inv hn hk ha hr hinv).2.2
  unfold crt60 at hC
  change (a+n*d)%k=r at hC
  have H : (a+n*(x/n))%k=(a+n*d)%k := by rw [←hX,hxk,hC]
  have H' := cancelMod60 a (n*(x/n)) (n*d) k (by omega) H
  have H'' := congrMul55 k (n*(x/n)) (n*d) inv H'
  rw [Nat.mul_right_comm n (x/n) inv, Nat.mul_right_comm n d inv] at H''
  rw [Nat.mul_mod (n*inv),Nat.mul_mod (n*inv),hinv,Nat.one_mul,Nat.one_mul,Nat.mod_mod,Nat.mod_mod,
      Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hd] at H''
  unfold crt60
  change x=a+n*d
  rw [←H'',←hX]

/-- Transporting a signed determinant to a child followed by CRT reconstruction
    cannot lose the residues of any actual integer solution. -/
theorem transportCRT60 (A S Ap Sp a c m n k lam inv : Nat)
    (hm : 0<m) (hn : 0<n) (hk : 1<k) (hd : m∣n)
    (hA : lam*A%m=Ap%m) (hS : lam*S%m=Sp%m)
    (hInv : m*inv%k=1) (hN : n=m*k) :
    let j := detRep55 Ap Sp a c n%n
    let j0 := lam*(detRep55 A S a c m%m)%m
    j=crt60 j0 (j%k) m k inv := by
  dsimp only
  apply crtUnique60 _ _ _ _ _ _ hm hk
  · rw [←hN];exact Nat.mod_lt _ hn
  · exact Nat.mod_lt _ hm
  · exact Nat.mod_lt _ (by omega)
  · exact hInv
  · rw [Nat.mod_mod_of_dvd _ hd]
    exact detTransport55 A S Ap Sp a c m n lam hm hn hd hA hS
  · rfl

#print axioms Stage60.crtCong60
#print axioms Stage60.crtUnique60
#print axioms Stage60.transportCRT60
end Stage60
