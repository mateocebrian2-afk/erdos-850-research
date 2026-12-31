import Sieve51
namespace Stage55
open Stage51
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def detRep55 (A S a c M : Nat) : Nat := A*c+(M-1)*(S*a)

theorem congrReduce55 {n m x y : Nat} (hn : n∣m) (h : x%m=y%m) : x%n=y%n := by
  have H := congrArg (fun z => z%n) h
  change x%m%n=y%m%n at H
  rwa [Nat.mod_mod_of_dvd _ hn,Nat.mod_mod_of_dvd _ hn] at H

theorem congrAdd55 (n x y k : Nat) (h : x%n=y%n) : (x+k)%n=(y+k)%n := by
  rw [Nat.add_mod x k,Nat.add_mod y k,h]

theorem congrMul55 (n x y k : Nat) (h : x%n=y%n) : (x*k)%n=(y*k)%n := by
  rw [Nat.mul_mod x k,Nat.mul_mod y k,h]

/-- A nonnegative representative of the signed determinant Ac−Sa.
    The same J projects to every divisor of the chart period. -/
theorem detRepCong55 (A S a c M n : Nat) (hM : 0<M) (hn : n∣M) :
    (detRep55 A S a c M%n+S*a)%n=A*c%n := by
  have H : detRep55 A S a c M+S*a=A*c+M*(S*a) := by
    unfold detRep55
    rw [Nat.add_assoc,←Nat.succ_mul,show (M-1).succ=M by omega]
  rw [Nat.mod_add_mod,H,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hn (Nat.dvd_mul_right M (S*a))),Nat.add_zero,Nat.mod_mod]

theorem coprimeOfDvd55 (g A S : Nat) (hg : g∣A) (h : A.Coprime S) : g.Coprime S := by
  have hd := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left g S) hg) (Nat.gcd_dvd_right g S)
  rw [h.gcd_eq_one] at hd
  exact Nat.dvd_one.mp hd

theorem gcdJLeft55 (A S a b c d n j : Nat)
    (hAS : A.Coprime S) (hab : a.Coprime b)
    (hrel : b*S%n=d*A%n) (hj : (j+S*a)%n=A*c%n) :
    j.gcd (n.gcd A)=1 := by
  let g := j.gcd (n.gcd A)
  have hgj : g∣j := Nat.gcd_dvd_left _ _
  have hgn : g∣n := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgA : g∣A := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hc := coprimeOfDvd55 g A S hgA hAS
  have E := congrReduce55 hgn hj
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hgj,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hgA (Nat.dvd_mul_right A c))] at E
  have hga := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero E)
  have F := congrReduce55 hgn hrel
  rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hgA (Nat.dvd_mul_left A d)),Nat.mul_comm b S] at F
  have hgb := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero F)
  have hh := Nat.dvd_gcd hga hgb
  rw [hab.gcd_eq_one] at hh
  exact Nat.dvd_one.mp hh

theorem gcdJRight55 (A S a b c d n j : Nat)
    (hAS : A.Coprime S) (hcd : c.Coprime d)
    (hrel : b*S%n=d*A%n) (hj : (j+S*a)%n=A*c%n) :
    j.gcd (n.gcd S)=1 := by
  let g := j.gcd (n.gcd S)
  have hgj : g∣j := Nat.gcd_dvd_left _ _
  have hgn : g∣n := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgS : g∣S := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hc := coprimeOfDvd55 g S A hgS hAS.symm
  have E := congrReduce55 hgn hj
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hgj,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hgS (Nat.dvd_mul_right S a))] at E
  have hgc := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero E.symm)
  have F := congrReduce55 hgn hrel
  rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hgS (Nat.dvd_mul_left S b)),Nat.mul_comm d A] at F
  have hgd := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero F.symm)
  have hh := Nat.dvd_gcd hgc hgd
  rw [hcd.gcd_eq_one] at hh
  exact Nat.dvd_one.mp hh

theorem gcdERes55 (E u n : Nat) (h : E.Coprime u) :
    (E%n).gcd (n.gcd u)=1 := by
  let g := (E%n).gcd (n.gcd u)
  have hgr : g∣E%n := Nat.gcd_dvd_left _ _
  have hgn : g∣n := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgu : g∣u := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hge : g∣E := by
    rw [←Nat.mod_add_div E n]
    exact Nat.dvd_add hgr (Nat.dvd_trans hgn (Nat.dvd_mul_right _ _))
  have hh := Nat.dvd_gcd hge hgu
  rw [h.gcd_eq_one] at hh
  exact Nat.dvd_one.mp hh

theorem gcdESub55 (t u : Nat) (htu : u≤t) (h : t.Coprime u) : (t-u).Coprime u := by
  let g := (t-u).gcd u
  have ht : g∣t := by
    rw [←Nat.sub_add_cancel htu]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hh := Nat.dvd_gcd ht (Nat.gcd_dvd_right (t-u) u)
  rw [h.gcd_eq_one] at hh
  exact Nat.dvd_one.mp hh

/-- Transport the signed determinant between compatible representatives. -/
theorem detTransport55 (A S Ap Sp a c m n lam : Nat)
    (hm : 0<m) (hn : 0<n) (hd : m∣n)
    (hA : lam*A%m=Ap%m) (hS : lam*S%m=Sp%m) :
    detRep55 Ap Sp a c n%m=lam*(detRep55 A S a c m%m)%m := by
  have h1 := detRepCong55 Ap Sp a c n m hn hd
  have h2 := detRepCong55 A S a c m m hm (Nat.dvd_refl _)
  -- Add the same modular quantity lam*S*a to both sides, then cancel.
  have hSA : (lam*S*a)%m=(Sp*a)%m := congrMul55 m (lam*S) Sp a hS
  have hAC : (lam*A*c)%m=(Ap*c)%m := congrMul55 m (lam*A) Ap c hA
  have H := congrArg (fun x => (lam*x)%m) h2
  change (lam*((detRep55 A S a c m%m+S*a)%m))%m=(lam*(A*c%m))%m at H
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod, Nat.mul_add,←Nat.mul_assoc lam A c,←Nat.mul_assoc lam S a] at H
  have h2' : (lam*(detRep55 A S a c m%m)+Sp*a)%m=Ap*c%m := by
    rw [Nat.add_mod,←hSA,←Nat.add_mod,H,hAC]
  have Heq := h1.trans h2'.symm
  -- Cancel the equal addend by reducing both sides to sums of residues.
  simp only [Nat.add_mod (detRep55 Ap Sp a c n%m) (Sp*a) m, Nat.add_mod (lam*(detRep55 A S a c m%m)) (Sp*a) m,Nat.mod_mod] at Heq
  have hh := Nat.mod_lt (detRep55 Ap Sp a c n) hm
  have hh' := Nat.mod_lt (lam*(detRep55 A S a c m%m)) hm
  have hs := Nat.mod_lt (Sp*a) hm
  let x := detRep55 Ap Sp a c n%m
  let y := lam*(detRep55 A S a c m%m)%m
  let z := Sp*a%m
  change (x+z)%m=(y+z)%m at Heq
  change x=y
  by_cases hx : x+z<m
  · rw [Nat.mod_eq_of_lt hx] at Heq
    by_cases hy : y+z<m
    · rw [Nat.mod_eq_of_lt hy] at Heq; omega
    · have hge : m≤y+z := by omega
      have hl : y+z-m<m := by omega
      rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hl] at Heq
      omega
  · have hge : m≤x+z := by omega
    have hl : x+z-m<m := by omega
    rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hl] at Heq
    by_cases hy : y+z<m
    · rw [Nat.mod_eq_of_lt hy] at Heq; omega
    · have hg : m≤y+z := by omega
      have hly : y+z-m<m := by omega
      rw [Nat.mod_eq_sub_mod hg,Nat.mod_eq_of_lt hly] at Heq
      omega

end Stage55
#print axioms Stage55.detRepCong55
#print axioms Stage55.gcdJLeft55
#print axioms Stage55.gcdJRight55
#print axioms Stage55.gcdERes55
#print axioms Stage55.gcdESub55
#print axioms Stage55.detTransport55
