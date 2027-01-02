import Symbol107

/-! The two endpoint multipliers and T+1 have full multiplicative rank. -/
namespace Stage107
open Stage98 Stage95 Stage106
set_option maxHeartbeats 1500000

private theorem rankLeSymbol107 {A C E i j k r s u : ℕ} (hA : 1<A) (hC : 1<C)
    (hE : 0<E) (hc : A.Coprime C)
    (hn : ∀ m n k : ℕ, 0<k → A^m*C^n≠E^k)
    (h : A^i*C^j*E^k=A^r*C^s*E^u) (hle : u≤k) :
    i=r ∧ j=s ∧ k=u := by
  have hh : A^i*C^j*E^(k-u)=A^r*C^s := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<E^u by positivity)
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hle,h]
  have hi : i≤r := by
    apply (Nat.pow_le_pow_iff_right hA).mp
    apply Nat.le_of_dvd (by positivity)
    apply (hc.pow i s).dvd_of_dvd_mul_right
    rw [←hh]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hj : j≤s := by
    apply (Nat.pow_le_pow_iff_right hC).mp
    apply Nat.le_of_dvd (by positivity)
    apply (hc.symm.pow j r).dvd_of_dvd_mul_left
    rw [←hh]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : A^(r-i)*C^(s-j)=E^(k-u) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<A^i*C^j by positivity)
    rw [hh,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
  have hk : k=u := by
    by_contra hne
    exact hn _ _ _ (by omega) he
  rw [hk,Nat.sub_self,pow_zero] at he
  have hl : A^(r-i)=1 := Nat.dvd_one.mp (he ▸ dvd_mul_right _ (C^(s-j)))
  have hr : C^(s-j)=1 := Nat.dvd_one.mp (he ▸ dvd_mul_left _ (A^(r-i)))
  have := (Nat.pow_le_pow_iff_right (n:=r-i) (m:=0) hA).mp (by simp [hl])
  have := (Nat.pow_le_pow_iff_right (n:=s-j) (m:=0) hC).mp (by simp [hr])
  omega

theorem rankSymbol107 {x y t i j k r s u : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hm : monotone106 x y)
    (ht : 2*(y-x)=t*block95 x)
    (h : (y/x)^i*((y+2)/(x+2))^j*(t+1)^k=(y/x)^r*((y+2)/(x+2))^s*(t+1)^u) :
    i=r ∧ j=s ∧ k=u := by
  have hn := fun m n k => independentSymbol107 (m:=m) (n:=n) (k:=k) hx hxy hs hm ht
  obtain ⟨A,C,hA,hC,hcop,ha,hc,_⟩ := rowsSymbol107 hx hxy hs hm ht
  have ha' : y/x=A := by rw [ha,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hc,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  rw [ha',hc'] at h
  simp only [ha',hc'] at hn
  rcases Nat.le_total u k with hl|hl
  · exact rankLeSymbol107 hA hC (by omega) hcop hn h hl
  obtain ⟨a,b,c⟩ := rankLeSymbol107 hA hC (by omega) hcop hn h.symm hl
  exact ⟨a.symm,b.symm,c.symm⟩

end Stage107

