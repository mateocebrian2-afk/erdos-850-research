import Windows77

namespace Stage79
open Cubic850

/-- Since u and t-u are strictly between 0 and p, both have valuation zero.
    The inequality b < d prevents cancellation in the shifted identity. -/
theorem exactValuations79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (htp : t < p) :
    padicValNat p (3^(p-1)-1) = b ∧ padicValNat p (3^(t-u)-1) = b ∧
    p^b ∣ 3^(Nat.gcd (t-u) (p-1))-1 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  have hlt : b < d := by rw [add_mul] at hbd; omega
  obtain ⟨hr1,_⟩ := algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega)
    hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  obtain ⟨_,hneq,hval⟩ := exact_p_shift hp h5 hb (by omega) (by omega) (by omega) hx hy
  have hpu : ¬p ∣ u := fun h => (by omega : ¬p ≤ u) (Nat.le_of_dvd (by omega) h)
  have hpn : ¬p ∣ t-u := fun h => (by omega : ¬p ≤ t-u) (Nat.le_of_dvd (by omega) h)
  rw [padicValNat.eq_zero_of_not_dvd hpu, add_zero, min_eq_left hlt.le] at hneq
  rw [padicValNat.eq_zero_of_not_dvd hpn, add_zero] at hval
  have hv := hneq hlt.ne'
  have hw := hval.symm.trans hv
  refine ⟨hw,hv,?_⟩
  have hg := Nat.one_lt_pow (by omega : p-1 ≠ 0) (by decide : 1 < 3)
  have he := Nat.one_lt_pow (by omega : t-u ≠ 0) (by decide : 1 < 3)
  have hwp : p^b ∣ 3^(p-1)-1 := (padicValNat_dvd_iff_le (by omega)).mpr hw.ge
  have hwn : p^b ∣ 3^(t-u)-1 := (padicValNat_dvd_iff_le (by omega)).mpr hv.ge
  have hgcd := Nat.dvd_gcd hwn hwp
  rwa [Nat.pow_sub_one_gcd_pow_sub_one] at hgcd

/-- Exact divisibility of the base-three Fermat difference. -/
theorem exactOrder79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000 < p) (hca : c < a) (htp : t < p) :
    p^b ∣ 3^(p-1)-1 ∧ ¬ p^(b+1) ∣ 3^(p-1)-1 := by
  have hw := (exactValuations79 h hca htp).1
  obtain ⟨hp,_⟩ := h
  haveI : Fact p.Prime := ⟨hp⟩
  have hg := Nat.one_lt_pow (by omega : p-1 ≠ 0) (by decide : 1 < 3)
  have hn : 3^(p-1)-1 ≠ 0 := by omega
  rw [padicValNat_dvd_iff_le hn, padicValNat_dvd_iff_le hn, hw]
  omega

end Stage79

#print axioms Stage79.exactValuations79
#print axioms Stage79.exactOrder79
