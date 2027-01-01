import HigherNormalized74
import OrderRestriction71
import POrder72
namespace Stage74
open Stage70 Stage71 Stage72
set_option maxHeartbeats 0
theorem cOrder74 (p q a c d t u : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a)
    (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hcap : d<195+7*u) (hc : 3≤c) (hdiv : 2^(c-2)∣t-u)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    2^(c-3)∣p-1 ∧ (d-6*u≤144 → 2^(c-2)∣p-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hp2 : 2∣p-1 := by rcases hpOdd with ⟨n,hn⟩; exact ⟨n,by omega⟩
  have hTpow : (3:ZMod p)^(t-u)=1 := by
    have H := rootPowerEq71 p q a c d t u 1 hp htu.le (by omega) (by decide) (by simp) hx hy
    simpa using H
  refine ⟨?_,?_⟩
  · by_cases hc5 : 5≤c
    · have h8 : 8∣t-u := (pow_dvd_pow (2:Nat) (show 3≤c-2 by omega)).trans hdiv
      have H := (eighthOrder71 p q a c d t u hp hpmin hheight hca htu.le hu hd hcap h8 hx hy).1
      have hEq : (t-u)/4=((t-u)/8)*2 := by obtain ⟨n,hn⟩ := h8; omega
      have hn : (3:ZMod p)^((t-u)/(2^2))≠1 := by norm_num; rw [hEq,pow_mul]; exact H
      have H' := orderTransfer71 p (t-u) (c-2) 2 hp (by omega) hdiv hTpow hn
      simpa [show c-2-2+1=c-3 by omega] using H'
    · have hc34 : c=3∨c=4 := by omega
      rcases hc34 with rfl|rfl <;> norm_num at * <;> assumption
  · intro hgap
    by_cases hc4 : 4≤c
    · have h4 : 4∣t-u := (pow_dvd_pow (2:Nat) (show 2≤c-2 by omega)).trans hdiv
      have H := (fourthPrimitive74 p q a c d t u hp hpmin hheight ha hca htu hu hd hgap h4 hx hy).1
      have hEq : (t-u)/2=((t-u)/4)*2 := by obtain ⟨n,hn⟩ := h4; omega
      have hneg : (-1:ZMod p)≠1 := by
        intro H1
        have h2 : (2:ZMod p)=0 := by linear_combination -H1
        have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
        have := Nat.le_of_dvd (by decide : 0<(2:Nat)) hd2
        omega
      have hn : (3:ZMod p)^((t-u)/(2^1))≠1 := by
        norm_num
        rw [hEq,pow_mul,H]
        exact hneg
      have H' := orderTransfer71 p (t-u) (c-2) 1 hp (by omega) hdiv hTpow hn
      simpa [show c-2-1+1=c-2 by omega] using H'
    · have hc3 : c=3 := by omega
      simpa [hc3] using hp2


/-- The primitive fourth-root condition forces the principal order
    multiplier to be odd. In particular it is one for 3|u. -/
theorem oddMultiplier74 (p q a c d t u m : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (ha : 5≤a) (hca : c<a)
    (htu : u<t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hgap : d-6*u≤144) (hc4 : 4≤c) (hdiv : 2^(c-2)∣t-u)
    (hm4 : m≤4) (hcop : m.Coprime u)
    (hmEq : t-u=orderOf (3:ZMod (p^6))*m)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    Odd m ∧ (3∣u → m=1) := by
  letI : Fact p.Prime := ⟨hp⟩
  let h := orderOf (3:ZMod (p^6))
  have h4 : 4∣t-u := (pow_dvd_pow (2:Nat) (show 2≤c-2 by omega)).trans hdiv
  have H := (fourthPrimitive74 p q a c d t u hp hpmin hheight ha hca htu hu hd hgap h4 hx hy).1
  have hEq : (t-u)/2=((t-u)/4)*2 := by obtain ⟨n,hn⟩ := h4; omega
  have hneg : (-1:ZMod p)≠1 := by
    intro H1
    have h2 : (2:ZMod p)=0 := by linear_combination -H1
    have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by decide : 0<(2:Nat)) hd2
    omega
  have hn : (3:ZMod p)^((t-u)/2)≠1 := by rw [hEq,pow_mul,H]; exact hneg
  have hh := (orderInitial72 p q a c d t u hp htu (by omega) hx hy).2.2.2
  have hhmod : (3:ZMod p)^h=1 := by
    change (3:ZMod p)^orderOf (3:ZMod (p^6))=1
    exact_mod_cast hh
  have hom : Odd m := by
    by_contra Hm
    have he : Even m := Nat.not_odd_iff_even.mp Hm
    obtain ⟨r,hr⟩ := he
    have HT : (t-u)/2=h*r := by
      rw [hmEq,hr]
      change (h*(r+r))/2=h*r
      rw [←two_mul,show h*(2*r)=h*r*2 by ring,Nat.mul_div_cancel _ (by decide)]
    exact hn (by rw [HT,pow_mul,hhmod,one_pow])
  refine ⟨hom,?_⟩
  intro H3
  have HH : m=1∨m=3 := by rcases hom with ⟨v,hv⟩; omega
  rcases HH with rfl|rfl
  · rfl
  · exact Nat.eq_one_of_dvd_coprimes hcop dvd_rfl H3

#print axioms Stage74.cOrder74
#print axioms Stage74.oddMultiplier74
end Stage74
