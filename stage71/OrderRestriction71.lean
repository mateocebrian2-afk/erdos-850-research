import HigherGap71
namespace Stage71
open Stage70
set_option maxHeartbeats 0

/-- If y has 2-power order and its smaller power is not one,
    the order forces a power of two in p-1. -/
theorem powerOrderDiv71 (p s j : Nat) (y : ZMod p) (hp : p.Prime)
    (hj : j≤s) (hpow : y^(2^s)=1) (hn : y^(2^(s-j))≠1) :
    2^(s-j+1)∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have H := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k,hk,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp H
  have hl : s-j+1≤k := by
    by_contra! h
    have Hk : k≤s-j := by omega
    have hd : orderOf y∣2^(s-j) := by rw [heq]; exact pow_dvd_pow (2:Nat) Hk
    exact hn (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hy : y≠0 := by
    intro hy
    rw [hy,zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  have Hp := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy)
  rw [heq] at Hp
  exact (pow_dvd_pow (2:Nat) hl).trans Hp

theorem orderTransfer71 (p T s j : Nat) (hp : p.Prime)
    (hj : j≤s) (hdiv : 2^s∣T)
    (hpow : (3:ZMod p)^T=1)
    (hne : (3:ZMod p)^(T/(2^j))≠1) :
    2^(s-j+1)∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hdiv
  let y := (3:ZMod p)^r
  have hyPow : y^(2^s)=1 := by
    unfold y; rw [←pow_mul,Nat.mul_comm,←hr]; exact hpow
  have hdivEq : T/(2^j)=r*2^(s-j) := by
    calc
      _ = (2^s*r)/(2^j) := by rw [←hr]
      _ = (r*2^(s-j))*(2^j)/(2^j) := by
        have he : (2:Nat)^s=2^j*2^(s-j) := by rw [←pow_add,Nat.add_sub_cancel' hj]
        rw [he]
        ring
      _ = _ := Nat.mul_div_cancel _ (by positivity)
  have hyNe : y^(2^(s-j))≠1 := by
    unfold y
    rw [←pow_mul,←hdivEq]
    exact hne
  exact powerOrderDiv71 p s j y hp hj hyPow hyNe

/-- The prior structural divisibility 2^(c-2)|(t-u) is explicitly
    supplied. The fourth and eighth root results now constrain the
    entire corresponding 2-adic factor of p-1, not just p mod 4. -/
theorem cOrder71 (p q a c d t u : Nat) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p) (hca : c<a)
    (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u) (hd : 6*u+59≤d)
    (hcap : d<195+7*u) (hc : 3≤c) (hdiv : 2^(c-2)∣t-u)
    (hx : 2^a*p^6+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    2^(c-3)∣p-1 ∧ (d-6*u≤118 → 2^(c-2)∣p-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hp2 : 2∣p-1 := by rcases hpOdd with ⟨n,hn⟩; exact ⟨n,by omega⟩
  have hTpow : (3:ZMod p)^(t-u)=1 := by
    have H := rootPowerEq71 p q a c d t u 1 hp htu (by omega) (by decide) (by simp) hx hy
    simpa using H
  refine ⟨?_,?_⟩
  · by_cases hc5 : 5≤c
    · have h8 : 8∣t-u := (pow_dvd_pow (2:Nat) (show 3≤c-2 by omega)).trans hdiv
      have H := (eighthOrder71 p q a c d t u hp hpmin hheight hca htu hu hd hcap h8 hx hy).1
      have hEq : (t-u)/4=((t-u)/8)*2 := by obtain ⟨n,hn⟩ := h8; omega
      have hn : (3:ZMod p)^((t-u)/(2^2))≠1 := by norm_num; rw [hEq,pow_mul]; exact H
      have H' := orderTransfer71 p (t-u) (c-2) 2 hp (by omega) hdiv hTpow hn
      simpa [show c-2-2+1=c-3 by omega] using H'
    · have hc34 : c=3∨c=4 := by omega
      rcases hc34 with rfl|rfl <;> norm_num at * <;> assumption
  · intro hgap
    by_cases hc4 : 4≤c
    · have h4 : 4∣t-u := (pow_dvd_pow (2:Nat) (show 2≤c-2 by omega)).trans hdiv
      have H := (fourthPrimitive71 p q a c d t u hp hpmin hheight hca htu hu hd hgap h4 hx hy).1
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

#print axioms Stage71.powerOrderDiv71
#print axioms Stage71.orderTransfer71
#print axioms Stage71.cOrder71
end Stage71
