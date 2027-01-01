import Project88

namespace Stage88
open Cubic850
set_option maxHeartbeats 1500000

private theorem residue88 {M N : ℕ} (h : 3^N ≡ 1 [MOD M]) (n : ℕ) :
    3^(n%N) ≡ 3^n [MOD M] := by
  have h' := (h.symm.pow (n/N)).mul_left (3^(n%N))
  rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h'
  exact h'

private theorem order88 {M N n : ℕ} (hn : 0 < N) (hm : 3^N ≡ 1 [MOD M])
    (htest : ∀ i : Fin N, 3^i.val ≡ 1 [MOD M] → i.val=0)
    (h : 3^n ≡ 1 [MOD M]) : n % N = 0 :=
  htest ⟨n%N,Nat.mod_lt _ hn⟩ ((residue88 hm n).trans h)

private theorem evenPow88 {p b : ℕ} (hp : Odd p) (hb : 2 ∣ b) : p^b ≡ 1 [MOD 8] := by
  have h2 : p^2 ≡ 1 [MOD 8] := by
    have hp2 := Nat.odd_iff.mp hp
    have hv : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases hv with hi | hi | hi | hi <;> rw [hi]
  obtain ⟨j,rfl⟩ := hb
  rw [pow_mul]
  simpa using h2.pow j

private theorem heightTen88 {p q b c d t u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h11 : 11 ≤ q) (hu : 9 ≤ u) (hpq : p^b < q) (hdb : d < b)
    (hy : 2^c*p^d+1=3^t*q^u) : 10 ≤ c := by
  have hq3 : (2:ℕ)^10 ≤ q^3 := (by decide : 2^10 ≤ (11:ℕ)^3).trans
    (Nat.pow_le_pow_left h11 3)
  have hl : 2^10*p^d < 3^t*q^u := by
    refine lt_of_lt_of_le ((Nat.mul_le_mul_right (p^d) hq3).trans_lt
      (Nat.mul_lt_mul_of_pos_left ((Nat.pow_le_pow_right hp.pos hdb.le).trans_lt hpq)
        (pow_pos hq.pos _))) ?_
    rw [←pow_succ]
    exact (Nat.pow_le_pow_right hq.pos (by omega : 3+1 ≤ u)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  rw [←hy] at hl
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_right (by omega : 2^10*p^d ≤ 2^c*p^d) (pow_pos hp.pos _))

private theorem zero88 {k n : ℕ} (m : ℕ) (hn : k ≤ n) : 2^n*m+1 ≡ 1 [MOD 2^k] := by
  have hh : 2^n*m ≡ 0 [MOD 2^k] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn) _)
  exact hh.add_right 1

private theorem transport88 {p q a b c d t u T N k : ℕ}
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) (hc : k ≤ c)
    (hT : T+u ≡ t [MOD N]) (hm : 3^N ≡ 1 [MOD 2^k]) :
    3^T*(2^a*p^b+1)^u ≡ 1 [MOD 2^k] := by
  have h3 : 3^(T+u) ≡ 3^t [MOD 2^k] := by
    apply (residue88 hm (T+u)).symm.trans
    rw [hT]
    exact residue88 hm t
  rw [hx,mul_pow,←mul_assoc,←pow_add]
  apply (h3.mul_right _).trans
  rw [←hy]
  exact zero88 _ hc

private theorem shiftTest88 {p a b k N v u T : ℕ}
    (hn : 0 < N) (hm : 3^N ≡ 1 [MOD 2^k])
    (htest : ∀ i : Fin N, 3^i.val ≡ 1 [MOD 2^k] → i.val=0)
    (hX : 2^a*p^b+1 ≡ 3^v [MOD 2^k])
    (hY : 3^T*(2^a*p^b+1)^u ≡ 1 [MOD 2^k]) : (T+v*u)%N = 0 := by
  have hpow := ((hX.symm.pow u).mul_left (3^T)).trans hY
  rw [←pow_mul,←pow_add] at hpow
  exact order88 hn hm htest hpow


/-- For a=7, we have 3q ≡ 3^160 modulo 2^10. Larger exponents in the same
    class give 3q ≡ 1. Both alternatives constrain the signed shift. -/
theorem dyadic88 {p q a b c d t u r T : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 9 ≤ u) (ho : Odd u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hdb : d < b)
    (hT : T+u ≡ t [MOD 256]) (hA : a%6=1) :
    T%256 = (96*u)%256 ∨ T%256=0 := by
  obtain ⟨hr1,_,_,_,ha5,_,_,_,hpq,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht (by omega) ho hx hy
  rw [hr1,pow_one] at hx
  have hc10 := heightTen88 hp hq h11 hu hpq hdb hy
  have hm : 3^256 ≡ 1 [MOD 2^10] := by decide
  have test : ∀ i : Fin 256, 3^i.val ≡ 1 [MOD 2^10] → i.val=0 := by decide +kernel
  have hY := transport88 hx hy (by omega : 10 ≤ c) hT hm
  by_cases ha' : a=7
  · left
    rw [ha'] at hY
    have hh := ((evenPow88 (hp.odd_of_ne_two (by omega)) (by omega : 2∣b)).mul_left' (2^7)).add_right 1
    have hX : 2^7*p^b+1 ≡ 3^160 [MOD 2^10] := hh.trans (by decide)
    have := shiftTest88 (by decide : 0<256) hm test hX hY
    omega
  · right
    have hX : 2^a*p^b+1 ≡ 3^0 [MOD 2^10] := zero88 _ (by omega)
    have := shiftTest88 (by decide : 0<256) hm test hX hY
    simpa using this

/-- For a=5, we have 3q ≡ 3^40 modulo 2^8. Larger exponents in the same
    class give 3q ≡ 1. Both alternatives constrain the signed shift. -/
theorem dyadicFive88 {p q a b c d t u r T : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 9 ≤ u) (ho : Odd u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hdb : d < b)
    (hT : T+u ≡ t [MOD 64]) (hA : a%6=5) :
    T%64 = (24*u)%64 ∨ T%64=0 := by
  obtain ⟨hr1,_,_,_,ha5,_,_,_,hpq,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht (by omega) ho hx hy
  rw [hr1,pow_one] at hx
  have hc10 := heightTen88 hp hq h11 hu hpq hdb hy
  have hm : 3^64 ≡ 1 [MOD 2^8] := by decide
  have test : ∀ i : Fin 64, 3^i.val ≡ 1 [MOD 2^8] → i.val=0 := by decide +kernel
  have hY := transport88 hx hy (by omega : 8 ≤ c) hT hm
  by_cases ha' : a=5
  · left
    rw [ha'] at hY
    have hh := ((evenPow88 (hp.odd_of_ne_two (by omega)) (by omega : 2∣b)).mul_left' (2^5)).add_right 1
    have hX : 2^5*p^b+1 ≡ 3^40 [MOD 2^8] := hh.trans (by decide)
    have := shiftTest88 (by decide : 0<64) hm test hX hY
    omega
  · right
    have hX : 2^a*p^b+1 ≡ 3^0 [MOD 2^8] := zero88 _ (by omega)
    have := shiftTest88 (by decide : 0<64) hm test hX hY
    simpa using this

theorem shift88 {p q a b c d t u r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 9 ≤ u) (ho : Odd u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hdb : d < b) :
    t ≡ u [MOD 8] := by
  obtain ⟨hr1,_,_,_,ha5,_,_,_,hpq,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht (by omega) ho hx hy
  rw [hr1,pow_one] at hx
  have hc10 := heightTen88 hp hq h11 hu hpq hdb hy
  have hm : 3^8 ≡ 1 [MOD 2^5] := by decide
  have test : ∀ i : Fin 8, 3^i.val ≡ 1 [MOD 2^5] → i.val=0 := by decide +kernel
  have hT : t+7*u+u ≡ t [MOD 8] := by unfold Nat.ModEq; omega
  have hY := transport88 hx hy (by omega : 5 ≤ c) hT hm
  have hX : 2^a*p^b+1 ≡ 3^0 [MOD 2^5] := zero88 _ ha5
  have := shiftTest88 (by decide : 0<8) hm test hX hY
  unfold Nat.ModEq
  omega

end Stage88
#print axioms Stage88.dyadic88
#print axioms Stage88.dyadicFive88
#print axioms Stage88.shift88

