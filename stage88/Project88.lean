import Local84

namespace Stage88
open Cubic850 Stage84
set_option maxHeartbeats 1500000

/-- The projective relation at all permitted auxiliary primes. The period
    M is a common multiple of their multiplicative group orders. -/
def Good88 (M L A B d u R T : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → 5 ≤ l → l ≤ L → l-1 ∣ M →
    ∃ y : ZMod l, y ≠ 0 ∧ 1+2^A*y^6 ≠ 0 ∧ 3^T*(1+2^A*y^6)^u-1 ≠ 0 ∧
      (3^T*(1+2^A*y^6)^u-1)^(6*B) = 2^(6*R)*y^(6*d)

/-- Project once to a smaller period. The witness y stays unchanged. -/
theorem reduceGood88 {M N L A B d u R T : ℕ} (h6 : 6 ∣ M) (hmn : M ∣ N)
    (h : Good88 N L A B d u R T) :
    Good88 M L A B d u (R%(M/6)) (T%M) := by
  intro l hp h5 hmax hdiv
  letI : Fact l.Prime := ⟨hp⟩
  have htwo : (2:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<2) (by omega : 2<l)
  have hthree : (3:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<3) (by omega : 3<l)
  obtain ⟨y,hy,hx,hz,he⟩ := h l hp h5 hmax (hdiv.trans hmn)
  rw [modPower84 hthree hdiv]
  refine ⟨y,hy,hx,hz,?_⟩
  rw [sixPower84 htwo hdiv h6 (show R%(M/6) ≡ R [MOD M/6] from Nat.mod_mod _ _)]
  exact he

private theorem residue88 (x y : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ r : ℕ, r < M ∧ r+y ≡ x [MOD M] := by
  refine ⟨(x+(M-1)*y)%M,Nat.mod_lt _ hM,?_⟩
  apply (Nat.ModEq.add_right y (show (x+(M-1)*y)%M ≡ x+(M-1)*y [MOD M] from
    Nat.mod_mod _ _)).trans
  rw [add_assoc, ←Nat.succ_mul, show (M-1).succ=M by omega]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem shiftEight88 {p q a b c d t u T : ℕ} (ha : 5 ≤ a) (hc : 5 ≤ c)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) (hT : T+u ≡ t [MOD 8]) :
    8 ∣ T := by
  have powMod (k : ℕ) : (3:ZMod 32)^(k%8)=3^k := by
    have h : (3:ZMod 32)^8=1 := by decide
    calc
      _ = (3:ZMod 32)^(k%8+8*(k/8)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
      _ = 3^k := by rw [Nat.mod_add_div]
  have zeroMod (k : ℕ) (hk : 5 ≤ k) : (2:ZMod 32)^k = 0 := by
    rw [←Nat.add_sub_of_le hk,pow_add,show (2:ZMod 32)^5=0 by decide,zero_mul]
  have hx' : (2:ZMod 32)^a*p^b+1=3*q := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod 32)) hx
  have hy' : (2:ZMod 32)^c*p^d+1=3^t*(q:ZMod 32)^u := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod 32)) hy
  rw [zeroMod a ha,zero_mul,zero_add] at hx'
  rw [zeroMod c hc,zero_mul,zero_add,←powMod t,←hT,powMod,pow_add,
    mul_assoc,←mul_pow,←hx',one_pow,mul_one,←powMod T] at hy'
  have test : ∀ i : Fin 8, (1:ZMod 32)=3^i.val → i.val=0 := by decide
  exact Nat.dvd_of_mod_eq_zero (test ⟨T%8,Nat.mod_lt _ (by decide)⟩ hy')

private theorem fieldUnit88 {p l : ℕ} (hp : p.Prime) (hl : 5 ≤ l) (hne : p ≠ l) :
    (p:ZMod l) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro hd
  rcases hp.eq_one_or_self_of_dvd l hd with h|h <;> omega


/-- The equation in the field uses the congruence T+u ≡ t. It also
    works when the actual difference t-u is negative. -/
theorem local88 {p q a B c d t u M L R T β δ : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hx : 2^a*p^(6*B)+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hproj : B*δ = d*β) (h6 : 6 ∣ M) (hR : R+(a/6)*δ ≡ c*β [MOD M/6]) (hT : T+u ≡ t [MOD M])
    (havoid : ∀ l : ℕ, l.Prime → 5 ≤ l → l ≤ L → l-1 ∣ M → p≠l ∧ q≠l) :
    Good88 M L (a%6) β δ u R T := by
  intro l hl h5 hL hdiv
  letI : Fact l.Prime := ⟨hl⟩
  have htwo : (2:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<2) (by omega : 2<l)
  have hthree : (3:ZMod l)≠0 := by
    exact_mod_cast small84 (by decide : 0<3) (by omega : 3<l)
  obtain ⟨hp',hq'⟩ := havoid l hl h5 hL hdiv
  have hp0 := fieldUnit88 hp h5 hp'
  have hq0 := fieldUnit88 hq h5 hq'
  let y := (2:ZMod l)^(a/6)*(p:ZMod l)^B
  rw [add_comm] at hx
  have hx' : (1:ZMod l)+2^a*(p:ZMod l)^(6*B)=3*q := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hx
  have hX : 1+2^(a%6)*y^6=3*q := by
    unfold y
    rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add,mul_comm (a/6),Nat.mod_add_div,
        mul_comm B 6]
    exact hx'
  have hY : (2:ZMod l)^c*p^d+1=3^t*(q:ZMod l)^u := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) hy
  have hz : 3^T*(1+2^(a%6)*y^6)^u-1 = 2^c*(p:ZMod l)^d := by
    rw [hX,mul_pow,←mul_assoc,←pow_add,←modPower84 hthree hdiv (T+u),
        hT,modPower84 hthree hdiv,←hY,add_sub_cancel_right]
  refine ⟨y,mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp0),?_,?_⟩
  · rw [hX]
    exact mul_ne_zero hthree hq0
  · rw [hz]
    have hbal : B*δ ≡ d*β [MOD M/6] := by rw [hproj]
    exact ⟨mul_ne_zero (pow_ne_zero _ htwo) (pow_ne_zero _ hp0),
      balance84 hp0 htwo hdiv h6 hbal hR⟩


/-- Each shift class comes from the same t for all fields. The extra
    congruence on T is useful when 3 divides d, since then t=1. -/
theorem projectLift88 {p q a b c d t u r M L : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hu : 3 ≤ u) (ho : Odd u) (h3 : 3 ∣ u)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^u) (hdb : d < b)
    (hM : 0 < M) (h24 : 24 ∣ M)
    (havoid : ∀ l : ℕ, l.Prime → 5 ≤ l → l ≤ L → l-1 ∣ M → p≠l ∧ q≠l) :
    ∃ A R T, (A=1 ∨ A=5) ∧ A=a%6 ∧ R<M/6 ∧ T<M ∧ 8∣T ∧ ¬3∣T ∧
      (T+u).Coprime (Nat.gcd u M) ∧ (T+u ≡ t [MOD M]) ∧ (3∣d → t=1) ∧
      Good88 M L A ((b/6)/Nat.gcd (b/6) d) (d/Nat.gcd (b/6) d) u R T := by
  obtain ⟨hr1,_,_,htc,ha5,hao,h3a,_,_,hxy,_,h3d,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht hu ho hx hy
  have hc5 : 5 ≤ c := by
    by_contra! h
    exact hxy.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega : c≤a))
      (Nat.pow_le_pow_right hp.pos hdb.le))
  rw [hr1,pow_one] at hx
  obtain ⟨T,hTM,hT⟩ := residue88 t u hM
  let g := Nat.gcd (b/6) d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hproj : (b/6)*(d/g) = d*((b/6)/g) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_left_comm g, Nat.mul_div_cancel' (Nat.gcd_dvd_right (b/6) d),
        mul_left_comm g, Nat.mul_div_cancel' (Nat.gcd_dvd_left (b/6) d),mul_comm]
  obtain ⟨R,hRM,hR⟩ := residue88 (c*((b/6)/g)) (a/6*(d/g)) (by omega : 0 < M/6)
  have hcT : (T+u).Coprime (Nat.gcd u M) := by
    rw [Nat.coprime_iff_gcd_eq_one,(hT.of_dvd (Nat.gcd_dvd_right u M)).gcd_eq]
    exact (htc.coprime_dvd_right (Nat.gcd_dvd_left u M)).gcd_eq_one
  have ht3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (hcT.coprime_dvd_right (Nat.dvd_gcd h3 (by omega))).symm
  have ha1 := Nat.odd_iff.mp hao
  refine ⟨a%6,R,T,by omega,rfl,hRM,hTM,shiftEight88 ha5 hc5 hx hy
    (hT.of_dvd (by omega)),by omega,hcT,hT,(fun h => (h3d h).1),?_⟩
  apply local88 hp hq _ hy hproj (by omega) hR hT havoid
  rwa [Nat.mul_div_cancel' hb]

end Stage88
#print axioms Stage88.projectLift88
#print axioms Stage88.reduceGood88
