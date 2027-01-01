import Cross99

/-! A bounded divisor sieve for the a=b=1 endpoint system.
Both a divisor and its complement lie in fixed classes modulo m.
One of the two class parameters must be less than 64. -/
namespace Stage100
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private abbrev allowed100 (u J : ℕ) : Prop :=
  (u=9 ∧ J=73) ∨ (u=11 ∧ J=89) ∨
    (15≤u ∧ J∈([4681,1057,217,4161,513,2049,8193] : List ℕ))

private abbrev step100 (u : ℕ) := 2^(max 2 (u-13))

private def possible100 (u : ℕ) : Bool :=
  (List.range 28).any fun g => decide (2≤u ∧ 8≤g ∧ g%2=1 ∧ g∣u)

private def test100 (u J : ℕ) : Bool :=
  decide (1<J ∧ J%4=1 ∧ J∣2^u-1 ∧ 2^(u-13)∣J-1 → allowed100 u J)

private theorem checked100 :
    ((List.range 28).all fun u => if possible100 u then
      (List.range 64).all fun k =>
        test100 u (step100 u*k+1) && test100 u ((2^u-1)/(step100 u*k-1))
      else true) = true := by
  decide +kernel

theorem candidates100 {J u g : ℕ} (hj : 1<J) (h4 : J%4=1) (hu : u≤27) (hg : 8≤g)
    (ho : Odd g) (ht : g∣u) (hu2 : 2≤u) (hk : J∣2^u-1) (hp : 2^(u-13) ∣ J-1) :
    (u=9 ∧ J=73) ∨ (u=11 ∧ J=89) ∨ (15≤u ∧ J∈([4681,1057,217,4161,513,2049,8193] : List ℕ)) := by
  have hg' := Nat.le_of_dvd (by omega : 0<u) ht
  have hi : possible100 u = true := List.any_eq_true.mpr
    ⟨g,List.mem_range.mpr (by omega),decide_eq_true ⟨hu2,hg,Nat.odd_iff.mp ho,ht⟩⟩
  have hw := List.all_eq_true.mp checked100 u (List.mem_range.mpr (by omega))
  rw [if_pos hi] at hw
  have test (hh : test100 u J = true) : allowed100 u J :=
    (of_decide_eq_true hh) ⟨hj,h4,hk,hp⟩
  let m := step100 u
  have hmp : 0<m := by unfold m step100; positivity
  have hstep : m∣J-1 := by
    unfold m step100
    rcases le_total 2 (u-13) with h|h
    · rwa [max_eq_right h]
    rw [max_eq_left h]
    omega
  have hpow : m∣2^u := pow_dvd_pow _ (by omega : max 2 (u-13)≤u)
  have hsize : 2^u<(m*64)^2 := by
    unfold m step100
    rw [show (64:ℕ)=2^6 by decide,←pow_add,←pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
  obtain ⟨t,he⟩ := hk
  have h2 := Nat.one_lt_pow (by omega : u≠0) (by decide : 1<2)
  have htp : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<J*t)
  have hstep' : m∣t+1 := by
    have hz := Nat.dvd_sub hpow (dvd_mul_of_dvd_left hstep t)
    have h : 2^u-(J-1)*t=t+1 := by
      have hh := congrArg (· * t) (Nat.sub_add_cancel hj.le)
      dsimp only at hh
      rw [add_mul,one_mul] at hh
      omega
    rwa [h] at hz
  obtain ⟨k,hk⟩ := hstep
  obtain ⟨l,hl⟩ := hstep'
  by_cases hk' : k<64
  · have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hw k (List.mem_range.mpr hk'))
    apply test
    simpa only [show step100 u*k+1=J by change m*k+1=J; omega] using hh.1
  have hl' : l<64 := by
    by_contra! h
    have ha := Nat.mul_le_mul_left m (by omega : 64≤k)
    have hb := Nat.mul_le_mul_left m h
    have hh := Nat.mul_le_mul (by omega : m*64+1≤J) (by omega : m*64-1≤t)
    have heq : (m*64+1)*(m*64-1)+1=(m*64)^2 := by
      have hx := congrArg (· * (m*64+1)) (Nat.sub_add_cancel (by omega : 1≤m*64))
      nlinarith only [hx]
    omega
  have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hw l (List.mem_range.mpr hl'))
  apply test
  simpa only [show step100 u*l-1=t by change m*l-1=t; omega,
    Nat.div_eq_of_eq_mul_left htp he] using hh.2

end Stage100
