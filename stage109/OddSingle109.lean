import Link109
import Square109

/-! A central power cannot be 1 modulo q^a+1, for either parity of its exponent. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem impossible109 {q a c : ℕ} (hq : 3<q) (ha : 0<a)
    (h : 3*q^c ≡ 1 [MOD q^a+1]) : False := by
  let M := q^a+1
  have hh : q^a*q^a ≡ 1 [MOD M] := by
    have hpos : 1≤q^a := by exact Nat.pow_pos (by omega)
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hpos
    have he : q^a*q^a=1+M*i := by unfold M;rw [hi];ring
    rw [he]
    simpa only [add_zero] using (dvd_mul_right M i).modEq_zero_nat.add_left 1
  have hu : 3^a*(q^a)^c ≡ 1 [MOD M] := by
    have ht := h.pow a
    rwa [mul_pow,←pow_mul,mul_comm c a,pow_mul,one_pow] at ht
  have hlt : 3^a<q^a := Nat.pow_lt_pow_left hq ha.ne'
  have hone := Nat.one_lt_pow ha.ne' (by decide : 1<3)
  have he2 : (q^a)^2 ≡ 1 [MOD M] := by rwa [pow_two]
  have hsmall : 3^a<M := by unfold M;omega
  rcases Nat.even_or_odd c with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj,←two_mul,pow_mul] at hu
    have hw := ((he2.pow j).mul_left (3^a)).symm.trans hu
    rw [one_pow,mul_one] at hw
    have := hw.eq_of_lt_of_lt hsmall (by omega)
    omega
  rw [hj,pow_succ,←mul_assoc] at hu
  have hw := hu.mul_right (q^a)
  rw [one_mul,mul_assoc,←pow_two,mul_assoc,←pow_add,show 2*j+2=2*(j+1) by ring,pow_mul] at hw
  have hz := ((he2.pow (j+1)).mul_left (3^a)).symm.trans hw
  rw [one_pow,mul_one] at hz
  have := hz.eq_of_lt_of_lt hsmall (by unfold M;omega)
  omega

theorem singleEven109 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K) (h9 : ¬9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) : 2∣t := by
  by_contra ho
  obtain ⟨s,q,a,n,U,w,Z,_,hq,hq3,ha,_,hK,hB,_,hw,h3,_⟩ :=
    data109 hx hxy hs hd ht hred hX hk3 h9 hn
  have htq : t=3*q^a+2 := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hodd : ¬2∣q := by intro h;have := dvd_pow h ha.ne';omega
  have hq' : 3<q := by omega
  have hz := link109 hx hxy hs hd ht hred hX
    (by omega : t+1=3*(q^a+1)) (by omega) hn
  obtain ⟨v,hv⟩ := hz
  have h4 (z : ℕ) : z^2%4=0 ∨ z^2%4=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 by omega) with hh|hh|hh|hh <;> rw [hh] <;> decide
  have hM : (q^a+1)%4=2 := by have := h4 w;omega
  have hv2 : 2∣v := by
    have hh := congrArg (· % 4) hv
    dsimp only at hh
    rw [Nat.mul_mod (q^a+1),hM] at hh
    have := h4 (x+1)
    have : (x+1)^2=x*(x+2)+1 := by ring
    omega
  obtain ⟨u,hu⟩ := hv2
  obtain ⟨B,hb,hb',he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hb',Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hB
  apply impossible109 (c:=a+n) hq' ha
  have hid : (x+1)^2=(q^a+1)*(2*u)+1 := by rw [←hu,←hv];ring
  have heB : 3*q^(a+n)=1+(q^a+1)*(t*u) := by
    rw [hid,hB] at he
    linarith only [he]
  rw [heB]
  simpa only [add_zero] using (dvd_mul_right (q^a+1) (t*u)).modEq_zero_nat.add_left 1
end Stage109
