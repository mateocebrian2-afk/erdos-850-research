import Lift112
import PairOuter112

/-! A working prime at the center forces two simultaneous obstructions
in multiplicative order on the endpoint supports. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

private theorem total112 {n f m : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣n → p^f ≡ 1 [MOD m]) :
    n^f ≡ 1 [MOD m] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n=1
    · rw [hn1,one_pow]
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨k,hk⟩ := hpn
    have hk0 := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    have hlt : k<n := by rw [hk];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk0)
    have hd : k∣n := by rw [hk];exact dvd_mul_left _ _
    have hh := ih k hlt hk0 (fun r hr h' => h r hr (h'.trans hd))
    rw [hk,mul_pow]
    simpa only [one_mul] using (h p hp ⟨k,hk⟩).mul hh

theorem witness112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) {q a z i : ℕ} (hq : q.Prime)
    (ha : 0<a) (hxq : x+1=q^a*z) (hz : ¬q∣z) (huq : ¬q∣u) (hvq : ¬q∣v)
    (hi : i=0 ∨ i=2) :
    ∃ p : ℕ, p.Prime ∧ p∣num112 x y i*den112 x y i ∧ p∣x+i ∧
      p∣v*(2*u+v) ∧ ¬p^(q-1) ≡ 1 [MOD q^(a+1)] := by
  let d := den112 x y i
  let n := num112 x y i
  let Z := poly112 x u v i
  obtain ⟨hd0,hdn,_,hdx,_,hdv,_,heq,_⟩ := row112 hx hxy hs hu hv hc he (i:=i) (by omega)
  have he' : d*Z=v*n := by
    change v/d*n=Z at heq
    rw [←heq,←mul_assoc,Nat.mul_div_cancel' hdv]
  obtain ⟨hlo,hhi⟩ := (digits112 hq ha hxq hz huq).2.2 i hi
  have hlt : v<Z := by
    unfold Z poly112
    split_ifs <;> exact Nat.lt_add_of_pos_left (by positivity)
  have hq1 := hq.one_lt
  have hn := (sharp112 hq ha hlt hvq (by omega : 0<q-1)
    (fun h => by have := Nat.le_of_dvd (by omega : 0<q-1) h;omega)
    (by intro h;omega) hlo hhi).2
  by_contra! h
  have hfix (p : ℕ) (hp : p.Prime) (hpd : p∣n*d) : p^(q-1) ≡ 1 [MOD q^(a+1)] := by
    apply h p hp hpd
    · rcases hp.dvd_mul.mp hpd with h|h
      · exact (support112 hx hxy hs hu hv hc he (i:=i) (by omega) hp h).1
      exact h.trans hdx
    rcases hp.dvd_mul.mp hpd with h|h
    · exact dvd_mul_of_dvd_right ((support112 hx hxy hs hu hv hc he (i:=i) (by omega) hp h).2.2.2
        (by omega)) _
    exact dvd_mul_of_dvd_left (h.trans hdv) _
  have hn' := total112 (hd0.trans hdn) (fun p hp h => hfix p hp (dvd_mul_of_dvd_left h d))
  have hd' := total112 hd0 (fun p hp h => hfix p hp (dvd_mul_of_dvd_right h n))
  have h1 : Z^(q-1) ≡ (d*Z)^(q-1) [MOD q^(a+1)] := by
    rw [mul_pow d]
    simpa only [one_mul] using hd'.symm.mul_right (Z^(q-1))
  have h2 : (v*n)^(q-1) ≡ v^(q-1) [MOD q^(a+1)] := by
    rw [mul_pow v]
    simpa only [mul_one] using hn'.mul_left (v^(q-1))
  rw [he'] at h1
  exact hn (h1.trans h2)

end Stage112
