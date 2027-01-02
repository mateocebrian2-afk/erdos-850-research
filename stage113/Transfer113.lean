import Main113

/-! Any implication between two residue systems on a cyclic subgroup
must fail on at least one active prime whenever it fails on the ratio. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

def follows113 (s m r t : ℕ) :=
  ∀ i j : ℕ, r^i ≡ r^j [MOD s] → t^i ≡ t^j [MOD m]

def paired113 (s m r t p : ℕ) :=
  ∃ i : ℕ, p ≡ r^i [MOD s] ∧ p ≡ t^i [MOD m]

theorem total113 {s m r t n : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣n → paired113 s m r t p) :
    paired113 s m r t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n=1
    · exact ⟨0,by rw [hn1,pow_zero],by rw [hn1,pow_zero]⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hn1
    have hk0 := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    have hlt : k<n := by rw [hk];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk0)
    have hd : k∣n := by rw [hk];exact dvd_mul_left _ _
    obtain ⟨i,h1,h2⟩ := h p hp ⟨k,hk⟩
    obtain ⟨j,h3,h4⟩ := ih k hlt hk0 (fun q hq h' => h q hq (h'.trans hd))
    exact ⟨i+j,by rw [hk,pow_add];exact h1.mul h3,by rw [hk,pow_add];exact h2.mul h4⟩

theorem transfer113 {s m r t n d : ℕ} (hn : 0<n) (hd : 0<d)
    (hf : follows113 s m r t) (hs : n ≡ d [MOD s]) (hm : ¬n ≡ d [MOD m]) :
    ∃ p : ℕ, p.Prime ∧ p∣n*d ∧ ¬paired113 s m r t p := by
  by_contra! h
  obtain ⟨i,hi,hi'⟩ := total113 hn (fun p hp h' => h p hp (dvd_mul_of_dvd_left h' d))
  obtain ⟨j,hj,hj'⟩ := total113 hd (fun p hp h' => h p hp (dvd_mul_of_dvd_right h' n))
  exact hm (hi'.trans ((hf i j (hi.symm.trans (hs.trans hj))).trans hj'.symm))

theorem endpoint113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {q a z i s r t : ℕ} (hq : q.Prime) (ha : 0<a)
    (hxq : x+1=q^a*z) (hz : ¬q∣z) (huq : ¬q∣u)
    (hi : i=0 ∨ i=2) (hsu : s∣u) (hf : follows113 s (q^(a+1)) r t) :
    ∃ p : ℕ, p.Prime ∧ p∣num112 x y i*den112 x y i ∧ p∣x+i ∧
      p∣v*(2*u+v) ∧ ¬paired113 s (q^(a+1)) r t p := by
  obtain ⟨hd,hdn,_,hdx,_,hdv,_,hw,hm⟩ := row112 hx hxy hs hu hv hc he (i:=i) (by omega)
  have hn : ¬num112 x y i ≡ den112 x y i [MOD q^(a+1)] := by
    intro h
    have h1 := h.mul_left (v/den112 x y i)
    rw [hw,Nat.div_mul_cancel hdv] at h1
    exact ((digits112 hq ha hxq hz huq).2.2 i hi).2 h1
  obtain ⟨p,hp,hpn,hb⟩ := transfer113 (hd.trans hdn) hd hf (hm.of_dvd hsu) hn
  refine ⟨p,hp,hpn,?_,?_,hb⟩
  · rcases hp.dvd_mul.mp hpn with h|h
    · exact (support112 hx hxy hs hu hv hc he (i:=i) (by omega) hp h).1
    exact h.trans hdx
  rcases hp.dvd_mul.mp hpn with h|h
  · exact dvd_mul_of_dvd_right ((support112 hx hxy hs hu hv hc he (i:=i) (by omega) hp h).2.2.2
      (by omega)) _
  exact dvd_mul_of_dvd_left (h.trans hdv) _

end Stage113
