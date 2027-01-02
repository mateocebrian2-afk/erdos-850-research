import RankSymbol107
import Center107

/-! The two central factors B and K are multiplicatively independent for T=2(K+1). -/
namespace Stage107
open Stage98 Stage95 Stage106
set_option maxHeartbeats 1500000

private theorem centerPureSymbol107 {x y t K B m n : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=t*block95 x)
    (hT : t=2*(K+1)) (hB : y+1=(x+1)*B)
    (hk : 0<K) (hkb : K<B) (hm : 0<m) (hn : 0<n) (he : K^m=B^n) : False := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  have ha := Nat.div_pos (Nat.gcd_le_left n hm) hg
  have hb := Nat.div_pos (Nat.gcd_le_right m hn) hg
  have hh : K^(m/Nat.gcd m n)=B^(n/Nat.gcd m n) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left m n),
      Nat.div_mul_cancel (Nat.gcd_dvd_right m n),he]
  obtain ⟨q,hq,eq,eb⟩ := commBase98 hk hkb ha hb (Nat.coprime_div_gcd_div_gcd hg) hh
  exact dependentCenter107 hx hxy hs ht hq hb ha (by rw [←eq,hT]) (by rw [←eb,hB])

private theorem pairLeSymbol107 {B K i j r s : ℕ} (hb : 1<B) (hk : 1<K)
    (hn : ∀ m n : ℕ, 0<m → 0<n → K^m≠B^n)
    (h : B^i*K^j=B^r*K^s) (hl : j<s) : False := by
  have h1 : B^i=B^r*K^(s-j) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<K^j by positivity)
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hl.le,h]
  have hi : r < i := by
    have hh := Nat.mul_lt_mul_of_pos_left
      (Nat.one_lt_pow (show s-j≠0 by omega) hk) (show 0<B^r by positivity)
    rw [←h1,mul_one] at hh
    by_contra! hle
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by omega) hle)) hh
  apply hn (s-j) (i-r) (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0<B^r by positivity)
  rw [←h1,←pow_add,Nat.add_sub_of_le hi.le]

theorem centerRankSymbol107 {x y t K B i j r s : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ht : 2*(y-x)=t*block95 x)
    (hT : t=2*(K+1)) (hB : y+1=(x+1)*B)
    (hk : 1<K) (hkb : K<B) (h : B^i*K^j=B^r*K^s) : i=r ∧ j=s := by
  have hn := fun m n hm hn =>
    centerPureSymbol107 (m:=m) (n:=n) hx hxy hs ht hT hB (by omega) hkb hm hn
  have hb := hk.trans hkb
  rcases lt_trichotomy j s with hl|rfl|hl
  · exact False.elim (pairLeSymbol107 hb hk hn h hl)
  · exact ⟨(Nat.pow_right_inj hb).mp
      (Nat.eq_of_mul_eq_mul_right (show 0<K^j by positivity) h),rfl⟩
  exact False.elim (pairLeSymbol107 hb hk hn h.symm hl)

end Stage107

