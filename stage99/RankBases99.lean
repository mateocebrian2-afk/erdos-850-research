import RankEquiv99

/-! Exact normal form of the endpoint powers for an exceptional match.
The row X is the one congruent to 2 mod 4, regardless of its size. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

def oddPowers99 (m n : ℕ) : Prop :=
  ∃ A a b : ℕ, 1<A ∧ ¬2∣A ∧ 0<a ∧ 0<b ∧ Nat.Coprime a b ∧
    oddPart99 m=A^a ∧ oddPart99 n=A^b

theorem swapPowers99 {m n : ℕ} (h : oddPowers99 m n) : oddPowers99 n m := by
  obtain ⟨A,a,b,hA,h2,ha,hb,hc,hm,hn⟩ := h
  exact ⟨A,b,a,hA,h2,hb,ha,hc.symm,hn,hm⟩

private theorem toPowers {u v : ℕ} (hu : 1<u) (hv : 0<v) (h2 : ¬2∣u)
    (hd : ∃ r s : ℕ, 0<r ∧ 0<s ∧ u^r=v^s) :
    ∃ A a b : ℕ, 1<A ∧ ¬2∣A ∧ 0<a ∧ 0<b ∧ Nat.Coprime a b ∧ u=A^a ∧ v=A^b := by
  obtain ⟨r,s,hr,hs,he⟩ := hd
  have hg := Nat.gcd_pos_of_pos_left s hr
  have ha := Nat.div_pos (Nat.gcd_le_left s hr) hg
  have hb := Nat.div_pos (Nat.gcd_le_right r hs) hg
  have hh : u^(r/Nat.gcd r s)=v^(s/Nat.gcd r s) := by
    apply (Nat.pow_left_inj hg.ne').mp
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left r s),
      Nat.div_mul_cancel (Nat.gcd_dvd_right r s),he]
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : ∃ A a b : ℕ, 1<A ∧ 0<a ∧ 0<b ∧ Nat.Coprime a b ∧ u=A^a ∧ v=A^b := by
    rcases lt_trichotomy u v with hl|hl|hl
    · obtain ⟨A,hA,hx,hy⟩ := commBase98 (by omega) hl ha hb hc hh
      exact ⟨A,_,_,hA,hb,ha,hc.symm,hx,hy⟩
    · exact ⟨u,1,1,hu,by decide,by decide,by decide,by simp,by simp [hl]⟩
    obtain ⟨A,hA,hy,hx⟩ := commBase98 hv hl hb ha hc.symm hh.symm
    exact ⟨A,_,_,hA,hb,ha,hc.symm,hx,hy⟩
  obtain ⟨A,a,b,hA,ha',hb',hc',hx,hy⟩ := h
  exact ⟨A,a,b,hA,fun h => h2 (by rw [hx]; exact dvd_pow h ha'.ne'),ha',hb',hc',hx,hy⟩

theorem oddLarge99 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) : 1<oddPart99 (x+i) := by
  obtain ⟨p,q,hp,hq,hne,hpx,hqx⟩ := twoPrimes98 hx hxy hs hi
  obtain ⟨r,hr,hr2,hd⟩ : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣x+i := by
    by_cases h : p=2
    · exact ⟨q,hq,by omega,hqx⟩
    exact ⟨p,hp,h,hpx⟩
  rw [←oddFactor99 (x+i)] at hd
  have hh := (hr.dvd_mul.mp hd).resolve_left (fun h => hr2
    ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  exact hr.one_lt.trans_le (Nat.le_of_dvd (oddPos99 (by omega)) hh)

theorem powersIff99 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2) :
    proportional99 (x+i) (y+i) ↔ oddPowers99 (x+i) (y+i) := by
  constructor
  · exact toPowers (oddLarge99 hx hxy hs hi) (oddPos99 (by omega)) (oddIsOdd99 (by omega))
  rintro ⟨A,a,b,_,_,ha,hb,_,hA,hB⟩
  exact ⟨b,a,hb,ha,by rw [hA,hB,←pow_mul,←pow_mul,mul_comm a b]⟩

theorem rankBases99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    relation99 x y ↔ oddPowers99 x y ∧ oddPowers99 (x+2) (y+2) :=
  (rankIff99 hx hxy hs).trans (and_congr (powersIff99 hx hxy hs (i:=0) (by decide))
    (powersIff99 hx hxy hs (i:=2) (by decide)))

end Stage99
