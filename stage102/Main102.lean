import Assemble102
import Center102
import Parity102

/-! Any match with two perfect powers at the center uses at least seven
distinct prime divisors. No restriction on the two exponents beyond > 1. -/
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1500000

theorem endpointsFive102 {x y Z W k l : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hk : 1<k) (hl : 1<l)
    (hZ : x+1=Z^k) (hW : y+1=W^l) :
    5≤(x*(x+2)).primeFactors.card := by
  obtain ⟨p,hp,j,hj⟩ := Nat.exists_prime_and_dvd hk.ne'
  obtain ⟨q,hq,i,hi⟩ := Nat.exists_prime_and_dvd hl.ne'
  rw [hj,mul_comm p j,pow_mul] at hZ
  rw [hi,mul_comm q i,pow_mul] at hW
  exact primePair102 hx hxy hs hp hq hZ hW

theorem powersSeven102 {x y Z W k l : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hk : 1<k) (hl : 1<l)
    (hZ : x+1=Z^k) (hW : y+1=W^l) :
    7≤(x*(x+1)*(x+2)).primeFactors.card := by
  have hm := endpointsFive102 hx hxy hs hk hl hZ hW
  obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := twoPrimes98 hx hxy hs (by decide : 1≤2)
  have hc : 1<(x+1).primeFactors.card := Finset.one_lt_card.mpr
    ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hp',by omega⟩,q,Nat.mem_primeFactors.mpr ⟨hq,hq',by omega⟩,hne⟩
  have next (n : ℕ) : Nat.Coprime n (n+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hd : Nat.Coprime (x*(x+2)) (x+1) := (next x).mul_left (next (x+1)).symm
  rw [mul_right_comm,hd.primeFactors_mul,Finset.card_union_of_disjoint hd.disjoint_primeFactors]
  omega

def properPower102 (m : ℕ) : Prop := ∃ z k : ℕ, 1<k ∧ m=z^k

theorem primitiveCenter102 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+1)*(x+2)).primeFactors.card≤6) :
    ¬properPower102 (x+1) ∨ ¬properPower102 (y+1) := by
  by_contra! h
  obtain ⟨⟨Z,k,hk,hZ⟩,⟨W,l,hl,hW⟩⟩ := h
  have := powersSeven102 hx hxy hs hk hl hZ hW
  omega

private theorem primitiveGcd102 {P Q a b : ℕ} (ha : 0<a)
    (h : ¬properPower102 (P^a*Q^b)) : Nat.Coprime a b := by
  have hp := Nat.gcd_pos_of_pos_left b ha
  by_contra hn
  have ht : Nat.gcd a b≠1 := hn
  obtain ⟨i,hi⟩ := Nat.gcd_dvd_left a b
  obtain ⟨j,hj⟩ := Nat.gcd_dvd_right a b
  apply h
  refine ⟨P^i*Q^j,Nat.gcd a b,by omega,?_⟩
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm i,mul_comm j,←hi,←hj]

theorem coprimeRow102 {x y P Q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+1)*(x+2)).primeFactors.card≤6)
    (ha : 0<a) (hc : 0<c) (he : x+1=P^a*Q^b) (hf : y+1=P^c*Q^d) :
    Nat.Coprime a b ∨ Nat.Coprime c d := by
  have hh := primitiveCenter102 hx hxy hs h6
  rw [he,hf] at hh
  exact hh.imp (primitiveGcd102 ha) (primitiveGcd102 hc)

theorem minimalCenter102 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : ¬relation99 x y)
    (h6 : (x*(x+1)*(x+2)).primeFactors.card=6) :
    ∃ p q a b c d : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      x+1=p^a*q^b ∧ y+1=p^c*q^d ∧ a*d≠c*b ∧ (Nat.Coprime a b ∨ Nat.Coprime c d) := by
  obtain ⟨p,q,a,b,c,d,hp,hq,hpq,ha,hb,hc,hd,he,hf⟩ :=
    twoBases102 (by omega) (by omega) (hs 1 (by decide)) (shape102 hx hxy hs hi h6).1
  refine ⟨p,q,a,b,c,d,hp,hq,hpq,ha,hb,hc,hd,he,hf,?_,coprimeRow102 hx hxy hs h6.le ha hc he hf⟩
  intro hn
  apply rankTwo98 hx hxy hs (by decide : 1≤2) hc ha
  rw [he,hf,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    mul_comm b c,←hn,mul_comm d a,mul_comm c a]

end Stage102
