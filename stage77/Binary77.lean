import Extremos21

namespace Stage77
open Cubic850
set_option exponentiation.threshold 5100

/-- Absorb the square of the binary factor using blocks of 5000
    in the ternary exponent. -/
theorem squareC77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hd1 : d≤5000) :
    (2^c)^2 < p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨h2,_,hsharp⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  have hp0 := hp.pos
  have h3 : 3^(t-u) < p^5000 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < p^(u*b)*2^(u*a-c))).trans_lt
      (hsharp.trans_le (Nat.pow_le_pow_right hp0 hd1))
  have block (m : ℕ) (hm : 30 ≤ m) : (20000*(m+1))^2 ≤ 3^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ (3:ℕ) m]
      nlinarith only [ih, hm, Nat.zero_le (m^2)]
  apply (Nat.pow_le_pow_left h2 2).trans_lt
  by_contra! hT
  have ht0 : 150000 ≤ t-u := by
    by_contra! hsmall
    have H := Nat.pow_le_pow_left (show 4*(t-u) ≤ 600000 by omega) 2
    exact (lt_irrefl p) (hT.trans_lt (H.trans_lt (lt_trans (by decide) hpmin)))
  have ht1 := block ((t-u)/5000) (by omega)
  have ht2 : p ≤ 3^((t-u)/5000) :=
    hT.trans ((Nat.pow_le_pow_left (by omega) 2).trans ht1)
  apply h3.not_ge
  calc
    _ ≤ (3^((t-u)/5000))^5000 := Nat.pow_le_pow_left ht2 _
    _ ≤ 3^(t-u) := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem smallC77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hd1 : d≤5000) :
    2^c < p := by
  have H := squareC77 h hpmin hca hd1
  rw [pow_two] at H
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt H

theorem tinyC77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hd1 : d≤300) :
    (2^c)^2 < p :=
  squareC77 h hpmin hca (by omega)

end Stage77
#print axioms Stage77.squareC77
#print axioms Stage77.smallC77
#print axioms Stage77.tinyC77
