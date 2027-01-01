import Close75

namespace Stage75
open Cubic850
set_option exponentiation.threshold 1100

/-- The factor 2^c costs less than one power of p throughout d ≤ 1000. -/
theorem smallC75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hd1 : d≤1000) :
    2^c < p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨h2,_,hsharp⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  have hp0 := hp.pos
  have h3 : 3^(t-u) < p^1000 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < p^(u*b)*2^(u*a-c))).trans_lt
      (hsharp.trans_le (Nat.pow_le_pow_right hp0 hd1))
  have block (m : ℕ) (hm : 10 ≤ m) : 4000*(m+1) ≤ 3^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  apply h2.trans_lt
  by_contra! hT
  have hblock := block ((t-u)/1000) (by omega)
  apply h3.not_ge
  calc
    _ ≤ (3^((t-u)/1000))^1000 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 3^(t-u) := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

end Stage75
#print axioms Stage75.smallC75
