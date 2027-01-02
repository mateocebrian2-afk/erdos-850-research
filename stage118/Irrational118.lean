import Bound118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def irrational118 (p : ℕ) (e : ℕ → ℕ) :=
  ∀ N a b : ℕ, 0<N → ∃ n : ℕ, ¬N*e (p^n)+b ≡ a [MOD p^n]

theorem irrationalRow118 {u v p : ℕ} {S : Fin 3 → Finset ℕ}
    {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ} {i j : Fin 3}
    (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hP : 0<pool114 u v)
    (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (hs : apartProfile118 S d) (hp : p.Prime) (hpj : p∈S j)
    (hj : j.val≠1) (hij : i≠j) :
    ∃ r ∈ S i, irrational118 p (fun L => E L i r) := by
  classical
  by_contra hn
  unfold irrational118 at hn
  push Not at hn
  have H (r : ℕ) : ∃ N a b : ℕ, 0<N ∧
      (r∈S i → ∀ n : ℕ, N*E (p^n) i r+b ≡ a [MOD p^n]) := by
    by_cases hr : r∈S i
    · obtain ⟨N,a,b,hN,he⟩ := hn r hr
      exact ⟨N,a,b,hN,fun _ => he⟩
    exact ⟨1,0,0,by decide,fun h' => (hr h').elim⟩
  choose D A B hd using H
  let N := ∏ r ∈ S i, D r
  let a := fun r => N / D r * A r
  let b := fun r => N / D r * B r
  have hN : 0<N := Finset.prod_pos (fun r _ => (hd r).1)
  have he (n r : ℕ) (hr : r∈S i) :
      N*E (p^n) i r + b r ≡ a r [MOD p^n] := by
    have hh := ((hd r).2 hr n).mul_left (N / D r)
    rw [mul_add,←mul_assoc,Nat.div_mul_cancel (show D r∣N from Finset.dvd_prod_of_mem D hr)] at hh
    exact hh
  let R := costRigid118 u v (N*(p-1)) *
    (max ((d i^N * mon118 (S i) a)^(p-1)) ((mon118 (S i) b)^(p-1)))^2
  have hl : p^(R+1)≤R := exponentBound118 hv hc hne hP h hs hp hpj hj hij hN (he R)
  have hg := (Nat.lt_two_pow_self (n:=R+1)).trans_le (Nat.pow_le_pow_left hp.two_le (R+1))
  omega

end Stage118
