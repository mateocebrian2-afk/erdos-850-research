import PeriodicProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

abbrev primes118 := Fin 3 → Finset ℕ
abbrev exps118 := Fin 3 → ℕ → ℕ
abbrev values118 := Fin 3 → ℕ

def term118 (S : primes118) (a : values118) (e : exps118) (i : Fin 3) :=
  a i * ∏ p ∈ S i, p^(e i p)

def shift118 (r y : exps118) (L k : ℕ) (i : Fin 3) (p : ℕ) :=
  r i p + L*(k+y i p)

def eq118 (u M : ℕ) (T : values118) :=
  T 0 + T 2 ≡ 2*T 1 + 2*u [MOD M]

theorem factorShift118 {S : Finset ℕ} {n L k : ℕ} {r : ℕ → ℕ}
    (hn : 0<n) (hs : n.primeFactors=S) (hl : 0<L)
    (hk : ∀ p ∈ S, p^(L*(k+1))∣n)
    (hr : ∀ p ∈ S, r p<L) (he : ∀ p ∈ S, n.factorization p ≡ r p [MOD L]) :
    ∃ y : ℕ → ℕ, n=∏ p ∈ S, p^(r p+L*(k+y p)) := by
  have H (p : ℕ) : ∃ t : ℕ, p∈S → n.factorization p = r p+L*(k+t) := by
    by_cases h : p∈S
    · have hp := Nat.prime_of_mem_primeFactors (show p∈n.primeFactors by rwa [hs])
      have hh := (hp.pow_dvd_iff_le_factorization hn.ne').mp (hk p h)
      have hr' := hr p h
      rw [mul_add,mul_one] at hh
      obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' (show r p ≤ n.factorization p by omega)).mp
        (he p h).symm
      have hka : k≤a := by
        by_contra! hlt
        have := Nat.mul_lt_mul_of_pos_left hlt hl
        omega
      refine ⟨a-k,fun _ => ?_⟩
      rw [Nat.add_sub_of_le hka]
      omega
    exact ⟨0,fun h' => (h h').elim⟩
  choose y hy using H
  have hf := Nat.factorization_prod_pow_eq_self hn.ne'
  unfold Finsupp.prod at hf
  rw [Nat.support_factorization,hs] at hf
  refine ⟨y,hf.symm.trans (Finset.prod_congr rfl ?_)⟩
  intro p hp
  rw [hy p hp]

theorem shiftLocal118 {u v : ℕ} {S : primes118} {c d : values118}
    {X : ℕ → ℕ} {E : ℕ → exps118}
    (hP : 0<pool114 u v) (h : periodicData118 (u:=u) (v:=v) S c d X E)
    {L : ℕ} (hL : 0<L) (k M : ℕ) (hM : 0<M) :
    ∃ y : exps118, eq118 u M
      (term118 S (fun i => c i*d i) (shift118 (E L) y L k)) := by
  obtain ⟨z,n,_,_,hw⟩ := h.2.2 _ L (L*(k+1)) (Nat.mul_pos hP hM) (dvd_mul_right _ _) hL
  have H (i : Fin 3) := factorShift118 (k:=k) (r:=E L i) (hw i).1.2.1
    (hw i).1.2.2.1 hL (hw i).1.2.2.2.1 (fun p _ => (h.2.1 i p).1 _ hL) (hw i).2
  choose y hy using H
  have hr (i : Fin 3) :
      term118 S (fun j => c j*d j) (shift118 (E L) y L k) i ≡ poly112 z u v i.val [MOD M] := by
    unfold term118 shift118
    rw [←hy i]
    exact (hw i).1.2.2.2.2.2.1.of_dvd (dvd_mul_left _ _)
  have he : poly112 z u v (0:Fin 3).val+poly112 z u v (2:Fin 3).val =
      2*poly112 z u v (1:Fin 3).val+2*u := by norm_num [poly112];ring
  refine ⟨y,((hr 0).add (hr 2)).trans ?_⟩
  rw [he]
  exact (((hr 1).mul_left 2).add_right _).symm

end Stage118
