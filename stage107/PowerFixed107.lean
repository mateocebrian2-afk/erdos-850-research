import CompositeFixed107

/-! No product of two prime powers for T+1 can simultaneously support
the two distinct prime power multipliers at the endpoints. -/
namespace Stage107
set_option maxHeartbeats 1500000

theorem noTwoFixed107 {x t p r a b u v : ℕ} (hx : 6≤x) (ht : 0<t)
    (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    (hl : 2*p^u=2+t*(x+1)*(x+2)) (hj : 2*r^v=2+t*x*(x+1))
    (ha : 0<a) (hb : 0<b) (he : t+1=p^a*r^b) : False := by
  exact compositeFixed107 hx ht hp.one_lt hr.one_lt
    ((Nat.coprime_primes hp hr).mpr hne) hl hj ha hb he

private theorem factorTwoFixed107 {n p r : ℕ} (hn : 0<n)
    (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    (h : ∀ l : ℕ, l.Prime → l∣n → l=p ∨ l=r) :
    n=p^(n.factorization p)*r^(n.factorization r) := by
  apply Nat.factorization_inj hn.ne' (show _ ≠ 0 by have := hp.pos; have := hr.pos; positivity)
  have h1 := hp.pos
  have h2 := hr.pos
  rw [Nat.factorization_mul (by positivity) (by positivity),hp.factorization_pow,hr.factorization_pow]
  ext l
  by_cases hl : l=p
  · subst l
    simp [hne]
  by_cases hl' : l=r
  · subst l
    simp [hne.symm]
  have hz : n.factorization l=0 := by
    by_cases hq : l.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h' => (h l hq h').elim hl hl')
    exact Nat.factorization_eq_zero_of_non_prime _ hq
  simp [hz,hl,hl']

theorem thirdFixed107 {x t p r u v : ℕ} (hx : 6≤x) (ht : 0<t)
    (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    (hl : 2*p^u=2+t*(x+1)*(x+2)) (hj : 2*r^v=2+t*x*(x+1))
    (hpr : p*r∣t+1) : ∃ l : ℕ, l.Prime ∧ l∣t+1 ∧ l≠p ∧ l≠r := by
  have ha := hp.factorization_pos_of_dvd (by omega : t+1≠0) ((dvd_mul_right p r).trans hpr)
  have hb := hr.factorization_pos_of_dvd (by omega : t+1≠0) ((dvd_mul_left r p).trans hpr)
  by_contra hn
  apply noTwoFixed107 hx ht hp hr hne hl hj ha hb
  apply factorTwoFixed107 (by omega) hp hr hne
  intro l hq hd
  by_contra! h
  exact hn ⟨l,hq,hd,h.1,h.2⟩

end Stage107
