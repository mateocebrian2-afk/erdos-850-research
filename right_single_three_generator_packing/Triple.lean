import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveTriplePacking

theorem triple_factorization {s t a b c : ℕ} (hs : s.Prime) (ht : t.Prime) :
    (2^a*s^b*t^c).factorization =
      Finsupp.single 2 a+Finsupp.single s b+Finsupp.single t c := by
  have h2 : (2:ℕ).Prime := by decide
  rw [Nat.factorization_mul
       (mul_ne_zero (pow_ne_zero _ h2.ne_zero) (pow_ne_zero _ hs.ne_zero))
       (pow_ne_zero _ ht.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ h2.ne_zero) (pow_ne_zero _ hs.ne_zero),
      h2.factorization_pow,hs.factorization_pow,ht.factorization_pow]

theorem triple_unique {s t a b c d e f : ℕ}
    (hs : s.Prime) (ht : t.Prime) (hs2 : s≠2) (ht2 : t≠2) (hst : s≠t)
    (h : 2^a*s^b*t^c=2^d*s^e*t^f) :
    a=d ∧ b=e ∧ c=f := by
  have hf := congrArg Nat.factorization h
  rw [triple_factorization hs ht,triple_factorization hs ht] at hf
  have h1 := congrArg (fun z : ℕ →₀ ℕ => z 2) hf
  have h2 := congrArg (fun z : ℕ →₀ ℕ => z s) hf
  have h3 := congrArg (fun z : ℕ →₀ ℕ => z t) hf
  refine ⟨?_,?_,?_⟩
  · simpa [Finsupp.single_apply,hs2,ht2,Ne.symm hs2,Ne.symm ht2] using h1
  · simpa [Finsupp.single_apply,hs2,ht2,hst,Ne.symm hs2,Ne.symm hst] using h2
  · simpa [Finsupp.single_apply,hs2,ht2,hst,Ne.symm ht2,Ne.symm hst] using h3

theorem small_divisor_zero {r z : ℤ} (hr : 0<r) (hd : r∣z)
    (hlt : |z|<r) : z=0 := by
  obtain ⟨a,rfl⟩ := hd
  by_cases ha : a=0
  · simp [ha]
  · have ha1 : 1≤|a| := by
      by_cases hp : 0≤a
      · rw [abs_of_nonneg hp]; omega
      · rw [abs_of_neg (by omega : a<0)]; omega
    rw [abs_mul,abs_of_pos hr] at hlt
    have hm := mul_le_mul_of_nonneg_left ha1 hr.le
    linarith

def monomial {A B C : ℕ} (s t : ℕ) (x : Fin A × Fin B × Fin C) : ℕ :=
  2^x.1.val*s^x.2.1.val*t^x.2.2.val

theorem triple_inject {G : Type*} [Fintype G]
    {s t M A B C : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hs2 : s≠2) (ht2 : t≠2) (hst : s≠t)
    (f : Fin A × Fin B × Fin C → G)
    (hsize : ∀ (x : Fin A × Fin B × Fin C),
      0<(monomial s t x : ℤ) ∧ (monomial s t x : ℤ)<M)
    (heq : ∀ x y, f x=f y →
      (M:ℤ)∣(monomial s t x : ℤ)-(monomial s t y : ℤ)) :
    A*(B*C)≤Fintype.card G := by
  have hf : Function.Injective f := by
    intro x y h
    have hx := hsize x
    have hy := hsize y
    have hM : 0<(M:ℤ) := by omega
    have hlt : |(monomial s t x:ℤ)-(monomial s t y:ℤ)|<M :=
      abs_lt.mpr ⟨by omega,by omega⟩
    have hd := small_divisor_zero hM (heq x y h) hlt
    have hn : monomial s t x=monomial s t y := by exact_mod_cast sub_eq_zero.mp hd
    obtain ⟨h1,h2,h3⟩ := triple_unique hs ht hs2 ht2 hst
      (by simpa [monomial] using hn)
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  simpa using Fintype.card_le_of_injective f hf

-- Cancellation of the entire central order N from the lcm upper bound.
theorem cancel_central_order {L o N J v k : ℕ}
    (hL : L∣N*J) (ho : o∣v) (hN : N∣k*v) :
    Nat.lcm L o ∣ k*v*J := by
  apply Nat.lcm_dvd
  · exact dvd_trans hL (Nat.mul_dvd_mul_right hN J)
  · exact dvd_trans ho (dvd_trans (dvd_mul_left v k) (dvd_mul_right (k*v) J))

theorem power_dvd_transfer (b n : ℕ) (h : n≤b) :
    3^n ∣ 3^b := by
  refine ⟨3^(b-n),?_⟩
  rw [←pow_add]
  congr 1
  omega

theorem triple_weight {W U S T A B C K : ℝ}
    (hW : 0<W) (hU : 0<U) (hS : 0<S) (hT : 0<T)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hx : W<3*U*A) (hy : W<3*S*B) (hz : W<3*T*C)
    (hcard : A*(B*C)≤K) :
    W^3<27*K*U*S*T := by
  have h1 := mul_lt_mul_of_pos_right hx (show 0<W^2 by positivity)
  have h2 := mul_lt_mul_of_pos_left hy (show 0<3*U*A*W by positivity)
  have h3 := mul_lt_mul_of_pos_left hz (show 0<9*U*S*A*B by positivity)
  have h4 := mul_le_mul_of_nonneg_left hcard (show 0≤27*U*S*T by positivity)
  nlinarith

theorem cubic_C_bound {m Lc S T K k v J g E R h : ℝ}
    (hc : 0<Lc) (hs : 0<S) (ht : 0<T) (hk : 0<k)
    (hv0 : 0<v) (hJ : 0<J) (hg : 0<g) (hh : 0<h)
    (hpack : (m*Lc)^3<27*K*S*T)
    (hK : K≤k*v*J)
    (hST : S*T≤g*E)
    (hE : E<20000000000000*R*h)
    (hR : R<400000000000*Lc*h)
    (hv : v<1000000000000*Lc*h) :
    m^3*Lc<216*(10:ℝ)^36*k*g*J*h^3 := by
  have h1 := mul_le_mul_of_nonneg_right hK (show 0≤27*S*T by positivity)
  have h2 := mul_le_mul_of_nonneg_left hST (show 0≤27*k*v*J by positivity)
  have h3 := mul_lt_mul_of_pos_left hE (show 0<27*k*v*J*g by positivity)
  have h4 := mul_lt_mul_of_pos_left hR
    (show 0<540000000000000*k*v*J*g*h by positivity)
  have h5 := mul_lt_mul_of_pos_left hv
    (show 0<216*(10:ℝ)^24*k*J*g*Lc*h^2 by positivity)
  have hp : Lc^2*(m^3*Lc)<Lc^2*(216*(10:ℝ)^36*k*g*J*h^3) := by
    norm_num
    nlinarith
  exact (mul_lt_mul_left (show 0<Lc^2 by positivity)).mp hp

theorem general_mu_C_bound {m Lc g J mu h : ℝ}
    (hg : 0<g) (hJ : 0<J) (hmu : 0<mu) (hh : 0<h)
    (hG : g<9000000000000*mu*h)
    (hD : J<108000000000000*mu*h)
    (hC : m^3*Lc<648*(10:ℝ)^36*g*J*h^3) :
    m^3*Lc<7*(10:ℝ)^65*mu^2*h^5 := by
  have h1 := mul_lt_mul_of_pos_left hG
    (show 0<648*(10:ℝ)^36*J*h^3 by positivity)
  have h2 := mul_lt_mul_of_pos_left hD
    (show 0<648*(10:ℝ)^36*9000000000000*mu*h^4 by positivity)
  have hp : 0<mu^2*h^5 := by positivity
  norm_num
  nlinarith

theorem unequal_mu_C_bound {m Lc g J h : ℝ}
    (hg : 0<g) (hJ : 0<J) (hh : 0<h)
    (hG : g<3000000000000*h)
    (hD : J<108000000000000*h)
    (hC : m^3*Lc<216*(10:ℝ)^36*g*J*h^3) :
    m^3*Lc<8*(10:ℝ)^64*h^5 := by
  have h1 := mul_lt_mul_of_pos_left hG
    (show 0<216*(10:ℝ)^36*J*h^3 by positivity)
  have h2 := mul_lt_mul_of_pos_left hD
    (show 0<216*(10:ℝ)^36*3000000000000*h^4 by positivity)
  have hp : 0<h^5 := by positivity
  norm_num
  nlinarith

theorem H_mu {H C mu h m : ℝ}
    (hm : 1≤m) (hc : 0<C) (hmu : 0<mu) (hh : 0<h)
    (hC : m^3*C<7*(10:ℝ)^65*mu^2*h^5)
    (hH : H<1200000000000000000000000*mu*C*h^2) :
    H<(10:ℝ)^90*mu^3*h^7 := by
  have hm3 : 1≤m^3 := by
    have hp : m^3≥1^3 := by gcongr
    norm_num at hp
    exact hp
  have h1 : C<7*(10:ℝ)^65*mu^2*h^5 := by
    have h0 := mul_le_mul_of_nonneg_right hm3 hc.le
    linarith
  have h2 := mul_lt_mul_of_pos_left h1
    (show 0<1200000000000000000000000*mu*h^2 by positivity)
  have hp : 0<mu^3*h^7 := by positivity
  norm_num
  nlinarith

theorem H_unequal {H C h m : ℝ}
    (hm : 1≤m) (hc : 0<C) (hh : 0<h)
    (hC : m^3*C<8*(10:ℝ)^64*h^5)
    (hH : H<1200000000000000000000000*C*h^2) :
    H<(10:ℝ)^89*h^7 := by
  have hm3 : 1≤m^3 := by
    have hp : m^3≥1^3 := by gcongr
    norm_num at hp
    exact hp
  have h1 : C<8*(10:ℝ)^64*h^5 := by
    have h0 := mul_le_mul_of_nonneg_right hm3 hc.le
    linarith
  have h2 := mul_lt_mul_of_pos_left h1
    (show 0<1200000000000000000000000*h^2 by positivity)
  have hp : 0<h^7 := by positivity
  norm_num
  nlinarith

theorem a1_v_ratio {m Lc g J v h : ℝ}
    (hg : 0<g) (hh : 0<h) (hm : 0<m)
    (hJ : J<19000000000000*h)
    (hC : m^3*Lc<648*(10:ℝ)^36*g*J*h^3)
    (hv : v<1000000000000*Lc*h) :
    m^3*v<13*(10:ℝ)^63*g*h^5 := by
  have h1 := mul_lt_mul_of_pos_left hJ
    (show 0<648*(10:ℝ)^36*g*h^3 by positivity)
  have h2 := mul_lt_mul_of_pos_left hv (show 0<m^3 by positivity)
  have hC' : m^3*Lc<648*(10:ℝ)^36*g*h^3*(19000000000000*h) := by nlinarith
  have h3 := mul_lt_mul_of_pos_right hC'
    (show 0<1000000000000*h by positivity)
  have hp : 0<g*h^5 := by positivity
  norm_num
  nlinarith

theorem a1_N_ratio {m v g N h : ℝ} (hm : 0<m) (hg : 0<g)
    (hh : 0<h) (hN : g*N≤3*v)
    (hv : m^3*v<13*(10:ℝ)^63*g*h^5) :
    m^3*N<39*(10:ℝ)^63*h^5 := by
  have h1 := mul_le_mul_of_nonneg_left hN (show 0≤m^3 by positivity)
  have h2 := mul_lt_mul_of_pos_left hv (show 0<(3:ℝ) by norm_num)
  have hp : g*(m^3*N)<g*(39*(10:ℝ)^63*h^5) := by nlinarith
  exact (mul_lt_mul_left hg).mp hp

theorem a1_exponent_bound {N J rho h x : ℝ}
    (hN0 : 0<N) (hJ0 : 0<J) (hrho0 : 0<rho) (hh : 0<h)
    (hN : N<39*(10:ℝ)^63*h^5)
    (hJ : J<19000000000000*h) (hrho : rho<1100000000000*h)
    (hx : x≤rho*N+N*J) :
    x<(10:ℝ)^78*h^6 := by
  have h1 := mul_lt_mul_of_pos_right hN hrho0
  have h2 := mul_lt_mul_of_pos_left hrho (show 0<39*(10:ℝ)^63*h^5 by positivity)
  have h3 := mul_lt_mul_of_pos_right hN hJ0
  have h4 := mul_lt_mul_of_pos_left hJ (show 0<39*(10:ℝ)^63*h^5 by positivity)
  have hp : 0<h^6 := by positivity
  norm_num
  nlinarith

theorem positive_height_cutoff {H F S y h B D ell : ℝ}
    (hF : 0<F) (hS : 0<S) (hy : 0<y) (hh : 0<h)
    (hB : 0<B) (heq : H=D*F^3*S^7*y^7)
    (hH : H<B*F^3*h^7) (hlog : h≤ell*S*y) (hc : B*ell^7<D) : False := by
  have hp : h^7≤(ell*S*y)^7 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp (show 0≤B*F^3 by positivity)
  have hpos : 0<F^3*S^7*y^7 := by positivity
  have hstrict := mul_lt_mul_of_pos_right hc hpos
  have hk : H<H := calc
    H < B*F^3*h^7 := hH
    _ ≤ B*F^3*(ell*S*y)^7 := hm
    _ = (B*ell^7)*(F^3*S^7*y^7) := by ring
    _ < D*(F^3*S^7*y^7) := hstrict
    _ = H := by rw [heq]; ring
  exact (lt_irrefl H) hk

theorem cutoff_general_constant : (10:ℕ)^90*262^7<10^108 := by norm_num
theorem cutoff_unequal_constant : (10:ℕ)^89*257^7<10^106 := by norm_num
theorem e_bound_constant : 8*(10:ℕ)^76*257^6<3^192 := by norm_num

theorem odd_exponent_bound {e v : ℕ} (he : 1≤e) (eo : e%2=1)
    (h : 3^(e-1)≤v) (hv : v<3^192) : e≤191 := by
  have he2 : e≤192 := by
    by_contra hn
    have hc : 192≤e-1 := by omega
    have hp : 3^192≤3^(e-1) := by gcongr <;> norm_num
    omega
  omega

#print axioms triple_factorization
#print axioms triple_unique
#print axioms small_divisor_zero
#print axioms triple_inject
#print axioms cancel_central_order
#print axioms power_dvd_transfer
#print axioms triple_weight
#print axioms cubic_C_bound
#print axioms general_mu_C_bound
#print axioms unequal_mu_C_bound
#print axioms H_mu
#print axioms H_unequal
#print axioms a1_v_ratio
#print axioms a1_N_ratio
#print axioms a1_exponent_bound
#print axioms positive_height_cutoff
#print axioms cutoff_general_constant
#print axioms cutoff_unequal_constant
#print axioms e_bound_constant
#print axioms odd_exponent_bound
end ExternalFiveTriplePacking
