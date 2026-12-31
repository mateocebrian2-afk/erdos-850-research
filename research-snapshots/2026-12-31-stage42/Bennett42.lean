import Mathlib.Tactic
namespace Erdos850.N42

/-- External corollary of Bennett (2004), Theorem 1.2:
    the equal-coefficient case is excluded elementarily as well.
    Explicit hypothesis, not a new axiom. -/
def Bennett23 : Prop :=
  ∀ (u r s X Y : ℕ), 5≤u → 1<X → 1<Y →
    2^s*X^u+1=3^r*Y^u → False

/-- All multiples of u in the exponent d are excluded, with no bound on
    c,t or p. Reduction uses only quotient and remainder identities. -/
theorem excludeMultiple (external : Bennett23)
    {u t d c p q : ℕ} (hu : 5≤u) (hd : 0<d) (hp : 1<p) (hq : 1<q)
    (hud : u∣d) (H : 2^c*p^d+1=3^t*q^u) : False := by
  obtain ⟨j,hj⟩ := hud
  have hj0 : 0<j := by
    by_contra! hz
    have hz' : j=0 := by omega
    rw [hz',Nat.mul_zero] at hj
    omega
  have HX : 1<2^(c/u)*p^j := by
    have h1 : 1≤(2:ℕ)^(c/u) := one_le_pow₀ (by decide)
    have h2 : p≤p^j := by
      calc
        p = p^1 := by simp
        _ ≤ _ := pow_le_pow_right₀ (by omega) hj0
    have h3 := Nat.mul_le_mul_right (p^j) h1
    simp only [Nat.one_mul] at h3
    omega
  have HY : 1<3^(t/u)*q := by
    have h1 : 1≤(3:ℕ)^(t/u) := one_le_pow₀ (by decide)
    have h2 := Nat.mul_le_mul_right q h1
    simp only [Nat.one_mul] at h2
    omega
  have E1 : 2^(c%u)*(2^(c/u)*p^j)^u = 2^c*p^d := by
    rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add,mul_comm (c/u) u,
      Nat.mod_add_div,mul_comm j u,←hj]
  have E2 : 3^(t%u)*(3^(t/u)*q)^u=3^t*q^u := by
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_add,mul_comm (t/u) u,Nat.mod_add_div]
  exact external u (t%u) (c%u) _ _ hu HX HY (by rwa [E1,E2])

end Erdos850.N42
#print axioms Erdos850.N42.excludeMultiple
