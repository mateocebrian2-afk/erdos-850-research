import Poly75
namespace Stage75
open Stage72

def scaledZero75 (m r : ℤ) : List ℤ → Bool
  | [] => true
  | a::l => decide (m ∣ r*a) && scaledZero75 m (r*16) l

theorem scaledDvd75 (m r x : ℤ) (l : List ℤ) (hx : 16∣x)
    (h : scaledZero75 m r l = true) : m ∣ r*eval72 l x := by
  induction l generalizing r with
  | nil => simp [eval72]
  | cons a l ih =>
    simp only [scaledZero75,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨z,hz⟩ := hx
    rw [eval72,mul_add,show r*(x*eval72 l x)=r*16*eval72 l x*z by rw [hz]; ring]
    exact dvd_add h.1 (dvd_mul_of_dvd_left (ih _ h.2) z)

def denomOK75 (v : ℕ) : List ℤ → Bool
  | [] => false
  | b::l => decide (0<b/2^v ∧ b/2^v<970000000000000 ∧
        b=2^v*(b/2^v) ∧ (2:ℤ)^(v+1)∣b-2^v) && scaledZero75 (2^(v+1)) 16 l

theorem denom75 (p v : ℕ) (B : List ℤ) (x : ℤ)
    (hp : 970000000000000<p) (hprime : p.Prime) (hx : 16∣x) (hpx : (p:ℤ)∣x)
    (h : denomOK75 v B=true) :
    (¬(p:ℤ)∣eval72 B x) ∧ ∃ w : ℤ, Odd w ∧ eval72 B x=2^v*w := by
  cases B with
  | nil => simp [denomOK75] at h
  | cons b l =>
    simp only [denomOK75,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [eval72]
    constructor
    · intro hd
      have hh := (dvd_add_left (dvd_mul_of_dvd_left hpx (eval72 l x))).mp hd
      rw [h.1.2.2.1] at hh
      have hpr := Nat.prime_iff_prime_int.mp hprime
      rcases hpr.dvd_mul.mp hh with h2|hb
      · have := Int.le_of_dvd (by decide : (0:ℤ)<2) (hpr.dvd_of_dvd_pow h2)
        omega
      · have := Int.le_of_dvd h.1.1 hb
        omega
    · have htail := scaledDvd75 _ _ _ l hx h.2
      have h' : (2:ℤ)^(v+1)∣x*eval72 l x := by
        obtain ⟨z,hz⟩ := hx
        rw [show x*eval72 l x=16*eval72 l x*z by rw [hz]; ring]
        exact dvd_mul_of_dvd_left htail _
      obtain ⟨z,hz⟩ := dvd_add h.1.2.2.2 h'
      refine ⟨2*z+1,⟨z,rfl⟩,?_⟩
      rw [pow_succ] at hz
      linear_combination hz

end Stage75
#print axioms Stage75.denom75
