import Pell96
import Mathlib.Data.Nat.ModEq

/-! Divisibility and odd indices of the squared negative Pell unit.
Here c = 2w²+1 and g=c²−1. -/
namespace Stage107
open Stage96
set_option maxHeartbeats 1800000

def factor107 (c g j : ℕ) := cos96 c g j+(c+1)*sin96 c g j

theorem modPell107 {w c g : ℕ} (hc : c=2*w^2+1) (hg : c^2=g+1) (j : ℕ) :
    factor107 c g j ≡ 2*j+1 [MOD w^2] := by
  have h1 : c ≡ 1 [MOD w^2] := by
    rw [hc]
    simpa using (dvd_mul_left (w^2) 2).modEq_zero_nat.add_right 1
  have h2 : g ≡ 0 [MOD w^2] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [←hg]
    simpa using h1.pow 2
  have h : cos96 c g j ≡ 1 [MOD w^2] ∧ sin96 c g j ≡ j [MOD w^2] := by
    induction j with
    | zero => simp; exact ⟨Nat.ModEq.refl _, Nat.ModEq.refl _⟩
    | succ k ih =>
      rw [cosSucc96,sinSucc96]
      refine ⟨?_,?_⟩
      · simpa using (h1.mul ih.1).add (h2.mul_right (sin96 c g k))
      simpa [add_comm] using ih.1.add (h1.mul ih.2)
  simpa [factor107,add_comm] using h.1.add ((h1.add_right 1).mul h.2)

theorem oddPell107 {w c g : ℕ} (hc : c=2*w^2+1) (hg : c^2=g+1) (j : ℕ) :
    cos96 c g (2*j+1)=2*(w*factor107 c g j)^2+1 := by
  rw [two_mul,cosSucc96,(addition96 c g j j).1,(addition96 c g j j).2,factor107]
  have h := norm96 hg j
  subst c
  have he : g=4*w^2*(w^2+1) := by linarith only [hg]
  rw [he] at h ⊢
  linarith only [h]

theorem evenPell107 {c g : ℕ} (hg : c^2=g+1) (j : ℕ) :
    cos96 c g (2*j)+1=2*(cos96 c g j)^2 := by
  rw [two_mul,(addition96 c g j j).1]
  linarith only [norm96 hg j]

theorem dividesPell107 {c g m k L : ℕ} (hg : c^2=g+1) (hd : m∣k)
    (he : cos96 c g m=L+1) : cos96 c g k ≡ 1 [MOD L] := by
  have hc : cos96 c g m ≡ 1 [MOD L] := by rw [he]; simp
  have h0 : g*(sin96 c g m)^2 ≡ 0 [MOD L] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [←norm96 hg]
    simpa using hc.pow 2
  obtain ⟨n,rfl⟩ := hd
  suffices cos96 c g (m*n) ≡ 1 [MOD L] ∧
      g*sin96 c g (m*n)*sin96 c g m ≡ 0 [MOD L] from this.1
  induction n with
  | zero => simp; exact ⟨Nat.ModEq.refl _, Nat.ModEq.refl _⟩
  | succ n ih =>
    rw [Nat.mul_succ,(addition96 c g (m*n) m).1,(addition96 c g (m*n) m).2]
    constructor
    · simpa only [one_mul,add_zero] using (ih.1.mul hc).add ih.2
    rw [show g*(cos96 c g (m*n)*sin96 c g m+sin96 c g (m*n)*cos96 c g m)*sin96 c g m =
      cos96 c g (m*n)*(g*(sin96 c g m)^2)+(g*sin96 c g (m*n)*sin96 c g m)*cos96 c g m by ring]
    simpa using (h0.mul_left (cos96 c g (m*n))).add (ih.2.mul_right (cos96 c g m))

theorem growsPell107 {c g : ℕ} (hc : 1<c) {j : ℕ} (hj : 0<j) :
    2*j+1<factor107 c g j := by
  have h (k : ℕ) : 1≤cos96 c g k ∧ k≤sin96 c g k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [cosSucc96,sinSucc96]
      constructor <;> nlinarith [ih.1,ih.2]
  unfold factor107
  nlinarith [(h j).1,(h j).2]

end Stage107
