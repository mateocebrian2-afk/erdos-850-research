import Det21
import Newton82

namespace Stage82
open Cubic850 Cubic850.N21 Finset Matrix
variable {G N : ℕ}

def wt82 (c : ℕ) : N20.Idx G N → ℕ
 | .inl (.inl g) => g.val + g.val/3 + g.val/9
 | .inl (.inr g) => c + (g.val + g.val/3 + g.val/9)
 | .inr _ => 2*c

set_option maxHeartbeats 2400000 in
/-- Expansion modulo 3^(2c) creates two distinct copies of the Newton
    columns. The second gains c powers of three. Remainders cost 2c. -/
theorem weights82 {W K t u c : ℕ} {B : ℤ}
    (hcol : ∀ {T : ℤ}, T ≡ 1 [ZMOD 3] → ∀ k f g : ℕ,
      (3:ℤ)^(g+g/3+g/9) ∣ (3:ℤ)^(2*f) * col T g k f)
    (hb : ¬ (3:ℤ) ∣ B) (h3 : ¬ 3 ∣ u) (hu : Odd u)
    (h : B^u * (-2:ℤ)^t ≡ 1 [ZMOD (3:ℤ)^c])
    (e : Fin (W*K) ≃ Fin W × Fin K) (l m : Fin (W*K) → ℕ) :
    ∃ G : ℕ, ∃ f : Fin (W*K) → N20.Idx G (W*K), Function.Injective f ∧
      (3:ℤ)^(∑ j, wt82 c (f j)) ∣
        (3:ℤ)^(∑ i, 3*(e i).2.val) * (matB21 B t u e l m).det := by
  obtain ⟨T,r,hT,htu,hr⟩ := lift82 hb h3 hu h
  let k := fun i => (e i).1.val
  let d := fun i => (e i).2.val
  let n := fun j => t*l j+u*m j
  let G := (∑ j, n j)+1
  have hn (j) : n j < G := Nat.lt_succ_of_le (single_le_sum (f:=n)
    (fun _ _ => Nat.zero_le _) (mem_univ j))
  choose a ha using fun j => pad T (n j) (hn j)
  choose y hy using fun j i => entry82 htu hr (l j) (m j) (d i) (k i) (W-1)
    (by unfold k; omega)
  let b : N20.Idx G (W*K) → Fin (W*K) → ℤ
    | .inl (.inl g), i => (3:ℤ)^(2*d i)*col T g.val (k i) (d i)
    | .inl (.inr g), i => ((3:ℤ)^c * (k i:ℤ))*((3:ℤ)^(2*d i)*col T g.val (k i) (d i))
    | .inr j, i => (3:ℤ)^(2*d i) * ((3:ℤ)^(2*c)*y j i)
  let Q := fun j => B^(l j*(W-1))
  let p (j : Fin (W*K)) : N20.Idx G (W*K) → ℤ
    | .inl (.inl g) => Q j*a j g
    | .inl (.inr g) => -(l j:ℤ)*r*Q j*a j g
    | .inr j' => if j'=j then 1 else 0
  have hd (g : N20.Idx G (W*K)) (i) : (3:ℤ)^wt82 c g ∣ b g i := by
    rcases g with (g|g)|j
    · exact hcol hT _ _ _
    · rw [wt82,pow_add]
      exact mul_dvd_mul (dvd_mul_right _ _) (hcol hT _ _ _)
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  let M := matB21 B t u e l m
  let A := (of fun i j => (3:ℤ)^(3*d i)*M i j)ᵀ
  have he (j) : A j = ∑ g, p j g • b g := by
    funext i
    change (3:ℤ)^(3*d i) * (((n j).choose (d i):ℤ) * B^(l j*(W-1-k i)) *
      (-2:ℤ)^(m j*k i)) = _
    rw [show 3*d i = 2*d i + d i by omega,pow_add,mul_assoc,show (n j) = t*l j+u*m j from rfl,hy,←show (n j) = t*l j+u*m j from rfl,ha,mul_add]
    simp only [Fintype.sum_sum_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,p,b,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,Q]
    rw [mul_assoc (∑ _, _) _ _, mul_sub,mul_one]
    simp only [sum_mul,mul_sum]
    rw [←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro g _
    ring
  refine ⟨G,?_⟩
  have hp := N20.combination 3 (wt82 c) b hd p A he ⟨Sum.inr,Sum.inr_injective⟩
  unfold A at hp
  rw [det_transpose,det_mul_column,prod_pow_eq_pow_sum] at hp
  exact hp
end Stage82
#print axioms Stage82.weights82
