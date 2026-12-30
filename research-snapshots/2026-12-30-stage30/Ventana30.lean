import Cota30
namespace Cubic850.N30
open Finset Matrix N20 N13V
variable {G N : ℕ}

private theorem padClip (T : ℤ) (n : ℕ) (hn : n < G) :
    ∃ a : Fin G → ℤ, ∀ k f, v T n k f = ∑ g, a g * col T g.val k f := by
  obtain ⟨a,ha⟩ := expansion T n
  let d := fun g => if g < n+1 then a g else 0
  refine ⟨fun g => d g.val,?_⟩
  intro k f
  rw [ha,Fin.sum_univ_eq_sum_range (fun g => d g * col T g k f)]
  calc
    _ = ∑ g ∈ range (n+1), d g * col T g k f := by
      exact sum_congr rfl fun i hi => by simp [d,mem_range.mp hi]
    _ = _ := sum_subset (range_mono hn) fun i _ hi => by simp [d,mt mem_range.mpr hi]

/-- The window clips an integer order to the interval [a,b]. -/
def clip (a b x : ℕ) := min (x-a) (b-a)

theorem clip_le (a b x : ℕ) : clip a b x ≤ x := by unfold clip;omega
theorem clip_bound (a b x : ℕ) : clip a b x ≤ b-a := by unfold clip;omega

/-- Two independent Newton divisibilities give the clipped row/column
potential, strictly stronger than applying either potential globally. -/
theorem colClip (T : ℤ) (hT : T ≡ 1 [ZMOD 4]) (k f g L a b : ℕ) :
    (2:ℤ)^(L+costB g+clip a b (g/4)) ∣
      (2:ℤ)^(L-(f-clip a b f))*col T g k f := by
  have h1 := colScaleB T hT k f g f
  simp at h1
  have h2 := col_dvd T hT k f g
  change (2:ℤ)^(costB g+g/4) ∣ col T g k f at h2
  have hm : (2:ℤ)^(costB g+max f (g/4)) ∣ col T g k f := by
    rcases le_total f (g/4) with h|h
    · rw [max_eq_right h];exact h2
    · rw [max_eq_left h];simpa [Nat.add_comm] using h1
  apply dvd_trans (pow_dvd_pow (2:ℤ) (show L+costB g+clip a b (g/4) ≤
    (L-(f-clip a b f))+(costB g+max f (g/4)) by
      unfold clip;omega))
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) hm

def wtClip (c L a b : ℕ) : Idx G N → ℕ
 | .inl (.inl g) => L + costB g + clip a b (g.val/4)
 | .inl (.inr g) => c + (L + costB g + clip a b (g.val/4))
 | .inr _ => 2*c

set_option maxHeartbeats 900000 in
theorem weightsClip {N W t u c : ℕ} {S : Fin W → ℕ} {B : ℤ} (hb : Odd B) (hu : Odd u)
    (h : B^u * (-3:ℤ)^t ≡ 1 [ZMOD (2:ℤ)^c])
    (e : N27.Ix (N:=N) (S:=S)) (l m : Fin N → ℕ) (L a₀ b₀ : ℕ) :
    ∃ G : ℕ, ∃ f : Fin N → Idx G N, Function.Injective f ∧
      (2:ℤ)^(∑ j, wtClip c L a₀ b₀ (f j)) ∣
        (2:ℤ)^(∑ i, ((L-((e i).2.val-clip a₀ b₀ (e i).2.val))+4*(e i).2.val)) * (N27.mat B t u e l m).det := by
  obtain ⟨T,r,hT,htu,hr⟩ := lift hb hu h
  let k := fun i => (e i).1.val
  let d := fun i => (e i).2.val
  let n := fun j => t*l j+u*m j
  let G := (∑ j, n j)+1
  have hn (j) : n j < G := Nat.lt_succ_of_le (single_le_sum (f:=n)
    (fun _ _ => Nat.zero_le _) (mem_univ j))
  choose a ha using fun j => padClip T (n j) (hn j)
  choose y hy using fun j i => entry htu hr (l j) (m j) (d i) (k i) (W-1)
    (by unfold k; have := (e i).1.isLt; omega)
  let u0 := fun i => (2:ℤ)^(L-(d i-clip a₀ b₀ (d i)))
  let b : Idx G N → Fin N → ℤ
    | .inl (.inl g), i => u0 i * col T g.val (k i) (d i)
    | .inl (.inr g), i => (2:ℤ)^c * (k i:ℤ) * (u0 i * col T g.val (k i) (d i))
    | .inr j, i => (2:ℤ)^(2*c)*(u0 i*y j i)
  let Q := fun j => B^(l j*(W-1))
  let p (j : Fin N) : Idx G N → ℤ
    | .inl (.inl g) => Q j*a j g
    | .inl (.inr g) => -(l j:ℤ)*r*Q j*a j g
    | .inr j' => if j'=j then 1 else 0
  have hd (g : Idx G N) (i) : (2:ℤ)^wtClip c L a₀ b₀ g ∣ b g i := by
    rcases g with (g|g)|j
    · exact colClip T hT _ _ _ _ _ _
    · rw [wtClip,pow_add]
      exact mul_dvd_mul (dvd_mul_right _ _) (colClip T hT _ _ _ _ _ _)
    · exact dvd_mul_right _ _
  let M := N27.mat B t u e l m
  let A := (of fun i j => (2:ℤ)^((L-(d i-clip a₀ b₀ (d i)))+4*d i)*M i j)ᵀ
  have he (j) : A j = ∑ g, p j g • b g := by
    funext i
    simp only [A,transpose_apply,of_apply,M,N27.mat,E24.interp]
    rw [←mul_assoc ((n j).choose (d i):ℤ)]
    change (2:ℤ)^((L-(d i-clip a₀ b₀ (d i)))+4*d i) * (((n j).choose (d i):ℤ) * B^(l j*(W-1-k i)) *
      (-3:ℤ)^(m j*k i)) = _
    rw [pow_add,pow_mul,show (2:ℤ)^4=16 by norm_num,mul_assoc,show (n j) = t*l j+u*m j from rfl,hy,←show (n j) = t*l j+u*m j from rfl,ha]
    simp only [Fintype.sum_sum_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,p,b,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,Q]
    rw [mul_assoc, mul_sub,mul_one]
    unfold u0
    simp only [sum_mul]
    rw [mul_add,mul_sum,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro g _
    ring
    ring
  refine ⟨G,?_⟩
  have hp := combination 2 (wtClip c L a₀ b₀) b hd p A he ⟨Sum.inr,Sum.inr_injective⟩
  unfold A at hp
  rw [det_transpose,det_mul_column,prod_pow_eq_pow_sum] at hp
  exact hp
end Cubic850.N30
#print axioms Cubic850.N30.weightsClip
