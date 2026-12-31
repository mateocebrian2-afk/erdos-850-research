import Envelope35
namespace Cubic850.N35
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def qNode {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (w0 ws z0 zs : ℚ) (k : ℕ) : ℚ :=
  qEnv s l (w0+(k:ℚ)*ws) (z0+(k:ℚ)*zs)

def rawNode {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (w0 ws z0 zs : ℚ) (k : ℕ) : ℤ :=
  rawEnv s l (num w0 ws k) (den w0 ws) (num z0 zs k) (den z0 zs)

def qTrap {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (w0 ws z0 zs h : ℚ) (n : ℕ) : ℚ :=
  let f := qNode s l w0 ws z0 zs
  h*((f 0+f n)/2+∑ k ∈ range (n-1), f (k+1))

/-- Uniform integer denominator for weights within a complete column.
Only the final accumulated integer is divided, plus a proved error. -/
def boundTrap {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (w0 ws z0 zs h : ℚ) (n : ℕ) : ℚ :=
  let f := rawNode s l w0 ws z0 zs
  let D := 100000*(S:ℚ)*(den w0 ws:ℚ)
  h*((((f 0+f n+2*(∑ k ∈ range (n-1),f (k+1))):ℤ):ℚ)/(2*D)+(n:ℚ)*err l)

theorem trap_bound {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (w0 ws z0 zs h : ℚ) (n : ℕ) (hn : 0<n) (hh : 0≤h)
    (h0 : |z0|≤1) (h1 : |z0+(n:ℚ)*zs|≤1) :
    qTrap s l w0 ws z0 zs h n ≤ boundTrap s l w0 ws z0 zs h n := by
  let f := qNode s l w0 ws z0 zs
  let g := rawNode s l w0 ws z0 zs
  let D := 100000*(S:ℚ)*(den w0 ws:ℚ)
  have HD : 0 < D := by
    exact mul_pos (mul_pos (by norm_num) Spos) (by exact_mod_cast den_pos w0 ws)
  have single (k : ℕ) (hk : k≤n) : f k ≤ (g k:ℚ)/D+err l := by
    have H := env_bound s l (num w0 ws k) (den w0 ws) (num z0 zs k) (den z0 zs)
      (den_pos w0 ws) (den_pos z0 zs) (by rw [affine_eq]; exact affine_abs hk h0 h1)
    rw [affine_eq,affine_eq] at H
    exact H
  have H0 := single 0 (Nat.zero_le _)
  have H1 := single n le_rfl
  have HF := sum_le_sum (s:=range (n-1)) (fun k hk =>
    single (k+1) (by have := mem_range.mp hk;omega))
  rw [sum_add_distrib,←sum_div,sum_const,card_range,nsmul_eq_mul] at HF
  have HN : ((n-1:ℕ):ℚ)+1 = n := by
    rw [Nat.cast_sub (by omega : 1≤n)]
    norm_num
  have H : (f 0+f n)/2+∑ k ∈ range (n-1),f (k+1) ≤
      (((g 0+g n+2*(∑ k ∈ range (n-1),g (k+1))):ℤ):ℚ)/(2*D)+(n:ℚ)*err l := by
    push_cast
    have he : (((g 0:ℚ)+(g n:ℚ)+2*(∑ k ∈ range (n-1),(g (k+1):ℚ)))/(2*D)) =
        ((g 0:ℚ)/D+(g n:ℚ)/D)/2+(∑ k ∈ range (n-1),(g (k+1):ℚ))/D := by ring
    rw [he]
    rw [←HN]
    linarith only [H0,H1,HF]
  exact mul_le_mul_of_nonneg_left H hh

end Cubic850.N35
#print axioms Cubic850.N35.trap_bound
