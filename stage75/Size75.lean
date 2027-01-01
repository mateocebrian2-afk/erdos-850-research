import PolyList72

namespace Stage75
open Stage72

/-- A bound for the evaluation of a polynomial in increasing order of degree. -/
theorem evalBound75 (p e k : ℕ) (x : ℤ) (L : List ℤ)
    (hp : 1 ≤ (p:ℤ)) (hx : |x| ≤ (p:ℤ)^e) (hlen : L.length ≤ k+1) :
    |eval72 L x| ≤ (p:ℤ)^(e*k) * (L.map (fun a => |a|)).sum := by
  induction k generalizing L with
  | zero =>
    cases L with
    | nil => simp [eval72]
    | cons a L =>
      have h : L = [] := by simpa using hlen
      simp [h,eval72]
  | succ k ih =>
    cases L with
    | nil => simp [eval72]
    | cons a L =>
      have hlen' : L.length ≤ k+1 := by simpa using hlen
      have h := ih L hlen'
      simp only [eval72,List.map_cons,List.sum_cons,mul_add]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hp)
      · rw [abs_mul]
        apply (mul_le_mul hx h (abs_nonneg _) (by positivity)).trans
        rw [←mul_assoc, ←pow_add, mul_one, Nat.add_comm e]

/-- At height p^e, a coefficient norm at most p² costs at most two
    extra powers of p. -/
theorem degreeSizeSum75 (p e k : ℕ) (x : ℤ) (L : List ℤ)
    (hp : 970000000000000 < p) (hx : |x| ≤ (p:ℤ)^e)
    (hcoeff : (L.map (fun a => |a|)).sum ≤ (p:ℤ)^2) (hlen : L.length ≤ k+1) :
    |eval72 L x| ≤ (p:ℤ)^(e*k+2) := by
  rw [pow_add]
  exact (evalBound75 p e k x L (by omega) hx hlen).trans
    (mul_le_mul_of_nonneg_left hcoeff (by positivity))

theorem coeffSum75 (L : List ℤ) (hcoeff : ∀ a ∈ L, |a| ≤ 10^25) :
    (L.map (fun a => |a|)).sum ≤ (L.length:ℤ)*10^25 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hcoeff a (by simp)
    have hL := ih (fun b hb => hcoeff b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    linarith only [ha,hL]

theorem degreeSize75 (p e : ℕ) (x : ℤ) (L : List ℤ) (k : ℕ)
    (hp : 970000000000000 < p) (hx : |x| ≤ (p:ℤ)^e)
    (hcoeff : ∀ a ∈ L, |a| ≤ 10^25) (hlen : L.length ≤ k+1) (hk : k≤1000) :
    |eval72 L x| ≤ (p:ℤ)^(e*k+2) := by
  apply degreeSizeSum75 p e k x L hp hx _ hlen
  calc
    _ ≤ (L.length:ℤ)*10^25 := coeffSum75 L hcoeff
    _ ≤ 1001 * 10^25 := mul_le_mul_of_nonneg_right (by omega) (by norm_num)
    _ ≤ (970000000000000:ℤ)^2 := by norm_num
    _ ≤ (p:ℤ)^2 := pow_le_pow_left₀ (by norm_num) (by omega) _

/-- If the squared root and the two polynomial degrees fit in the
    indicated exponents, the signed difference is smaller than p^k. -/
theorem size75 (p Z k f g w : ℕ) (A B : ℤ) (hp : 970000000000000 < p)
    (hZ : Z^2 < p^w) (ha : |A| ≤ (p:ℤ)^f) (hb : |B| ≤ (p:ℤ)^g)
    (hf : f+1≤k) (hg : 2*g+w+2≤2*k)
    (eps : ℤ) (he : eps=1 ∨ eps= -1) :
    |B*(Z:ℤ)-eps*A| < (p:ℤ)^k := by
  have hp1 : (1:ℤ) ≤ p := by omega
  have hp0 : (0:ℤ) < p := by omega
  have hZ' : (Z:ℤ)^2 < (p:ℤ)^w := by exact_mod_cast hZ
  have hb' : ((p:ℤ)^g * Z)^2 < ((p:ℤ)^(k-1))^2 := by
    rw [mul_pow,←pow_mul,←pow_mul]
    apply (mul_lt_mul_of_pos_left hZ' (pow_pos hp0 (g*2))).trans_le
    rw [←pow_add]
    exact pow_le_pow_right₀ hp1 (by omega)
  have hb'' : (p:ℤ)^g * Z < (p:ℤ)^(k-1) := by
    by_contra! h
    exact (not_le_of_gt hb') (pow_le_pow_left₀ (by positivity) h _)
  have h1 : |B*(Z:ℤ)| < (p:ℤ)^(k-1) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg Z)]
    exact (mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg Z)).trans_lt hb''
  have h2 : |eps*A| ≤ (p:ℤ)^(k-1) := by
    have H : |eps| = 1 := by rcases he with rfl|rfl <;> norm_num
    rw [abs_mul,H,one_mul]
    exact ha.trans (pow_le_pow_right₀ hp1 (by omega))
  apply (abs_sub _ _).trans_lt
  apply (add_lt_add_of_lt_of_le h1 h2).trans_le
  rw [←two_mul]
  calc
    _ ≤ (p:ℤ)*(p:ℤ)^(k-1) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]

#print axioms Stage75.evalBound75
#print axioms Stage75.degreeSize75
#print axioms Stage75.size75
end Stage75
