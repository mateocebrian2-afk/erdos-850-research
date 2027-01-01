import RankOdd99

/-! Synchronize the two endpoint relations by cancelling powers of two. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

private theorem scale {a b r s : ℕ} (h : oddPart99 a ^ r = oddPart99 b ^ s)
    (hl : b.factorization 2 * s ≤ a.factorization 2 * r) :
    a^r=2^(a.factorization 2 * r - b.factorization 2 * s)*b^s := by
  calc
    _ = 2^(a.factorization 2 * r)*oddPart99 a ^ r := by
      rw [pow_mul,←mul_pow,oddFactor99]
    _ = _ := by
      rw [h,show b^s=2^(b.factorization 2*s)*oddPart99 b ^ s by
        rw [pow_mul,←mul_pow,oddFactor99]]
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hl]

private theorem oriented {a b : ℕ} (hi : ∀ r s : ℕ, 0<r → 0<s → a^r≠b^s)
    (h : proportional99 a b) :
    ∃ r s r' s' k : ℕ, r≠r' ∧ 0<k ∧ a^r*b^s=2^k*(a^r'*b^s') := by
  obtain ⟨r,s,hr,hs,he⟩ := h
  rcases lt_trichotomy (a.factorization 2 * r) (b.factorization 2 * s) with hl|hl|hl
  · exact ⟨0,s,r,0,_,by omega,Nat.sub_pos_of_lt hl,by simpa using scale he.symm hl.le⟩
  · have hh := scale he hl.ge
    rw [hl,Nat.sub_self,pow_zero,one_mul] at hh
    exact (hi r s hr hs hh).elim
  exact ⟨r,0,0,s,_,by omega,Nat.sub_pos_of_lt hl,by simpa using scale he hl.le⟩

theorem proportionalRelation99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (h0 : proportional99 x y)
    (h2 : proportional99 (x+2) (y+2)) : relation99 x y := by
  obtain ⟨a,b,a',b',k,ha,_,hk⟩ := oriented
    (fun _ _ => rankTwo98 hx hxy hs (i:=0) (by decide)) h0
  obtain ⟨e,f,e',f',l,_,hl,he⟩ := oriented
    (fun _ _ => rankTwo98 hx hxy hs (i:=2) (by decide)) h2
  refine ⟨a*l,b*l,0,0,e'*k,f'*k,a'*l,b'*l,0,0,e*k,f*k,?_,
    fun h => ha (Nat.mul_right_cancel hl h.1)⟩
  simp only [Nat.add_zero] at hk
  have hh : (x^a*y^b)^l*((x+2)^e'*(y+2)^f')^k =
      (x^a'*y^b')^l*((x+2)^e*(y+2)^f)^k := by
    rw [hk,he,mul_pow,mul_pow (2^l),←pow_mul,←pow_mul,mul_comm k l]
    ring
  unfold sixProduct98
  simp only [pow_zero,mul_one,pow_mul]
  simp only [mul_pow] at hh
  simpa only [mul_assoc] using hh

theorem rankIff99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    relation99 x y ↔ proportional99 x y ∧ proportional99 (x+2) (y+2) :=
  ⟨relationProportional99 hx hxy hs,fun h => proportionalRelation99 hx hxy hs h.1 h.2⟩

theorem rankResidues99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : relation99 x y) :
    (x%4=0 ∧ y%4=2) ∨ (x%4=2 ∧ y%4=0) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,hn⟩ := hr
  have ho : ¬(x%2=1 ∨ x%4=y%4) := fun ho => hn (rankSix98 hx hxy hs ho h)
  have := hs 0 (by decide) 2 Nat.prime_two
  omega

end Stage99
