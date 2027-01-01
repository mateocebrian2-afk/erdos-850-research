import InvBase89
import Close86

namespace Stage89
/- Adapted from Div85, Nodes85, Relation85 and Grid85 for a variable gcd. -/
open Real Stage85 Stage86
set_option maxHeartbeats 2300000

/-- Two distinct positive integers cannot have a positive logarithmic gap
    smaller than the reciprocal of the larger one. -/
private theorem integerGap85 {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : 0 < log A - log B) :
    exp (-log A) ≤ log A - log B := by
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hlt : B < A := by exact_mod_cast (log_lt_log_iff hb ha).mp (sub_pos.mp h)
  have hsep : (B:ℝ)+1 ≤ A := by exact_mod_cast (show B+1 ≤ A by omega)
  have he := add_one_le_exp (log B - log A)
  rw [exp_sub, exp_log hb, exp_log ha] at he
  rw [exp_neg, exp_log ha, ←one_div]
  apply (div_le_iff₀ ha).mpr
  linarith only [hsep, (le_div_iff₀ ha).mp he]

/-- A common divisor cannot move two distinct layers into one node.
    Only the separation of the layers is needed, not an absolute gcd bound. -/
theorem invSeparation89 {p d M E T : ℕ} (H : Narrow89 p d M E T) :
    Nat.gcd M (Nat.gcd E T) * (200*(1000*⌈log d⌉₊)^2) < M := by
  by_contra! hbad
  let g := Nat.gcd M (Nat.gcd E T)
  have hg := Nat.gcd_pos_of_pos_left (Nat.gcd E T) H.hm
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hgm : g ∣ M := Nat.gcd_dvd_left _ _
  have hge : g ∣ E := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hgt : g ∣ T := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m,hm⟩ := hgm
  obtain ⟨e,he⟩ := hge
  obtain ⟨t,ht⟩ := hgt
  let A := p^m
  let B := 2^e*3^t
  have hp := H.hp.pos
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have heq : (M:ℝ)*log p-E*log 2-T*log 3 = g*(log A-log B) := by
    unfold A B
    rw [hm,he,ht]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    ring
  have hpos := H.pos
  have hgap := H.gap
  rw [heq] at hpos hgap
  have hAB : 0<log A-log B := pos_of_mul_pos_right hpos (Nat.cast_nonneg _)

  have hm' : m ≤ 200*(1000*⌈log d⌉₊)^2 := Nat.le_of_mul_le_mul_left (hm.ge.trans hbad) hg
  have hr : (m:ℝ) ≤ 200*(1000*(⌈log d⌉₊:ℝ))^2 := by exact_mod_cast hm'
  have hl : 1 ≤ (⌈log d⌉₊:ℝ) := (show 1 ≤ log d by linarith only [H.lower]).trans (Nat.le_ceil _)
  have hu : -2000000000*(⌈log d⌉₊:ℝ)^6*log p ≤ -log A := by
    unfold A
    push_cast
    rw [log_pow,neg_mul (m:ℝ) (log p) |>.symm]
    apply mul_le_mul_of_nonneg_right _ (by linarith only [H.hpL])
    have h2 := pow_le_pow_right₀ hl (by decide : 2 ≤ 6)
    linarith only [hr,h2,sq_nonneg (⌈log d⌉₊:ℝ)]
  exact (not_lt_of_ge ((exp_le_exp.mpr hu).trans ((integerGap85 ha hb hAB).trans
    (le_mul_of_one_le_left hAB.le hg')))) hgap
/-- Eliminate one coefficient of an integral relation while retaining
    the exact three-way gcd, including when a coefficient is negative. -/
private theorem relationFactor85 {M E T : ℕ} {α β γ : ℤ}
    (hr : α*E + β*T = γ*M) :
    Nat.gcd M T ∣ Nat.gcd M (Nat.gcd E T)*α.natAbs := by
  let G := Nat.gcd M T
  have hm : (G:ℤ) ∣ M := by exact_mod_cast (Nat.gcd_dvd_left M T)
  have ht : (G:ℤ) ∣ T := by exact_mod_cast (Nat.gcd_dvd_right M T)
  have he : (G:ℤ) ∣ α*E := by
    rw [show α*(E:ℤ) = γ*M - β*T by rw [←hr,add_sub_cancel_right]]
    exact dvd_sub (dvd_mul_of_dvd_right hm γ) (dvd_mul_of_dvd_right ht β)
  have hd : G ∣ E*α.natAbs := by
    obtain ⟨k,hk⟩ := he
    have H := congrArg Int.natAbs hk
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at H
    exact ⟨k.natAbs, (Nat.mul_comm E α.natAbs).trans H⟩
  have hg := Nat.dvd_gcd (dvd_mul_right G α.natAbs) hd
  rw [Nat.gcd_mul_right] at hg
  rw [Nat.gcd_comm E T,←Nat.gcd_assoc]
  exact hg

/-- Select S = T when α is nonzero and S = E otherwise. The height of
    γ is immaterial. The surviving factor is bounded by the coefficient
    used in the reduction to two logarithms. -/
theorem invRelationGcd89 {p d M E T H : ℕ} (h : Narrow89 p d M E T)
    {α β γ : ℤ} (hr : α*E + β*T = γ*M)
    (hpos : 0 < max α.natAbs β.natAbs) (hb : max α.natAbs β.natAbs ≤ H) :
    Nat.gcd M (if α = 0 then E else T) ≤ Nat.gcd M (Nat.gcd E T)*H := by
  have hp := Nat.gcd_pos_of_pos_left (Nat.gcd E T) h.hm
  by_cases ha : α = 0
  · rw [if_pos ha]
    have hz : α.natAbs = 0 := by simp [ha]
    have hβ : 0 < β.natAbs := by omega
    have hh := relationFactor85 (M:=M) (E:=T) (T:=E) (α:=β) (β:=α) (γ:=γ)
      ((add_comm _ _).trans hr)
    rw [Nat.gcd_comm T E] at hh
    exact (Nat.le_of_dvd (Nat.mul_pos hp hβ) hh).trans (Nat.mul_le_mul_left _ (by omega))
  · rw [if_neg ha]
    have hα := Int.natAbs_pos.mpr ha
    exact (Nat.le_of_dvd (Nat.mul_pos hp hα) (relationFactor85 hr)).trans
      (Nat.mul_le_mul_left _ (by omega))
/-- The actual scale in the two-logarithm construction always fits.
    The inequality holds already with the elementary estimate exp 1 > 2. -/
theorem invRelationScale89 {p d M E T : ℕ} (h : Narrow89 p d M E T) :
    600*(1000*⌈log d⌉₊)^2 < M := by
  let x := (log d-45)/2
  have hd : 0<(d:ℝ) := by exact_mod_cast h.hd
  have hl := h.lower
  have hceil : (⌈log d⌉₊:ℝ) < log d+1 := Nat.ceil_lt_add_one (by linarith only [hl])
  have h1 := add_one_le_exp x
  have hbound : (⌈log d⌉₊:ℝ) ≤ 46*exp x := by
    unfold x at *
    linarith only [h1,hceil,hl]
  have h45 : (2:ℝ)^45 ≤ exp 45 := by
    have hu : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num) hu 45
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  have he : exp 45 * (exp x)^2 = d := by
    rw [←Real.exp_nat_mul,←exp_add,show 45+(↑(2:ℕ):ℝ)*x=log d by unfold x;push_cast;ring,
      exp_log hd]
  have hgap : (600:ℝ)*(1000*(⌈log d⌉₊:ℝ))^2 < M := by
    calc
      _ ≤ 600*(1000*(46*exp x))^2 := by gcongr
      _ = (600*(1000*46)^2)*(exp x)^2 := by ring
      _ < (0.99*exp 45)*(exp x)^2 := mul_lt_mul_of_pos_right
        (by linarith only [h45]) (by positivity)
      _ = 0.99*d := by rw [mul_assoc,he]
      _ ≤ _ := h.mlo
  exact_mod_cast hgap
private theorem deltaDvd85 {M S r r' v v' : ℕ}
    (h : M*r + S*v = M*r' + S*v') : M ∣ S*(v-v') := by
  have he : S*v ≡ S*v' [MOD M] :=
    (Nat.ModEq.self_mul_add (a:=r) (b:=S*v)).symm.trans
      (h ▸ (Nat.ModEq.self_mul_add (a:=r') (b:=S*v')))
  rw [Nat.mul_sub]
  rcases le_total (S*v') (S*v) with h'|h'
  · exact (Nat.modEq_iff_dvd' h').mp he.symm
  · rw [Nat.sub_eq_zero_of_le h']
    exact dvd_zero _

private theorem smallDelta85 {M S Δ W : ℕ} (hm : Nat.gcd M S * W < M)
    (hd : M ∣ S*Δ) (hs : Δ<W) : Δ=0 := by
  have hM : 0<M := by omega
  have h : M ∣ Nat.gcd M S * Δ := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right M Δ) hd
  by_contra hn
  have hl := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left S hM)
    (Nat.pos_of_ne_zero hn)) h
  exact hm.not_ge (hl.trans (Nat.mul_le_mul_left _ hs.le))

/-- The two projected coordinates recover the whole node. The bounds on
    r and s can be arbitrary. The layer index v ranges from 0 to V−1. -/
private theorem nodePair85 {M E T V r s v r' s' v' : ℕ}
    (hg : Nat.gcd M (Nat.gcd E T)*V < M)
    (hv : v<V) (hv' : v'<V)
    (h₁ : M*r+E*v = M*r'+E*v') (h₂ : M*s+T*v = M*s'+T*v') :
    r=r' ∧ s=s' ∧ v=v' := by
  have hg' := hg
  have hd {u w : ℕ} (he : M∣E*(u-w)) (ht : M∣T*(u-w)) (hu : u<V) : u≤w := by
    have hh := Nat.dvd_gcd he ht
    rw [Nat.gcd_mul_right] at hh
    exact Nat.sub_eq_zero_iff_le.mp (smallDelta85 hg' hh (by omega))
  have he := Nat.le_antisymm (hd (deltaDvd85 h₁) (deltaDvd85 h₂) hv)
    (hd (deltaDvd85 h₁.symm) (deltaDvd85 h₂.symm) hv')
  subst v'
  have hM : 0<M := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h₁),
    Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h₂),rfl⟩

/-- Ordinary rectangular grid, with arbitrary positive or zero side sizes. -/
private theorem nodes85 {R S V M E T : ℕ}
    (hg : Nat.gcd M (Nat.gcd E T)*V < M) :
    Function.Injective (fun x : Fin R × Fin S × Fin V =>
      (M*x.1.val+E*x.2.2.val, M*x.2.1.val+T*x.2.2.val)) := by
  rintro ⟨r,s,v⟩ ⟨r',s',v'⟩ h
  obtain ⟨hr,hs,hv⟩ := nodePair85 (r:=r.val) (s:=s.val) (r':=r'.val) (s':=s'.val)
    hg v.isLt v'.isLt (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Prod.ext (Fin.ext hr) (Prod.ext (Fin.ext hs) (Fin.ext hv))
private theorem recoverNat85 {p x y : ℕ} (hx : x<p) (hy : y<p)
    (h : (x:ZMod p) = (y:ZMod p)) : x=y :=
  ((ZMod.natCast_eq_natCast_iff x y p).mp h).eq_of_lt_of_lt hx hy

/-- A modulus larger than all coordinates preserves the full node grid. -/
private theorem nodesMod85 {R S V M E T p : ℕ}
    (hg : Nat.gcd M (Nat.gcd E T)*V < M)
    (h₁ : ∀ (r : Fin R) (v : Fin V), M*r.val+E*v.val < p)
    (h₂ : ∀ (s : Fin S) (v : Fin V), M*s.val+T*v.val < p) :
    Function.Injective (fun x : Fin R × Fin S × Fin V =>
      ((↑(M*x.1.val+E*x.2.2.val) : ZMod p), (↑(M*x.2.1.val+T*x.2.2.val) : ZMod p))) := by
  intro x y h
  exact nodes85 hg (Prod.ext
    (recoverNat85 (h₁ x.1 x.2.2) (h₁ y.1 y.2.2) (congrArg Prod.fst h))
    (recoverNat85 (h₂ x.2.1 x.2.2) (h₂ y.2.1 y.2.2) (congrArg Prod.snd h)))
/-- The initial two-coordinate grid at the actual depth V. -/
theorem invPlaneNodes89 {p d M E T I V : ℕ} (h : Narrow89 p d M E T)
    (hV : V=100000*⌈log d⌉₊^2)
    (hx : ∀ (r : Fin I) (v : Fin V), M*r.val+E*v.val<p)
    (hy : ∀ (s : Fin I) (v : Fin V), M*s.val+T*v.val<p) :
    Function.Injective (fun x : Fin I × Fin I × Fin V =>
      ((↑(M*x.1.val+E*x.2.2.val) : ZMod p), (↑(M*x.2.1.val+T*x.2.2.val) : ZMod p))) := by
  apply nodesMod85 _ hx hy
  rw [hV]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by
    rw [mul_pow]; omega)) (invSeparation89 h)

end Stage89
