import Erdos850Sieve
import Erdos850Formal.Residues

/-!
# Facts about the sieve program that do not involve a match

Correctness of modular exponentiation, trial division and the enumerations, and the completeness
of the indexed join.
-/

namespace Erdos850.Sieve

open Erdos850

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    unfold powMod
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, dite_false]
      rw [ih (e / 2) (by omega)]
      have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      split_ifs with h2
      · rw [hsq]; congr 2; omega
      · rw [hsq, ← Nat.mul_mod, ← pow_succ]; congr 2; omega

theorem ppm_map (bs : List ℕ) (f : ℕ → ℕ) (m : ℕ) : ppm bs (bs.map f) m = lprod bs f % m := by
  induction bs with
  | nil => simp [ppm, lprod_nil]
  | cons p bs ih =>
    simp only [List.map_cons, ppm, powMod_eq, ih, lprod_cons]
    rw [← Nat.mul_mod]

/-- Residues modulo `q` from `ZMod q`. -/
theorem mod_eq_of_cast_eq {a b q : ℕ} (h : (a : ZMod q) = b) : a % q = b % q :=
  (ZMod.natCast_eq_natCast_iff' a b q).1 h

theorem ppm_lt (bs ds : List ℕ) {p : ℕ} (hp : 0 < p) : ppm bs ds p < p := by
  cases bs <;> cases ds <;> simp only [ppm] <;> exact Nat.mod_lt _ hp

theorem trialDiv_spec (n : ℕ) : ∀ fuel d, trialDiv n d fuel = true →
    ∀ e, d ≤ e → e < d + fuel → e * e ≤ n → ¬ e ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d _ e h1 h2; omega
  | succ fuel ih =>
    intro d h e hde hlt hsq hdvd
    simp only [trialDiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨hmod, hrest⟩
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt'
      · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hrest e (by omega) (by omega) hsq hdvd

theorem isPrimeB_sound {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hsq : m * m ≤ n := Nat.le_sqrt.1 hms
  have hmn : m ≤ n := le_trans (Nat.le_mul_self m) hsq
  exact trialDiv_spec n n 2 ht m hm (by omega) hsq hdvd

/-! ### The discrete-logarithm tables -/

theorem tabsOf_spec (n : ℕ) {p : ℕ} {t : LogTab} (h : (tabsOf n)[p]? = some (some t)) :
    tabOK p t = true ∧ isPrimeB p = true := by
  unfold tabsOf at h
  rw [Array.getElem?_map, Array.getElem?_range] at h
  split_ifs at h with hp
  · simp only [Option.map_some, Option.some.injEq] at h
    simp only [mkTabChecked, Bool.and_eq_true, decide_eq_true_eq] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨h2, h1.2⟩
  · simp at h

theorem tabs_spec {p : ℕ} {t : LogTab} (h : tabs[p]? = some (some t)) :
    tabOK p t = true ∧ isPrimeB p = true := tabsOf_spec 5000 h

theorem tabOK_spec {p : ℕ} {t : LogTab} (h : tabOK p t = true) :
    t.g % p ≠ 0 ∧ (∀ k < p - 1, t.pw[k]! = powMod t.g k p) ∧
      ∀ a, 0 < a → a < p → t.lg[a]! < p - 1 ∧ t.pw[t.lg[a]!]! = a := by
  simp only [tabOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, hg⟩, hpw⟩, hlg⟩ := h
  refine ⟨hg, hpw, fun a ha hap => ?_⟩
  rcases hlg a hap with h0 | h1
  · omega
  · exact h1

theorem ppm_cast_log {p : ℕ} (hp : p.Prime) (t : LogTab)
    (hpw : ∀ k < p - 1, t.pw[k]! = powMod t.g k p)
    (hlg : ∀ a, 0 < a → a < p → t.lg[a]! < p - 1 ∧ t.pw[t.lg[a]!]! = a) :
    ∀ (bs ds : List ℕ), bs.all (· % p != 0) = true →
      ((ppm bs ds p : ℕ) : ZMod p) = (t.g : ZMod p) ^ logSum t p bs ds := by
  intro bs
  induction bs with
  | nil => intro ds _; cases ds <;> simp [ppm, logSum, ZMod.natCast_mod]
  | cons b bs ih =>
    intro ds hall
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hall
    cases ds with
    | nil => simp [ppm, logSum, ZMod.natCast_mod]
    | cons d ds =>
      simp only [ppm, logSum]
      rw [ZMod.natCast_mod, Nat.cast_mul, powMod_eq, ZMod.natCast_mod, Nat.cast_pow, ih ds hall.2]
      have hb0 : 0 < b % p := Nat.pos_of_ne_zero hall.1
      have hbp : b % p < p := Nat.mod_lt _ hp.pos
      obtain ⟨hl, hpl⟩ := hlg (b % p) hb0 hbp
      have hb : (b : ZMod p) = (t.g : ZMod p) ^ t.lg[b % p]! := by
        rw [← ZMod.natCast_mod b p]
        conv_lhs => rw [← hpl]
        rw [hpw _ hl, powMod_eq, ZMod.natCast_mod, Nat.cast_pow]
      rw [hb, ← pow_mul, ← pow_add, mul_comm (t.lg[b % p]!) d]

/-- Checked tables give the same residues as direct evaluation. -/
theorem ppmLWith_eq (T : Array (Option LogTab))
    (hT : ∀ p t, T[p]? = some (some t) → tabOK p t = true ∧ isPrimeB p = true)
    (bs ds : List ℕ) (p : ℕ) : ppmLWith T bs ds p = ppm bs ds p := by
  unfold ppmLWith
  split
  · rename_i t ht
    split_ifs with hall
    · obtain ⟨hok, hpr⟩ := hT p t ht
      have hp := isPrimeB_sound hpr
      have := Fact.mk hp
      obtain ⟨hg, hpw, hlg⟩ := tabOK_spec hok
      have hk : logSum t p bs ds % (p - 1) < p - 1 := Nat.mod_lt _ (by have := hp.two_le; omega)
      rw [hpw _ hk, powMod_eq]
      have hg0 : (t.g : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; exact hg (Nat.mod_eq_zero_of_dvd hd)
      have hcast : ((t.g ^ (logSum t p bs ds % (p - 1)) % p : ℕ) : ZMod p) =
          ((ppm bs ds p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, ppm_cast_log hp t hpw hlg bs ds hall]
        conv_rhs => rw [← Nat.mod_add_div (logSum t p bs ds) (p - 1)]
        rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hg0, one_pow, mul_one]
      have := mod_eq_of_cast_eq hcast
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos), Nat.mod_eq_of_lt (ppm_lt bs ds hp.pos)] at this
    · rfl
  · rfl

/-- The program's tables give the same residues as direct evaluation. -/
theorem ppmL_eq (bs ds : List ℕ) (p : ℕ) : ppmL bs ds p = ppm bs ds p :=
  ppmLWith_eq tabs (fun _ _ h => tabs_spec h) bs ds p

theorem mem_lifts (step q : ℕ) (bs : List ℕ) (f g : ℕ → ℕ)
    (h : ∀ p ∈ bs, ∃ k < q, g p = f p + step * k) : bs.map g ∈ lifts step q (bs.map f) := by
  induction bs with
  | nil => simp [lifts]
  | cons p bs ih =>
    obtain ⟨k, hk, hg⟩ := h p (by simp)
    have ih := ih fun r hr => h r (by simp [hr])
    simp only [List.map_cons, lifts, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k, hk, _, ih, by rw [hg]⟩

theorem mem_codes (S : List ℕ) (c : ℕ → ℕ) (h : ∀ p ∈ S, c p < if p = 2 then 4 else 3) :
    S.map c ∈ codes S := by
  induction S with
  | nil => simp [codes]
  | cons p S ih =>
    have ih := ih fun r hr => h r (by simp [hr])
    simp only [List.map_cons, codes, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨c p, h p (by simp), _, ih, rfl⟩

theorem tri_self {α : Type} (f : Fin 3 → α) : tri (f 0) (f 1) (f 2) = f := by
  funext j; fin_cases j <;> rfl

theorem placementOf_b (S cs : List ℕ) (j : Fin 3) :
    (placementOf S cs).b j = ((S.zip cs).filter fun (_, t) => onOffset t j).map Prod.fst := by
  unfold placementOf; fin_cases j <;> rfl

theorem placementOf_map (S : List ℕ) (c : ℕ → ℕ) (j : Fin 3) :
    (placementOf S (S.map c)).b j = S.filter fun p => onOffset (c p) j := by
  rw [placementOf_b]
  induction S with
  | nil => simp
  | cons p S ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    split_ifs <;> simp [ih]

theorem zip_map_map {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem zip_self_map {α β : Type*} (l : List α) (g : α → β) :
    l.zip (l.map g) = l.map fun a => (a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- A key strictly below the array size survives `modify` at any index. -/
theorem mem_getD_modify {α : Type*} (A : Array (List α)) (i k : ℕ) (c b : α)
    (hb : b ∈ A.getD k [] ∨ (b = c ∧ i = k)) (hk : k < A.size) :
    b ∈ (A.modify i (c :: ·)).getD k [] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify] at hb ⊢
  rw [Array.getElem?_eq_getElem hk] at hb ⊢
  simp only [Option.getD_some, Option.map_some] at hb ⊢
  rcases hb with hb | ⟨rfl, rfl⟩
  · split_ifs <;> simp [hb]
  · simp

theorem mem_buckets_aux (q : ℕ) (b : Cand) :
    ∀ (T : List Cand) (acc : Array (List Cand)), acc.size = q → b.auxv.headD 0 < q →
      (b ∈ acc.getD (b.auxv.headD 0) [] ∨ b ∈ T) →
      b ∈ (T.foldl (fun acc c => acc.modify (c.auxv.headD 0) (c :: ·)) acc).getD
        (b.auxv.headD 0) [] := by
  intro T
  induction T with
  | nil =>
    intro acc _ _ h
    simpa using h
  | cons c T ih =>
    intro acc hs hk h
    simp only [List.foldl_cons]
    apply ih _ (by simp [hs]) hk
    rcases h with h | h
    · left; exact mem_getD_modify _ _ _ _ _ (Or.inl h) (by omega)
    · rcases List.mem_cons.1 h with rfl | h
      · left; exact mem_getD_modify _ _ _ _ _ (Or.inr ⟨rfl, rfl⟩) (by omega)
      · right; exact h

theorem mem_buckets (q : ℕ) (T : List Cand) (b : Cand) (hb : b ∈ T) (hq : b.auxv.headD 0 < q) :
    b ∈ (buckets q T).getD (b.auxv.headD 0) [] :=
  mem_buckets_aux q b T _ (by simp) hq (Or.inr hb)

/-- The centre lemma: when the identity holds at an odd prime `q`, the centre residue is the one
`centre` computes, unless both endpoint residues are `1`. -/
theorem centre_spec {q u v w : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hu : u < q) (hv : v < q)
    (hw : w < q) (h : auxOK q u v w = true) : centre q u w = none ∨ centre q u w = some v := by
  haveI := Fact.mk hq
  unfold centre
  by_cases h11 : u = 1 ∧ w = 1
  · left; simp [h11.1, h11.2]
  right
  have hne : ¬ (u == 1 && w == 1) = true := by simpa using h11
  simp only [hne]
  simp only [auxOK, Bool.and_eq_true, beq_iff_eq] at h
  have hid := h.2
  have hid' : ((2 * u * w + 2 * v : ℕ) : ZMod q) = ((u * v + w * v + u + w : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 hid
  push_cast at hid'
  have hden : (((2 * q + 2 - u - w) % q : ℕ) : ZMod q) = 2 - (u : ZMod q) - w := by
    rw [ZMod.natCast_mod]
    have : (2 * q + 2 - u - w : ℕ) = 2 * q + 2 - (u + w) := by omega
    rw [this, Nat.cast_sub (by omega)]
    push_cast; rw [ZMod.natCast_self]; ring
  have hnum : (((u + w + 2 * q - 2 * (u * w % q)) % q : ℕ) : ZMod q) =
      (u : ZMod q) + w - 2 * u * w := by
    rw [ZMod.natCast_mod]
    have hle : 2 * (u * w % q) ≤ u + w + 2 * q := by
      have := Nat.mod_lt (u * w) (by omega : 0 < q); omega
    rw [Nat.cast_sub hle]
    push_cast; rw [ZMod.natCast_mod, ZMod.natCast_self]; push_cast; ring
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  -- the denominator does not vanish
  have hd0 : (2 * q + 2 - u - w) % q ≠ 0 := by
    intro hz
    have hz' : 2 - (u : ZMod q) - w = 0 := by rw [← hden, hz]; simp
    have hUW : (u : ZMod q) * w = 1 := by
      have : (2 : ZMod q) * ((u : ZMod q) * w - 1) = 0 := by
        linear_combination hid' - ((v : ZMod q) + 1) * hz'
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination this
    have hU : ((u : ZMod q) - 1) ^ 2 = 0 := by linear_combination -hUW - (u : ZMod q) * hz'
    have hU1 : (u : ZMod q) = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hU; linear_combination this
    have hW1 : (w : ZMod q) = 1 := by linear_combination -hz' - hU1
    apply h11
    constructor
    · have := mod_eq_of_cast_eq (show ((u : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) by simpa using hU1)
      rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega)] at this
    · have := mod_eq_of_cast_eq (show ((w : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) by simpa using hW1)
      rwa [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)] at this
  have hd0' : ((2 * q + 2 - u - w) % q == 0) = false := by simpa using hd0
  simp only [hd0', Bool.false_eq_true, if_false]
  -- the computed centre residue equals `v`
  have hD : (2 - (u : ZMod q) - w : ZMod q) ≠ 0 := by
    rw [← hden]; intro hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact hd0 (Nat.eq_zero_of_dvd_of_lt hz (Nat.mod_lt _ (by omega)))
  have hcast : (((u + w + 2 * q - 2 * (u * w % q)) % q * powMod ((2 * q + 2 - u - w) % q) (q - 2) q
      % q : ℕ) : ZMod q) = v := by
    rw [ZMod.natCast_mod ((u + w + 2 * q - 2 * (u * w % q)) % q *
      powMod ((2 * q + 2 - u - w) % q) (q - 2) q) q, Nat.cast_mul, hnum, powMod_eq,
      ZMod.natCast_mod, Nat.cast_pow, hden]
    have hinv : (2 - (u : ZMod q) - w) ^ (q - 2) * (2 - (u : ZMod q) - w) = 1 := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hD
    have : (v : ZMod q) * (2 - (u : ZMod q) - w) = (u : ZMod q) + w - 2 * u * w := by
      linear_combination hid'
    calc ((u : ZMod q) + w - 2 * u * w) * (2 - (u : ZMod q) - w) ^ (q - 2)
        = (v : ZMod q) * ((2 - (u : ZMod q) - w) ^ (q - 2) * (2 - (u : ZMod q) - w)) := by
          rw [← this]; ring
      _ = v := by rw [hinv, mul_one]
  have := mod_eq_of_cast_eq hcast
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt hv] at this
  exact congrArg some this

/-- Completeness of the join. -/
theorem joinAny_of {pl : Placement} {pins : Pins} {lv : Level} {T0 T1 T2 : List Cand}
    {k : Cand → Cand → Cand → Bool} {a b c : Cand} (ha : a ∈ T0) (hb : b ∈ T1) (hc : c ∈ T2)
    (hj : jointOK pl pins lv a b c = true) (hk : k a b c = true)
    (hcen : ∀ q rest, lv.aux = q :: rest →
      (centre q (a.auxv.headD 0) (c.auxv.headD 0) = none ∨
        centre q (a.auxv.headD 0) (c.auxv.headD 0) = some (b.auxv.headD 0)) ∧
      b.auxv.headD 0 < q) :
    joinAny pl pins lv T0 T1 T2 k = true := by
  unfold joinAny
  split
  · simp only [List.any_eq_true, Bool.and_eq_true]
    exact ⟨a, ha, b, hb, c, hc, hj, hk⟩
  · rename_i q rest hq
    obtain ⟨hcen, hbq⟩ := hcen q rest hq
    simp only [List.any_eq_true, Bool.and_eq_true]
    refine ⟨a, ha, c, hc, b, ?_, hj, hk⟩
    rcases hcen with h | h
    · rw [h]; exact hb
    · rw [h]; exact mem_buckets q T1 b hb hbq

end Erdos850.Sieve
