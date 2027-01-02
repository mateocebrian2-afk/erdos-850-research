import Contrast113
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-! Products of primes in a unit group. Inverses may be replaced by
nonnegative powers. The residual modulus is allowed to be one. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

def supported114 (B n : ℕ) : Prop :=
  0<n ∧ ∀ p : ℕ, p.Prime → p∣n → p∣B

def primes114 (m g : ℕ) : Set (ZMod m)ˣ :=
  {w | ∃ p : ℕ, p.Prime ∧ p∣g ∧ p.Coprime m ∧ (w : ZMod m)=p}

def image114 (m g : ℕ) := Subgroup.closure (primes114 m g)

theorem fromImage114 {m g : ℕ} (_hm : 0<m) {w : (ZMod m)ˣ} (hw : w∈image114 m g) :
    ∃ n : ℕ, supported114 g n ∧ n.Coprime m ∧ (w : ZMod m)=n := by
  letI : NeZero m := ⟨_hm.ne'⟩
  unfold image114 at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p,hp,hg,hc,he⟩ := hx
    refine ⟨p,⟨hp.pos,?_⟩,hc,he⟩
    intro l hl h
    rwa [(Nat.prime_dvd_prime_iff_eq hl hp).mp h]
  | one =>
    exact ⟨1,⟨by decide,fun p hp h => (hp.not_dvd_one h).elim⟩,Nat.coprime_one_left _,by simp⟩
  | mul x y _ _ ih jh =>
    obtain ⟨a,ha,hca,ea⟩ := ih
    obtain ⟨b,hb,hcb,eb⟩ := jh
    refine ⟨a*b,⟨Nat.mul_pos ha.1 hb.1,?_⟩,hca.mul_left hcb,by simp [ea,eb]⟩
    intro p hp h
    exact (hp.dvd_mul.mp h).elim (ha.2 p hp) (hb.2 p hp)
  | inv x _ ih =>
    obtain ⟨a,ha,hca,ea⟩ := ih
    have hex : x^(orderOf x-1)=x⁻¹ := by
      apply mul_right_cancel (b:=x)
      rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one,inv_mul_cancel]
    refine ⟨a^(orderOf x-1),⟨pow_pos ha.1 _,fun p hp h => ha.2 p hp (hp.dvd_of_dvd_pow h)⟩,
      hca.pow_left _,?_⟩
    simp [←hex,ea]

theorem intoImage114 {m g n : ℕ} (hn : supported114 g n) (hc : n.Coprime m) :
    ∃ w ∈ image114 m g, (w : ZMod m)=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · exact ⟨1,Subgroup.one_mem _,by simp [h]⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h
    have hpn : p∣n := ⟨k,hk⟩
    have hkn : k∣n := by rw [hk];exact dvd_mul_left _ _
    have hk0 := Nat.pos_of_mul_pos_left (show 0<p*k by rw [←hk];exact hn.1)
    have hlt : k<n := by rw [hk];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk0)
    obtain ⟨w,hw,ew⟩ := ih k hlt ⟨hk0,fun r hr hd => hn.2 r hr (hd.trans hkn)⟩ (hc.of_dvd_left hkn)
    let v := ZMod.unitOfCoprime p (hc.of_dvd_left hpn)
    have ev : (v : ZMod m)=p := ZMod.coe_unitOfCoprime _ _
    have hv : v∈image114 m g :=
      Subgroup.subset_closure (show v∈primes114 m g from ⟨p,hp,hn.2 p hp hpn,hc.of_dvd_left hpn,ev⟩)
    exact ⟨v*w,(image114 m g).mul_mem hv hw,by rw [Units.val_mul,ev,ew,hk,Nat.cast_mul]⟩

end Stage114
