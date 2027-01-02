import KernelThree109
import Mathlib.Tactic.Linarith

/-! The branch without p discards it from the support list. The branch
using p moves one copy from the remainder y to the accumulated product x.
The invariant y * 2^length < 2^k is preserved in either case. -/
namespace Stage109
set_option maxHeartbeats 1500000

theorem walkSoundThree109 {m r k x y : ℕ} {l : List ℕ}
    (hy : 0<y) (hb : x*y<102000000)
    (hs : ∀ p : ℕ, p.Prime → p∣y → p∈l)
    (hf : y*2^l.length<2^k)
    (hw : walkThree109 m r k l x=true) :
    3*((x*y)*(x*y))%m ≠ r := by
  induction k generalizing x y l with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | nil =>
      have he : y=1 := by
        by_contra h
        obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
        exact List.not_mem_nil (hs p hp hd)
      rw [he,mul_one]
      change (!Nat.beq (3*(x*x)%m) r)=true at hw
      intro he'
      rw [he',Nat.beq_refl] at hw
      contradiction
    | cons p l =>
      change (walkThree109 m r k l x &&
        (Nat.ble 102000000 (x*p) || walkThree109 m r k (p::l) (x*p)))=true at hw
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hw
      rw [pow_succ 2 k] at hf
      by_cases hp : p.Prime ∧ p∣y
      · obtain ⟨z,hz⟩ := hp.2
        rw [hz,←mul_assoc x p z] at hb ⊢
        have hzp : 0<z := by rw [hz] at hy;exact Nat.pos_of_mul_pos_left hy
        have hx := (Nat.le_mul_of_pos_right (x*p) hzp).trans_lt hb
        have hr' := (Bool.or_eq_true_iff.mp hr).resolve_left (by rw [Nat.ble_eq];omega)
        apply ih hzp hb _ _ hr'
        · intro q hq hqz
          apply hs q hq
          rw [hz]
          exact dvd_mul_of_dvd_right hqz _
        rw [hz] at hf
        have hh := Nat.mul_le_mul_right (z*2^(p::l).length) hp.1.two_le
        linarith only [hf,hh]
      apply ih hy hb _ _ hl
      · intro q hq hqy
        exact (List.mem_cons.mp (hs q hq hqy)).resolve_left
          (by rintro rfl;exact hp ⟨hq,hqy⟩)
      rw [List.length_cons,pow_succ 2 l.length] at hf
      linarith only [hf]

end Stage109
