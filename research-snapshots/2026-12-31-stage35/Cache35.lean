import Quadrature35
namespace Cubic850.N35
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def cacheS (s : Fin 7 → ℤ) : Vector ℤ 7 := Vector.ofFn s
def cacheL {M : ℕ} (l : Fin 7 → Fin M → ℤ) : Vector (Vector ℤ M) 7 :=
  Vector.ofFn (fun k => Vector.ofFn (l k))
def readS (s : Vector ℤ 7) (k : Fin 7) : ℤ := s[k.val]
def readL {M : ℕ} (l : Vector (Vector ℤ M) 7) (k : Fin 7) (d : Fin M) : ℤ :=
  l[k.val][d.val]
theorem readS_cache (s : Fin 7 → ℤ) : readS (cacheS s) = s := by
  funext k
  simp [readS,cacheS]
theorem readL_cache {M : ℕ} (l : Fin 7 → Fin M → ℤ) : readL (cacheL l) = l := by
  funext k d
  simp [readL,cacheL]

/-- Materialize coefficient tables once per column, avoiding large nested
Fin lookup expressions in the original stage-33 table. -/
def cachedTrap {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (w0 ws z0 zs h : ℚ) (n : ℕ) : ℚ :=
  let cs := cacheS s
  let cl := cacheL l
  boundTrap (readS cs) (readL cl) w0 ws z0 zs h n
theorem cachedTrap_eq {M : ℕ} (s : Fin 7 → ℤ) (l : Fin 7 → Fin M → ℤ)
    (w0 ws z0 zs h : ℚ) (n : ℕ) :
    cachedTrap s l w0 ws z0 zs h n=boundTrap s l w0 ws z0 zs h n := by
  dsimp only [cachedTrap]
  rw [readS_cache,readL_cache]
end Cubic850.N35
#print axioms Cubic850.N35.cachedTrap_eq
