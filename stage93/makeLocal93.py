"""Convert the explicit polynomial in Big93.lean into an exact sum tree.
The Lean kernel checks that the two expressions agree by definition.
"""
from pathlib import Path
import re
root = Path(__file__).parent
terms = re.findall(r'\((-?\d+):ℤ\)\*X\^\((\d+):ℕ\)\*Y\^\((\d+):ℕ\)', (root/'Big93.lean').read_text())
assert len(terms) == 244

def tree(raw):
    if len(raw)==1:
        c,i,j = raw[0]
        return f'(Expr93.mon ({c}) {i} {j})'
    mid=len(raw)//2
    return f'(Expr93.add {tree(raw[:mid])}\n  {tree(raw[mid:])})'

(root/'Local93.lean').write_text('''import Taylor93
import Big93

namespace Stage93

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

private def cert93 : Expr93 :=
  '''+tree(terms)+'''

private theorem eq93 (x y : ℤ) : cert93.value x y = big93 x y := by rfl

private theorem left93 : clears cert93 9 1 = true := by decide +kernel
private theorem mid93 : clears cert93 9 0 = true := by decide +kernel
private theorem right93 : clears cert93 9 (-1) = true := by decide +kernel

/-- All three ninth powers divide the same auxiliary integer. -/
theorem local93 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      3*(y+i).factorization p ≤ 16*(x+i).factorization p) :
    ∀ i : ℕ, i≤2 → ((y:ℤ)+i)^9 ∣ big93 ((x:ℤ)+1) ((y:ℤ)+1) := by
  intro i hi
  have hc : clears cert93 9 (1-(i:ℤ)) = true := by
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact left93
    · exact mid93
    · exact right93
  have hh := taylor93 cert93 9 (1-(i:ℤ)) hc
    (by omega : 0<x+i) (by omega : 0<y+i) (H i hi)
  rw [eq93] at hh
  push_cast at hh
  rw [show (x:ℤ)+i+(1-i)=x+1 by ring, show (y:ℤ)+i+(1-i)=y+1 by ring] at hh
  exact hh

end Stage93
#print axioms Stage93.local93
''')
