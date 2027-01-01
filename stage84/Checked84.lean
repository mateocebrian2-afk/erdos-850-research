import Reach84
import Case1D11_84
import Case1D1_84
import Case1D35_84
import Case1D385_84
import Case1D55_84
import Case1D5_84
import Case1D77_84
import Case1D7_84
import Case5D11_84
import Case5D1_84
import Case5D35_84
import Case5D385_84
import Case5D55_84
import Case5D5_84
import Case5D77_84
import Case5D7_84

namespace Stage84

theorem checked84 : Check84 := by
  intro A D ha hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases ha with rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact empty1D1_84
  · exact empty1D5_84
  · exact empty1D7_84
  · exact empty1D11_84
  · exact empty1D35_84
  · exact empty1D55_84
  · exact empty1D77_84
  · exact empty1D385_84
  · exact empty5D1_84
  · exact empty5D5_84
  · exact empty5D7_84
  · exact empty5D11_84
  · exact empty5D35_84
  · exact empty5D55_84
  · exact empty5D77_84
  · exact empty5D385_84

end Stage84
#print axioms Stage84.checked84
