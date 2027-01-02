import Rows00Three109
import Rows01Three109
import Rows02Three109
import Rows03Three109
import Rows04Three109
import Rows05Three109
import Rows06Three109
import Rows07Three109
import Rows08Three109
import Rows09Three109
import Rows10Three109
import Rows11Three109
import Rows12Three109
import Rows13Three109

namespace Stage109

theorem batchesThree109 (k : ℕ) (h : k<98) :
    batchThree109 (12*k) 12 = true := by
  by_cases h0 : k<7
  · exact rows00Three109 k (by omega) h0
  by_cases h1 : k<14
  · exact rows01Three109 k (by omega) h1
  by_cases h2 : k<21
  · exact rows02Three109 k (by omega) h2
  by_cases h3 : k<28
  · exact rows03Three109 k (by omega) h3
  by_cases h4 : k<35
  · exact rows04Three109 k (by omega) h4
  by_cases h5 : k<42
  · exact rows05Three109 k (by omega) h5
  by_cases h6 : k<49
  · exact rows06Three109 k (by omega) h6
  by_cases h7 : k<56
  · exact rows07Three109 k (by omega) h7
  by_cases h8 : k<63
  · exact rows08Three109 k (by omega) h8
  by_cases h9 : k<70
  · exact rows09Three109 k (by omega) h9
  by_cases h10 : k<77
  · exact rows10Three109 k (by omega) h10
  by_cases h11 : k<84
  · exact rows11Three109 k (by omega) h11
  by_cases h12 : k<91
  · exact rows12Three109 k (by omega) h12
  exact rows13Three109 k (by omega) h

end Stage109
