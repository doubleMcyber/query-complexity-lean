import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0010 to 0014 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0010 :
    checkRange 4 6154796 10000000 true 154 12636 35 [12936] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0011 :
    checkRange 4 6154796 10000000 true 147 13252 36 [13688] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0012 :
    checkRange 4 6154796 10000000 true 141 13840 37 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0013 :
    checkRange 4 6154796 10000000 true 136 14404 37 [14456] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0014 :
    checkRange 4 6154796 10000000 true 131 14948 38 [15248] = true := by
  decide +kernel

end Paper3.K34
