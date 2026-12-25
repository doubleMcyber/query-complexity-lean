import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0025 to 0029 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0025 :
    checkRange 4 6154796 10000000 true 99 19972 44 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0026 :
    checkRange 4 6154796 10000000 true 97 20368 44 [20444] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0027 :
    checkRange 4 6154796 10000000 true 95 20756 45 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0028 :
    checkRange 4 6154796 10000000 true 93 21136 45 [21384] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0029 :
    checkRange 4 6154796 10000000 true 92 21508 46 [] = true := by
  decide +kernel

end Paper3.K34
