import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0035 to 0036 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0035 :
    checkRange 4 6154796 10000000 true 84 23624 48 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0036 :
    checkRange 4 6154796 10000000 true 82 23960 48 [] = true := by
  decide +kernel

end Paper3.K34
