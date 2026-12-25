import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0030 to 0034 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0030 :
    checkRange 4 6154796 10000000 true 90 21876 46 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0031 :
    checkRange 4 6154796 10000000 true 89 22236 46 [22344] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0032 :
    checkRange 4 6154796 10000000 true 87 22592 47 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0033 :
    checkRange 4 6154796 10000000 true 86 22940 47 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0034 :
    checkRange 4 6154796 10000000 true 85 23284 47 [23328] = true := by
  decide +kernel

end Paper3.K34
