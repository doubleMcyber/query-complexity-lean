import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0015 to 0019 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0015 :
    checkRange 4 6154796 10000000 true 127 15472 39 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0016 :
    checkRange 4 6154796 10000000 true 123 15980 39 [16064] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0017 :
    checkRange 4 6154796 10000000 true 119 16472 40 [16896] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0018 :
    checkRange 4 6154796 10000000 true 116 16948 41 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0019 :
    checkRange 4 6154796 10000000 true 113 17412 41 [17752] = true := by
  decide +kernel

end Paper3.K34
