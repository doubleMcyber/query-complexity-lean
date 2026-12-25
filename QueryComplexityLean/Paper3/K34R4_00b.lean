import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0005 to 0009 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0005 :
    checkRange 4 6154796 10000000 true 213 8940 30 [9504] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0006 :
    checkRange 4 6154796 10000000 true 196 9792 31 [10148] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0007 :
    checkRange 4 6154796 10000000 true 182 10576 32 [10816] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0008 :
    checkRange 4 6154796 10000000 true 171 11304 33 [11500] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0009 :
    checkRange 4 6154796 10000000 true 162 11988 34 [12208] = true := by
  decide +kernel

end Paper3.K34
