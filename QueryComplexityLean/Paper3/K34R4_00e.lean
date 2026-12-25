import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0020 to 0024 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0020 :
    checkRange 4 6154796 10000000 true 110 17864 42 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0021 :
    checkRange 4 6154796 10000000 true 108 18304 42 [18628] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0022 :
    checkRange 4 6154796 10000000 true 105 18736 43 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0023 :
    checkRange 4 6154796 10000000 true 103 19156 43 [19528] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0024 :
    checkRange 4 6154796 10000000 true 101 19568 44 [] = true := by
  decide +kernel

end Paper3.K34
