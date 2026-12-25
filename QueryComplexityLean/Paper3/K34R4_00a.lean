import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs, chunks 0000 to 0004 of K34R4_00 (split out so they build in parallel). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0000 :
    checkRange 4 6154796 10000000 true 995 20 2 [44, 96, 172, 268, 384, 520, 680, 856, 1060, 1280, 1524, 1788, 2072, 2380, 2704, 3052, 3424, 3816] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0001 :
    checkRange 4 6154796 10000000 true 414 4000 20 [4228, 4660, 5112, 5588] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0002 :
    checkRange 4 6154796 10000000 true 317 5656 24 [6084, 6600] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0003 :
    checkRange 4 6154796 10000000 true 268 6924 26 [7140, 7700] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0004 :
    checkRange 4 6154796 10000000 true 236 7996 28 [8280, 8884] = true := by
  decide +kernel

end Paper3.K34
