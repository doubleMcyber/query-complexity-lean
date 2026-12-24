import QueryComplexityLean.Paper3.K34R4_00
import QueryComplexityLean.Paper3.K34R4_01
import QueryComplexityLean.Paper3.K34R4_02
import QueryComplexityLean.Paper3.K34R4_03
import QueryComplexityLean.Paper3.K34R4_04
import QueryComplexityLean.Paper3.K34R4_05
import QueryComplexityLean.Paper3.K34R4_06
import QueryComplexityLean.Paper3.K34R4_07
import QueryComplexityLean.Paper3.K34R4_08
import QueryComplexityLean.Paper3.K34R4_09
import QueryComplexityLean.Paper3.K34R4_10
import QueryComplexityLean.Paper3.K34R4_11
import QueryComplexityLean.Paper3.K34R4_12
import QueryComplexityLean.Paper3.K34R4_13
import QueryComplexityLean.Paper3.K34R4_14
import QueryComplexityLean.Paper3.K34R4_15
import QueryComplexityLean.Paper3.K34R4_16
import QueryComplexityLean.Paper3.K34R4_17

/-! thm:k34, K = 4: every admissible N with 20 ≤ N < 100000 passes `checkN`. -/

namespace Paper3.K34

theorem cov4 : Cov 4 6154796 10000000 true 20 100000 := by
  have h0 : Cov 4 6154796 10000000 true 20 24288 := seg4_00
  have h1 : Cov 4 6154796 10000000 true 24288 34072 := seg4_01
  have h1 := cov_trans h0 h1 (by norm_num) (by norm_num)
  have h2 : Cov 4 6154796 10000000 true 34072 41612 := seg4_02
  have h2 := cov_trans h1 h2 (by norm_num) (by norm_num)
  have h3 : Cov 4 6154796 10000000 true 41612 47964 := seg4_03
  have h3 := cov_trans h2 h3 (by norm_num) (by norm_num)
  have h4 : Cov 4 6154796 10000000 true 47964 53568 := seg4_04
  have h4 := cov_trans h3 h4 (by norm_num) (by norm_num)
  have h5 : Cov 4 6154796 10000000 true 53568 58632 := seg4_05
  have h5 := cov_trans h4 h5 (by norm_num) (by norm_num)
  have h6 : Cov 4 6154796 10000000 true 58632 63280 := seg4_06
  have h6 := cov_trans h5 h6 (by norm_num) (by norm_num)
  have h7 : Cov 4 6154796 10000000 true 63280 67608 := seg4_07
  have h7 := cov_trans h6 h7 (by norm_num) (by norm_num)
  have h8 : Cov 4 6154796 10000000 true 67608 71680 := seg4_08
  have h8 := cov_trans h7 h8 (by norm_num) (by norm_num)
  have h9 : Cov 4 6154796 10000000 true 71680 75512 := seg4_09
  have h9 := cov_trans h8 h9 (by norm_num) (by norm_num)
  have h10 : Cov 4 6154796 10000000 true 75512 79168 := seg4_10
  have h10 := cov_trans h9 h10 (by norm_num) (by norm_num)
  have h11 : Cov 4 6154796 10000000 true 79168 82656 := seg4_11
  have h11 := cov_trans h10 h11 (by norm_num) (by norm_num)
  have h12 : Cov 4 6154796 10000000 true 82656 85996 := seg4_12
  have h12 := cov_trans h11 h12 (by norm_num) (by norm_num)
  have h13 : Cov 4 6154796 10000000 true 85996 89204 := seg4_13
  have h13 := cov_trans h12 h13 (by norm_num) (by norm_num)
  have h14 : Cov 4 6154796 10000000 true 89204 92304 := seg4_14
  have h14 := cov_trans h13 h14 (by norm_num) (by norm_num)
  have h15 : Cov 4 6154796 10000000 true 92304 95324 := seg4_15
  have h15 := cov_trans h14 h15 (by norm_num) (by norm_num)
  have h16 : Cov 4 6154796 10000000 true 95324 98204 := seg4_16
  have h16 := cov_trans h15 h16 (by norm_num) (by norm_num)
  have h17 : Cov 4 6154796 10000000 true 98204 100000 := seg4_17
  have h17 := cov_trans h16 h17 (by norm_num) (by norm_num)
  exact cov_mono h17 (by norm_num)

end Paper3.K34
