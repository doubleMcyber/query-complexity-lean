import QueryComplexityLean.Paper3.K34R3_00
import QueryComplexityLean.Paper3.K34R3_01
import QueryComplexityLean.Paper3.K34R3_02
import QueryComplexityLean.Paper3.K34R3_03
import QueryComplexityLean.Paper3.K34R3_04
import QueryComplexityLean.Paper3.K34R3_05
import QueryComplexityLean.Paper3.K34R3_06
import QueryComplexityLean.Paper3.K34R3_07
import QueryComplexityLean.Paper3.K34R3_08
import QueryComplexityLean.Paper3.K34R3_09
import QueryComplexityLean.Paper3.K34R3_10
import QueryComplexityLean.Paper3.K34R3_11
import QueryComplexityLean.Paper3.K34R3_12
import QueryComplexityLean.Paper3.K34R3_13
import QueryComplexityLean.Paper3.K34R3_14
import QueryComplexityLean.Paper3.K34R3_15
import QueryComplexityLean.Paper3.K34R3_16
import QueryComplexityLean.Paper3.K34R3_17
import QueryComplexityLean.Paper3.K34R3_18
import QueryComplexityLean.Paper3.K34R3_19
import QueryComplexityLean.Paper3.K34R3_20
import QueryComplexityLean.Paper3.K34R3_21
import QueryComplexityLean.Paper3.K34R3_22
import QueryComplexityLean.Paper3.K34R3_23

/-! thm:k34, K = 3: every admissible N with 6 ≤ N < 100000 passes `checkN`. -/

namespace Paper3.K34

theorem cov3 : Cov 3 5907744 10000000 false 6 100000 := by
  have h0 : Cov 3 5907744 10000000 false 6 21036 := seg3_00
  have h1 : Cov 3 5907744 10000000 false 21036 29520 := seg3_01
  have h1 := cov_trans h0 h1 (by norm_num) (by norm_num)
  have h2 : Cov 3 5907744 10000000 false 29520 36051 := seg3_02
  have h2 := cov_trans h1 h2 (by norm_num) (by norm_num)
  have h3 : Cov 3 5907744 10000000 false 36051 41562 := seg3_03
  have h3 := cov_trans h2 h3 (by norm_num) (by norm_num)
  have h4 : Cov 3 5907744 10000000 false 41562 46422 := seg3_04
  have h4 := cov_trans h3 h4 (by norm_num) (by norm_num)
  have h5 : Cov 3 5907744 10000000 false 46422 50808 := seg3_05
  have h5 := cov_trans h4 h5 (by norm_num) (by norm_num)
  have h6 : Cov 3 5907744 10000000 false 50808 54843 := seg3_06
  have h6 := cov_trans h5 h6 (by norm_num) (by norm_num)
  have h7 : Cov 3 5907744 10000000 false 54843 58602 := seg3_07
  have h7 := cov_trans h6 h7 (by norm_num) (by norm_num)
  have h8 : Cov 3 5907744 10000000 false 58602 62124 := seg3_08
  have h8 := cov_trans h7 h8 (by norm_num) (by norm_num)
  have h9 : Cov 3 5907744 10000000 false 62124 65454 := seg3_09
  have h9 := cov_trans h8 h9 (by norm_num) (by norm_num)
  have h10 : Cov 3 5907744 10000000 false 65454 68625 := seg3_10
  have h10 := cov_trans h9 h10 (by norm_num) (by norm_num)
  have h11 : Cov 3 5907744 10000000 false 68625 71652 := seg3_11
  have h11 := cov_trans h10 h11 (by norm_num) (by norm_num)
  have h12 : Cov 3 5907744 10000000 false 71652 74550 := seg3_12
  have h12 := cov_trans h11 h12 (by norm_num) (by norm_num)
  have h13 : Cov 3 5907744 10000000 false 74550 77340 := seg3_13
  have h13 := cov_trans h12 h13 (by norm_num) (by norm_num)
  have h14 : Cov 3 5907744 10000000 false 77340 80037 := seg3_14
  have h14 := cov_trans h13 h14 (by norm_num) (by norm_num)
  have h15 : Cov 3 5907744 10000000 false 80037 82629 := seg3_15
  have h15 := cov_trans h14 h15 (by norm_num) (by norm_num)
  have h16 : Cov 3 5907744 10000000 false 82629 85143 := seg3_16
  have h16 := cov_trans h15 h16 (by norm_num) (by norm_num)
  have h17 : Cov 3 5907744 10000000 false 85143 87597 := seg3_17
  have h17 := cov_trans h16 h17 (by norm_num) (by norm_num)
  have h18 : Cov 3 5907744 10000000 false 87597 89973 := seg3_18
  have h18 := cov_trans h17 h18 (by norm_num) (by norm_num)
  have h19 : Cov 3 5907744 10000000 false 89973 92283 := seg3_19
  have h19 := cov_trans h18 h19 (by norm_num) (by norm_num)
  have h20 : Cov 3 5907744 10000000 false 92283 94551 := seg3_20
  have h20 := cov_trans h19 h20 (by norm_num) (by norm_num)
  have h21 : Cov 3 5907744 10000000 false 94551 96744 := seg3_21
  have h21 := cov_trans h20 h21 (by norm_num) (by norm_num)
  have h22 : Cov 3 5907744 10000000 false 96744 98904 := seg3_22
  have h22 := cov_trans h21 h22 (by norm_num) (by norm_num)
  have h23 : Cov 3 5907744 10000000 false 98904 100002 := seg3_23
  have h23 := cov_trans h22 h23 (by norm_num) (by norm_num)
  exact cov_mono h23 (by norm_num)

end Paper3.K34
