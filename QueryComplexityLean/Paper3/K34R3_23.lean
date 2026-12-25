import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 3: kernel-checked integer runs (generated data: N, run count, global-round breakpoints). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk3_0829 :
    checkRange 3 5907744 10000000 false 20 98904 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0830 :
    checkRange 3 5907744 10000000 false 20 98964 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0831 :
    checkRange 3 5907744 10000000 false 20 99024 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0832 :
    checkRange 3 5907744 10000000 false 20 99084 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0833 :
    checkRange 3 5907744 10000000 false 20 99144 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0834 :
    checkRange 3 5907744 10000000 false 20 99204 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0835 :
    checkRange 3 5907744 10000000 false 20 99264 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0836 :
    checkRange 3 5907744 10000000 false 20 99324 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0837 :
    checkRange 3 5907744 10000000 false 20 99384 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0838 :
    checkRange 3 5907744 10000000 false 20 99444 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0839 :
    checkRange 3 5907744 10000000 false 20 99504 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0840 :
    checkRange 3 5907744 10000000 false 20 99564 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0841 :
    checkRange 3 5907744 10000000 false 20 99624 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0842 :
    checkRange 3 5907744 10000000 false 20 99684 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0843 :
    checkRange 3 5907744 10000000 false 20 99744 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0844 :
    checkRange 3 5907744 10000000 false 20 99804 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0845 :
    checkRange 3 5907744 10000000 false 20 99864 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0846 :
    checkRange 3 5907744 10000000 false 20 99924 67 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3_0847 :
    checkRange 3 5907744 10000000 false 6 99984 67 [] = true := by
  decide +kernel

theorem seg3_23 : Cov 3 5907744 10000000 false 98904 100002 := by
  have h0 : Cov 3 5907744 10000000 false 98904 98964 := cov_of_check (by norm_num) chunk3_0829
  have h1 : Cov 3 5907744 10000000 false 98964 99024 := cov_of_check (by norm_num) chunk3_0830
  have h1 := cov_trans h0 h1 (by norm_num) (by norm_num)
  have h2 : Cov 3 5907744 10000000 false 99024 99084 := cov_of_check (by norm_num) chunk3_0831
  have h2 := cov_trans h1 h2 (by norm_num) (by norm_num)
  have h3 : Cov 3 5907744 10000000 false 99084 99144 := cov_of_check (by norm_num) chunk3_0832
  have h3 := cov_trans h2 h3 (by norm_num) (by norm_num)
  have h4 : Cov 3 5907744 10000000 false 99144 99204 := cov_of_check (by norm_num) chunk3_0833
  have h4 := cov_trans h3 h4 (by norm_num) (by norm_num)
  have h5 : Cov 3 5907744 10000000 false 99204 99264 := cov_of_check (by norm_num) chunk3_0834
  have h5 := cov_trans h4 h5 (by norm_num) (by norm_num)
  have h6 : Cov 3 5907744 10000000 false 99264 99324 := cov_of_check (by norm_num) chunk3_0835
  have h6 := cov_trans h5 h6 (by norm_num) (by norm_num)
  have h7 : Cov 3 5907744 10000000 false 99324 99384 := cov_of_check (by norm_num) chunk3_0836
  have h7 := cov_trans h6 h7 (by norm_num) (by norm_num)
  have h8 : Cov 3 5907744 10000000 false 99384 99444 := cov_of_check (by norm_num) chunk3_0837
  have h8 := cov_trans h7 h8 (by norm_num) (by norm_num)
  have h9 : Cov 3 5907744 10000000 false 99444 99504 := cov_of_check (by norm_num) chunk3_0838
  have h9 := cov_trans h8 h9 (by norm_num) (by norm_num)
  have h10 : Cov 3 5907744 10000000 false 99504 99564 := cov_of_check (by norm_num) chunk3_0839
  have h10 := cov_trans h9 h10 (by norm_num) (by norm_num)
  have h11 : Cov 3 5907744 10000000 false 99564 99624 := cov_of_check (by norm_num) chunk3_0840
  have h11 := cov_trans h10 h11 (by norm_num) (by norm_num)
  have h12 : Cov 3 5907744 10000000 false 99624 99684 := cov_of_check (by norm_num) chunk3_0841
  have h12 := cov_trans h11 h12 (by norm_num) (by norm_num)
  have h13 : Cov 3 5907744 10000000 false 99684 99744 := cov_of_check (by norm_num) chunk3_0842
  have h13 := cov_trans h12 h13 (by norm_num) (by norm_num)
  have h14 : Cov 3 5907744 10000000 false 99744 99804 := cov_of_check (by norm_num) chunk3_0843
  have h14 := cov_trans h13 h14 (by norm_num) (by norm_num)
  have h15 : Cov 3 5907744 10000000 false 99804 99864 := cov_of_check (by norm_num) chunk3_0844
  have h15 := cov_trans h14 h15 (by norm_num) (by norm_num)
  have h16 : Cov 3 5907744 10000000 false 99864 99924 := cov_of_check (by norm_num) chunk3_0845
  have h16 := cov_trans h15 h16 (by norm_num) (by norm_num)
  have h17 : Cov 3 5907744 10000000 false 99924 99984 := cov_of_check (by norm_num) chunk3_0846
  have h17 := cov_trans h16 h17 (by norm_num) (by norm_num)
  have h18 : Cov 3 5907744 10000000 false 99984 100002 := cov_of_check (by norm_num) chunk3_0847
  have h18 := cov_trans h17 h18 (by norm_num) (by norm_num)
  exact h18

end Paper3.K34
