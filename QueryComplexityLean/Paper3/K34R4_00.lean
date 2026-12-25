import QueryComplexityLean.Paper3.K34R4_00a
import QueryComplexityLean.Paper3.K34R4_00b
import QueryComplexityLean.Paper3.K34R4_00c
import QueryComplexityLean.Paper3.K34R4_00d
import QueryComplexityLean.Paper3.K34R4_00e
import QueryComplexityLean.Paper3.K34R4_00f
import QueryComplexityLean.Paper3.K34R4_00g
import QueryComplexityLean.Paper3.K34R4_00h

/-! thm:k34, K = 4: the chunk theorems for N < 24288 live in K34R4_00a to K34R4_00h; this module chains them. -/

namespace Paper3.K34

theorem seg4_00 : Cov 4 6154796 10000000 true 20 24288 := by
  have h0 : Cov 4 6154796 10000000 true 20 4000 := cov_of_check (by norm_num) chunk4_0000
  have h1 : Cov 4 6154796 10000000 true 4000 5656 := cov_of_check (by norm_num) chunk4_0001
  have h1 := cov_trans h0 h1 (by norm_num) (by norm_num)
  have h2 : Cov 4 6154796 10000000 true 5656 6924 := cov_of_check (by norm_num) chunk4_0002
  have h2 := cov_trans h1 h2 (by norm_num) (by norm_num)
  have h3 : Cov 4 6154796 10000000 true 6924 7996 := cov_of_check (by norm_num) chunk4_0003
  have h3 := cov_trans h2 h3 (by norm_num) (by norm_num)
  have h4 : Cov 4 6154796 10000000 true 7996 8940 := cov_of_check (by norm_num) chunk4_0004
  have h4 := cov_trans h3 h4 (by norm_num) (by norm_num)
  have h5 : Cov 4 6154796 10000000 true 8940 9792 := cov_of_check (by norm_num) chunk4_0005
  have h5 := cov_trans h4 h5 (by norm_num) (by norm_num)
  have h6 : Cov 4 6154796 10000000 true 9792 10576 := cov_of_check (by norm_num) chunk4_0006
  have h6 := cov_trans h5 h6 (by norm_num) (by norm_num)
  have h7 : Cov 4 6154796 10000000 true 10576 11304 := cov_of_check (by norm_num) chunk4_0007
  have h7 := cov_trans h6 h7 (by norm_num) (by norm_num)
  have h8 : Cov 4 6154796 10000000 true 11304 11988 := cov_of_check (by norm_num) chunk4_0008
  have h8 := cov_trans h7 h8 (by norm_num) (by norm_num)
  have h9 : Cov 4 6154796 10000000 true 11988 12636 := cov_of_check (by norm_num) chunk4_0009
  have h9 := cov_trans h8 h9 (by norm_num) (by norm_num)
  have h10 : Cov 4 6154796 10000000 true 12636 13252 := cov_of_check (by norm_num) chunk4_0010
  have h10 := cov_trans h9 h10 (by norm_num) (by norm_num)
  have h11 : Cov 4 6154796 10000000 true 13252 13840 := cov_of_check (by norm_num) chunk4_0011
  have h11 := cov_trans h10 h11 (by norm_num) (by norm_num)
  have h12 : Cov 4 6154796 10000000 true 13840 14404 := cov_of_check (by norm_num) chunk4_0012
  have h12 := cov_trans h11 h12 (by norm_num) (by norm_num)
  have h13 : Cov 4 6154796 10000000 true 14404 14948 := cov_of_check (by norm_num) chunk4_0013
  have h13 := cov_trans h12 h13 (by norm_num) (by norm_num)
  have h14 : Cov 4 6154796 10000000 true 14948 15472 := cov_of_check (by norm_num) chunk4_0014
  have h14 := cov_trans h13 h14 (by norm_num) (by norm_num)
  have h15 : Cov 4 6154796 10000000 true 15472 15980 := cov_of_check (by norm_num) chunk4_0015
  have h15 := cov_trans h14 h15 (by norm_num) (by norm_num)
  have h16 : Cov 4 6154796 10000000 true 15980 16472 := cov_of_check (by norm_num) chunk4_0016
  have h16 := cov_trans h15 h16 (by norm_num) (by norm_num)
  have h17 : Cov 4 6154796 10000000 true 16472 16948 := cov_of_check (by norm_num) chunk4_0017
  have h17 := cov_trans h16 h17 (by norm_num) (by norm_num)
  have h18 : Cov 4 6154796 10000000 true 16948 17412 := cov_of_check (by norm_num) chunk4_0018
  have h18 := cov_trans h17 h18 (by norm_num) (by norm_num)
  have h19 : Cov 4 6154796 10000000 true 17412 17864 := cov_of_check (by norm_num) chunk4_0019
  have h19 := cov_trans h18 h19 (by norm_num) (by norm_num)
  have h20 : Cov 4 6154796 10000000 true 17864 18304 := cov_of_check (by norm_num) chunk4_0020
  have h20 := cov_trans h19 h20 (by norm_num) (by norm_num)
  have h21 : Cov 4 6154796 10000000 true 18304 18736 := cov_of_check (by norm_num) chunk4_0021
  have h21 := cov_trans h20 h21 (by norm_num) (by norm_num)
  have h22 : Cov 4 6154796 10000000 true 18736 19156 := cov_of_check (by norm_num) chunk4_0022
  have h22 := cov_trans h21 h22 (by norm_num) (by norm_num)
  have h23 : Cov 4 6154796 10000000 true 19156 19568 := cov_of_check (by norm_num) chunk4_0023
  have h23 := cov_trans h22 h23 (by norm_num) (by norm_num)
  have h24 : Cov 4 6154796 10000000 true 19568 19972 := cov_of_check (by norm_num) chunk4_0024
  have h24 := cov_trans h23 h24 (by norm_num) (by norm_num)
  have h25 : Cov 4 6154796 10000000 true 19972 20368 := cov_of_check (by norm_num) chunk4_0025
  have h25 := cov_trans h24 h25 (by norm_num) (by norm_num)
  have h26 : Cov 4 6154796 10000000 true 20368 20756 := cov_of_check (by norm_num) chunk4_0026
  have h26 := cov_trans h25 h26 (by norm_num) (by norm_num)
  have h27 : Cov 4 6154796 10000000 true 20756 21136 := cov_of_check (by norm_num) chunk4_0027
  have h27 := cov_trans h26 h27 (by norm_num) (by norm_num)
  have h28 : Cov 4 6154796 10000000 true 21136 21508 := cov_of_check (by norm_num) chunk4_0028
  have h28 := cov_trans h27 h28 (by norm_num) (by norm_num)
  have h29 : Cov 4 6154796 10000000 true 21508 21876 := cov_of_check (by norm_num) chunk4_0029
  have h29 := cov_trans h28 h29 (by norm_num) (by norm_num)
  have h30 : Cov 4 6154796 10000000 true 21876 22236 := cov_of_check (by norm_num) chunk4_0030
  have h30 := cov_trans h29 h30 (by norm_num) (by norm_num)
  have h31 : Cov 4 6154796 10000000 true 22236 22592 := cov_of_check (by norm_num) chunk4_0031
  have h31 := cov_trans h30 h31 (by norm_num) (by norm_num)
  have h32 : Cov 4 6154796 10000000 true 22592 22940 := cov_of_check (by norm_num) chunk4_0032
  have h32 := cov_trans h31 h32 (by norm_num) (by norm_num)
  have h33 : Cov 4 6154796 10000000 true 22940 23284 := cov_of_check (by norm_num) chunk4_0033
  have h33 := cov_trans h32 h33 (by norm_num) (by norm_num)
  have h34 : Cov 4 6154796 10000000 true 23284 23624 := cov_of_check (by norm_num) chunk4_0034
  have h34 := cov_trans h33 h34 (by norm_num) (by norm_num)
  have h35 : Cov 4 6154796 10000000 true 23624 23960 := cov_of_check (by norm_num) chunk4_0035
  have h35 := cov_trans h34 h35 (by norm_num) (by norm_num)
  have h36 : Cov 4 6154796 10000000 true 23960 24288 := cov_of_check (by norm_num) chunk4_0036
  have h36 := cov_trans h35 h36 (by norm_num) (by norm_num)
  exact h36

end Paper3.K34
