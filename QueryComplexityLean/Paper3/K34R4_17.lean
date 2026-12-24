import QueryComplexityLean.Paper3.K34Check

/-! thm:k34, K = 4: kernel-checked integer runs (generated data: N, run count, global-round breakpoints). -/

namespace Paper3.K34

set_option maxRecDepth 100000 in
theorem chunk4_0613 :
    checkRange 4 6154796 10000000 true 20 98204 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0614 :
    checkRange 4 6154796 10000000 true 20 98284 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0615 :
    checkRange 4 6154796 10000000 true 20 98364 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0616 :
    checkRange 4 6154796 10000000 true 20 98444 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0617 :
    checkRange 4 6154796 10000000 true 20 98524 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0618 :
    checkRange 4 6154796 10000000 true 20 98604 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0619 :
    checkRange 4 6154796 10000000 true 20 98684 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0620 :
    checkRange 4 6154796 10000000 true 20 98764 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0621 :
    checkRange 4 6154796 10000000 true 20 98844 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0622 :
    checkRange 4 6154796 10000000 true 20 98924 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0623 :
    checkRange 4 6154796 10000000 true 20 99004 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0624 :
    checkRange 4 6154796 10000000 true 20 99084 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0625 :
    checkRange 4 6154796 10000000 true 20 99164 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0626 :
    checkRange 4 6154796 10000000 true 20 99244 97 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0627 :
    checkRange 4 6154796 10000000 true 20 99324 97 [99356] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0628 :
    checkRange 4 6154796 10000000 true 20 99404 98 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0629 :
    checkRange 4 6154796 10000000 true 20 99484 98 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0630 :
    checkRange 4 6154796 10000000 true 20 99564 98 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0631 :
    checkRange 4 6154796 10000000 true 20 99644 98 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0632 :
    checkRange 4 6154796 10000000 true 20 99724 98 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0633 :
    checkRange 4 6154796 10000000 true 20 99804 98 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0634 :
    checkRange 4 6154796 10000000 true 20 99884 98 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4_0635 :
    checkRange 4 6154796 10000000 true 9 99964 98 [] = true := by
  decide +kernel

theorem seg4_17 : Cov 4 6154796 10000000 true 98204 100000 := by
  have h0 : Cov 4 6154796 10000000 true 98204 98284 := cov_of_check (by norm_num) chunk4_0613
  have h1 : Cov 4 6154796 10000000 true 98284 98364 := cov_of_check (by norm_num) chunk4_0614
  have h1 := cov_trans h0 h1 (by norm_num) (by norm_num)
  have h2 : Cov 4 6154796 10000000 true 98364 98444 := cov_of_check (by norm_num) chunk4_0615
  have h2 := cov_trans h1 h2 (by norm_num) (by norm_num)
  have h3 : Cov 4 6154796 10000000 true 98444 98524 := cov_of_check (by norm_num) chunk4_0616
  have h3 := cov_trans h2 h3 (by norm_num) (by norm_num)
  have h4 : Cov 4 6154796 10000000 true 98524 98604 := cov_of_check (by norm_num) chunk4_0617
  have h4 := cov_trans h3 h4 (by norm_num) (by norm_num)
  have h5 : Cov 4 6154796 10000000 true 98604 98684 := cov_of_check (by norm_num) chunk4_0618
  have h5 := cov_trans h4 h5 (by norm_num) (by norm_num)
  have h6 : Cov 4 6154796 10000000 true 98684 98764 := cov_of_check (by norm_num) chunk4_0619
  have h6 := cov_trans h5 h6 (by norm_num) (by norm_num)
  have h7 : Cov 4 6154796 10000000 true 98764 98844 := cov_of_check (by norm_num) chunk4_0620
  have h7 := cov_trans h6 h7 (by norm_num) (by norm_num)
  have h8 : Cov 4 6154796 10000000 true 98844 98924 := cov_of_check (by norm_num) chunk4_0621
  have h8 := cov_trans h7 h8 (by norm_num) (by norm_num)
  have h9 : Cov 4 6154796 10000000 true 98924 99004 := cov_of_check (by norm_num) chunk4_0622
  have h9 := cov_trans h8 h9 (by norm_num) (by norm_num)
  have h10 : Cov 4 6154796 10000000 true 99004 99084 := cov_of_check (by norm_num) chunk4_0623
  have h10 := cov_trans h9 h10 (by norm_num) (by norm_num)
  have h11 : Cov 4 6154796 10000000 true 99084 99164 := cov_of_check (by norm_num) chunk4_0624
  have h11 := cov_trans h10 h11 (by norm_num) (by norm_num)
  have h12 : Cov 4 6154796 10000000 true 99164 99244 := cov_of_check (by norm_num) chunk4_0625
  have h12 := cov_trans h11 h12 (by norm_num) (by norm_num)
  have h13 : Cov 4 6154796 10000000 true 99244 99324 := cov_of_check (by norm_num) chunk4_0626
  have h13 := cov_trans h12 h13 (by norm_num) (by norm_num)
  have h14 : Cov 4 6154796 10000000 true 99324 99404 := cov_of_check (by norm_num) chunk4_0627
  have h14 := cov_trans h13 h14 (by norm_num) (by norm_num)
  have h15 : Cov 4 6154796 10000000 true 99404 99484 := cov_of_check (by norm_num) chunk4_0628
  have h15 := cov_trans h14 h15 (by norm_num) (by norm_num)
  have h16 : Cov 4 6154796 10000000 true 99484 99564 := cov_of_check (by norm_num) chunk4_0629
  have h16 := cov_trans h15 h16 (by norm_num) (by norm_num)
  have h17 : Cov 4 6154796 10000000 true 99564 99644 := cov_of_check (by norm_num) chunk4_0630
  have h17 := cov_trans h16 h17 (by norm_num) (by norm_num)
  have h18 : Cov 4 6154796 10000000 true 99644 99724 := cov_of_check (by norm_num) chunk4_0631
  have h18 := cov_trans h17 h18 (by norm_num) (by norm_num)
  have h19 : Cov 4 6154796 10000000 true 99724 99804 := cov_of_check (by norm_num) chunk4_0632
  have h19 := cov_trans h18 h19 (by norm_num) (by norm_num)
  have h20 : Cov 4 6154796 10000000 true 99804 99884 := cov_of_check (by norm_num) chunk4_0633
  have h20 := cov_trans h19 h20 (by norm_num) (by norm_num)
  have h21 : Cov 4 6154796 10000000 true 99884 99964 := cov_of_check (by norm_num) chunk4_0634
  have h21 := cov_trans h20 h21 (by norm_num) (by norm_num)
  have h22 : Cov 4 6154796 10000000 true 99964 100000 := cov_of_check (by norm_num) chunk4_0635
  have h22 := cov_trans h21 h22 (by norm_num) (by norm_num)
  exact h22

end Paper3.K34
