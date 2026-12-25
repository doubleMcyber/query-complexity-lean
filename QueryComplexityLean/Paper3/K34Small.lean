import QueryComplexityLean.Paper3.K34Assemble
import QueryComplexityLean.Paper3.K34Data3
import QueryComplexityLean.Paper3.K34Data4

/-!
# thm:k34 for every admissible N below 10^5, and the whole row from the tail

`k34_small`: for K = 3 (6 ≤ N, 3 ∣ N) and K = 4 (20 ≤ N, 4 ∣ N) with N < 10^5 the
conclusion of `Paper3.Finite.k34_conditional` holds with no hypothesis. The upper bound
comes from the kernel-checked integer runs of `K34Data3` and `K34Data4` (two-phase
schedules, `checkN_depth`) and the rational bounds `V3_lower`, `V4_lower`; the lower
bound is `Paper3.Finite.lbN`.

`k34_of_tail`: every admissible N, from the remaining gap `Tail34` (admissible N ≥ 10^5).
-/

namespace Paper3.K34

theorem k34_small {K n : ℕ} (hs : Admissible K n) (hlt : n < 100000) : K34Concl K n :=
  k34_small_of cov3 cov4 hs hlt

theorem k34_of_tail (ht : Tail34) {K n : ℕ} (hs : Admissible K n) : K34Concl K n :=
  k34_of_tail_of cov3 cov4 ht hs

end Paper3.K34
