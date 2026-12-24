import QueryComplexityLean.Paper3.K34Small
import QueryComplexityLean.Paper3.K34Gap3

/-!
# thm:k34: K = 3 complete, K = 4 from `Gap4`

`k34_three`: the conclusion of `Paper3.Finite.k34_conditional` for K = 3 and every N ≥ 6
divisible by 3, with no hypothesis (N < 10^5 from `k34_small`, N ≥ 10^5 from `gap3`).

`k34_of_gap4`: the conclusion for every admissible (K, N), assuming only `Gap4` (a run of
depth at most ⌈V_4 √N⌉ for K = 4 and N ≥ 10^5 divisible by 4). Every N < 10^5 is
unconditional (`k34_small`). `k34_of_gaps` is the same with `Gap3` as a hypothesis.

`k34_of_witness4`: the same from `Gap4W`, the witness of `k34_conditional` (certificate or
partial-query data) for K = 4 and N ≥ 10^5 only.
-/

open Real

namespace Paper3.K34

open Paper3.Finite

theorem k34_of_gaps (h3 : Gap3) (h4 : Gap4) {K n : ℕ}
    (hs : (K = 3 ∧ 6 ≤ n ∧ 3 ∣ n) ∨ (K = 4 ∧ 20 ≤ n ∧ 4 ∣ n)) :
    (depths K n).Nonempty ∧
    ⌈Coeff.V K*√((n:ℝ)-K)⌉₊ ≤ sInf (depths K n) ∧ sInf (depths K n) ≤ ⌈top34 K n⌉₊ :=
  k34_of_tail (tail_of_gaps h3 h4) hs

theorem k34_of_gap4 (h4 : Gap4) {K n : ℕ}
    (hs : (K = 3 ∧ 6 ≤ n ∧ 3 ∣ n) ∨ (K = 4 ∧ 20 ≤ n ∧ 4 ∣ n)) :
    (depths K n).Nonempty ∧
    ⌈Coeff.V K*√((n:ℝ)-K)⌉₊ ≤ sInf (depths K n) ∧ sInf (depths K n) ≤ ⌈top34 K n⌉₊ :=
  k34_of_gaps gap3 h4 hs

theorem k34_three {n : ℕ} (h6 : 6 ≤ n) (hd : 3 ∣ n) : K34Concl 3 n := by
  by_cases hlt : n < 100000
  · exact k34_small (Or.inl ⟨rfl, h6, hd⟩) hlt
  · obtain ⟨T, hT, hB⟩ := tail3_of_gap3 gap3 n (by omega) hd
    exact concl_of_depth (by norm_num) (by omega) hT hB

/-- The remaining gap in the vocabulary of `Paper3.Finite.k34_conditional`: its per-N witness
(an interval certificate or partial-query data) for K = 4 and every N ≥ 10^5 divisible by 4. -/
def Gap4W : Prop := ∀ N : ℕ, 100000 ≤ N → 4 ∣ N →
  certificate ((4:ℕ):ℝ) N (top34 ((4:ℕ):ℝ) N) ∨ partialData ((4:ℕ):ℝ) N (top34 ((4:ℕ):ℝ) N)

theorem gap4_of_witness (h : Gap4W) : Gap4 := by
  intro N hN hd
  have hk : (2:ℝ) ≤ ((4:ℕ):ℝ) := by norm_num
  have hkn : ((4:ℕ):ℝ) < N := by exact_mod_cast (show 4 < N by omega)
  obtain ⟨hne,-,hle⟩ := upper_data hk hkn (h N hN hd)
  exact ⟨_, Nat.sInf_mem hne, hle⟩

theorem k34_of_witness4 (h : Gap4W) {K n : ℕ}
    (hs : (K = 3 ∧ 6 ≤ n ∧ 3 ∣ n) ∨ (K = 4 ∧ 20 ≤ n ∧ 4 ∣ n)) :
    (depths K n).Nonempty ∧
    ⌈Coeff.V K*√((n:ℝ)-K)⌉₊ ≤ sInf (depths K n) ∧ sInf (depths K n) ≤ ⌈top34 K n⌉₊ :=
  k34_of_gap4 (gap4_of_witness h) hs

end Paper3.K34
