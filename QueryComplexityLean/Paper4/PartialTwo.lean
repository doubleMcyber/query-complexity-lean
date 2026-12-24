import QueryComplexityLean.Paper4.RowGaps

/-!
# `prop:partial` (c), the `E*` clause for `K = 2`

For two blocks Paper 3 solves the reduced Las Vegas program exactly (`Paper3.LV.lvktwo_N`) and
gives its asymptotics (`Paper3.LV.lv_asymptotics`). With the algorithm-level identification
`Paper3.LV.Bridge.lvprogram_bit` this gives:

* `expected_two`: `E*(2n, 2) = answer(2n)` for every `n ≥ 2`.
* `expected_two_limit`: `E*(2n, 2)/√(2n) → π/(4√2)`.
* `lvgap_two_iff`: the gap `Paper.RowGaps.PartialLVGap 2` holds if and only if the continuum
  value is `Jinf 2 = π/(4√2)`. So for `K = 2` the remaining gap is a statement about the
  continuum program alone.
-/

noncomputable section
namespace Paper.Partial.Two
open Filter Real PartialSearch PartialSearch.Quantum
open scoped Topology

/-- The canonical direction for `k = 2` is Paper 3's two-block direction. -/
lemma dir_two {N : ℝ} (hN : 2 ≤ N) :
    Paper3.Finite.dir ((2:ℕ):ℝ) N = Paper3.LV.dir (1/√N) (√(1 - 2/N)) := by
  have hN0 : 0 < N := by linarith
  have hsN : 0 < √N := sqrt_pos.mpr hN0
  have h1 : √(((2:ℕ):ℝ) - 1) = 1 := by norm_num
  have h2 : √(N - ((2:ℕ):ℝ)) / √N = √(1 - 2/N) := by
    rw [← sqrt_div' _ hN0.le]
    congr 1
    rw [sub_div, div_self hN0.ne']
    norm_num
  funext i
  fin_cases i
  · norm_num [Paper3.Finite.dir, Paper3.LV.dir]
  · norm_num [Paper3.Finite.dir, Paper3.LV.dir]
  · simp only [Paper3.Finite.dir, Paper3.LV.dir]
    exact h2

/-- `E*` for two blocks is Paper 3's exact two-block answer. -/
theorem expected_two {n : ℕ} (hn : 2 ≤ n) :
    bitExpectedOpt 2 n = ((Paper3.LV.answer (2*n) : ℝ) : EReal) := by
  have hN : (4:ℕ) ≤ 2*n := by omega
  have h := Paper3.LV.lvktwo_N hN
  have hc : ((2*n : ℕ) : ℝ) = ((2:ℕ):ℝ) * n := by norm_num
  have hs : √(((2:ℕ):ℝ) - 1) = 1 := by norm_num
  have hd := dir_two (N := ((2:ℕ):ℝ) * n) (by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith)
  rw [Paper3.LV.Bridge.lvprogram_bit (le_refl 2) hn, hs, hd]
  rw [hc] at h
  apply le_antisymm
  · exact sInf_le ⟨_, h.1, rfl⟩
  · apply le_sInf
    rintro _ ⟨c, hc', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h.2 hc')

/-- `E*(2n, 2)/√(2n) → π/(4√2)`. -/
theorem expected_two_limit :
    Tendsto (fun n : ℕ => (bitExpectedOpt 2 n).toReal / √((2*n : ℕ) : ℝ)) atTop
      (𝓝 (π / (4 * √2))) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have h := Paper3.LV.lv_asymptotics.2.comp h2
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply]
  rw [expected_two hn, EReal.toReal_coe]

/-- For `K = 2` the `E*` gap of `prop:partial` is exactly the continuum identity
`Jinf 2 = π/(4√2)`. -/
theorem lvgap_two_iff :
    Paper.RowGaps.PartialLVGap 2 ↔ Paper3.Continuum.Jinf ((2:ℕ):ℝ) = ((π / (4 * √2) : ℝ) : EReal) := by
  constructor
  · rintro ⟨J, hJ, hlim⟩
    rw [hJ, tendsto_nhds_unique hlim expected_two_limit]
  · intro h
    exact ⟨_, h, expected_two_limit⟩

end Paper.Partial.Two
