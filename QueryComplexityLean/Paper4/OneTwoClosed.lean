import QueryComplexityLean.Paper4.RowGaps
import QueryComplexityLean.Paper4.OneTwoAsymp
import QueryComplexityLean.Paper4.OneTwoJrel

/-!
# `cor:onetwo` closed: `lim E*_N/√N = J_rel = γ = π/8 + 1/4`

* `Paper.OneTwo.Upper.findOne_limit`: `E*_N` is eventually finite and `E*_N/√N → γ`
  (lower bound `findOneOpt_eventually`, upper bound by the explicit damped-Grover runs of
  `OneTwoUpper`).
* `Paper.OneTwo.RelaxedUpper.jrel_eq_gamma`: the relaxed value is `γ` (a feasible relaxed
  trajectory with cost `γ` on both orbits, plus `jrel_ge_gamma`).
* `onetwo_gap`: the gap `Paper.RowGaps.OneTwoGap` holds, with `J = γ`.
* `onetwo`: the conclusion of `Paper.RowGaps.onetwo_of_gap`, now unconditional.
-/

noncomputable section
namespace Paper.OneTwo.Closed
open Filter
open scoped Topology Real

/-- The gap of `cor:onetwo` holds with `J = π/8 + 1/4`. -/
theorem onetwo_gap : Paper.RowGaps.OneTwoGap :=
  ⟨π/8 + 1/4, Paper.OneTwo.RelaxedUpper.jrel_eq_gamma, Paper.OneTwo.Upper.findOne_limit.1,
    Paper.OneTwo.Upper.findOne_limit.2⟩

/-- `cor:onetwo`, unconditional: the limit of `E*_N/√N` exists, equals `J_rel`, and
`J_rel ≥ γ`. -/
theorem onetwo :
    (∃ J : ℝ, Paper.OneTwo.Relaxed.Jrel = (J : EReal) ∧
      Tendsto (fun N : ℕ => (Paper.OneTwo.Model.findOneOpt N).toReal / √(N:ℝ)) atTop (𝓝 J) ∧
      π/8 + 1/4 ≤ J) ∧
    (((π/8 + 1/4 : ℝ)) : EReal) ≤ Paper.OneTwo.Relaxed.Jrel :=
  Paper.RowGaps.onetwo_of_gap onetwo_gap

/-- The value: `J_rel = γ`, `E*_N` is eventually finite, and `E*_N/√N → γ`. -/
theorem onetwo_value :
    Paper.OneTwo.Relaxed.Jrel = ((π/8 + 1/4 : ℝ) : EReal) ∧
    (∀ᶠ N : ℕ in atTop, Paper.OneTwo.Model.findOneOpt N ≠ ⊤) ∧
    Tendsto (fun N : ℕ => (Paper.OneTwo.Model.findOneOpt N).toReal / √(N:ℝ)) atTop
      (𝓝 (π/8 + 1/4)) :=
  ⟨Paper.OneTwo.RelaxedUpper.jrel_eq_gamma, Paper.OneTwo.Upper.findOne_limit⟩

end Paper.OneTwo.Closed
