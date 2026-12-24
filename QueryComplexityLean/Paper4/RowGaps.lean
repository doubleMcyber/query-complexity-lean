import QueryComplexityLean.Paper4.OneTwoBridge
import QueryComplexityLean.Paper4.OneTwoRelaxed
import QueryComplexityLean.Paper4.PartialDepth
import QueryComplexityLean.Paper4.PartialLV

/-!
# Remaining gaps of `cor:onetwo` and `prop:partial`, as Lean statements

Each gap is a `Prop`. The theorems below show that the gap, together with the proved pieces,
gives the paper's statement. No gap is assumed anywhere else.
-/

noncomputable section
namespace Paper.RowGaps
open Filter Set
open scoped Topology Real

/-! ## `cor:onetwo` -/

/-- The remaining gap of `cor:onetwo`: the scaled optimal expected cost of Find-one under
`|x| ∈ {1,2}` converges to the relaxed value `Jrel`, which is finite. -/
def OneTwoGap : Prop :=
  ∃ J : ℝ, Paper.OneTwo.Relaxed.Jrel = (J : EReal) ∧
    (∀ᶠ N : ℕ in atTop, Paper.OneTwo.Model.findOneOpt N ≠ ⊤) ∧
    Tendsto (fun N : ℕ => (Paper.OneTwo.Model.findOneOpt N).toReal / √(N:ℝ)) atTop (𝓝 J)

/-- `cor:onetwo` from its gap: the limit exists and equals `Jrel`, and `Jrel ≥ γ`. The
inequality `Jrel ≥ γ` and the algorithm-level bound `liminf E*/√N ≥ γ` hold without the gap
(`Paper.OneTwo.Relaxed.jrel_ge_gamma`, `Paper.OneTwo.Model.findOneOpt_eventually`). -/
theorem onetwo_of_gap (h : OneTwoGap) :
    (∃ J : ℝ, Paper.OneTwo.Relaxed.Jrel = (J : EReal) ∧
      Tendsto (fun N : ℕ => (Paper.OneTwo.Model.findOneOpt N).toReal / √(N:ℝ)) atTop (𝓝 J) ∧
      π/8 + 1/4 ≤ J) ∧
    (((π/8 + 1/4 : ℝ)) : EReal) ≤ Paper.OneTwo.Relaxed.Jrel := by
  obtain ⟨J, hJ, hfin, hlim⟩ := h
  refine ⟨⟨J, hJ, hlim, ?_⟩, Paper.OneTwo.Relaxed.jrel_ge_gamma⟩
  have hge := Paper.OneTwo.Relaxed.jrel_ge_gamma
  rw [hJ] at hge
  exact EReal.coe_le_coe_iff.mp hge

/-- Consistency of the gap with the existing conditional theorem `Paper.OneTwo.lower_bound`:
under the gap, its hypotheses hold with `both N = E*_N`, so it gives the same bound. -/
theorem onetwo_gap_lower (h : OneTwoGap) : ∃ J : ℝ, Paper.OneTwo.Relaxed.Jrel = (J : EReal) ∧
    π/8 + 1/4 ≤ J := by
  obtain ⟨J, hJ, hfin, hlim⟩ := h
  refine ⟨J, hJ, Paper.OneTwo.Model.lower_bound_model
    (fun N => (Paper.OneTwo.Model.findOneOpt N).toReal) J ?_ hlim⟩
  filter_upwards [hfin, eventually_ge_atTop 2] with N hN h2
  have hb : (((Paper.OneTwo.Model.lowerSeq N : ℝ)) : EReal) ≤ Paper.OneTwo.Model.findOneOpt N :=
    Paper.OneTwo.Model.findOneOpt_lower h2
  have hbot : Paper.OneTwo.Model.findOneOpt N ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hb
  exact (EReal.coe_toReal hN hbot).symm

/-! ## `prop:partial` (c) -/

/-- Remaining gap for the `T_ε` clause at the level of the level program: Theorem B(a) for the
partial-search level program with some continuum reachable sets, left continuity of `V(ε)` and
nonemptiness of the time sets just below `ε`. The bit-level part of the gap (a reduction from
bounded-error bit-query algorithms to the level program with readout error `errP`) has no Lean
statement because bounded-error bit-query algorithms are not defined in the repository. -/
def PartialEpsGap (K : ℕ) (ε : ℝ) : Prop :=
  ∃ Reach : ℝ → Set PartialSearch.V, Paper.Partial.Limit.TheoremBa K Reach ∧
    ContinuousWithinAt (Paper.ThmB.V Reach (Paper.Partial.Limit.errP K)) (Iio ε) ε ∧
    ∀ᶠ ε' in 𝓝[<] ε, (Paper.ThmB.times Reach (Paper.Partial.Limit.errP K) ε').Nonempty

/-- Remaining gap for the `E*` clause: the optimal worst-input expected bit-query cost, divided
by `√(Kn)`, converges to Paper 3's continuum Las Vegas value `Jinf K`, which is finite. That `E*`
is finite for every `n ≥ 2` is proved (`Paper.Partial.LV.expected_finite`). -/
def PartialLVGap (K : ℕ) : Prop :=
  ∃ J : ℝ, Paper3.Continuum.Jinf K = (J : EReal) ∧
    Tendsto (fun n : ℕ => (PartialSearch.Quantum.bitExpectedOpt K n).toReal / √((K*n : ℕ) : ℝ))
      atTop (𝓝 J)

/-- `prop:partial` (c) from its gaps. The `T*` clause is unconditional
(`Paper.Partial.Depth.exact_depth_limit_bit`). Under `PartialEpsGap` the level-program `T_ε`
limit exists. Under `PartialLVGap` the `E*` limit exists and lies between Paper 3's closed-form
continuum bound `target K` and `V_K`; the upper bound uses `E* ≤ T*`
(`Paper.Partial.LV.expected_limsup`). -/
theorem partial_of_gaps {K : ℕ} (hk : 2 ≤ K) :
    Tendsto (fun n => (Paper.Partial.Limit.Tstar K n : ℝ) / √((K*n : ℕ) : ℝ)) atTop
      (𝓝 (Paper3.Coeff.V K)) ∧
    (∀ ε, PartialEpsGap K ε → ∃ v : ℝ,
      Tendsto (fun n => (Paper.Partial.Limit.Teps K ε n : ℝ) / Paper.Partial.Limit.σ K n) atTop
        (𝓝 v)) ∧
    (PartialLVGap K → ∃ J : ℝ, Paper3.Continuum.target K ≤ J ∧ J ≤ Paper3.Coeff.V K ∧
      Tendsto (fun n : ℕ => (PartialSearch.Quantum.bitExpectedOpt K n).toReal / √((K*n : ℕ) : ℝ))
        atTop (𝓝 J)) := by
  refine ⟨Paper.Partial.Depth.exact_depth_limit_bit hk, fun ε ⟨Reach, h, hl, hne⟩ =>
    ⟨_, Paper.Partial.Limit.error_depth_limit hk h hl hne⟩,
    fun ⟨J, hJ, hlim⟩ => ⟨J, ?_, ?_, hlim⟩⟩
  · have hge := Paper3.Continuum.lvclosed_inf (k := (K:ℝ)) (by exact_mod_cast hk)
    rw [hJ] at hge
    exact EReal.coe_le_coe_iff.mp hge
  · exact le_of_forall_pos_le_add fun δ hδ =>
      le_of_tendsto hlim (Paper.Partial.LV.expected_limsup hk hδ)

end Paper.RowGaps
