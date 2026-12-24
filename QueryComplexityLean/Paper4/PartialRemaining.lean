import QueryComplexityLean.Paper3.Relaxed
import QueryComplexityLean.Paper4.PartialTwo

/-!
# The exact remaining gap of `prop:partial` (c)

The `T*` clause is proved for every `K ≥ 2` (`Paper.Partial.Depth.exact_depth_limit_bit`) and the
`E*` clause is proved for `K = 2` (`Paper.Partial.Two.lvgap_two`). What remains is the `E*`
clause for `K ≥ 3` (`Paper.RowGaps.PartialLVGap K`) and the `T_ε` clause at the bit level with
Paper 3's value `V_K(ε)` (`PartialEpsClause K ε` below). The definitions `BitEps`, `TepsBit`,
`VKeps` and `PartialEpsClause` are the block proposed in finding D1 of the blind review
(`lean_p4rev_1224/REVIEW.md`), unchanged; the existing weaker `Paper.RowGaps.PartialEpsGap` is
left as it is.
-/

noncomputable section
namespace Paper.Partial.Remaining
open Filter Set
open scoped Topology Real

section EpsClause
open PartialSearch PartialSearch.Quantum

/-- Bounded-error bit-query algorithms with `T` queries for partial search: after the final
instrument, every input names a wrong block with probability at most `ε`. -/
def BitEps (K n : ℕ) (ε : ℝ) (T : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E),
    ∃ u ∈ bitRun K n E T, ∃ w : Item K n → Bank (Fin K) E, Channel u w ∧
      ∀ i : Item K n, ((n:ℝ)*K) * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i.1), ‖w i j‖^2 ≤ ε

/-- The least such depth. -/
def TepsBit (K n : ℕ) (ε : ℝ) : ℕ := sInf {T | BitEps K n ε T}

/-- Paper 3's `V_K(ε)`: the least time over the admissible interval (`prop:Veps`). -/
def VKeps (K : ℕ) (ε : ℝ) : ℝ :=
  sInf (Paper3.Relaxed.time K (Paper3.Relaxed.nu K ε) ''
    Set.Icc (Paper3.Relaxed.nu K ε) (Paper3.Relaxed.hi K (Paper3.Relaxed.nu K ε)))

/-- The `T_ε` clause of `prop:partial` (c), at the bit level, with the paper's value. -/
def PartialEpsClause (K : ℕ) (ε : ℝ) : Prop :=
  Tendsto (fun n => (TepsBit K n ε : ℝ) / √((K*n : ℕ) : ℝ)) atTop (𝓝 (VKeps K ε))

end EpsClause

/-- The exact remaining gap of `prop:partial` (c): the `E*` clause for `K ≥ 3` and the `T_ε`
clause for `K ≥ 2` and `0 ≤ ε < (K-1)/K`. Not proved. -/
def PartialRemaining : Prop :=
  (∀ K : ℕ, 3 ≤ K → Paper.RowGaps.PartialLVGap K) ∧
  (∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 ≤ ε → ε < ((K:ℝ) - 1) / K → PartialEpsClause K ε)

/-- The proved part of `prop:partial` (c): the `T*` limit for every `K ≥ 2` and the `E*` limit
`π/(4√2) = J_2` for `K = 2`. -/
theorem proved_part :
    (∀ K : ℕ, 2 ≤ K → Tendsto (fun n => (Paper.Partial.Limit.Tstar K n : ℝ) / √((K*n : ℕ) : ℝ))
      atTop (𝓝 (Paper3.Coeff.V K))) ∧
    Paper3.Continuum.Jinf ((2:ℕ):ℝ) = ((π / (4 * √2) : ℝ) : EReal) ∧
    Paper.RowGaps.PartialLVGap 2 :=
  ⟨fun _ hk => Paper.Partial.Depth.exact_depth_limit_bit hk, Paper.Partial.Two.jinf_two,
    Paper.Partial.Two.lvgap_two⟩

/-- With the remaining gap, the `E*` clause holds for every `K ≥ 2`. -/
theorem lvgap_of_remaining (h : PartialRemaining) {K : ℕ} (hk : 2 ≤ K) :
    Paper.RowGaps.PartialLVGap K := by
  rcases Nat.lt_or_ge K 3 with h3 | h3
  · obtain rfl : K = 2 := by omega
    exact Paper.Partial.Two.lvgap_two
  · exact h.1 K h3

end Paper.Partial.Remaining
