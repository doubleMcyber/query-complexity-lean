import QueryComplexityLean.Paper3.Relaxed
import QueryComplexityLean.Paper4.PartialTwo

/-!
# The exact remaining gap of `prop:partial` (c)

The `T*` clause is proved for every `K ≥ 2` (`Paper.Partial.Depth.exact_depth_limit_bit`) and the
`E*` clause is proved for `K = 2` (`Paper.Partial.Two.lvgap_two`). What remains is the `E*`
clause for `K ≥ 3` (`Paper.RowGaps.PartialLVGap K`) and the `T_ε` clause at the bit level with
Paper 3's value `V_K(ε)` (`PartialEpsClause K ε` below) for `ε > 0`; the case `ε = 0` is the `T*`
clause (`epsClause_zero`). The definitions `BitEps`, `TepsBit`, `VKeps` and `PartialEpsClause` are
the block proposed in finding D1 of the blind review (`lean_p4rev_1224/REVIEW.md`), with the output
register of `BitEps` corrected to that of `PartialSearch.Quantum.measure` (review
`lean_p4brev_1224`); the existing weaker `Paper.RowGaps.PartialEpsGap` is left as it is.
-/

noncomputable section
namespace Paper.Partial.Remaining
open Filter Set
open scoped Topology Real

section EpsClause
open PartialSearch PartialSearch.Quantum

/-- Bounded-error bit-query algorithms with `T` queries for partial search: after the final
instrument, every input names a wrong block with probability at most `ε`. The instrument has the
output register of `PartialSearch.Quantum.measure` (one copy of the full register per block), so
`BitEps K n 0 T ↔ BitExact K n T` for `K, n ≥ 1`. -/
def BitEps (K n : ℕ) (ε : ℝ) (T : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E),
    ∃ u ∈ bitRun K n E T, ∃ w : Item K n → Bank (Fin K) (Bits (Item K n) E), Channel u w ∧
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

/-! The `ε = 0` instance: `T_0 = T*` and `V_K(0) = V_K`. -/

theorem bitEps_zero_iff {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) (T : ℕ) :
    BitEps K n 0 T ↔ BitExact K n T := by
  constructor
  · rintro ⟨E, i1, i2, i3, i4, u, hu, w, hw, hε⟩
    refine ⟨E, i1, i2, i3, i4, u, hu, w, hw, ?_⟩
    intro i j hj
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hK' : (0:ℝ) < K := by exact_mod_cast hK
    have hpos : (0:ℝ) < (n:ℝ) * K := mul_pos hn' hK'
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i.1), ‖w i j‖^2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hs : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i.1), ‖w i j‖^2 = 0 := by
      have := hε i
      by_contra h
      have hp : 0 < ∑ j ∈ Finset.univ.filter (fun j => j ≠ i.1), ‖w i j‖^2 :=
        lt_of_le_of_ne hnn (Ne.symm h)
      have := mul_pos hpos hp
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖w i j‖)).mp hs j
      (by simp [hj])
    simpa using h0
  · rintro ⟨E, i1, i2, i3, i4, u, hu, w, hw, hex⟩
    refine ⟨E, i1, i2, i3, i4, u, hu, w, hw, fun i => ?_⟩
    have : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i.1), ‖w i j‖^2 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hex i j (Finset.mem_filter.mp hj).2]
        simp
    rw [this]
    simp

theorem tepsBit_zero {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    TepsBit K n 0 = Paper.Partial.Limit.Tstar K n := by
  unfold TepsBit Paper.Partial.Limit.Tstar
  congr 1
  ext T
  exact bitEps_zero_iff hK hn T

theorem vkeps_zero {K : ℕ} (hk : 2 ≤ K) : VKeps K 0 = Paper3.Coeff.V K := by
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have he' : (0:ℝ) < ((K:ℝ) - 1) / K := div_pos (by linarith) (by linarith)
  have hnu : Paper3.Relaxed.nu (K:ℝ) 0 = 0 := by simp [Paper3.Relaxed.nu]
  have hV := Paper3.Relaxed.Veps (k := (K:ℝ)) (ε := 0) hk' le_rfl he'
  obtain ⟨_, h2, _, _, h5⟩ := hV
  simp only [hnu] at h2
  have hcond : (0:ℝ) ≤ ((K:ℝ) - 2) / ((K:ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  obtain ⟨hmem, hmin⟩ := h2 hcond
  have hl : IsLeast (Paper3.Relaxed.time (K:ℝ) 0 '' Set.Icc 0 (Paper3.Relaxed.hi (K:ℝ) 0))
      (Paper3.Relaxed.time (K:ℝ) 0 (Paper3.Relaxed.opt (K:ℝ) 0)) := by
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    by_cases h : c = Paper3.Relaxed.opt (K:ℝ) 0
    · rw [h]
    · exact (hmin c hc h).le
  unfold VKeps
  rw [hnu, hl.csInf_eq, h5]
  rfl

/-- The `ε = 0` instance of the `T_ε` conjunct of `PartialRemaining` is already a theorem. -/
theorem epsClause_zero {K : ℕ} (hk : 2 ≤ K) : PartialEpsClause K 0 := by
  unfold PartialEpsClause
  rw [vkeps_zero hk]
  refine (Paper.Partial.Depth.exact_depth_limit_bit hk).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [tepsBit_zero (by omega) hn]

end EpsClause

/-- The exact remaining gap of `prop:partial` (c): the `E*` clause for `K ≥ 3` and the `T_ε`
clause for `K ≥ 2` and `0 < ε < (K-1)/K` (the case `ε = 0` is `epsClause_zero`). Not proved. -/
def PartialRemaining : Prop :=
  (∀ K : ℕ, 3 ≤ K → Paper.RowGaps.PartialLVGap K) ∧
  (∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ε < ((K:ℝ) - 1) / K → PartialEpsClause K ε)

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

/-- With the remaining gap, the `T_ε` clause holds for every `K ≥ 2` and `0 ≤ ε < (K-1)/K`. -/
theorem epsClause_of_remaining (h : PartialRemaining) {K : ℕ} (hk : 2 ≤ K) {ε : ℝ}
    (he : 0 ≤ ε) (he' : ε < ((K:ℝ) - 1) / K) : PartialEpsClause K ε := by
  rcases he.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact epsClause_zero hk
  · exact h.2 K hk ε hpos he'

end Paper.Partial.Remaining
