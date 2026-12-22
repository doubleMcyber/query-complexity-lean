import QueryComplexityLean.Paper3.OneStep
import QueryComplexityLean.Paper3.PartialSearch

/-!
# Paper 3, the bit-query Las Vegas model and the full Gram budgets

`PartialSearch.Quantum.BitLasVegas` is the operational Las Vegas model (complex
separable workspaces, countable instruments, the address/bit oracle, a halted
register split off after each call with an exact readout). `Paper3.LV.budgets` is
the full real Gram program of `Checks`.

* `bit_budget`: every bit-query Las Vegas run with worst-input expected cost at
  most c gives c ∈ budgets.
* `budget_bit`: every budget is the cost bound of a bit-query Las Vegas run on a
  finite-dimensional workspace.
* `algCosts_eq`, `lvprogram_bit`: the set of attainable cost bounds is exactly
  `budgets`, and `bitExpectedOpt k n` equals the infimum of the reduced Las Vegas
  program at the canonical parameters.
* `lvktwo_bit`, `lvktwo_bit_answer`: for two blocks the optimal expected cost is attained
  and equals the closed form of `lvktwo`, i.e. `answer (2n)`.
-/

section
open Matrix WithLp Readout Real
open PartialSearch.Quantum (realGram realPSD realSplit freeReal splitGram makeRound matchesGram
  vectors readout_iff unpackLV LasVegas BitLasVegas bitExpectedOpt BitLive Bits Reg Live pack put
  packInner putInner putIso extendChannel sectorToBit bitRun measure Channel splitState run free_iff)
open scoped InnerProductSpace
noncomputable section
namespace Paper3.LV.Bridge

variable {k n : ℕ}

lemma Dfull_phase (b : Item k n) : Dfull (some b) = PartialSearch.phase b := by
  unfold Dfull PartialSearch.phase
  congr 1
  funext i
  by_cases h : i = b
  · subst h; simp
  · simp [h, Ne.symm h]

lemma gram_diag {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : X → E) (i : X) :
    realGram v i i = ‖v i‖ ^ 2 := by
  change (⟪v i, v i⟫_ℂ).re = _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (v i)

lemma split_inner {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u h : X → E)
    (x y : X) : ⟪splitState u h x, splitState u h y⟫_ℂ = ⟪u x, u y⟫_ℂ + ⟪h x, h y⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp [splitState, add_comm]

lemma const_gram {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : X → E} {c : ℝ}
    (h : ∀ x y, ⟪v x, v y⟫_ℂ = (c : ℂ)) (x y : X) : v x = v y := by
  rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ, inner_sub_left, inner_sub_right,
    inner_sub_right, h, h, h, h]
  simp

/-- Lower direction: a sector-model Las Vegas run gives a budget. -/
theorem sector_budget {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : ℕ → Live k n E} {c : ℝ} (hu : LasVegas u c) : c ∈ budgets k n := by
  choose w h hpre hpost hr using hu.next
  refine ⟨fun t => realGram (u t), fun t => realGram (PartialSearch.Quantum.oracle (w t)), ?_,
    fun t => ?_, fun t => ?_, fun i => ?_⟩
  · have h0 := hu.init
    rw [run] at h0
    ext i j
    change (⟪u 0 i, u 0 j⟫_ℂ).re = P0 k n i j
    rw [h0.1 i j]
    rw [show (⟪u 0 j, u 0 j⟫_ℂ).re = ‖u 0 j‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (u 0 j),
      h0.2 j]
    simp [P0, mul_comm]
  · obtain ⟨h1, h2⟩ := realSplit (w t)
    refine ⟨fun s => realGram (fun x => w t x s), fun s => realPSD _, ?_, ?_⟩
    · rw [Fintype.sum_option]
      change _ = realGram (u t)
      rw [freeReal (hpre t)]
      exact h1.symm
    · rw [Fintype.sum_option, Dfull_none, Matrix.one_mul, Matrix.mul_one]
      simp only [Dfull_phase]
      exact h2.symm
  · refine ⟨realGram (h t), (outputs_iff _).mpr ⟨realPSD _, fun i j hij => ?_⟩, ?_⟩
    · simp [realGram, (readout_iff (h t)).mp (hr t) i j hij]
    · exact (freeReal (hpost t)).trans (splitGram _ _)
  · obtain ⟨a, ha, hb⟩ := hu.expected i
    have hN : 0 < (k:ℝ) * n := by
      have : 0 < k := by
        by_contra hk
        simp only [not_lt, nonpos_iff_eq_zero] at hk
        subst hk
        exact i.1.elim0
      have : 0 < n := by
        by_contra hn
        simp only [not_lt, nonpos_iff_eq_zero] at hn
        subst hn
        exact i.2.elim0
      positivity
    refine ⟨(k:ℝ) * n * a, ?_, ?_⟩
    · rw [le_div_iff₀ (by rw [mul_comm]; exact hN)] at hb
      linarith [mul_comm (k:ℝ) n]
    · simpa only [gram_diag] using ha.mul_left ((k:ℝ) * n)

/-- Lower direction for the bit-query model. -/
theorem bit_budget {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : ℕ → BitLive k n E} {c : ℝ} (hu : BitLasVegas u c) : c ∈ budgets k n :=
  sector_budget (unpackLV hu)

/-- Bit-query vectors in a finite-dimensional workspace with a prescribed real PSD Gram matrix. -/
lemma bitVectors {G : Full k n} (hG : G.PosSemidef) (j : Item k n) :
    ∃ v : Item k n → Bits (Item k n) (EuclideanSpace ℂ (Item k n)),
      ∀ x y, ⟪v x, v y⟫_ℂ = (G x y : ℂ) := by
  obtain ⟨a, ha⟩ := vectors hG
  refine ⟨fun x => pack j (put (none : Option (Item k n)) (a x)), fun x y => ?_⟩
  rw [packInner, putInner, ha]

/-- Upper direction: every budget is the cost bound of a bit-query Las Vegas run. -/
theorem budget_bit (hk : 2 ≤ k) (hn : 2 ≤ n) {d : ℝ} (hd : d ∈ budgets k n) :
    ∃ u : ℕ → BitLive k n (EuclideanSpace ℂ (Item k n)), BitLasVegas u d := by
  obtain ⟨X, Y, h0, hq, hf, hc⟩ := hd
  let j : Item k n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hX : ∀ t, (X t).PosSemidef := fun t => by
    obtain ⟨G, hg, he, _⟩ := hq t
    rw [← he]; exact posSemidef_sum _ fun b _ => hg b
  choose u hu using fun t => bitVectors (hX t) j
  have hround : ∀ t, ∃ w : Item k n → Reg (Item k n) (EuclideanSpace ℂ (Item k n)),
      matchesGram w (X t) ∧ matchesGram (PartialSearch.Quantum.oracle w) (Y t) := fun t => by
    obtain ⟨G, hg, hgX, hgY⟩ := hq t
    obtain ⟨w, h1, h2⟩ := makeRound (G none) (fun b => G (some b)) (hg none) (fun b => hg (some b))
    refine ⟨w, ?_, ?_⟩
    · rw [← hgX, Fintype.sum_option]; exact h1
    · rw [← hgY, Fintype.sum_option, Dfull_none, Matrix.one_mul, Matrix.mul_one]
      simp only [Dfull_phase]
      exact h2
  choose w hw1 hw2 using hround
  choose F hF hYF using hf
  choose h hh using fun t => bitVectors ((outputs_iff _).mp (hF t)).1 j
  have hN : 0 < (k:ℝ) * n := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  refine ⟨u, ⟨?_, fun t => ⟨fun x => pack j (w t x), h t, ?_, ?_, ?_⟩, fun x => ?_⟩⟩
  · rw [bitRun]
    have hc0 : ∀ x y, ⟪u 0 x, u 0 y⟫_ℂ = ((1 / ((k:ℝ) * n) : ℝ) : ℂ) := fun x y => by
      rw [hu 0 x y, h0]; simp [P0]
    refine ⟨const_gram hc0, fun i => ?_⟩
    have hi := congrArg Complex.re (hc0 i i)
    rw [Complex.ofReal_re] at hi
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u 0 i)]
    change (⟪u 0 i, u 0 i⟫_ℂ).re = _
    rw [hi, mul_comm]
  · exact extendChannel (LinearIsometry.id) ((free_iff _ _).mpr fun x y => by
      rw [hu t x y, packInner, hw1 t x y])
  · have hfree : PartialSearch.Quantum.Free (PartialSearch.Quantum.oracle (w t))
        (splitState (u (t+1)) (h t)) := (free_iff _ _).mpr fun x y => by
      rw [split_inner, hw2 t x y, hu (t+1) x y, hh t x y, hYF t]
      simp
    exact extendChannel (putIso (X := Bool) false) ((sectorToBit j (w t)).2.seq hfree)
  · have hread : PartialSearch.Quantum.readout (h t) := (readout_iff (h t)).mpr fun x y hxy => by
      rw [hh t x y, ((outputs_iff _).mp (hF t)).2 x y hxy]; simp
    obtain ⟨v, hv, hz⟩ := hread
    exact ⟨v, extendChannel (putIso j.1) hv, hz⟩
  · obtain ⟨b, hb, hs⟩ := hc x
    have hn2 : ∀ t, ‖u t x‖ ^ 2 = X t x x := fun t => by
      have hi := congrArg Complex.re (hu t x x)
      rw [Complex.ofReal_re] at hi
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u t x)]
      exact hi
    refine ⟨b / ((k:ℝ) * n), ?_, ?_⟩
    · simp only [hn2]
      have := hs.div_const ((k:ℝ) * n)
      simpa only [mul_div_cancel_left₀ _ hN.ne'] using this
    · rw [mul_comm (n:ℝ) k]
      exact div_le_div_of_nonneg_right hb hN.le

/-- The worst-input expected cost bounds of bit-query Las Vegas algorithms. -/
def algCosts (k n : ℕ) : Set ℝ :=
  {c | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E)
    (u : ℕ → BitLive k n E), BitLasVegas u c}

theorem algCosts_eq (hk : 2 ≤ k) (hn : 2 ≤ n) : algCosts k n = budgets k n := by
  ext c
  constructor
  · rintro ⟨E, hE, hI, _, _, u, hu⟩
    let _ := hE
    let _ := hI
    exact bit_budget hu
  · intro hc
    obtain ⟨u, hu⟩ := budget_bit hk hn hc
    exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, u, hu⟩

theorem bitExpectedOpt_eq (hk : 2 ≤ k) (hn : 2 ≤ n) :
    bitExpectedOpt k n = sInf ((fun c : ℝ => (c : EReal)) '' budgets k n) := by
  rw [← algCosts_eq hk hn]
  unfold bitExpectedOpt algCosts
  congr 1
  ext z
  constructor
  · rintro ⟨c, E, hE, hI, hC, hS, u, hu, rfl⟩
    exact ⟨c, ⟨E, hE, hI, hC, hS, u, hu⟩, rfl⟩
  · rintro ⟨c, ⟨E, hE, hI, hC, hS, u, hu⟩, rfl⟩
    exact ⟨c, E, hE, hI, hC, hS, u, hu, rfl⟩

lemma sInf_budgets (hk : 2 ≤ k) (hn : 2 ≤ n) :
    sInf ((fun c : ℝ => (c : EReal)) '' budgets k n) =
      sInf ((fun c : ℝ => (c : EReal)) ''
        costs (√((k:ℝ)-1)) (1/√((k:ℝ)*n)) (Paper3.Finite.dir k ((k:ℝ)*n))) := by
  apply le_antisymm
  · apply sInf_le_sInf
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, (budget_iff_canonical hk hn).mpr ⟨c, hc, le_rfl⟩, rfl⟩
  · apply le_sInf
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc, hca⟩ := (budget_iff_canonical hk hn).mp ha
    have hm : ((c : ℝ) : EReal) ∈ (fun c : ℝ => (c : EReal)) ''
        costs (√((k:ℝ)-1)) (1/√((k:ℝ)*n)) (Paper3.Finite.dir k ((k:ℝ)*n)) := ⟨c, hc, rfl⟩
    exact (sInf_le hm).trans (EReal.coe_le_coe_iff.mpr hca)

/-- prop:lvprogram for algorithms: the optimal worst-input expected bit-query cost equals the
infimum of the reduced Las Vegas program at the canonical parameters (in the extended reals). -/
theorem lvprogram_bit (hk : 2 ≤ k) (hn : 2 ≤ n) :
    bitExpectedOpt k n = sInf ((fun c : ℝ => (c : EReal)) ''
      costs (√((k:ℝ)-1)) (1/√((k:ℝ)*n)) (Paper3.Finite.dir k ((k:ℝ)*n))) :=
  (bitExpectedOpt_eq hk hn).trans (sInf_budgets hk hn)

theorem algCosts_isLeast {v : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (h : IsLeast (budgets k n) v) :
    IsLeast (algCosts k n) v ∧ bitExpectedOpt k n = (v : EReal) := by
  rw [algCosts_eq hk hn]
  refine ⟨h, ?_⟩
  rw [bitExpectedOpt_eq hk hn]
  apply le_antisymm
  · have hm : ((v : ℝ) : EReal) ∈ (fun c : ℝ => (c : EReal)) '' budgets k n := ⟨v, h.1, rfl⟩
    exact sInf_le hm
  · apply le_sInf
    rintro _ ⟨a, ha, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h.2 ha)

/-- thm:lvktwo for algorithms: for two blocks the optimal worst-input expected bit-query cost
is attained and equals the closed form. -/
theorem lvktwo_bit {n : ℕ} (hn : 2 ≤ n) :
    let N := 2*(n:ℝ)
    let β := arcsin (√(2/N))
    let t := ⌊π/(4*β)⌋₊
    IsLeast (algCosts 2 n) ((t:ℝ)+cos (2*β*t)/sin (2*β)) ∧
      bitExpectedOpt 2 n = (((t:ℝ)+cos (2*β*t)/sin (2*β) : ℝ) : EReal) := by
  intro N β t
  exact algCosts_isLeast le_rfl hn (lvktwo_full_unconditional hn)

/-- thm:lvktwo for algorithms, stated with `answer` so that `lv_fraction` (through
`lvTime` and `expectation`), `lvktwo_N` and `lv_asymptotics` apply to the bit-model optimum
directly: E*(2n, 2) = answer (2n), and it is attained. -/
theorem lvktwo_bit_answer {n : ℕ} (hn : 2 ≤ n) :
    IsLeast (algCosts 2 n) (answer (2*n)) ∧ bitExpectedOpt 2 n = (answer (2*n) : EReal) := by
  apply algCosts_isLeast le_rfl hn
  have h := lvktwo_N (N := 2*n) (by omega)
  have hb (a : ℝ) := budget_iff (a := a) (le_refl 2) hn (oneStep_two hn)
  push_cast at h
  norm_num only [Nat.cast_ofNat, show (2:ℝ)-1 = 1 by norm_num, Real.sqrt_one] at hb
  exact ⟨(hb _).mpr ⟨_, h.1, le_rfl⟩, fun a ha => by
    obtain ⟨c, hc, hca⟩ := (hb a).mp ha
    exact (h.2 hc).trans hca⟩

open Filter Topology in
/-- The error and limit clauses of thm:lvktwo along N = 2n, the sizes for which
`lvktwo_bit_answer` identifies `answer (2n)` with the bit-model optimum E*(2n, 2). -/
theorem lvktwo_bit_asymptotics :
    (∀ᶠ n : ℕ in atTop, |answer (2*n) - π/(4*arcsin (√(2/((2*n : ℕ) : ℝ))))| ≤
      32/((2*n : ℕ) : ℝ)) ∧
    Tendsto (fun n : ℕ => answer (2*n)/√((2*n : ℕ) : ℝ)) atTop (𝓝 (π/(4*√2))) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by simp only [id]; omega) tendsto_id
  exact ⟨ht.eventually lv_asymptotics.1, lv_asymptotics.2.comp ht⟩

/-- The fraction and C₀ clauses of thm:lvktwo for the bit-model optimum E*(2n, 2):
with b = 2 arcsin(√2/√(2n)), t = ⌊π/(2b)⌋ and θ = π/(2b) - t, the optimum equals `answer (2n)`,
θ ≤ answer (2n) - t ≤ θ b / sin b, and cos (b t) ∈ [0, sin b). -/
theorem lvktwo_bit_fraction {n : ℕ} (hn : 2 ≤ n) :
    let b := 2*arcsin (√2*(1/√((2*n : ℕ) : ℝ)))
    let t := ⌊π/(2*b)⌋₊
    let θ := π/(2*b)-(t:ℝ)
    PartialSearch.Quantum.bitExpectedOpt 2 n = (answer (2*n) : EReal) ∧
    θ ≤ answer (2*n) - t ∧ answer (2*n) - t ≤ θ*b/sin b ∧ cos (b*t) ∈ Set.Ico 0 (sin b) := by
  intro b t θ
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (4:ℝ) ≤ ((2*n : ℕ) : ℝ) := by push_cast; linarith
  have hsN : (2:ℝ) ≤ √((2*n : ℕ) : ℝ) := by
    have h := Real.sqrt_le_sqrt hN
    rwa [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hx : √2*(1/√((2*n : ℕ) : ℝ)) ≤ √2/2 := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsN
  have hsq : 0 < √((2*n : ℕ) : ℝ) := by linarith
  have hxpos : 0 < √2*(1/√((2*n : ℕ) : ℝ)) := mul_pos (by positivity) (one_div_pos.mpr hsq)
  have hb0 : 0 < b := mul_pos two_pos (Real.arcsin_pos.mpr hxpos)
  have hb1 : b ≤ π/2 := by
    have h := Real.arcsin_le_arcsin hx
    rw [← Real.sin_pi_div_four, Real.arcsin_sin (x := π/4) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])] at h
    show 2*arcsin _ ≤ π/2
    linarith
  exact ⟨(lvktwo_bit_answer hn).2, (lv_fraction hb0 hb1).1, (lv_fraction hb0 hb1).2,
    C0_range hb0 hb1⟩

end Paper3.LV.Bridge
end
end
