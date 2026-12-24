import QueryComplexityLean.Paper3.OneMarkBridge
import QueryComplexityLean.Paper4.PCModel
import QueryComplexityLean.Paper4.Limit

/-!
# Find-one under the promise |x| ∈ {1,2}: the algorithm-level lower bound

Corollary `cor:onetwo` of Paper 4 concerns Find-one (output a marked address) under the
promise that the marked set `x ⊆ [N]` has one or two elements, with one query per round
(m = 1), and the optimal worst-input expected number of queries `E*_N` of zero-error
algorithms. This module defines that optimum in the bit-query model of
`PartialSearch.Quantum` with the set-membership oracle of `PC.Model` and proves the lower
half of the corollary's leading constant for it, unconditionally:

* `SetLasVegas`: zero-error Las Vegas runs for a set-valued input with the relation
  "output an element of the marked set": a common unit start state, then rounds of an
  instrument (`Channel`), one oracle call (`setCall`) and an isometric split into a live
  register and a halted register whose answer register is zero on wrong answers.
  `c` bounds the expected query count `∑ₜ ‖u t z‖²` on every input `z`.
* `findOneOpt N`: the extended-real infimum of `c` over all such runs on complete
  separable workspaces, for the inputs `Input N` (subsets of `Fin N` of size 1 or 2).
* `restrict`: restricting a run to the singleton inputs, relabelling addresses
  `Fin N ≃ Fin N × Fin 1` and scaling by `1/√N` gives a `OneMark.Bridge.RelLasVegas` run
  for one marked item with output lists `{y}` (singleton restriction).
* `findOne_lower`, `findOneOpt_lower`: every such run has `c ≥ (π/4+1/2-1/N)/β(N)`
  (from `OneMark.Bridge.onemark_b_bit` with r = 1).
* `lower_seq_limit`: that bound divided by `√N` tends to `γ = π/8 + 1/4`.
* `findOneOpt_eventually`: for every `δ > 0`, eventually `(γ-δ)√N ≤ E*_N`
  (so `liminf E*_N/√N ≥ γ`).
* `lower_bound_model`: if `E*_N/√N` converges to `J`, then `γ ≤ J`; this is
  `Paper.OneTwo.lower_bound` with `hOne` and `hRestrict` discharged.
-/

noncomputable section
namespace Paper.OneTwo.Model
open Real Filter Matrix WithLp PartialSearch PartialSearch.Quantum PC.Model
open scoped Topology InnerProductSpace

/-- The inputs of Find-one under the promise |x| ∈ {1,2}. -/
abbrev Input (N : ℕ) := {s : Finset (Fin N) // s.card = 1 ∨ s.card = 2}

/-- The marked set of an input. -/
def marked (N : ℕ) : Input N → Finset (Fin N) := fun z => z.val

section model
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The halted register answers with an element of the marked set: a final instrument
with outcome register `A` has zero component on every wrong outcome. -/
def findAnswers (S : I → Finset A) (h : I → Bits A E) : Prop :=
  ∃ w : I → Bank A (Bits A E), Channel h w ∧ ∀ z y, y ∉ S z → w z y = 0

/-- Zero-error Las Vegas runs with the set-membership bit oracle. `u t` is the live
register before query `t+1`; the start state is a common unit vector. -/
structure SetLasVegas (S : I → Finset A) (u : ℕ → I → Bits A E) (c : ℝ) : Prop where
  init : u 0 ∈ setBitRun S E 0
  next : ∀ t, ∃ w h : I → Bits A E, Channel (u t) w ∧
    Channel (setCall S w) (splitState (u (t+1)) h) ∧ findAnswers S h
  expected : ∀ z, ∃ a : ℝ, HasSum (fun t => ‖u t z‖ ^ 2) a ∧ a ≤ c

end model

/-- The optimal worst-input expected query count `E*_N` of Find-one under |x| ∈ {1,2}. -/
def findOneOpt (N : ℕ) : EReal :=
  sInf {z | ∃ (c : ℝ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E)
    (u : ℕ → Input N → Bits (Fin N) E), SetLasVegas (marked N) u c ∧ z = (c : EReal)}

/-! ## Transport of instruments -/

section transport
variable {X Y E₁ E₂ B₁ B₂ : Type}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  [NormedAddCommGroup B₁] [InnerProductSpace ℂ B₁] [NormedAddCommGroup B₂] [InnerProductSpace ℂ B₂]

/-- An instrument stays an instrument after isometric relabelling of source and target,
restriction of the input set and a common scalar. -/
theorem channel_transport {u : X → E₁} {v : X → B₁} (h : Channel u v)
    (ι₁ : E₁ ≃ₗᵢ[ℂ] E₂) (ι₂ : B₁ ≃ₗᵢ[ℂ] B₂) (f : Y → X) (c : ℂ) :
    Channel (fun y => c • ι₁ (u (f y))) (fun y => c • ι₂ (v (f y))) := by
  obtain ⟨J, hJ, K, ho, hp, hs, he⟩ := h
  let K' : J → E₂ →ₗ[ℂ] B₂ := fun j =>
    (ι₂.toLinearEquiv.toLinearMap.comp (K j)).comp ι₁.symm.toLinearEquiv.toLinearMap
  have hK (j : J) (x : E₂) : K' j x = ι₂ (K j (ι₁.symm x)) := rfl
  refine ⟨J, hJ, K', ?_, ?_, ?_, ?_⟩
  · intro i j hij x y
    rw [hK, hK, LinearIsometryEquiv.inner_map_map]
    exact ho i j hij _ _
  · intro x
    simp only [hK, LinearIsometryEquiv.norm_map]
    have := hp (ι₁.symm x)
    rwa [LinearIsometryEquiv.norm_map] at this
  · intro x
    simp only [hK]
    exact (ι₂.toContinuousLinearEquiv.toContinuousLinearMap.summable (hs (ι₁.symm x)))
  · intro y
    simp only [hK, map_smul, LinearIsometryEquiv.symm_apply_apply]
    have hsum := hs (u (f y))
    rw [← he (f y)]
    have hs2 : Summable (fun j => ι₂ (K j (u (f y)))) :=
      ι₂.toContinuousLinearEquiv.toContinuousLinearMap.summable hsum
    rw [hs2.tsum_const_smul c]
    congr 1
    exact (ι₂.toContinuousLinearEquiv.toContinuousLinearMap.map_tsum hsum).symm

end transport

/-! ## Restriction to the singleton inputs -/

section restrict
variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The singleton input `{x}`. -/
def single (x : Fin N) : Input N := ⟨{x}, Or.inl (Finset.card_singleton x)⟩

/-- Addresses `Fin N` as items `Fin N × Fin 1` of the one-mark model. -/
def toItem (N : ℕ) : Fin N ≃ Item N 1 where
  toFun x := (x, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨a, b⟩ := p
    simp only [Prod.mk.injEq, true_and]
    exact (Fin.fin_one_eq_zero b).symm

lemma toItem_symm (p : Item N 1) : (toItem N).symm p = p.1 := rfl

/-- The relabelling of the bit workspace. -/
def relab (N : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Bits (Fin N) E ≃ₗᵢ[ℂ] Bits (Item N 1) E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ (Bank Bool E) (toItem N)

lemma relab_apply (v : Bits (Fin N) E) (p : Item N 1) : relab N E v p = v p.1 := by
  simp [relab, LinearIsometryEquiv.piLpCongrLeft_apply, toItem_symm]

/-- The relabelling of a split register. -/
def relab2 (N : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    PiLp 2 (fun _ : Bool => Bits (Fin N) E) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Bool => Bits (Item N 1) E) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => relab N E

lemma relab2_apply (v : PiLp 2 (fun _ : Bool => Bits (Fin N) E)) (b : Bool) :
    relab2 N E v b = relab N E (v b) := by
  simp [relab2, LinearIsometryEquiv.piLpCongrRight_apply]

/-- The relabelling of an answer register. -/
def relab3 (N : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Bank (Fin N) (Bits (Fin N) E) ≃ₗᵢ[ℂ] Bank (Fin N) (Bits (Item N 1) E) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => relab N E

lemma relab3_apply (v : Bank (Fin N) (Bits (Fin N) E)) (y : Fin N) :
    relab3 N E v y = relab N E (v y) := by
  simp [relab3, LinearIsometryEquiv.piLpCongrRight_apply]

/-- The scale between unit inputs and the one-mark convention `‖u x‖² = 1/N`. -/
def sc (N : ℕ) : ℂ := ((√(1/(N:ℝ)) : ℝ) : ℂ)

lemma norm_sc_sq (v : E) : ‖sc N • v‖ ^ 2 = (1/(N:ℝ)) * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, sc, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

/-- The restricted run on the one-mark items. -/
def restrict (u : ℕ → Input N → Bits (Fin N) E) : ℕ → BitLive N 1 E :=
  fun t p => sc N • relab N E (u t (single p.1))

lemma call_restrict (w : Input N → Bits (Fin N) E) (p : Item N 1) :
    bitCall (fun q => sc N • relab N E (w (single q.1))) p =
      sc N • relab N E (setCall (marked N) w (single p.1)) := by
  ext i b
  have hi : (i.1 ∈ marked N (single p.1)) ↔ i = p := by
    simp only [marked, single, Finset.mem_singleton]
    constructor
    · intro h
      exact Prod.ext h (Subsingleton.elim _ _)
    · intro h
      rw [h]
  simp only [bitCall, setCall, PiLp.smul_apply, relab_apply]
  by_cases h : i = p
  · have h' : i.1 ∈ marked N (single p.1) := hi.mpr h
    simp only [h, if_true]
    rw [h] at h'
    simp [h']
  · simp [h, (show i.1 ∉ marked N (single p.1) from fun h' => h (hi.mp h'))]

lemma split_restrict (u h : Input N → Bits (Fin N) E) (p : Item N 1) :
    splitState (fun q => sc N • relab N E (u (single q.1)))
        (fun q => sc N • relab N E (h (single q.1))) p =
      sc N • relab2 N E (splitState u h (single p.1)) := by
  ext b : 1
  rw [PiLp.smul_apply, relab2_apply]
  cases b <;> simp [splitState]

/-- Singleton restriction: a Find-one run under |x| ∈ {1,2} restricts to a one-mark run
with output lists `{y}` and worst-input expected cost `c`. -/
theorem restrict_lv (hN : 1 ≤ N) {u : ℕ → Input N → Bits (Fin N) E} {c : ℝ}
    (hu : SetLasVegas (marked N) u c) :
    OneMark.Bridge.RelLasVegas (fun y : Fin N => ({(toItem N) y} : Finset (Item N 1)))
      (restrict u) c := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu.init
    rw [bitRun]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [restrict, h1 (single i.1) (single j.1)]
    · rw [restrict, norm_sc_sq, LinearIsometryEquiv.norm_map, h2]
      push_cast
      ring
  · intro t
    obtain ⟨w, h, hw, hs, ha⟩ := hu.next t
    obtain ⟨wa, hwa, hz⟩ := ha
    refine ⟨fun q => sc N • relab N E (w (single q.1)),
      fun q => sc N • relab N E (h (single q.1)), ?_, ?_, ?_⟩
    · exact channel_transport hw (relab N E) (relab N E) (fun q : Item N 1 => single q.1) (sc N)
    · have ht := channel_transport hs (relab N E) (relab2 N E)
        (fun q : Item N 1 => single q.1) (sc N)
      have e1 : (fun y : Item N 1 => sc N • relab N E (setCall (marked N) w (single y.1))) =
          bitCall (fun q => sc N • relab N E (w (single q.1))) :=
        funext fun p => (call_restrict w p).symm
      have e2 : (fun y : Item N 1 => sc N • relab2 N E (splitState (u (t+1)) h (single y.1))) =
          splitState (restrict u (t+1)) (fun q => sc N • relab N E (h (single q.1))) :=
        funext fun p => (split_restrict (u (t+1)) h p).symm
      rw [e1, e2] at ht
      exact ht
    · refine ⟨fun q => sc N • relab3 N E (wa (single q.1)), ?_, ?_⟩
      · exact channel_transport hwa (relab N E) (relab3 N E)
          (fun q : Item N 1 => single q.1) (sc N)
      · intro x y hxy
        have hy : y ∉ marked N (single x.1) := by
          simp only [marked, single, Finset.mem_singleton]
          intro h
          apply hxy
          rw [Finset.mem_singleton]
          exact Prod.ext (by simp [toItem, h]) (Subsingleton.elim _ _)
        show sc N • relab3 N E (wa (single x.1)) y = 0
        rw [relab3_apply, hz _ _ hy, map_zero, smul_zero]
  · intro x
    obtain ⟨a, ha, hle⟩ := hu.expected (single x.1)
    refine ⟨(1/(N:ℝ)) * a, ?_, ?_⟩
    · have := ha.mul_left (1/(N:ℝ))
      convert this using 2 with t
      rw [restrict, norm_sc_sq, LinearIsometryEquiv.norm_map]
    · rw [show ((1:ℕ):ℝ) * (N:ℝ) = N by push_cast; ring, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hle hNr.le

end restrict

/-! ## The lower bound -/

/-- The cor:onemark bound for one marked item among `N`. -/
def lowerSeq (N : ℕ) : ℝ := (π/4 + 1/2 - 1/(N:ℝ)) / OneMark.beta N

/-- Every zero-error Find-one algorithm under |x| ∈ {1,2} with worst-input expected
query count at most `c` has `c ≥ (π/4+1/2-1/N)/β(N)`. -/
theorem findOne_lower {N : ℕ} (hN : 2 ≤ N) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u : ℕ → Input N → Bits (Fin N) E} {c : ℝ}
    (hu : SetLasVegas (marked N) u c) : lowerSeq N ≤ c := by
  have hv := restrict_lv (by omega) hu
  have hN' : 2 ≤ N * 1 := by omega
  have h := OneMark.Bridge.onemark_b_bit (k := N) (n := 1) (r := 1) hN' (by omega)
    (fun y : Fin N => ({(toItem N) y} : Finset (Item N 1)))
    (fun y => by rw [Finset.card_singleton]) hv
  simpa [lowerSeq] using h

theorem findOneOpt_lower {N : ℕ} (hN : 2 ≤ N) : ((lowerSeq N : ℝ) : EReal) ≤ findOneOpt N := by
  apply le_sInf
  rintro z ⟨c, E, _, _, _, _, u, hu, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (findOne_lower hN hu)

/-- The bound divided by `√N` tends to `γ = π/8 + 1/4`. -/
theorem lower_seq_limit :
    Tendsto (fun N : ℕ => lowerSeq N / √(N:ℝ)) atTop (𝓝 (π/8 + 1/4)) := by
  have hnum : Tendsto (fun N : ℕ => π/4 + 1/2 - 1/(N:ℝ)) atTop (𝓝 (π/4 + 1/2)) := by
    have h0 : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := π/4 + 1/2)).sub h0
  have ht := hnum.div OneMark.beta_limit (by norm_num)
  rw [show π/8 + 1/4 = (π/4 + 1/2)/2 by ring]
  apply ht.congr'
  exact Eventually.of_forall fun N => by simp only [Pi.div_apply, lowerSeq, div_div]

/-- `liminf E*_N/√N ≥ γ`: for every `δ > 0`, eventually `(γ-δ)√N ≤ E*_N`. -/
theorem findOneOpt_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (((π/8 + 1/4 - δ) * √(N:ℝ) : ℝ) : EReal) ≤ findOneOpt N := by
  have h1 := (lower_seq_limit.eventually (Ioi_mem_nhds (show π/8 + 1/4 - δ < π/8 + 1/4 by linarith)))
  filter_upwards [h1, eventually_ge_atTop 2] with N hN h2
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (findOneOpt_lower h2)
  have hs : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))
  have := (lt_div_iff₀ hs).mp hN
  exact this.le

/-- Corollary `cor:onetwo`, lower bound: if the optimum `E*_N` (finite for large `N`) has
the scaled limit `J`, then `J ≥ γ = π/8 + 1/4`. The hypotheses `hOne` and `hRestrict`
of `Paper.OneTwo.lower_bound` are discharged with `one = lowerSeq`. -/
theorem lower_bound_model (both : ℕ → ℝ) (J : ℝ)
    (hE : ∀ᶠ N : ℕ in atTop, findOneOpt N = (both N : EReal))
    (hBoth : Tendsto (fun n => both n / √(n:ℝ)) atTop (𝓝 J)) :
    π/8 + 1/4 ≤ J := by
  refine Paper.OneTwo.lower_bound lowerSeq both J lower_seq_limit hBoth ?_
  filter_upwards [hE, eventually_ge_atTop 2] with N h1 h2
  have := findOneOpt_lower h2
  rw [h1] at this
  exact EReal.coe_le_coe_iff.mp this

end Paper.OneTwo.Model
