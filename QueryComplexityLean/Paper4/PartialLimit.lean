import QueryComplexityLean.Paper3.Checks
import QueryComplexityLean.Paper3.PartialSearch
import QueryComplexityLean.Paper4.TheoremB

/-!
# Partial search as an instance of Theorem B: zero-error depth and readout

Paper 4, Proposition `prop:partial` (c): Theorem B(c) gives the limit of `T*/√N` as the value
of the continuum problem with readout set the line `p₁ = (K-1)p₀`, given the crossing
condition (X); the readout error for depth with error is `(√(K-1)a₀ - a₁)²/K`.

Paper 3's Lean development provides the finite program of partial search with `K` blocks of
size `n` (`N = Kn`): the level-mass reachable sets `PartialSearch.reach D t` with the oracle
reflection `D = reflM (query K (nK))`, and the exact reduction from bit-query algorithms
(`PartialSearch.Quantum.bitExact_iff`, `reduction`, `scoreZero`). This module

* proves that an exact bit-query algorithm with `T` queries exists if and only if the
  level program reaches the readout line in `T` rounds (`bitExact_iff_reach`), so the
  least exact depth `Tstar K n` is the zero-error depth of Theorem B(c) for these sets;
* checks the structural hypotheses of Steps 4 and 5 for these sets (they lie in the
  simplex, contain the segment from `e₀` to each point, and the readout line is closed);
* derives the zero-error depth limit `Tstar K n / √(Kn) → V(R)` from Theorem B(a) for these
  sets and the crossing condition (X) (`exact_depth_limit`), and the lower bound
  `liminf ≥ V(R)` from Theorem B(a) alone (`exact_depth_lower`);
* restates Paper 3's optimal block readout (`Readout.readout`) as the readout error
  `(√(K-1)√p₀ - √p₁)²/K` of Gram data with level masses `p` (`readout_error`), whose zero set
  in the simplex is the readout line (`err_zero_iff`).

Theorem B(a) for partial search (convergence of the reachable sets to the continuum
reachable sets of the star generator) is a hypothesis here; it is not proved.
-/

noncomputable section
namespace Paper.Partial.Limit
open Filter Set Matrix PartialSearch PartialSearch.Quantum Paper.ThmB
open scoped Topology

variable (K : ℕ)

/-- The oracle reflection of the level program for block size `n`. -/
def D (n : ℕ) : PartialSearch.M := reflM (query K ((n:ℝ)*K))

/-- The finite reachable level-mass sets, indexed by the block size `n`. -/
def RN (n T : ℕ) : Set PartialSearch.V := reach (D K n) T

/-- The scale `√N`, `N = Kn`. -/
def σ (n : ℕ) : ℝ := √((K:ℝ) * n)

/-- The readout line `p₁ = (K-1)p₀` (the zero-error readout set of the level program). -/
def R : Set PartialSearch.V := {p | p 1 = ((K:ℝ)-1) * p 0}

/-- The simplex of level masses. -/
def Δ : Set PartialSearch.V := {p | 0 ≤ p ∧ ∑ i, p i = 1}

/-- The least depth of an exact bit-query algorithm for partial search. -/
def Tstar (n : ℕ) : ℕ := sInf {T | BitExact K n T}

variable {K}

theorem R_closed : IsClosed (R K) :=
  isClosed_eq (continuous_apply 1) (continuous_const.mul (continuous_apply 0))

theorem Δ_compact : IsCompact (Δ : Set PartialSearch.V) := by
  have hb : Δ ⊆ Set.Icc (0 : PartialSearch.V) 1 := by
    rintro p ⟨h0, hs⟩
    refine ⟨h0, fun i => ?_⟩
    have := Finset.single_le_sum (f := p) (fun j _ => h0 j) (Finset.mem_univ i)
    simp only [Pi.one_apply]
    linarith
  refine isCompact_Icc.of_isClosed_subset ?_ hb
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)

theorem mirror (hk : 2 ≤ K) {n : ℕ} (hn : 2 ≤ n) : Mirror (D K n) :=
  (levels hk hn).mirror

/-- Exact reduction in reachable-set form. -/
theorem bitExact_iff_reach (hk : 2 ≤ K) {n : ℕ} (hn : 2 ≤ n) (T : ℕ) :
    BitExact K n T ↔ ∃ p ∈ RN K n T, p ∈ R K := by
  rw [bitExact_iff hk hn, reduction hk hn]
  exact scoreZero (mirror hk hn) (by exact_mod_cast hk : (2:ℝ) ≤ K) T

theorem RN_sub (hk : 2 ≤ K) {n : ℕ} (hn : 2 ≤ n) (T : ℕ) : RN K n T ⊆ Δ :=
  fun _ hp => reachableMass (mirror hk hn) hp

theorem RN_mono (hk : 2 ≤ K) {n : ℕ} (hn : 2 ≤ n) {T T' : ℕ} (h : T ≤ T') :
    RN K n T ⊆ RN K n T' := by
  intro p hp
  induction h with
  | refl => exact hp
  | step _ ih => exact idle ih (reachableMass (mirror hk hn) ih).1

theorem RN_star (n T : ℕ) (q : PartialSearch.V) (hq : q ∈ RN K n T) :
    segment ℝ start q ⊆ RN K n T := by
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  have h := reachMix hq hb (by linarith)
  rw [show 1 - b = a by linarith, add_comm] at h
  exact h

theorem σ_pos (hk : 2 ≤ K) : ∀ᶠ n : ℕ in atTop, 0 < σ K n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply Real.sqrt_pos.mpr
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  have : (2:ℝ) ≤ K := by exact_mod_cast hk
  positivity

/-- The structural part of `Approx` for partial search, for block sizes `n ≥ 2` (the finite
sets for `n < 2` are replaced by the start vector, which changes no limit). -/
def RN' (K n T : ℕ) : Set PartialSearch.V := if 2 ≤ n then RN K n T else {start}

theorem RN'_eventually : ∀ᶠ n : ℕ in atTop, ∀ T, RN' K n T = RN K n T := by
  filter_upwards [eventually_ge_atTop 2] with n hn T
  simp [RN', hn]

theorem start_mem_Δ : start ∈ (Δ : Set PartialSearch.V) :=
  ⟨startNonneg, by simp [start, Fin.sum_univ_succ]⟩

theorem RN'_sub (hk : 2 ≤ K) (n T : ℕ) : RN' K n T ⊆ Δ := by
  unfold RN'
  split_ifs with hn
  · exact RN_sub hk hn T
  · simpa using start_mem_Δ

theorem RN'_mono (hk : 2 ≤ K) (n : ℕ) {T T' : ℕ} (h : T ≤ T') : RN' K n T ⊆ RN' K n T' := by
  unfold RN'
  split_ifs with hn
  · exact RN_mono hk hn h
  · exact le_rfl

theorem RN'_star (n T : ℕ) (q : PartialSearch.V) (hq : q ∈ RN' K n T) :
    segment ℝ start q ⊆ RN' K n T := by
  unfold RN' at hq ⊢
  split_ifs at hq ⊢ with hn
  · exact RN_star n T q hq
  · rw [mem_singleton_iff] at hq
    subst hq
    rw [segment_same]

/-- Theorem B(a) for partial search, in the form used by Steps 4 and 5: the hypothesis that
the continuum reachable sets `Reach t` are the Hausdorff limits of the finite reachable sets
after `⌊t√(Kn)⌋` rounds (together with closedness and monotonicity of `Reach`). -/
def TheoremBa (K : ℕ) (Reach : ℝ → Set PartialSearch.V) : Prop :=
  (∀ t, IsClosed (Reach t)) ∧ (∀ t, Reach t ⊆ Δ) ∧ (∀ t t', t ≤ t' → Reach t ⊆ Reach t') ∧
  (∀ t, 0 ≤ t → ∀ δ > 0, ∀ᶠ n in atTop, RN' K n (rounds (σ K) t n) ⊆ Metric.thickening δ (Reach t)) ∧
  (∀ t, 0 ≤ t → ∀ p ∈ Reach t, ∃ q : ℕ → PartialSearch.V,
    (∀ᶠ n in atTop, q n ∈ RN' K n (rounds (σ K) t n)) ∧ Tendsto q atTop (𝓝 p))

theorem approx (hk : 2 ≤ K) {Reach : ℝ → Set PartialSearch.V} (h : TheoremBa K Reach) :
    Approx (σ K) Δ (RN' K) Reach where
  scale _ := Real.sqrt_nonneg _
  compact := Δ_compact
  sub := RN'_sub hk
  mono n _ _ h' := RN'_mono hk n h'
  closed := h.1
  reach_sub := h.2.1
  reach_mono := h.2.2.1
  outer := h.2.2.2.1
  inner := h.2.2.2.2

/-- For `n ≥ 2` the least exact depth is the zero-error depth of the finite program. -/
theorem Tstar_eq (hk : 2 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    Tstar K n = zdepth (RN' K) (fun _ => R K) n := by
  unfold Tstar zdepth
  congr 1
  ext T
  simp only [mem_ofPred_eq, bitExact_iff_reach hk hn, RN', if_pos hn]

/-- Theorem B(c) lower half for partial search, from Theorem B(a) alone: for `0 ≤ t < V(R)`,
eventually no exact bit-query algorithm has at most `t√(Kn)` queries. -/
theorem exact_depth_lower (hk : 2 ≤ K) {Reach : ℝ → Set PartialSearch.V}
    (h : TheoremBa K Reach) {t : ℝ} (ht : 0 ≤ t) (hV : t < VR Reach (R K)) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ t * σ K n → ¬ BitExact K n T := by
  have hout : OuterLimit (fun _ => R K) (R K) := by
    intro ρ x p _ hx hconv
    exact R_closed.mem_of_tendsto hconv (Eventually.of_forall hx)
  filter_upwards [zero_lower (approx hk h) hout ht hV, eventually_ge_atTop 2] with n hlow hn T hT hb
  obtain ⟨p, hp, hpR⟩ := (bitExact_iff_reach hk hn T).mp hb
  exact hlow T hT p (by simpa [RN', hn] using hp) hpR

/-- Proposition `prop:partial` (c) for the zero-error depth, given Theorem B(a) for partial
search and the crossing condition (X): `T*(Kn, K)/√(Kn) → V(R)`. -/
theorem exact_depth_limit (hk : 2 ≤ K) {Reach : ℝ → Set PartialSearch.V}
    (h : TheoremBa K Reach) (hX : Crossing Δ Reach (R K) start)
    (hne : (hitTimes Reach (R K)).Nonempty) :
    Tendsto (fun n => (Tstar K n : ℝ) / σ K n) atTop (𝓝 (VR Reach (R K))) := by
  have hout : OuterLimit (fun _ => R K) (R K) := by
    intro ρ x p _ hx hconv
    exact R_closed.mem_of_tendsto hconv (Eventually.of_forall hx)
  have hlim := zero_limit (approx hk h) hout (Eventually.of_forall fun _ => subset_rfl)
    RN'_star hX hne rfl (σ_pos hk)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Tstar_eq hk hn]

/-! ## The readout error -/

/-- The readout error of level masses `p` (Paper 3, `lem:readout`). -/
def errP (K : ℕ) (p : PartialSearch.V) : ℝ := (√((K:ℝ)-1) * √(p 0) - √(p 1))^2 / K

theorem errP_continuous : Continuous (errP K) := by
  unfold errP
  fun_prop

/-- Optimal block readout from the invariant Gram data with level masses `p`: the least
average error over positive semidefinite decompositions is `(√(K-1)√p₀ - √p₁)²/K`, at every
`n ≥ 2`. -/
theorem readout_error (hk : 2 ≤ K) {n : ℕ} (hn : 2 ≤ n) {p : PartialSearch.V}
    (hp : p ∈ (Δ : Set PartialSearch.V)) :
    IsLeast {e | ∃ G : Fin K → Readout.Mat (Readout.Item K n), (∀ i, (G i).PosSemidef) ∧
      ∑ i, G i = Readout.gram K n (p 0) (p 1) (p 2) ∧ e = 1 - Readout.success G}
      (errP K p) := by
  have hs : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hp.2
  obtain ⟨⟨⟨G, hg, hsum, he⟩, hmax⟩, herr, _⟩ :=
    Readout.readout hk hn (hp.1 0) (hp.1 1) (hp.1 2) hs
  constructor
  · refine ⟨G, hg, hsum, ?_⟩
    rw [he, herr]
    rfl
  · rintro e ⟨F, hf, hF, rfl⟩
    have := hmax ⟨F, hf, hF, rfl⟩
    have e1 : errP K p = 1 - Readout.S K (p 0) (p 1) (p 2) := by rw [herr]; rfl
    rw [e1]
    linarith

/-- The zero set of the readout error in the simplex is the readout line. -/
theorem err_zero_iff (hk : 2 ≤ K) {p : PartialSearch.V} (hp : 0 ≤ p) :
    errP K p = 0 ↔ p ∈ R K := by
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hK : (0:ℝ) < K := by linarith
  have hK1 : (0:ℝ) ≤ (K:ℝ) - 1 := by linarith
  unfold errP R
  rw [div_eq_zero_iff, or_iff_left hK.ne', sq_eq_zero_iff, sub_eq_zero, mem_ofPred_eq]
  constructor
  · intro h
    have h2 : (√((K:ℝ)-1) * √(p 0))^2 = (√(p 1))^2 := by rw [h]
    rw [mul_pow, Real.sq_sqrt hK1, Real.sq_sqrt (hp 0), Real.sq_sqrt (hp 1)] at h2
    linarith
  · intro h
    rw [← Real.sqrt_mul hK1, h]

/-- The least number of level-program rounds reaching readout error at most `ε`. -/
def Teps (K : ℕ) (ε : ℝ) (n : ℕ) : ℕ := depth (RN' K) (fun _ => errP K) ε n

/-- Theorem B(b) for the level program of partial search, given Theorem B(a) and the left
continuity of `V(ε)`: the least number of rounds reaching readout error `ε`, divided by
`√(Kn)`, tends to `V(ε)`. The readout error is the same function at every `n`
(`readout_error`). The link from bounded-error bit-query algorithms to the level program is
not formalised here. -/
theorem error_depth_limit (hk : 2 ≤ K) {Reach : ℝ → Set PartialSearch.V}
    (h : TheoremBa K Reach) {ε : ℝ}
    (hleft : ContinuousWithinAt (V Reach (errP K)) (Iio ε) ε)
    (hne : ∀ᶠ ε' in 𝓝[<] ε, (times Reach (errP K) ε').Nonempty) :
    Tendsto (fun n => (Teps K ε n : ℝ) / σ K n) atTop (𝓝 (V Reach (errP K) ε)) := by
  have hu : TendstoUniformlyOn (fun (_ : ℕ) => errP K) (errP K) atTop Δ :=
    Metric.tendstoUniformlyOn_iff.mpr fun e he =>
      Eventually.of_forall fun _ _ _ => by simpa using he
  exact error_limit (approx hk h) hu errP_continuous.continuousOn hleft hne (σ_pos hk)

end Paper.Partial.Limit
