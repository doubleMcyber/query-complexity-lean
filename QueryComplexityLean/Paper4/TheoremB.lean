import Mathlib

/-!
# Theorem B (b) and (c) from Theorem B (a)

Paper 4, Section "The scaling limit for one orbit", Theorem B. Part (a) says that the set
`Reach_N(t)` of level-mass vectors reachable by `⌊t√N⌋` rounds of the finite program `P_N`
converges in Hausdorff distance to the continuum reachable set `Reach(t)`, and that every
`Reach_N(t)` is convex. Steps 4 and 5 of the paper's proof derive (b) (depth with error) and
(c) (zero-error depth) from (a) using only:

* the finite reachable sets after `T` rounds, `RN N T`, lie in the compact simplex `Δ`, grow
  with `T` (idle rounds), are convex and contain the start vector `e₀` (only the segments from
  `e₀` are used);
* the scale `σ N` (the paper's `√N`; `√(Kn)` when partial search is indexed by the block size)
  is nonnegative and eventually positive;
* `Reach t` is closed and nondecreasing in `t`;
* (a) in the form of its two halves: `outer` (eventually `Reach_N(t)` lies in every
  neighbourhood `thickening δ (Reach t)`) and `inner` (every point of `Reach t` is a limit of
  points of `Reach_N(t)`); `of_hausdorff` derives both from `d_H → 0`;
* for (b): `err_N → err` uniformly on `Δ` with `err` continuous on `Δ`;
* for (c): the outer limit `Rout` of the halting slices `K N = C_N ∩ Δ`, a fixed closed set
  `R ⊆ K N` for large `N`, and the crossing condition (X).

This module proves (b) and (c) under these hypotheses. Depths are stated with the paper's
convention that the least depth is `+∞` when no depth works: a lower bound `t√N < T_N` is the
statement that no `T ≤ t√N` works, and an upper bound `T_N ≤ t√N` exhibits a `T ≤ t√N`.
-/

noncomputable section
namespace Paper.ThmB
open Filter Topology Set Metric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The rounds available at scaled time `t`; the paper's scale is `σ N = √N`. -/
def rounds (σ : ℕ → ℝ) (t : ℝ) (N : ℕ) : ℕ := ⌊t * σ N⌋₊

/-- Structural facts and Theorem B(a), in the form used by Steps 4 and 5. -/
structure Approx (σ : ℕ → ℝ) (Δ : Set P) (RN : ℕ → ℕ → Set P) (Reach : ℝ → Set P) : Prop where
  scale : ∀ N, 0 ≤ σ N
  compact : IsCompact Δ
  sub : ∀ N T, RN N T ⊆ Δ
  mono : ∀ N T T', T ≤ T' → RN N T ⊆ RN N T'
  closed : ∀ t, IsClosed (Reach t)
  reach_sub : ∀ t, Reach t ⊆ Δ
  reach_mono : ∀ t t', t ≤ t' → Reach t ⊆ Reach t'
  outer : ∀ t, 0 ≤ t → ∀ δ > 0, ∀ᶠ N in atTop, RN N (rounds σ t N) ⊆ thickening δ (Reach t)
  inner : ∀ t, 0 ≤ t → ∀ p ∈ Reach t, ∃ q : ℕ → P,
    (∀ᶠ N in atTop, q N ∈ RN N (rounds σ t N)) ∧ Tendsto q atTop (𝓝 p)

/-- Hausdorff convergence gives the two halves `outer` and `inner`. -/
theorem of_hausdorff {σ : ℕ → ℝ} {Δ : Set P} {RN : ℕ → ℕ → Set P} {Reach : ℝ → Set P}
    (hΔ : Bornology.IsBounded Δ) (sub : ∀ N T, RN N T ⊆ Δ) (reach_sub : ∀ t, Reach t ⊆ Δ) (t : ℝ)
    (hne : ∀ᶠ N in atTop, (RN N (rounds σ t N)).Nonempty) (hne' : (Reach t).Nonempty)
    (hd : Tendsto (fun N => hausdorffDist (RN N (rounds σ t N)) (Reach t)) atTop (𝓝 0)) :
    (∀ δ > 0, ∀ᶠ N in atTop, RN N (rounds σ t N) ⊆ thickening δ (Reach t)) ∧
    (∀ p ∈ Reach t, ∃ q : ℕ → P,
      (∀ᶠ N in atTop, q N ∈ RN N (rounds σ t N)) ∧ Tendsto q atTop (𝓝 p)) := by
  have fin : ∀ᶠ N in atTop, Metric.hausdorffEDist (RN N (rounds σ t N)) (Reach t) ≠ ⊤ := by
    filter_upwards [hne] with N hN
    exact hausdorffEDist_ne_top_of_nonempty_of_bounded hN hne'
      (hΔ.subset (sub _ _)) (hΔ.subset (reach_sub _))
  constructor
  · intro δ hδ
    filter_upwards [hd.eventually (gt_mem_nhds hδ), fin] with N h1 h2
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx h1 h2
    exact mem_thickening_iff.mpr ⟨y, hy, hxy⟩
  · intro p hp
    have key : ∀ᶠ N in atTop, ∃ x ∈ RN N (rounds σ t N),
        dist x p < hausdorffDist (RN N (rounds σ t N)) (Reach t) + 1/((N:ℝ)+1) := by
      filter_upwards [fin] with N h2
      exact exists_dist_lt_of_hausdorffDist_lt' hp (by
        have : (0:ℝ) < 1/((N:ℝ)+1) := by positivity
        linarith) h2
    classical
    let q : ℕ → P := fun N => if h : ∃ x ∈ RN N (rounds σ t N),
        dist x p < hausdorffDist (RN N (rounds σ t N)) (Reach t) + 1/((N:ℝ)+1) then h.choose else p
    have hq : ∀ᶠ N in atTop, q N ∈ RN N (rounds σ t N) ∧
        dist (q N) p < hausdorffDist (RN N (rounds σ t N)) (Reach t) + 1/((N:ℝ)+1) := by
      filter_upwards [key] with N h
      simp only [q, dif_pos h]
      exact h.choose_spec
    refine ⟨q, hq.mono fun N h => h.1, ?_⟩
    have hb : Tendsto (fun N : ℕ => hausdorffDist (RN N (rounds σ t N)) (Reach t) + 1/((N:ℝ)+1))
        atTop (𝓝 0) := by
      simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg) ?_ hb
    filter_upwards [hq] with N h
    exact h.2.le

section lower
variable {σ : ℕ → ℝ} {Δ : Set P} {RN : ℕ → ℕ → Set P} {Reach : ℝ → Set P}

/-- The compactness step shared by the lower halves of (b) and (c): if frequently some point
of `Reach_N(t)` has property `Q N`, then a subsequence of such points converges to a point of
`Reach t`. -/
theorem limit_point (A : Approx σ Δ RN Reach) {t : ℝ} (ht : 0 ≤ t) {Q : ℕ → P → Prop}
    (hf : ∃ᶠ N in atTop, ∃ p ∈ RN N (rounds σ t N), Q N p) :
    ∃ p ∈ Reach t, ∃ (ρ : ℕ → ℕ) (x : ℕ → P), StrictMono ρ ∧
      (∀ j, x j ∈ RN (ρ j) (rounds σ t (ρ j)) ∧ Q (ρ j) (x j)) ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hf
  choose y hy hQ using hP
  obtain ⟨p, hpΔ, ψ, hψ, hconv⟩ := A.compact.tendsto_subseq (fun j => A.sub _ _ (hy j))
  refine ⟨p, ?_, φ ∘ ψ, y ∘ ψ, hφ.comp hψ, fun j => ⟨hy (ψ j), hQ (ψ j)⟩, hconv⟩
  rw [← (A.closed t).closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  have hρ : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have h1 := hρ.eventually (A.outer t ht (δ/2) (by linarith))
  have h2 := hconv.eventually (ball_mem_nhds p (by linarith : (0:ℝ) < δ/2))
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  obtain ⟨b, hb, hdb⟩ := mem_thickening_iff.mp (hj1 (hy (ψ j)))
  refine ⟨b, hb, ?_⟩
  have := dist_triangle p (y (ψ j)) b
  rw [dist_comm] at hj2
  simp only [Function.comp] at hj2 hdb ⊢
  linarith

end lower

/-! ## Part (b): depth with error -/

section partB
variable {σ : ℕ → ℝ} {Δ : Set P} {RN : ℕ → ℕ → Set P} {Reach : ℝ → Set P}

/-- The times at which the continuum reaches readout error at most `ε`. -/
def times (Reach : ℝ → Set P) (err : P → ℝ) (ε : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ p ∈ Reach t, err p ≤ ε}

/-- `V(ε) = inf {t : min over Reach(t) of err ≤ ε}`. -/
def V (Reach : ℝ → Set P) (err : P → ℝ) (ε : ℝ) : ℝ := sInf (times Reach err ε)

/-- The least number of rounds of `P_N` reaching readout error at most `ε` (used where it
is known to exist). -/
def depth (RN : ℕ → ℕ → Set P) (errN : ℕ → P → ℝ) (ε : ℝ) (N : ℕ) : ℕ :=
  sInf {T | ∃ q ∈ RN N T, errN N q ≤ ε}

lemma times_bdd (err : P → ℝ) (ε : ℝ) : BddBelow (times Reach err ε) :=
  ⟨0, fun _ h => h.1⟩

lemma floor_of_le {t : ℝ} {N T : ℕ} (h : (T:ℝ) ≤ t * σ N) : T ≤ rounds σ t N :=
  Nat.le_floor h

/-- Theorem B(b), lower half, for errors `ε_N → ε` (this covers both the constant case and
the case `ε_N → 0`): for `0 ≤ t < V(ε)`, eventually no number `T ≤ t√N` of rounds reaches
readout error `ε_N`. -/
theorem error_lower (A : Approx σ Δ RN Reach) {err : P → ℝ} {errN : ℕ → P → ℝ}
    (hu : TendstoUniformlyOn errN err atTop Δ) (hc : ContinuousOn err Δ)
    {ε : ℝ} {εN : ℕ → ℝ} (hε : Tendsto εN atTop (𝓝 ε))
    {t : ℝ} (ht : 0 ≤ t) (hV : t < V Reach err ε) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ t * σ N → ∀ q ∈ RN N T, εN N < errN N q := by
  by_contra hcon
  have hf : ∃ᶠ N in atTop, ∃ q ∈ RN N (rounds σ t N), errN N q ≤ εN N := by
    refine (not_eventually.mp hcon).mono fun N hN => ?_
    push Not at hN
    obtain ⟨T, hT, q, hq, he⟩ := hN
    exact ⟨q, A.mono N T _ (floor_of_le hT) hq, he⟩
  obtain ⟨p, hp, ρ, x, hρ, hx, hconv⟩ := limit_point A ht hf
  have hpΔ : p ∈ Δ := A.reach_sub t hp
  have hxΔ : ∀ j, x j ∈ Δ := fun j => A.sub _ _ (hx j).1
  have hρt : Tendsto ρ atTop atTop := hρ.tendsto_atTop
  -- err (x j) → err p
  have h1 : Tendsto (fun j => err (x j)) atTop (𝓝 (err p)) :=
    (hc p hpΔ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall hxΔ⟩)
  -- errN (ρ j) (x j) - err (x j) → 0
  have h2 : Tendsto (fun j => errN (ρ j) (x j)) atTop (𝓝 (err p)) := by
    rw [Metric.tendsto_atTop] at h1 ⊢
    intro δ hδ
    obtain ⟨J, hJ⟩ := h1 (δ/2) (by linarith)
    have hU := (Metric.tendstoUniformlyOn_iff.mp hu (δ/2) (by linarith))
    obtain ⟨J', hJ'⟩ := eventually_atTop.mp (hρt.eventually hU)
    refine ⟨max J J', fun j hj => ?_⟩
    have a := hJ j (le_of_max_le_left hj)
    have b := hJ' j (le_of_max_le_right hj) (x j) (hxΔ j)
    have := dist_triangle (errN (ρ j) (x j)) (err (x j)) (err p)
    rw [dist_comm] at b
    linarith
  have h3 : Tendsto (fun j => εN (ρ j)) atTop (𝓝 ε) := hε.comp hρt
  have hle : err p ≤ ε := le_of_tendsto_of_tendsto h2 h3 (Eventually.of_forall fun j => (hx j).2)
  have : V Reach err ε ≤ t := csInf_le (times_bdd err ε) ⟨ht, p, hp, hle⟩
  linarith

/-- Theorem B(b), upper half at a point: if `p ∈ Reach t` has `err p < ε`, then eventually
`⌊t√N⌋` rounds reach readout error at most `ε`. -/
theorem error_upper_point (A : Approx σ Δ RN Reach) {err : P → ℝ} {errN : ℕ → P → ℝ}
    (hu : TendstoUniformlyOn errN err atTop Δ) (hc : ContinuousOn err Δ)
    {ε t : ℝ} (ht : 0 ≤ t) {p : P} (hp : p ∈ Reach t) (he : err p < ε) :
    ∀ᶠ N in atTop, ∃ q ∈ RN N (rounds σ t N), errN N q ≤ ε := by
  obtain ⟨q, hq, hconv⟩ := A.inner t ht p hp
  have hpΔ := A.reach_sub t hp
  have hqΔ : ∀ᶠ N in atTop, q N ∈ Δ := hq.mono fun N h => A.sub _ _ h
  have h1 : Tendsto (fun N => err (q N)) atTop (𝓝 (err p)) :=
    (hc p hpΔ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hconv, hqΔ⟩)
  have hU := Metric.tendstoUniformlyOn_iff.mp hu ((ε - err p)/2) (by linarith)
  have h2 := h1.eventually (Metric.ball_mem_nhds (err p) (by linarith : (0:ℝ) < (ε - err p)/2))
  filter_upwards [hq, hqΔ, hU, h2] with N hN hNΔ hUN h2N
  refine ⟨q N, hN, ?_⟩
  have a := hUN (q N) hNΔ
  rw [Real.dist_eq] at h2N
  rw [Real.dist_eq] at a
  have := abs_lt.mp a
  have := abs_lt.mp h2N
  linarith

/-- Theorem B(b), upper half: for `ε' < ε` with `V(ε') < t` (and some finite time reaching
error `ε'`), eventually some `T ≤ t√N` rounds reach readout error at most `ε`; that is,
`limsup T_{ε,N}/√N ≤ V(ε')` for every `ε' < ε`. -/
theorem error_upper (A : Approx σ Δ RN Reach) {err : P → ℝ} {errN : ℕ → P → ℝ}
    (hu : TendstoUniformlyOn errN err atTop Δ) (hc : ContinuousOn err Δ)
    {ε ε' t : ℝ} (hε : ε' < ε) (hne : (times Reach err ε').Nonempty)
    (hV : V Reach err ε' < t) :
    ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T:ℝ) ≤ t * σ N ∧ ∃ q ∈ RN N T, errN N q ≤ ε := by
  obtain ⟨s, ⟨hs0, p, hp, hpe⟩, hst⟩ := exists_lt_of_csInf_lt hne hV
  have ht : 0 ≤ t := by linarith
  filter_upwards [error_upper_point A hu hc ht (A.reach_mono s t hst.le hp)
    (lt_of_le_of_lt hpe hε)] with N ⟨q, hq, he⟩
  exact ⟨rounds σ t N, Nat.floor_le (mul_nonneg ht (A.scale N)), q, hq, he⟩

/-- Theorem B(b), the limit: if `V` is left-continuous at `ε` (and the continuum reaches
error `ε'` for `ε'` just below `ε`), then `T_{ε,N}/√N → V(ε)`. -/
theorem error_limit (A : Approx σ Δ RN Reach) {err : P → ℝ} {errN : ℕ → P → ℝ}
    (hu : TendstoUniformlyOn errN err atTop Δ) (hc : ContinuousOn err Δ) {ε : ℝ}
    (hleft : ContinuousWithinAt (V Reach err) (Iio ε) ε)
    (hne : ∀ᶠ ε' in 𝓝[<] ε, (times Reach err ε').Nonempty) (hσ : ∀ᶠ N : ℕ in atTop, 0 < σ N) :
    Tendsto (fun N => (depth RN errN ε N : ℝ) / σ N) atTop (𝓝 (V Reach err ε)) := by
  -- for every b > V ε, eventually some T ≤ b√N works
  have up : ∀ b, V Reach err ε < b →
      ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T:ℝ) ≤ b * σ N ∧ ∃ q ∈ RN N T, errN N q ≤ ε := by
    intro b hb
    have h1 : ∀ᶠ ε' in 𝓝[<] ε, V Reach err ε' < b :=
      hleft.eventually (gt_mem_nhds hb)
    have h2 : ∀ᶠ ε' in 𝓝[<] ε, ε' < ε := self_mem_nhdsWithin
    obtain ⟨ε', h1', h2', h3'⟩ := (h1.and (h2.and hne)).exists
    exact error_upper A hu hc h2' h3' h1'
  have Vnn : 0 ≤ V Reach err ε := by
    apply Real.sInf_nonneg
    intro x hx
    exact hx.1
  have hsq : ∀ᶠ N : ℕ in atTop, 0 < σ N := hσ
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards [hsq] with N hN
      exact lt_of_lt_of_le ha0 (by positivity)
    push Not at ha0
    filter_upwards [error_lower A hu hc tendsto_const_nhds ha0 ha, up (V Reach err ε + 1) (by linarith),
      hsq] with N hlow hup hN
    obtain ⟨T, _, q, hq, he⟩ := hup
    have hmem : depth RN errN ε N ∈ {T | ∃ q ∈ RN N T, errN N q ≤ ε} := Nat.sInf_mem ⟨T, q, hq, he⟩
    obtain ⟨q', hq', he'⟩ := hmem
    rw [lt_div_iff₀ hN]
    by_contra hcon
    push Not at hcon
    have := hlow _ hcon q' hq'
    linarith
  · intro b hb
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    filter_upwards [up b' hb1, hsq] with N hup hN
    obtain ⟨T, hT, q, hq, he⟩ := hup
    have hle : depth RN errN ε N ≤ T := Nat.sInf_le ⟨q, hq, he⟩
    rw [div_lt_iff₀ hN]
    calc (depth RN errN ε N : ℝ) ≤ T := by exact_mod_cast hle
      _ ≤ b' * σ N := hT
      _ < b * σ N := by nlinarith

end partB

/-! ## Part (c): zero-error depth -/

section partC
variable {σ : ℕ → ℝ} {Δ : Set P} {RN : ℕ → ℕ → Set P} {Reach : ℝ → Set P}

/-- The times at which the continuum reaches a readout set `R`. -/
def hitTimes (Reach : ℝ → Set P) (R : Set P) : Set ℝ := {t | 0 ≤ t ∧ (Reach t ∩ R).Nonempty}

/-- `V(R) = inf {t : Reach(t) ∩ R ≠ ∅}`. -/
def VR (Reach : ℝ → Set P) (R : Set P) : ℝ := sInf (hitTimes Reach R)

/-- `Rout` contains the outer limit of the halting slices `K N`: every limit of a sequence
`x j ∈ K (ρ j)` along a subsequence lies in `Rout`. -/
def OuterLimit (K : ℕ → Set P) (Rout : Set P) : Prop :=
  ∀ (ρ : ℕ → ℕ) (x : ℕ → P) (p : P), StrictMono ρ → (∀ j, x j ∈ K (ρ j)) →
    Tendsto x atTop (𝓝 p) → p ∈ Rout

/-- The crossing condition (X) for a readout set `R` and start vector `e₀`. -/
def Crossing (Δ : Set P) (Reach : ℝ → Set P) (R : Set P) (e₀ : P) : Prop :=
  ∀ t > VR Reach R, ∃ p ∈ Reach t, ∃ r > 0, ∀ q ∈ Δ, dist q p ≤ r →
    (segment ℝ e₀ q ∩ R).Nonempty

/-- Theorem B(c), lower half: `liminf T*_N/√N ≥ V(Rout)`. For `0 ≤ t < V(Rout)`, eventually
no `T ≤ t√N` rounds reach the halting slice `K N`. -/
theorem zero_lower (A : Approx σ Δ RN Reach) {K : ℕ → Set P} {Rout : Set P}
    (hout : OuterLimit K Rout) {t : ℝ} (ht : 0 ≤ t) (hV : t < VR Reach Rout) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ t * σ N → ∀ q ∈ RN N T, q ∉ K N := by
  by_contra hcon
  have hf : ∃ᶠ N in atTop, ∃ q ∈ RN N (rounds σ t N), q ∈ K N := by
    refine (not_eventually.mp hcon).mono fun N hN => ?_
    push Not at hN
    obtain ⟨T, hT, q, hq, hk⟩ := hN
    exact ⟨q, A.mono N T _ (floor_of_le hT) hq, hk⟩
  obtain ⟨p, hp, ρ, x, hρ, hx, hconv⟩ := limit_point A ht hf
  have hpR : p ∈ Rout := hout ρ x p hρ (fun j => (hx j).2) hconv
  have : VR Reach Rout ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, p, hp, hpR⟩
  linarith

/-- Theorem B(c), upper half: if `R ⊆ K N` for large `N`, the finite reachable sets contain
the segment from `e₀` to each of their points (they are convex and contain `e₀`), and the crossing condition (X) holds, then for every `t > V(R)`
eventually some `T ≤ t√N` rounds reach `K N`; that is, `limsup T*_N/√N ≤ V(R)`. -/
theorem zero_upper (A : Approx σ Δ RN Reach) {K : ℕ → Set P} {R : Set P} {e₀ : P}
    (hR : ∀ᶠ N in atTop, R ⊆ K N) (hstar : ∀ N T q, q ∈ RN N T → segment ℝ e₀ q ⊆ RN N T)
    (hX : Crossing Δ Reach R e₀) {t : ℝ} (ht : VR Reach R < t)
    (hne : (hitTimes Reach R).Nonempty) :
    ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, (T:ℝ) ≤ t * σ N ∧ ∃ q ∈ RN N T, q ∈ K N := by
  have Vnn : 0 ≤ VR Reach R := by
    obtain ⟨s, hs⟩ := hne
    exact le_csInf ⟨s, hs⟩ fun x hx => hx.1
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨p, hp, r, hr, hcross⟩ := hX t ht
  obtain ⟨q, hq, hqp⟩ := A.inner t ht0 p hp
  have hclose := hqp.eventually (Metric.closedBall_mem_nhds p hr)
  filter_upwards [hq, hclose, hR] with N hN hd hRK
  obtain ⟨y, hy, hyR⟩ := hcross (q N) (A.sub _ _ hN) (mem_closedBall.mp hd)
  exact ⟨rounds σ t N, Nat.floor_le (mul_nonneg ht0 (A.scale N)), y, hstar N _ _ hN hy, hRK hyR⟩

/-- The least number of rounds reaching the halting slice (used where it exists). -/
def zdepth (RN : ℕ → ℕ → Set P) (K : ℕ → Set P) (N : ℕ) : ℕ :=
  sInf {T | ∃ q ∈ RN N T, q ∈ K N}

/-- Theorem B(c), the limit: if moreover `V(Rout) = V(R)`, then `T*_N/√N → V(R)`. -/
theorem zero_limit (A : Approx σ Δ RN Reach) {K : ℕ → Set P} {R Rout : Set P} {e₀ : P}
    (hout : OuterLimit K Rout) (hR : ∀ᶠ N in atTop, R ⊆ K N)
    (hstar : ∀ N T q, q ∈ RN N T → segment ℝ e₀ q ⊆ RN N T)
    (hX : Crossing Δ Reach R e₀) (hne : (hitTimes Reach R).Nonempty)
    (heq : VR Reach Rout = VR Reach R) (hσ : ∀ᶠ N : ℕ in atTop, 0 < σ N) :
    Tendsto (fun N => (zdepth RN K N : ℝ) / σ N) atTop (𝓝 (VR Reach R)) := by
  have Vnn : 0 ≤ VR Reach R := by
    obtain ⟨s, hs⟩ := hne
    exact le_csInf ⟨s, hs⟩ fun x hx => hx.1
  have hsq : ∀ᶠ N : ℕ in atTop, 0 < σ N := hσ
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards [hsq] with N hN
      exact lt_of_lt_of_le ha0 (by positivity)
    push Not at ha0
    filter_upwards [zero_lower A hout ha0 (heq ▸ ha),
      zero_upper A hR hstar hX (by linarith : VR Reach R < VR Reach R + 1) hne, hsq]
      with N hlow hup hN
    obtain ⟨T, _, q, hq, hk⟩ := hup
    obtain ⟨q', hq', hk'⟩ : zdepth RN K N ∈ {T | ∃ q ∈ RN N T, q ∈ K N} :=
      Nat.sInf_mem ⟨T, q, hq, hk⟩
    rw [lt_div_iff₀ hN]
    by_contra hcon
    push Not at hcon
    exact hlow _ hcon q' hq' hk'
  · intro b hb
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    filter_upwards [zero_upper A hR hstar hX hb1 hne, hsq] with N hup hN
    obtain ⟨T, hT, q, hq, hk⟩ := hup
    have hle : zdepth RN K N ≤ T := Nat.sInf_le ⟨q, hq, hk⟩
    rw [div_lt_iff₀ hN]
    calc (zdepth RN K N : ℝ) ≤ T := by exact_mod_cast hle
      _ ≤ b' * σ N := hT
      _ < b * σ N := by nlinarith

end partC

end Paper.ThmB
