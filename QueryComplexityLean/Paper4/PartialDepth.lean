import QueryComplexityLean.Paper3.Checks
import QueryComplexityLean.Paper3.PartialSearch
import QueryComplexityLean.Paper4.PartialLimit

/-!
# The zero-error depth limit of partial search, for bit-query algorithms

Paper 4, Proposition `prop:partial` (c), clause for `T*`: the limit of `T*(N,K)/√N` exists and
equals the continuum value `V_K` computed in Paper 3, here `Paper3.Coeff.V K = τ_K(C*_K)`.

Paper 3's Lean development contains the two halves for its reduced schedule model
`Paper3.Finite.Exact` (`Paper3.Finite.lbN_all` for the lower bound, and `Paper3.Coeff.aK` with
`Paper3.Finite.from_certificate` for the upper bound), and separately the reduction from
bit-query algorithms to the level program `PartialSearch.reach`
(`PartialSearch.Quantum.bitExact_iff`, `PartialSearch.Quantum.reduction`,
`PartialSearch.scoreZero`). Its README records that no Lean theorem composes the two. This
module composes them:

* `reflM_query`: the oracle reflection of the level program is Paper 3's `reflect (dir K N)`;
* `reach_iff`: the level-program reachable set is `Paper3.Finite.Reach`;
* `bitExact_iff_depths`: an exact bit-query algorithm of depth `T` exists if and only if
  `T ∈ Paper3.Finite.depths K N`, `N = Kn`, for `K, n ≥ 2`;
* `exact_depth_limit_bit`: `T*(Kn, K)/√(Kn) → V_K` as `n → ∞`, for every `K ≥ 2`.

No hypothesis beyond `2 ≤ K` is used.
-/

noncomputable section
namespace Paper.Partial.Depth
open Filter Matrix PartialSearch PartialSearch.Quantum
open scoped Topology

theorem query_eq_dir {K N : ℝ} (hN : K < N) (hK : 0 ≤ K) :
    query K N = Paper3.Finite.dir K N := by
  have hN0 : 0 < N := by linarith
  ext i
  fin_cases i
  · rfl
  · rfl
  · show √(1 - K * eps N ^ 2) = √(N - K) / √N
    rw [epsSq hN0, ← Real.sqrt_div (by linarith)]
    congr 1
    field_simp

theorem reflM_eq_reflect (x : PartialSearch.V) : reflM x = Paper3.reflect x := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [reflM, outer, Paper3.reflect, vecMulVec_apply]
    ring
  · simp [reflM, outer, Paper3.reflect, vecMulVec_apply, h, Pi.single_apply, Ne.symm h]
    ring

theorem reflM_query {K N : ℝ} (hN : K < N) (hK : 0 ≤ K) :
    reflM (query K N) = Paper3.reflect (Paper3.Finite.dir K N) := by
  rw [query_eq_dir hN hK, reflM_eq_reflect]

theorem dir_round {K N : ℝ} (hk : 2 ≤ K) (hN : K < N) {p q : PartialSearch.V} :
    (∃ H, allowed p H ∧ step (reflM (query K N)) p H = q) ↔
      ∃ H, Paper3.Round (√(K-1)) (1/√N) (Paper3.Finite.dir K N) p q H := by
  have hN0 : 0 < N := by linarith
  have hs : 0 < √(K-1) := Real.sqrt_pos.mpr (by linarith)
  have hr2 : 0 < Paper3.Finite.dir K N 2 := by
    show 0 < √(N - K) / √N
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hN0)
  rw [reflM_query hN (by linarith)]
  constructor
  · rintro ⟨H, ⟨hpsd, hcap⟩, rfl⟩
    refine ⟨H, ⟨hs, by positivity, rfl, rfl, hr2, hpsd, fun i => hcap i, fun i => ?_⟩⟩
    simp only [step, delta, Pi.add_apply, Pi.sub_apply, diag_apply]
    ring
  · rintro ⟨H, h⟩
    refine ⟨H, ⟨h.psd, fun i => h.cap i⟩, funext fun i => ?_⟩
    rw [h.step i]
    simp only [step, delta, Pi.add_apply, Pi.sub_apply, diag_apply]
    ring

/-- The level-program reachable sets are Paper 3's reduced reachable sets. -/
theorem reach_iff {K N : ℝ} (hk : 2 ≤ K) (hN : K < N) (t : ℕ) (p : PartialSearch.V) :
    p ∈ reach (reflM (query K N)) t ↔ Paper3.Finite.Reach K N t p := by
  constructor
  · intro hp
    induction t generalizing p with
    | zero =>
      rw [reach, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨fun _ => ![1,0,0], rfl, fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩
    | succ t ih =>
      rw [reach] at hp
      obtain ⟨q, hq, H, ha, rfl⟩ := hp
      obtain ⟨H', hH'⟩ := (dir_round hk hN).mp ⟨H, ha, rfl⟩
      exact (ih q hq).step hH'
  · intro hp
    induction t generalizing p with
    | zero =>
      obtain ⟨m, h0, _, rfl⟩ := hp
      rw [reach, Set.mem_singleton_iff, h0]
      rfl
    | succ t ih =>
      obtain ⟨m, h0, hs, rfl⟩ := hp
      have hr : Paper3.Finite.Reach K N t (m t) := ⟨m, h0, fun j hj => hs j (by omega), rfl⟩
      obtain ⟨H, ha, he⟩ := (dir_round hk hN).mpr (hs t (by omega))
      rw [reach]
      exact ⟨m t, ih (m t) hr, H, ha, he⟩

theorem reach_iff_depths {K N : ℝ} (hk : 2 ≤ K) (hN : K < N) (T : ℕ) :
    (∃ p ∈ reach (reflM (query K N)) T, (K-1) * p 0 ≤ p 1) ↔ T ∈ Paper3.Finite.depths K N := by
  constructor
  · rintro ⟨p, hp, hfin⟩
    obtain ⟨m, h0, hs, rfl⟩ := (reach_iff hk hN T p).mp hp
    exact ⟨m, h0, hs, hfin⟩
  · rintro ⟨m, h0, hs, hfin⟩
    exact ⟨m T, (reach_iff hk hN T (m T)).mpr ⟨m, h0, hs, rfl⟩, hfin⟩

/-- An exact bit-query algorithm of depth `T` exists if and only if `T` is a depth of
Paper 3's reduced schedule model at `N = Kn`. -/
theorem bitExact_iff_depths {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) (T : ℕ) :
    BitExact K n T ↔ T ∈ Paper3.Finite.depths K ((K*n : ℕ) : ℝ) := by
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hN : (K:ℝ) < ((K*n : ℕ) : ℝ) := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith
  have hq : ((n:ℝ) * K) = ((K*n : ℕ) : ℝ) := by push_cast; ring
  have hD : Mirror (reflM (query K ((n:ℝ)*K))) := (levels hk hn).mirror
  rw [bitExact_iff hk hn, reduction hk hn, ← reach_iff_depths hk' hN, ← hq]
  constructor
  · intro hf
    obtain ⟨p, hp, he⟩ := (scoreZero hD hk' T).mp hf
    exact ⟨p, hp, he.ge⟩
  · rintro ⟨p, hp, hfin⟩
    have hs : 0 ≤ score K p := by rw [score_eq]; linarith
    exact hs.trans ((maximum hD K T).2 ⟨p, hp, rfl⟩)

theorem Tstar_eq {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) :
    Paper.Partial.Limit.Tstar K n = sInf (Paper3.Finite.depths K ((K*n : ℕ) : ℝ)) := by
  unfold Paper.Partial.Limit.Tstar
  congr 1
  ext T
  exact bitExact_iff_depths hk hn T

/-- Two-sided bound at every block size `n ≥ 2` for `N = Kn`, with constants from Paper 3:
`V√N - VK/√N < T*` always, and eventually `T* ≤ V√N + A/√N + 1`. -/
theorem exact_depth_bounds {K : ℕ} (hk : 2 ≤ K) :
    (∀ n, 2 ≤ n → Paper3.Coeff.V K * √((K*n : ℕ) : ℝ) - Paper3.Coeff.V K * K / √((K*n : ℕ) : ℝ)
      < Paper.Partial.Limit.Tstar K n) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      (Paper.Partial.Limit.Tstar K n : ℝ) ≤
        Paper3.Coeff.V K * √((K*n : ℕ) : ℝ) + A / √((K*n : ℕ) : ℝ) + 1 := by
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hK0 : 0 < K := by omega
  have hNk (n : ℕ) (hn : 2 ≤ n) : K < K*n := by nlinarith
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [Tstar_eq hk hn]
    exact (Paper3.Finite.lbN_all hk (hNk n hn) (Dvd.intro n rfl)).2.2
  · obtain ⟨A, B, hA, _, h⟩ := Paper3.Coeff.aK hk'
    refine ⟨A, hA, ?_⟩
    have hmap : Tendsto (fun n : ℕ => K*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hK0) tendsto_id
    filter_upwards [hmap.eventually h, eventually_ge_atTop 2] with n hn h2
    obtain ⟨hl, hU, _⟩ := hn
    obtain ⟨i, hv, hi⟩ := hl.1
    have hN : (K:ℝ) < ((K*n : ℕ) : ℝ) := by exact_mod_cast hNk n h2
    have hc : Paper3.Finite.certificate K ((K*n : ℕ) : ℝ)
        (Paper3.Coeff.V K * √((K*n : ℕ) : ℝ) + A / √((K*n : ℕ) : ℝ)) :=
      ⟨i, hv, hi ▸ hU⟩
    obtain ⟨_, _, hup⟩ := Paper3.Finite.from_certificate hk' hN hc
    rw [Tstar_eq hk h2]
    have hB : 0 ≤ Paper3.Coeff.V K * √((K*n : ℕ) : ℝ) + A / √((K*n : ℕ) : ℝ) :=
      add_nonneg (mul_nonneg (Paper3.Finite.vk_pos hk').le (Real.sqrt_nonneg _))
        (div_nonneg hA (Real.sqrt_nonneg _))
    calc ((sInf (Paper3.Finite.depths K ((K*n : ℕ) : ℝ)) : ℕ) : ℝ)
        ≤ (⌈Paper3.Coeff.V K * √((K*n : ℕ) : ℝ) + A / √((K*n : ℕ) : ℝ)⌉₊ : ℝ) := by
          exact_mod_cast hup
      _ ≤ _ := (Nat.ceil_lt_add_one hB).le

/-- Proposition `prop:partial` (c), the `T*` clause, for bit-query algorithms:
`T*(Kn, K)/√(Kn) → V_K` as `n → ∞`, with `V_K = τ_K(C*_K)` the continuum value of Paper 3. -/
theorem exact_depth_limit_bit {K : ℕ} (hk : 2 ≤ K) :
    Tendsto (fun n => (Paper.Partial.Limit.Tstar K n : ℝ) / √((K*n : ℕ) : ℝ)) atTop
      (𝓝 (Paper3.Coeff.V K)) := by
  obtain ⟨hlow, A, hA, hup⟩ := exact_depth_bounds hk
  set V := Paper3.Coeff.V K
  set s : ℕ → ℝ := fun n => √((K*n : ℕ) : ℝ)
  have hK0 : 0 < K := by omega
  have hs : Tendsto s atTop atTop := by
    have hmap : Tendsto (fun n : ℕ => ((K*n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hK0) tendsto_id)
    exact Real.tendsto_sqrt_atTop.comp hmap
  have he : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hspos : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  have hl : Tendsto (fun n => V - V*K*((s n)⁻¹)^2) atTop (𝓝 V) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (he.pow 2))
  have hu : Tendsto (fun n => V + A*((s n)⁻¹)^2 + (s n)⁻¹) atTop (𝓝 V) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul (he.pow 2))).add he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hspos, eventually_ge_atTop 2] with n hpos h2
    rw [le_div_iff₀ hpos]
    have e : (V - V*K*((s n)⁻¹)^2) * s n = V * s n - V * K / s n := by
      field_simp
    rw [e]
    exact (hlow n h2).le
  · filter_upwards [hspos, hup] with n hpos hb
    rw [div_le_iff₀ hpos]
    have e : (V + A*((s n)⁻¹)^2 + (s n)⁻¹) * s n = V * s n + A / s n + 1 := by
      field_simp
    rw [e]
    exact hb

/-- The same limit with the scale `√(Kn)` written as in `Paper.Partial.Limit`. -/
theorem exact_depth_limit_bit' {K : ℕ} (hk : 2 ≤ K) :
    Tendsto (fun n => (Paper.Partial.Limit.Tstar K n : ℝ) / Paper.Partial.Limit.σ K n) atTop
      (𝓝 (Paper3.Coeff.V K)) := by
  simpa [Paper.Partial.Limit.σ, Nat.cast_mul] using exact_depth_limit_bit hk

/-- Consistency with Theorem B(c): if the level program satisfies Theorem B(a) with some
continuum reachable sets `Reach` and the crossing condition (X) holds, then the continuum
hitting time `V(R)` of those sets equals Paper 3's `V_K`. -/
theorem VR_eq {K : ℕ} (hk : 2 ≤ K) {Reach : ℝ → Set PartialSearch.V}
    (h : Paper.Partial.Limit.TheoremBa K Reach)
    (hX : Paper.ThmB.Crossing Paper.Partial.Limit.Δ Reach (Paper.Partial.Limit.R K) start)
    (hne : (Paper.ThmB.hitTimes Reach (Paper.Partial.Limit.R K)).Nonempty) :
    Paper.ThmB.VR Reach (Paper.Partial.Limit.R K) = Paper3.Coeff.V K :=
  tendsto_nhds_unique (Paper.Partial.Limit.exact_depth_limit hk h hX hne)
    (exact_depth_limit_bit' hk)

end Paper.Partial.Depth
