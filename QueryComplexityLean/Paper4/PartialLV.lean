import QueryComplexityLean.Paper3.OneStepPhysical
import QueryComplexityLean.Paper4.PartialDepth

/-!
# Las Vegas cost of partial search is at most the exact depth

For every `K, n ≥ 2` the optimal worst-input expected bit-query cost `E*` of partial search
(`PartialSearch.Quantum.bitExpectedOpt`) is at most the exact depth `T*`. The README of the
repository records that this was not formalised for `K ≥ 3`.

The proof runs an exact level-program schedule that ends on the readout line and halts all of
its mass at the last round; this is a schedule of Paper 3's reduced Las Vegas program with cost
`T`, and `Paper3.LV.Bridge.lvprogram_bit` identifies `E*` with the infimum of that program.

Consequences: `E*` is finite and nonnegative for every `n ≥ 2`, and
`limsup E*(Kn,K)/√(Kn) ≤ V_K` (`expected_limsup`).
-/

noncomputable section
namespace Paper.Partial.LV
open Filter PartialSearch PartialSearch.Quantum
open scoped Topology

/-- An exact bit-query algorithm of depth `T` gives a schedule of Paper 3's reduced Las Vegas
program with cost exactly `T`. -/
theorem exact_cost {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) {T : ℕ} (hb : BitExact K n T) :
    (T : ℝ) ∈ Paper3.LV.costs (√((K:ℝ)-1)) (1/√((K:ℝ)*n)) (Paper3.Finite.dir K ((K:ℝ)*n)) := by
  set N : ℝ := (K:ℝ)*n with hNdef
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hKN : (K:ℝ) < N := by rw [hNdef]; nlinarith
  have hq : (n:ℝ)*K = N := by rw [hNdef]; ring
  have hD : Mirror (reflM (query K N)) := hq ▸ (levels hk hn).mirror
  obtain ⟨p, hp, hpR⟩ := (Paper.Partial.Limit.bitExact_iff_reach hk hn T).mp hb
  have hp' : p ∈ reach (reflM (query K N)) T := by
    rw [← hq]; exact hp
  have hT : T ≠ 0 := by
    rintro rfl
    rw [reach, Set.mem_singleton_iff] at hp'
    subst hp'
    have h1 : (0:ℝ) = ((K:ℝ)-1) * 1 := by simpa [Paper.Partial.Limit.R, start] using hpR
    linarith
  obtain ⟨m, h0, hs, hmT⟩ := (Paper.Partial.Depth.reach_iff hk' hKN T p).mp hp'
  have hmass : ∀ t ≤ T, 0 ≤ m t ∧ ∑ i, m t i = 1 := fun t ht =>
    reachableMass hD ((Paper.Partial.Depth.reach_iff hk' hKN t (m t)).mpr
      ⟨m, h0, fun j hj => hs j (by omega), rfl⟩)
  have hsq : √((K:ℝ)-1) ^ 2 = (K:ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < √((K:ℝ)-1) := Real.sqrt_pos.mpr (by linarith)
  have hN0 : 0 < N := by linarith
  have hr2 : 0 < Paper3.Finite.dir K N 2 := by
    show 0 < √(N - K) / √N
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hN0)
  have cone0 : Paper3.LV.cone (√((K:ℝ)-1)) 0 := ⟨fun _ => le_rfl, by simp⟩
  have round0 : Paper3.Round (√((K:ℝ)-1)) (1/√N) (Paper3.Finite.dir K N) 0 (0 + 0) 0 :=
    ⟨hs0, by positivity, rfl, rfl, hr2, Matrix.PosSemidef.zero, fun _ => le_rfl,
      fun _ => by simp⟩
  let q : ℕ → Paper3.Mass := fun t => if t < T then m t else 0
  have halive : ∀ t < T, Paper3.LV.alive (q t) = 1 := fun t ht => by
    have h := (hmass t ht.le).2
    rw [Fin.sum_univ_three] at h
    simp only [q, if_pos ht, Paper3.LV.alive]
    exact h
  have hzero : ∀ t ∉ Finset.range T, Paper3.LV.alive (q t) = 0 := fun t ht => by
    rw [Finset.mem_range, not_lt] at ht
    simp only [q, if_neg (not_lt.mpr ht), Paper3.LV.alive, Pi.zero_apply]
    ring
  refine ⟨q, ?_, ⟨fun t => ?_, summable_of_ne_finset_zero hzero⟩, ?_⟩
  · simp only [q, if_pos (Nat.pos_of_ne_zero hT)]
    exact h0
  · by_cases h1 : t + 1 < T
    · obtain ⟨H, hH⟩ := hs t (by omega)
      have e1 : q t = m t := if_pos (by omega)
      have e2 : q (t+1) = m (t+1) := if_pos h1
      rw [e1, e2]
      exact ⟨(hmass (t+1) h1.le).1, H, 0, cone0, by rw [add_zero]; exact hH⟩
    · by_cases h2 : t + 1 = T
      · obtain ⟨H, hH⟩ := hs t (by omega)
        have e1 : q t = m t := if_pos (by omega)
        have e2 : q (t+1) = 0 := if_neg h1
        rw [e1, e2]
        refine ⟨fun _ => le_rfl, H, m T, ⟨(hmass T le_rfl).1, ?_⟩, ?_⟩
        · rw [hsq, hmT]
          exact hpR
        · rw [zero_add, ← h2]
          exact hH
      · have e1 : q t = 0 := if_neg (by omega)
        have e2 : q (t+1) = 0 := if_neg h1
        rw [e1, e2]
        exact ⟨fun _ => le_rfl, 0, 0, cone0, round0⟩
  · unfold Paper3.LV.cost
    rw [tsum_eq_sum hzero, Finset.sum_congr rfl fun t ht => halive t (Finset.mem_range.mp ht)]
    simp

/-- `E* ≤ T` for every exact depth `T`. -/
theorem expected_le {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) {T : ℕ} (hb : BitExact K n T) :
    bitExpectedOpt K n ≤ ((T : ℝ) : EReal) := by
  rw [Paper3.LV.Bridge.lvprogram_bit hk hn]
  exact sInf_le ⟨T, exact_cost hk hn hb, rfl⟩

theorem expected_nonneg {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) : 0 ≤ bitExpectedOpt K n := by
  rw [Paper3.LV.Bridge.lvprogram_bit hk hn]
  apply le_sInf
  rintro _ ⟨c, ⟨p, _, hS, rfl⟩, rfl⟩
  apply EReal.coe_nonneg.mpr
  apply tsum_nonneg
  intro t
  have h := fun i => (hS.step t).nonneg i
  unfold Paper3.LV.alive
  linarith [h 0, h 1, h 2]

theorem bitExact_Tstar {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) :
    BitExact K n (Paper.Partial.Limit.Tstar K n) := by
  have hNk : K < K*n := by nlinarith
  have hl := (Paper3.Finite.lbN_all hk hNk (Dvd.intro n rfl)).1
  rw [Paper.Partial.Depth.Tstar_eq hk hn]
  exact (Paper.Partial.Depth.bitExact_iff_depths hk hn _).mpr hl.1

/-- `E* ≤ T*` for partial search with `K, n ≥ 2`. -/
theorem expected_le_Tstar {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) :
    bitExpectedOpt K n ≤ ((Paper.Partial.Limit.Tstar K n : ℝ) : EReal) :=
  expected_le hk hn (bitExact_Tstar hk hn)

theorem expected_finite {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) :
    bitExpectedOpt K n ≠ ⊤ ∧ bitExpectedOpt K n ≠ ⊥ :=
  ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (expected_le_Tstar hk hn),
    ne_bot_of_le_ne_bot (by simp) (expected_nonneg hk hn)⟩

theorem expected_toReal_le {K n : ℕ} (hk : 2 ≤ K) (hn : 2 ≤ n) :
    (bitExpectedOpt K n).toReal ≤ Paper.Partial.Limit.Tstar K n := by
  have h := EReal.toReal_le_toReal (expected_le_Tstar hk hn) (expected_finite hk hn).2
    (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at h

/-- `limsup E*(Kn,K)/√(Kn) ≤ V_K`. -/
theorem expected_limsup {K : ℕ} (hk : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (bitExpectedOpt K n).toReal / √((K*n : ℕ) : ℝ) ≤ Paper3.Coeff.V K + δ := by
  have h := (Paper.Partial.Depth.exact_depth_limit_bit hk).eventually
    (gt_mem_nhds (show Paper3.Coeff.V K < Paper3.Coeff.V K + δ by linarith))
  filter_upwards [h, eventually_ge_atTop 2] with n h1 h2
  refine le_trans ?_ h1.le
  exact div_le_div_of_nonneg_right (expected_toReal_le hk h2) (Real.sqrt_nonneg _)

end Paper.Partial.LV
