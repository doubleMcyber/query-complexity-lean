import QueryComplexityLean.Paper4.RowGaps

/-!
# `prop:partial` (c), the `E*` clause for `K = 2`

For two blocks Paper 3 solves the reduced Las Vegas program exactly (`Paper3.LV.lvktwo_N`) and
gives its asymptotics (`Paper3.LV.lv_asymptotics`). With the algorithm-level identification
`Paper3.LV.Bridge.lvprogram_bit` this gives:

* `expected_two`: `E*(2n, 2) = answer(2n)` for every `n ≥ 2`.
* `expected_two_limit`: `E*(2n, 2)/√(2n) → π/(4√2)`.
* `lvgap_two_iff`: the gap `Paper.RowGaps.PartialLVGap 2` holds if and only if the continuum
  value is `Jinf 2 = π/(4√2)`. So for `K = 2` the remaining gap is a statement about the
  continuum program alone.
* `jinf_two_le`: `Jinf 2 ≤ π/(4√2)`, by the continuum flow of the exact run: rotation at full
  speed for time `π/(4√2)` (`Yf`), then one halt of all mass (`Gf`, in the ratio `G₁ = G₀`).
* `lvgap_two_iff_ge`: `PartialLVGap 2 ↔ π/(4√2) ≤ Jinf 2`; only the continuum lower bound is
  missing for `K = 2`.
-/

noncomputable section
namespace Paper.Partial.Two
open Filter Real PartialSearch PartialSearch.Quantum
open scoped Topology

/-- The canonical direction for `k = 2` is Paper 3's two-block direction. -/
lemma dir_two {N : ℝ} (hN : 2 ≤ N) :
    Paper3.Finite.dir ((2:ℕ):ℝ) N = Paper3.LV.dir (1/√N) (√(1 - 2/N)) := by
  have hN0 : 0 < N := by linarith
  have hsN : 0 < √N := sqrt_pos.mpr hN0
  have h1 : √(((2:ℕ):ℝ) - 1) = 1 := by norm_num
  have h2 : √(N - ((2:ℕ):ℝ)) / √N = √(1 - 2/N) := by
    rw [← sqrt_div' _ hN0.le]
    congr 1
    rw [sub_div, div_self hN0.ne']
    norm_num
  funext i
  fin_cases i
  · norm_num [Paper3.Finite.dir, Paper3.LV.dir]
  · norm_num [Paper3.Finite.dir, Paper3.LV.dir]
  · simp only [Paper3.Finite.dir, Paper3.LV.dir]
    exact h2

/-- `E*` for two blocks is Paper 3's exact two-block answer. -/
theorem expected_two {n : ℕ} (hn : 2 ≤ n) :
    bitExpectedOpt 2 n = ((Paper3.LV.answer (2*n) : ℝ) : EReal) := by
  have hN : (4:ℕ) ≤ 2*n := by omega
  have h := Paper3.LV.lvktwo_N hN
  have hc : ((2*n : ℕ) : ℝ) = ((2:ℕ):ℝ) * n := by norm_num
  have hs : √(((2:ℕ):ℝ) - 1) = 1 := by norm_num
  have hd := dir_two (N := ((2:ℕ):ℝ) * n) (by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith)
  rw [Paper3.LV.Bridge.lvprogram_bit (le_refl 2) hn, hs, hd]
  rw [hc] at h
  apply le_antisymm
  · exact sInf_le ⟨_, h.1, rfl⟩
  · apply le_sInf
    rintro _ ⟨c, hc', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h.2 hc')

/-- `E*(2n, 2)/√(2n) → π/(4√2)`. -/
theorem expected_two_limit :
    Tendsto (fun n : ℕ => (bitExpectedOpt 2 n).toReal / √((2*n : ℕ) : ℝ)) atTop
      (𝓝 (π / (4 * √2))) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have h := Paper3.LV.lv_asymptotics.2.comp h2
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply]
  rw [expected_two hn, EReal.toReal_coe]

/-- For `K = 2` the `E*` gap of `prop:partial` is exactly the continuum identity
`Jinf 2 = π/(4√2)`. -/
theorem lvgap_two_iff :
    Paper.RowGaps.PartialLVGap 2 ↔ Paper3.Continuum.Jinf ((2:ℕ):ℝ) = ((π / (4 * √2) : ℝ) : EReal) := by
  constructor
  · rintro ⟨J, hJ, hlim⟩
    rw [hJ, tendsto_nhds_unique hlim expected_two_limit]
  · intro h
    exact ⟨_, h, expected_two_limit⟩


/-! ## The continuum flow of the exact two-block run -/

section flow
open MeasureTheory Set Paper3 Paper3.Continuum

/-- The rotation time `π/(4√2)` of the exact two-block run. -/
def T2 : ℝ := π / (4 * √2)

lemma T2_pos : 0 < T2 := by unfold T2; positivity

/-- The rotation angle, frozen at `π/2` from time `T2` on. -/
def ang (t : ℝ) : ℝ := 2 * √2 * min t T2

lemma ang_early {t : ℝ} (h : t ≤ T2) : ang t = 2 * √2 * t := by rw [ang, min_eq_left h]

lemma ang_late {t : ℝ} (h : T2 ≤ t) : ang t = π / 2 := by
  have hs : √2 ≠ 0 := by positivity
  rw [ang, min_eq_right h, T2]
  field_simp
  norm_num

lemma ang_lip (x y : ℝ) : |ang x - ang y| ≤ 2 * √2 * |x - y| := by
  rw [ang, ang, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * √2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := abs_min_sub_min_le_max x T2 y T2
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  exact this

/-- Total masses: level 0 `((1 + cos θ)/2)²`, level 1 `((1 - cos θ)/2)²`, level 2 `sin² θ / 2`. -/
def Yf (t : ℝ) : Mass :=
  ![(1 + cos (ang t)) ^ 2 / 4, (1 - cos (ang t)) ^ 2 / 4, sin (ang t) ^ 2 / 2]

/-- All mass halts at `T2`, in the ratio `1/4 : 1/4 : 1/2`. -/
def Gf (t : ℝ) : Mass := if t < T2 then 0 else ![1/4, 1/4, 1/2]

def pf (t : ℝ) : Mass := Yf t - Gf t

lemma lip0 (a b : ℝ) : |(1 + cos a) ^ 2 / 4 - (1 + cos b) ^ 2 / 4| ≤ |a - b| := by
  have h1 := abs_cos_sub_cos_le a b
  have h2 : |2 + cos a + cos b| ≤ 4 := abs_le.mpr
    ⟨by linarith [neg_one_le_cos a, neg_one_le_cos b], by linarith [cos_le_one a, cos_le_one b]⟩
  rw [show (1 + cos a) ^ 2 / 4 - (1 + cos b) ^ 2 / 4 = (cos a - cos b) * (2 + cos a + cos b) / 4 by
    ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc |cos a - cos b| * |2 + cos a + cos b| / 4 ≤ |a - b| * 4 / 4 := by gcongr
    _ = |a - b| := by ring

lemma lip1 (a b : ℝ) : |(1 - cos a) ^ 2 / 4 - (1 - cos b) ^ 2 / 4| ≤ |a - b| := by
  have h1 := abs_cos_sub_cos_le a b
  have h2 : |cos a + cos b - 2| ≤ 4 := abs_le.mpr
    ⟨by linarith [neg_one_le_cos a, neg_one_le_cos b], by linarith [cos_le_one a, cos_le_one b]⟩
  rw [show (1 - cos a) ^ 2 / 4 - (1 - cos b) ^ 2 / 4 = (cos a - cos b) * (cos a + cos b - 2) / 4 by
    ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc |cos a - cos b| * |cos a + cos b - 2| / 4 ≤ |a - b| * 4 / 4 := by gcongr
    _ = |a - b| := by ring

lemma lip2 (a b : ℝ) : |sin a ^ 2 / 2 - sin b ^ 2 / 2| ≤ |a - b| := by
  have h1 := abs_sin_sub_sin_le a b
  have h2 : |sin a + sin b| ≤ 2 := abs_le.mpr
    ⟨by linarith [neg_one_le_sin a, neg_one_le_sin b], by linarith [sin_le_one a, sin_le_one b]⟩
  rw [show sin a ^ 2 / 2 - sin b ^ 2 / 2 = (sin a - sin b) * (sin a + sin b) / 2 by
    ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc |sin a - sin b| * |sin a + sin b| / 2 ≤ |a - b| * 2 / 2 := by gcongr
    _ = |a - b| := by ring

lemma Yf_lip (i : Fin 3) : Lip (Ici 0) (coord Yf i) 3 := by
  intro x _ y _
  have hxy := ang_lip x y
  have hs : √2 < 1.5 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have h3 : 2 * √2 * |x - y| ≤ 3 * |x - y| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have key : |coord Yf i x - coord Yf i y| ≤ |ang x - ang y| := by
    fin_cases i
    · exact lip0 (ang x) (ang y)
    · exact lip1 (ang x) (ang y)
    · exact lip2 (ang x) (ang y)
  linarith

lemma pf_early {t : ℝ} (h : t < T2) : pf t = Yf t := by
  simp [pf, Gf, h]

lemma pf_late {t : ℝ} (h : T2 ≤ t) : pf t = 0 := by
  have hn : ¬ t < T2 := not_lt.mpr h
  funext i
  fin_cases i <;> simp [pf, Yf, Gf, hn, ang_late h] <;> norm_num

lemma hd0 (t : ℝ) : HasDerivAt (fun s => (1 + cos (2 * √2 * s)) ^ 2 / 4)
    (-(√2 * (1 + cos (2 * √2 * t)) * sin (2 * √2 * t))) t := by
  have h := ((((hasDerivAt_id' t).const_mul (2 * √2)).cos).const_add 1).pow 2 |>.div_const 4
  convert h using 1
  norm_num
  ring

lemma hd1 (t : ℝ) : HasDerivAt (fun s => (1 - cos (2 * √2 * s)) ^ 2 / 4)
    (√2 * (1 - cos (2 * √2 * t)) * sin (2 * √2 * t)) t := by
  have h := ((((hasDerivAt_id' t).const_mul (2 * √2)).cos).const_sub 1).pow 2 |>.div_const 4
  convert h using 1
  norm_num
  ring

lemma hd2 (t : ℝ) : HasDerivAt (fun s => sin (2 * √2 * s) ^ 2 / 2)
    (2 * √2 * sin (2 * √2 * t) * cos (2 * √2 * t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (2 * √2)).sin).pow 2 |>.div_const 2
  convert h using 1
  norm_num
  ring

lemma velocity_early {t : ℝ} (h0 : 0 ≤ t) (h : t < T2) :
    InVelocity 1 (pf t 0) (pf t 1) (pf t 2) (deriv (coord Yf 0) t) (deriv (coord Yf 1) t)
      (deriv (coord Yf 2) t) := by
  have ev : ∀ i : Fin 3, coord Yf i =ᶠ[𝓝 t] fun s =>
      ![(1 + cos (2 * √2 * s)) ^ 2 / 4, (1 - cos (2 * √2 * s)) ^ 2 / 4,
        sin (2 * √2 * s) ^ 2 / 2] i := by
    intro i
    filter_upwards [Iio_mem_nhds h] with s hs
    simp only [coord, Yf, ang_early (le_of_lt hs)]
  have d0 : deriv (coord Yf 0) t = -(√2 * (1 + cos (2 * √2 * t)) * sin (2 * √2 * t)) :=
    ((hd0 t).congr_of_eventuallyEq (ev 0)).deriv
  have d1 : deriv (coord Yf 1) t = √2 * (1 - cos (2 * √2 * t)) * sin (2 * √2 * t) :=
    ((hd1 t).congr_of_eventuallyEq (ev 1)).deriv
  have d2 : deriv (coord Yf 2) t = 2 * √2 * sin (2 * √2 * t) * cos (2 * √2 * t) :=
    ((hd2 t).congr_of_eventuallyEq (ev 2)).deriv
  rw [d0, d1, d2, pf_early h]
  have e0 : Yf t 0 = (1 + cos (2 * √2 * t)) ^ 2 / 4 := by
    simp only [Yf, ang_early h.le]; rfl
  have e1 : Yf t 1 = (1 - cos (2 * √2 * t)) ^ 2 / 4 := by
    simp only [Yf, ang_early h.le]; rfl
  have e2 : Yf t 2 = sin (2 * √2 * t) ^ 2 / 2 := by
    simp only [Yf, ang_early h.le]; rfl
  rw [e0, e1, e2]
  set c := cos (2 * √2 * t)
  set sn := sin (2 * √2 * t)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  refine ⟨√2 * (1 + c) * sn / 4, -(√2 * (1 - c) * sn / 4), ?_, ?_, ?_, ?_, ?_⟩
  · apply abs_le_sqrt
    apply le_of_eq
    linear_combination ((1 + c) ^ 2 * sn ^ 2 / 16) * h2
  · apply abs_le_sqrt
    apply le_of_eq
    linear_combination ((1 - c) ^ 2 * sn ^ 2 / 16) * h2
  · ring
  · ring
  · ring

lemma velocity_late {t : ℝ} (h : T2 < t) :
    InVelocity 1 (pf t 0) (pf t 1) (pf t 2) (deriv (coord Yf 0) t) (deriv (coord Yf 1) t)
      (deriv (coord Yf 2) t) := by
  have dz : ∀ i : Fin 3, deriv (coord Yf i) t = 0 := by
    intro i
    have ev : coord Yf i =ᶠ[𝓝 t] fun _ => Yf T2 i := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp only [coord, Yf, ang_late hs.le, ang_late (le_refl T2)]
    exact ((hasDerivAt_const t (Yf T2 i)).congr_of_eventuallyEq ev).deriv
  rw [dz 0, dz 1, dz 2, pf_late h.le]
  exact ⟨0, 0, by simp, by simp, by simp, by simp, by simp⟩

lemma s_one : √(((2:ℕ):ℝ) - 1) = 1 := by norm_num

theorem flow_one : Flow 1 pf Yf Gf where
  initial := by
    have h0 : ang 0 = 0 := by rw [ang_early T2_pos.le]; ring
    funext i
    fin_cases i <;> norm_num [Yf, h0]
  lip := ⟨3, by norm_num, Yf_lip⟩
  start := by simp [Gf, T2_pos]
  halt := by
    intro a b _ hab
    by_cases ha : a < T2 <;> by_cases hb : b < T2
    · simp [Gf, ha, hb]
    · refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> norm_num [Gf, ha, hb]
      · norm_num [Gf, ha, hb]
    · exact absurd (lt_of_le_of_lt hab hb) ha
    · simp [Gf, ha, hb]
  split := by
    intro t _ i
    simp [pf]
  positive := by
    intro t _ i
    by_cases h : t < T2
    · rw [pf_early h]
      fin_cases i <;> simp [Yf] <;> positivity
    · rw [pf_late (not_lt.mp h)]
      simp
  velocity := by
    have hae : ∀ᵐ t : ℝ, t ≠ T2 := by
      rw [ae_iff]
      simp
    filter_upwards [hae] with t ht h0
    rcases lt_or_gt_of_ne ht with h | h
    · exact velocity_early h0 h
    · exact velocity_late h

lemma total_early {t : ℝ} (h : t < T2) : Paper3.Continuum.total pf t = 1 := by
  rw [Paper3.Continuum.total, pf_early h]
  simp only [Yf]
  have := sin_sq_add_cos_sq (ang t)
  show (1 + cos (ang t)) ^ 2 / 4 + (1 - cos (ang t)) ^ 2 / 4 + sin (ang t) ^ 2 / 2 = 1
  linear_combination (1/2) * this

lemma total_late {t : ℝ} (h : T2 ≤ t) : Paper3.Continuum.total pf t = 0 := by
  simp [Paper3.Continuum.total, pf_late h]

theorem cost_two : IntegrableOn (Paper3.Continuum.total pf) (Ici 0) ∧ ∫ t in Ici 0, Paper3.Continuum.total pf t = π / (4 * √2) := by
  have hU : Ici (0:ℝ) = Ico 0 T2 ∪ Ici T2 := (Ico_union_Ici_eq_Ici T2_pos.le).symm
  have hdis : Disjoint (Ico (0:ℝ) T2) (Ici T2) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_lt.mpr hx')
  have eq1 : EqOn (Paper3.Continuum.total pf) (fun _ => (1:ℝ)) (Ico 0 T2) := fun t ht => total_early ht.2
  have eq2 : EqOn (Paper3.Continuum.total pf) (fun _ => (0:ℝ)) (Ici T2) := fun t ht => total_late ht
  have h1 : IntegrableOn (Paper3.Continuum.total pf) (Ico 0 T2) :=
    ((continuous_const : Continuous fun _ : ℝ => (1:ℝ)).integrableOn_Icc.mono_set
      Ico_subset_Icc_self).congr_fun eq1.symm measurableSet_Ico
  have h2 : IntegrableOn (Paper3.Continuum.total pf) (Ici T2) :=
    (integrableOn_zero).congr_fun eq2.symm measurableSet_Ici
  refine ⟨by rw [hU]; exact h1.union h2, ?_⟩
  rw [hU, setIntegral_union hdis measurableSet_Ici h1 h2,
    setIntegral_congr_fun measurableSet_Ico eq1, setIntegral_congr_fun measurableSet_Ici eq2,
    setIntegral_const, integral_zero, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le T2_pos.le]
  simp [T2]

/-- `Jinf 2 ≤ π/(4√2)`: the exact run is a continuum flow of cost `π/(4√2)`. -/
theorem jinf_two_le : Jinf ((2:ℕ):ℝ) ≤ ((π / (4 * √2) : ℝ) : EReal) := by
  unfold Jinf
  have hf : Flow (√(((2:ℕ):ℝ) - 1)) pf Yf Gf := by
    rw [s_one]
    exact flow_one
  refine sInf_le_of_le ⟨pf, Yf, Gf, hf, cost_two.1, rfl⟩ ?_
  rw [cost_two.2]

end flow

/-- For `K = 2` the `E*` gap of `prop:partial` is exactly the continuum lower bound
`Jinf 2 ≥ π/(4√2)`. -/
theorem lvgap_two_iff_ge :
    Paper.RowGaps.PartialLVGap 2 ↔
      ((π / (4 * √2) : ℝ) : EReal) ≤ Paper3.Continuum.Jinf ((2:ℕ):ℝ) := by
  rw [lvgap_two_iff]
  constructor
  · intro h
    rw [h]
  · intro h
    exact le_antisymm jinf_two_le h

end Paper.Partial.Two
