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
* `lvgap_two_iff_ge`: `PartialLVGap 2 ↔ π/(4√2) ≤ Jinf 2`.
* `flow_lower`: every continuum flow with `s = 1` has cost at least `π/(4√2)`. With `s = 1` the
  halts keep `G₁ = G₀`, so the gap `g = Y₀ - Y₁` equals `p₀ - p₁`; the velocity bounds give
  `|g'|² ≤ 8 (L² - g²)` with `L ≤ 1` the live mass, so `arcsin(c g)/(2√2)` falls at rate at
  most `L` for every `c < 1`.
* `jinf_two`: `Jinf 2 = π/(4√2)`, and `lvgap_two`: the gap `PartialLVGap 2` holds.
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


/-! ## The continuum lower bound for `s = 1` -/

section lower
open MeasureTheory Set Paper3 Paper3.Continuum

/-- The pointwise speed bound of the potential `arcsin(c (p₀ - p₁))`, in square-root coordinates. -/
lemma speed_ineq' {a b r x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hx : |x| ≤ a * r) (hy : |y| ≤ b * r) (hL : a ^ 2 + b ^ 2 + r ^ 2 ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (4 * x - 4 * y) ≤
      2 * √2 * (a ^ 2 + b ^ 2 + r ^ 2) * √(1 - c ^ 2 * (a ^ 2 - b ^ 2) ^ 2) := by
  set L := a ^ 2 + b ^ 2 + r ^ 2 with hLdef
  set g := a ^ 2 - b ^ 2 with hgdef
  set M := r * (a + b) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hS : c * (4 * x - 4 * y) ≤ 4 * c * M := by
    have h1 : x - y ≤ M := by
      have := le_abs_self x
      have := neg_abs_le y
      rw [hMdef]
      nlinarith
    nlinarith
  have hgL : g ^ 2 ≤ L ^ 2 := by
    rw [hgdef, hLdef]
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg r, mul_nonneg (sq_nonneg a) (sq_nonneg b),
      mul_nonneg (sq_nonneg r) (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hL1 : L ^ 2 ≤ 1 := by nlinarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hQ0 : 0 ≤ 1 - c ^ 2 * g ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg g]
  have e1 : L ^ 2 - g ^ 2 - 2 * M ^ 2 = (2 * a * b - r ^ 2) ^ 2 := by
    rw [hLdef, hgdef, hMdef]
    ring
  have hM : 2 * M ^ 2 ≤ L ^ 2 - g ^ 2 := by nlinarith [sq_nonneg (2 * a * b - r ^ 2)]
  have hQ : c ^ 2 * (L ^ 2 - g ^ 2) ≤ L ^ 2 * (1 - c ^ 2 * g ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg L),
      mul_nonneg (sq_nonneg (c * g)) (sub_nonneg.mpr hL1)]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hR : (2 * √2 * L * √(1 - c ^ 2 * g ^ 2)) ^ 2 = 8 * L ^ 2 * (1 - c ^ 2 * g ^ 2) := by
    rw [show (2 * √2 * L * √(1 - c ^ 2 * g ^ 2)) ^ 2 =
      4 * √2 ^ 2 * L ^ 2 * √(1 - c ^ 2 * g ^ 2) ^ 2 by ring, h2, sq_sqrt hQ0]
    ring
  have h8 : (4 * c * M) ^ 2 ≤ (2 * √2 * L * √(1 - c ^ 2 * g ^ 2)) ^ 2 := by
    rw [hR]
    nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg c)]
  calc c * (4 * x - 4 * y) ≤ 4 * c * M := hS
    _ = √((4 * c * M) ^ 2) := (sqrt_sq (by positivity)).symm
    _ ≤ √((2 * √2 * L * √(1 - c ^ 2 * g ^ 2)) ^ 2) := sqrt_le_sqrt h8
    _ = 2 * √2 * L * √(1 - c ^ 2 * g ^ 2) := sqrt_sq (by positivity)

lemma speed_ineq {p0 p1 p2 x y c : ℝ} (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2)
    (hx : |x| ≤ √(p0 * p2)) (hy : |y| ≤ √(p1 * p2)) (hL : p0 + p1 + p2 ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (4 * x - 4 * y) ≤ 2 * √2 * (p0 + p1 + p2) * √(1 - c ^ 2 * (p0 - p1) ^ 2) := by
  rw [sqrt_mul h0] at hx
  rw [sqrt_mul h1] at hy
  have := speed_ineq' (sqrt_nonneg p0) (sqrt_nonneg p1) (sqrt_nonneg p2) hx hy
    (by rw [sq_sqrt h0, sq_sqrt h1, sq_sqrt h2]; exact hL) hc0 hc1
  rwa [sq_sqrt h0, sq_sqrt h1, sq_sqrt h2] at this

/-- `arcsin` is Lipschitz on `[-c, c]` for `c < 1`. -/
lemma arcsin_lip {c u v : ℝ} (hc : c < 1) (hu : |u| ≤ c) (hv : |v| ≤ c) :
    |arcsin u - arcsin v| ≤ 1 / √(1 - c ^ 2) * |u - v| := by
  have hc0 : 0 ≤ c := (abs_nonneg u).trans hu
  have hpos : 0 < 1 - c ^ 2 := by nlinarith
  have hd : ∀ w ∈ Icc (-c) c, HasDerivWithinAt arcsin (1 / √(1 - w ^ 2)) (Icc (-c) c) w := by
    intro w hw
    exact (hasDerivAt_arcsin (by linarith [hw.1]) (by linarith [hw.2])).hasDerivWithinAt
  have hb : ∀ w ∈ Icc (-c) c, ‖1 / √(1 - w ^ 2)‖ ≤ 1 / √(1 - c ^ 2) := by
    intro w hw
    have hw2 : w ^ 2 ≤ c ^ 2 := by nlinarith [hw.1, hw.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (sqrt_pos.mpr hpos)
    exact sqrt_le_sqrt (by linarith)
  have hmem : ∀ w, |w| ≤ c → w ∈ Icc (-c) c := fun w hw => ⟨by linarith [neg_abs_le w],
    by linarith [le_abs_self w]⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc (-c) c)
    (hmem v hv) (hmem u hu)
  simpa only [Real.norm_eq_abs] using this

variable {p Y G : ℝ → Mass}

lemma fg_eq (h : Flow 1 p Y G) {t : ℝ} (ht : 0 ≤ t) :
    coord Y 0 t - coord Y 1 t = p t 0 - p t 1 := by
  have hG := (h.halts ht).2
  simp only [one_pow, one_mul] at hG
  simp only [coord]
  rw [h.split t ht 0, h.split t ht 1, hG]
  ring

lemma fsum_le_one (h : Flow 1 p Y G) {t : ℝ} (ht : 0 ≤ t) :
    coord Y 0 t + coord Y 1 t + coord Y 2 t ≤ 1 := by
  set S : ℝ → ℝ := fun s => coord Y 0 s + coord Y 1 s + coord Y 2 s with hS
  have hac : AbsolutelyContinuousOnInterval (fun s => -S s) 0 t :=
    (((h.ac 0 le_rfl ht).add (h.ac 1 le_rfl ht)).add (h.ac 2 le_rfl ht)).neg
  have hd : ∀ᵐ s : ℝ, s ∈ Icc 0 t → -deriv (fun s => -S s) s ≤ 0 := by
    filter_upwards [h.ae le_rfl ht, h.velocity] with s hd hv hs
    obtain ⟨x, y, _, _, du, dv, dw⟩ := hv hs.1
    have h3 := ((hd hs 0).hasDerivAt.add (hd hs 1).hasDerivAt).add (hd hs 2).hasDerivAt
    rw [du, dv, dw] at h3
    have hS' : HasDerivAt S 0 s := by
      convert h3 using 1
      ring
    have hn : HasDerivAt (fun s => -S s) (-0) s := hS'.neg
    rw [hn.deriv]
    simp
  have i2 := integrate ht hac intervalIntegrable_const hd
  simp only [intervalIntegral.integral_const, smul_zero] at i2
  have h0 : S 0 = 1 := by
    simp only [hS, coord, h.initial]
    norm_num
  have : S t ≤ 1 := by linarith
  exact this

lemma flive_le (h : Flow 1 p Y G) {t : ℝ} (ht : 0 ≤ t) : Paper3.Continuum.total p t ≤ 1 := by
  have h1 := fsum_le_one h ht
  have hG := (h.halts ht).1
  simp only [coord] at h1
  rw [Paper3.Continuum.total]
  rw [h.split t ht 0, h.split t ht 1, h.split t ht 2] at h1
  linarith [hG 0, hG 1, hG 2]

lemma fgap_le (h : Flow 1 p Y G) {t : ℝ} (ht : 0 ≤ t) :
    |coord Y 0 t - coord Y 1 t| ≤ Paper3.Continuum.total p t := by
  rw [fg_eq h ht, Paper3.Continuum.total, abs_le]
  have := h.positive t ht
  constructor <;> linarith [this 0, this 1, this 2]

/-- Some time with live mass below `ε`. -/
lemma fsmall (h : Flow 1 p Y G) (hfi : IntegrableOn (Paper3.Continuum.total p) (Ici 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ b, 0 ≤ b ∧ Paper3.Continuum.total p b ≤ ε := by
  by_contra hne
  push_neg at hne
  set J := ∫ t in Ici 0, Paper3.Continuum.total p t
  set n : ℝ := |J| / ε + 1
  have hn : 0 ≤ n := by positivity
  have h1 : ∫ t in (0:ℝ)..n, ε ≤ ∫ t in (0:ℝ)..n, Paper3.Continuum.total p t :=
    intervalIntegral.integral_mono_on hn intervalIntegrable_const (Continuum.Flow.int hfi le_rfl hn)
      fun t ht => (hne t ht.1).le
  have h2 := h.bound hfi le_rfl hn
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h3 : n * ε = |J| + ε := by
    rw [show n = |J| / ε + 1 from rfl, add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
  have := le_abs_self J
  linarith

/-- Every continuum flow with `s = 1` costs at least `π/(4√2)`. -/
theorem flow_lower (h : Flow 1 p Y G) (hfi : IntegrableOn (Paper3.Continuum.total p) (Ici 0)) :
    π / (4 * √2) ≤ ∫ t in Ici 0, Paper3.Continuum.total p t := by
  set J := ∫ t in Ici 0, Paper3.Continuum.total p t
  have hs2 : 0 < 2 * √2 := by positivity
  -- the bound for each `ε ∈ (0,1)`
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → (arcsin (1 - ε) - arcsin ε) / (2 * √2) ≤ J := by
    intro ε hε0 hε1
    set c := 1 - ε with hcdef
    have hc0 : 0 ≤ c := by linarith
    have hc1 : c < 1 := by linarith
    obtain ⟨b, hb0, hbε⟩ := fsmall h hfi hε0
    obtain ⟨LY, hLY, hl⟩ := h.lip
    set F : ℝ → ℝ := fun t => arcsin (c * (coord Y 0 t - coord Y 1 t)) / (2 * √2) with hF
    have hgc : ∀ t, 0 ≤ t → |c * (coord Y 0 t - coord Y 1 t)| ≤ c := by
      intro t ht
      rw [abs_mul, abs_of_nonneg hc0]
      have := (fgap_le h ht).trans (flive_le h ht)
      nlinarith [abs_nonneg (coord Y 0 t - coord Y 1 t)]
    -- `F` is Lipschitz, hence absolutely continuous
    have hK : 0 ≤ 1 / √(1 - c ^ 2) := by positivity
    have hFl : Lip (Ici 0) F (1 / √(1 - c ^ 2) * (2 * LY)) := by
      intro u hu v hv
      have hA := arcsin_lip hc1 (hgc u hu) (hgc v hv)
      have hu0 := hl 0 u hu v hv
      have hu1 := hl 1 u hu v hv
      have hgd : |c * (coord Y 0 u - coord Y 1 u) - c * (coord Y 0 v - coord Y 1 v)| ≤
          2 * LY * |u - v| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
        have : |coord Y 0 u - coord Y 1 u - (coord Y 0 v - coord Y 1 v)| ≤
            |coord Y 0 u - coord Y 0 v| + |coord Y 1 u - coord Y 1 v| := by
          rw [show coord Y 0 u - coord Y 1 u - (coord Y 0 v - coord Y 1 v) =
            (coord Y 0 u - coord Y 0 v) - (coord Y 1 u - coord Y 1 v) by ring]
          exact abs_sub _ _
        have hc1' : c ≤ 1 := hc1.le
        nlinarith [abs_nonneg (coord Y 0 u - coord Y 1 u - (coord Y 0 v - coord Y 1 v)),
          abs_nonneg (u - v)]
      have hs1 : (1:ℝ) ≤ 2 * √2 := by
        have : (1:ℝ) ≤ √2 := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt (by norm_num)
        linarith
      simp only [hF]
      rw [← sub_div, abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
      calc |arcsin (c * (coord Y 0 u - coord Y 1 u)) - arcsin (c * (coord Y 0 v - coord Y 1 v))|
          ≤ 1 / √(1 - c ^ 2) * (2 * LY * |u - v|) := hA.trans (mul_le_mul_of_nonneg_left hgd hK)
        _ = 1 / √(1 - c ^ 2) * (2 * LY) * |u - v| * 1 := by ring
        _ ≤ 1 / √(1 - c ^ 2) * (2 * LY) * |u - v| * (2 * √2) := by
          apply mul_le_mul_of_nonneg_left hs1
          positivity
    have hFac : AbsolutelyContinuousOnInterval F 0 b := by
      apply hFl.ac (by positivity)
      rw [uIcc_of_le hb0]
      exact fun t ht => ht.1
    -- the speed bound
    have hspeed : ∀ᵐ t : ℝ, t ∈ Icc 0 b → -deriv F t ≤ Paper3.Continuum.total p t := by
      filter_upwards [h.ae le_rfl hb0, h.velocity] with t hd hv ht
      obtain ⟨x, y, hx, hy, du, dv, _⟩ := hv ht.1
      have hg := hgc t ht.1
      have hne1 : c * (coord Y 0 t - coord Y 1 t) ≠ -1 := by
        intro he; rw [he] at hg; norm_num at hg; linarith
      have hne2 : c * (coord Y 0 t - coord Y 1 t) ≠ 1 := by
        intro he; rw [he] at hg; norm_num at hg; linarith
      have hgd : HasDerivAt (fun s => c * (coord Y 0 s - coord Y 1 s))
          (c * (deriv (coord Y 0) t - deriv (coord Y 1) t)) t :=
        ((hd ht 0).hasDerivAt.sub (hd ht 1).hasDerivAt).const_mul c
      have hFd := ((hasDerivAt_arcsin hne1 hne2).comp t hgd).div_const (2 * √2)
      have hFd' : deriv F t = 1 / √(1 - (c * (coord Y 0 t - coord Y 1 t)) ^ 2) *
          (c * (deriv (coord Y 0) t - deriv (coord Y 1) t)) / (2 * √2) := hFd.deriv
      rw [hFd', du, dv, fg_eq h ht.1]
      have hp := h.positive t ht.1
      have hsp := speed_ineq (c := c) (hp 0) (hp 1) (hp 2) hx (by simpa using hy)
        (flive_le h ht.1) hc0 hc1.le
      have hQ : 0 < 1 - (c * (p t 0 - p t 1)) ^ 2 := by
        have hg' := hg
        rw [fg_eq h ht.1] at hg'
        have : (c * (p t 0 - p t 1)) ^ 2 ≤ c ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hg' 2
        nlinarith
      rw [mul_pow] at hQ
      rw [mul_pow, Paper3.Continuum.total]
      have hsq := sqrt_pos.mpr hQ
      rw [show -(1 / √(1 - c ^ 2 * (p t 0 - p t 1) ^ 2) * (c * (-4 * x - -4 * 1 * y)) / (2 * √2)) =
        c * (4 * x - 4 * y) / (2 * √2 * √(1 - c ^ 2 * (p t 0 - p t 1) ^ 2)) by
          field_simp
          ring]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hsp]
    have hint := integrate hb0 hFac (Continuum.Flow.int hfi le_rfl hb0) hspeed
    have hJ := h.bound hfi le_rfl hb0
    have hF0 : F 0 = arcsin c / (2 * √2) := by
      simp only [hF, coord, h.initial]
      norm_num
    have hFb : F b ≤ arcsin ε / (2 * √2) := by
      simp only [hF]
      apply div_le_div_of_nonneg_right _ hs2.le
      apply monotone_arcsin
      have h1 := fgap_le h hb0
      calc c * (coord Y 0 b - coord Y 1 b) ≤ |c * (coord Y 0 b - coord Y 1 b)| := le_abs_self _
        _ = c * |coord Y 0 b - coord Y 1 b| := by rw [abs_mul, abs_of_nonneg hc0]
        _ ≤ 1 * Paper3.Continuum.total p b := mul_le_mul hc1.le h1 (abs_nonneg _) zero_le_one
        _ ≤ ε := by linarith
    rw [hF0] at hint
    rw [sub_div]
    linarith
  -- let `ε → 0`
  have hlim : Tendsto (fun ε : ℝ => (arcsin (1 - ε) - arcsin ε) / (2 * √2)) (𝓝[>] 0)
      (𝓝 ((arcsin (1 - 0) - arcsin 0) / (2 * √2))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Continuous.tendsto
    fun_prop
  rw [sub_zero, arcsin_one, arcsin_zero, sub_zero] at hlim
  have hval : π / 2 / (2 * √2) = π / (4 * √2) := by
    field_simp
    ring
  rw [hval] at hlim
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with ε h0 h1
  exact key ε h0 h1

theorem jinf_two_ge : ((π / (4 * √2) : ℝ) : EReal) ≤ Jinf ((2:ℕ):ℝ) := by
  apply le_sInf
  rintro _ ⟨p, Y, G, h, hi, rfl⟩
  rw [s_one] at h
  exact EReal.coe_le_coe_iff.mpr (flow_lower h hi)

end lower

/-- The continuum two-block value: `Jinf 2 = π/(4√2)`. -/
theorem jinf_two : Paper3.Continuum.Jinf ((2:ℕ):ℝ) = ((π / (4 * √2) : ℝ) : EReal) :=
  le_antisymm jinf_two_le jinf_two_ge

/-- The `E*` gap of `prop:partial` holds for `K = 2`. -/
theorem lvgap_two : Paper.RowGaps.PartialLVGap 2 :=
  lvgap_two_iff.mpr jinf_two

end Paper.Partial.Two
