import QueryComplexityLean.Paper4.OneTwoRelaxed
import QueryComplexityLean.Paper4.OneTwoAsymp

/-!
# Find-one under |x| ∈ {1,2}: `J_rel ≤ γ`, hence `J_rel = γ`

An explicit relaxed trajectory (`Paper.OneTwo.Relaxed.Traj`) with orbit costs at most
`γ = π/8 + 1/4`. In both orbits the Gram data stay rank one: orbit `i` (0: 1-subsets,
1: 2-subsets) has amplitude `A_i` on level 0 and `B_i` on level 1, `Γ₀ = (A Aᵀ)/2`,
`Γ₁ = (B Bᵀ)/2`, `Γ₂ = 0`, one common direction in the workspace for all slots.

* For `t ≤ t₀ = π/8`: rotation at full speed, `A_i = cos(ω_i t)`, `B_i = sin(ω_i t)`,
  `ω₀ = 2`, `ω₁ = 2√2` (the edges of `gen`); no halts.
* For `t ≥ t₀`: rotation at full speed and continuous halting of level-1 data at rate 8
  (`Gc' = 4 B Bᵀ`, in the cone `{Γ₀ = 0}`): `A' = -ω B`, `B' = ω A - 4B`, solved in closed
  form (`pa`, `pb`). Orbit 0 stays at the angle `π/4` with mass `e^{-4(t-t₀)}`.
* `Y(t) = Γ(0) + ∫₀ᵗ F`, where `F(t) ∈ V(Γ(t))` is the rotation velocity (`vel_mem`), so `Y` is
  Lipschitz and `Y' = F` everywhere; `G_c = Y - Γ`.
* Costs: each orbit pays `π/8` on `[0, t₀]`; after `t₀` the continuum Lyapunov forms
  `Q₁ = [[3/2,-1],[-1,1]]`, `Q₂ = [[3/5,-9/40],[-9/40,3/10]]` bound the rest by `1/4`.
* `jrel_le_gamma`, `jrel_eq_gamma`: `J_rel = γ`.
-/

noncomputable section
namespace Paper.OneTwo.RelaxedUpper
open Real Filter Set MeasureTheory Matrix Paper.Velocity Paper.OneTwo.Relaxed
open Paper.OneTwo.Upper (qf quad_nonpos qf_nonneg sqrt2_bounds Q1_limit Q2_limit)
open scoped Topology

/-! ## Amplitudes -/

def t0 : ℝ := π / 8
def om (i : ℕ) : ℝ := if i = 0 then 2 else 2 * √2
def c0 : ℝ := cos (2 * √2 * t0)
def s0 : ℝ := sin (2 * √2 * t0)

/-- Damped rotation `e^{-2τ}(α cos 2τ + β sin 2τ)`, `τ = t - t₀`. -/
def dr (α β t : ℝ) : ℝ := exp (-2 * (t - t0)) * (α * cos (2 * (t - t0)) + β * sin (2 * (t - t0)))

def ex (t : ℝ) : ℝ := exp (-2 * (t - t0))

def pa (i : ℕ) (t : ℝ) : ℝ := if i = 0 then ex t * (√2 / 2) else dr c0 (c0 - √2 * s0) t
def pb (i : ℕ) (t : ℝ) : ℝ := if i = 0 then ex t * (√2 / 2) else dr s0 (√2 * c0 - s0) t

def A (i : ℕ) (t : ℝ) : ℝ := if t ≤ t0 then cos (om i * t) else pa i t
def B (i : ℕ) (t : ℝ) : ℝ := if t ≤ t0 then sin (om i * t) else pb i t

lemma sqrt2_sq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)

lemma ex_deriv (t : ℝ) : HasDerivAt ex (-2 * ex t) t := by
  have h1 : HasDerivAt (fun t => -2 * (t - t0)) (-2) t := by
    simpa using ((hasDerivAt_id t).sub_const t0).const_mul (-2)
  have := h1.exp
  unfold ex
  convert this using 1
  ring

lemma dr_deriv (α β t : ℝ) : HasDerivAt (dr α β)
    (ex t * ((-2 * α + 2 * β) * cos (2 * (t - t0)) + (-2 * β - 2 * α) * sin (2 * (t - t0)))) t := by
  have h2 : HasDerivAt (fun t => 2 * (t - t0)) 2 t := by
    simpa using ((hasDerivAt_id t).sub_const t0).const_mul 2
  have hc := h2.cos
  have hs := h2.sin
  have := (ex_deriv t).mul ((hc.const_mul α).add (hs.const_mul β))
  have e : dr α β = fun t => ex t * (α * cos (2 * (t - t0)) + β * sin (2 * (t - t0))) := rfl
  rw [e]
  convert this using 1
  simp only [Pi.add_apply]
  ring

lemma pa_deriv (i : ℕ) (t : ℝ) : HasDerivAt (pa i) (-(om i * pb i t)) t := by
  by_cases hi : i = 0
  · subst hi
    have e : pa 0 = fun y => ex y * (√2 / 2) := by funext y; simp [pa]
    rw [e]
    have := (ex_deriv t).mul_const (√2 / 2)
    convert this using 1
    simp only [pb, om, ↓reduceIte]
    ring
  · have := dr_deriv c0 (c0 - √2 * s0) t
    have e : pa i = dr c0 (c0 - √2 * s0) := by funext t; simp [pa, hi]
    rw [e]
    simp only [pb, om, hi, if_false, dr]
    convert this using 1
    simp only [ex]
    linear_combination (-2 * exp (-2 * (t - t0)) * c0 * sin (2 * (t - t0))) * sqrt2_sq

lemma pb_deriv (i : ℕ) (t : ℝ) : HasDerivAt (pb i) (om i * pa i t - 4 * pb i t) t := by
  by_cases hi : i = 0
  · subst hi
    have e : pb 0 = fun y => ex y * (√2 / 2) := by funext y; simp [pb]
    rw [e]
    have := (ex_deriv t).mul_const (√2 / 2)
    convert this using 1
    simp only [pa, pb, om, ↓reduceIte]
    ring
  · have := dr_deriv s0 (√2 * c0 - s0) t
    have e : pb i = dr s0 (√2 * c0 - s0) := by funext t; simp [pb, hi]
    rw [e]
    simp only [pa, om, hi, if_false, dr]
    convert this using 1
    simp only [ex]
    linear_combination (exp (-2 * (t - t0)) * (-2 * s0) * sin (2 * (t - t0))) * sqrt2_sq

lemma pa_t0 (i : ℕ) : pa i t0 = cos (om i * t0) := by
  by_cases hi : i = 0
  · subst hi
    simp only [pa, om, eq_self_iff_true, ↓reduceIte, if_true, ex, sub_self, mul_zero, Real.exp_zero, one_mul]
    rw [show 2 * t0 = π / 4 by unfold t0; ring, cos_pi_div_four]
  · simp [pa, om, hi, dr, c0]

lemma pb_t0 (i : ℕ) : pb i t0 = sin (om i * t0) := by
  by_cases hi : i = 0
  · subst hi
    simp only [pb, om, eq_self_iff_true, ↓reduceIte, if_true, ex, sub_self, mul_zero, Real.exp_zero, one_mul]
    rw [show 2 * t0 = π / 4 by unfold t0; ring, sin_pi_div_four]
  · simp [pb, om, hi, dr, s0]

lemma pa_cont (i : ℕ) : Continuous (pa i) :=
  continuous_iff_continuousAt.mpr fun t => (pa_deriv i t).continuousAt
lemma pb_cont (i : ℕ) : Continuous (pb i) :=
  continuous_iff_continuousAt.mpr fun t => (pb_deriv i t).continuousAt

lemma A_cont (i : ℕ) : Continuous (A i) := by
  have e : A i = fun t => if t ≤ t0 then cos (om i * t) else pa i t := rfl
  rw [e]
  refine Continuous.if_le (by fun_prop) (pa_cont i) continuous_id continuous_const ?_
  intro x (hx : x = t0)
  rw [hx, pa_t0]

lemma B_cont (i : ℕ) : Continuous (B i) := by
  have e : B i = fun t => if t ≤ t0 then sin (om i * t) else pb i t := rfl
  rw [e]
  refine Continuous.if_le (by fun_prop) (pb_cont i) continuous_id continuous_const ?_
  intro x (hx : x = t0)
  rw [hx, pb_t0]

/-- `A` is differentiable everywhere (the derivatives match at `t₀`). -/
lemma A_deriv (i : ℕ) (t : ℝ) : HasDerivAt (A i) (-(om i * B i t)) t := by
  have h1 : ∀ s, HasDerivAt (fun s => cos (om i * s)) (-(om i * sin (om i * s))) s := by
    intro s
    have := ((hasDerivAt_id' s).const_mul (om i)).cos
    convert this using 1
    ring
  rcases lt_trichotomy t t0 with h | h | h
  · have ev : (fun s => cos (om i * s)) =ᶠ[𝓝 t] A i := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [A, le_of_lt (mem_Iio.mp hs)]
    rw [show B i t = sin (om i * t) by simp [B, h.le]]
    exact (h1 t).congr_of_eventuallyEq ev.symm
  · subst h
    have hl : HasDerivWithinAt (A i) (-(om i * B i t0)) (Iic t0) t0 := by
      have := (h1 t0).hasDerivWithinAt (s := Iic t0)
      rw [show B i t0 = sin (om i * t0) by simp [B]]
      refine this.congr (fun s hs => ?_) (by simp [A])
      simp [A, mem_Iic.mp hs]
    have hr : HasDerivWithinAt (A i) (-(om i * B i t0)) (Ici t0) t0 := by
      have := (pa_deriv i t0).hasDerivWithinAt (s := Ici t0)
      rw [show B i t0 = pb i t0 by simp [B, pb_t0]]
      refine this.congr (fun s hs => ?_) (by simp [A, pa_t0])
      rcases (mem_Ici.mp hs).lt_or_eq with hs | hs
      · simp [A, not_le.mpr hs]
      · subst hs; simp [A, pa_t0]
    have := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · have ev : pa i =ᶠ[𝓝 t] A i := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [A, not_le.mpr (mem_Ioi.mp hs)]
    rw [show B i t = pb i t by simp [B, not_le.mpr h]]
    exact (pa_deriv i t).congr_of_eventuallyEq ev.symm

lemma B_deriv_lt (i : ℕ) {t : ℝ} (h : t < t0) : HasDerivAt (B i) (om i * A i t) t := by
  have h1 : HasDerivAt (fun s => sin (om i * s)) (om i * cos (om i * t)) t := by
    have := ((hasDerivAt_id' t).const_mul (om i)).sin
    convert this using 1
    ring
  have ev : (fun s => sin (om i * s)) =ᶠ[𝓝 t] B i := by
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [B, le_of_lt (mem_Iio.mp hs)]
  rw [show A i t = cos (om i * t) by simp [A, h.le]]
  exact h1.congr_of_eventuallyEq ev.symm

lemma B_deriv_gt (i : ℕ) {t : ℝ} (h : t0 < t) : HasDerivAt (B i) (om i * A i t - 4 * B i t) t := by
  have ev : pb i =ᶠ[𝓝 t] B i := by
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp [B, not_le.mpr (mem_Ioi.mp hs)]
  rw [show A i t = pa i t by simp [A, not_le.mpr h], show B i t = pb i t by simp [B, not_le.mpr h]]
  exact (pb_deriv i t).congr_of_eventuallyEq ev.symm

/-! ## Bounds -/

lemma om_bounds (i : ℕ) : 0 ≤ om i ∧ om i ≤ 3 := by
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  unfold om
  split_ifs <;> constructor <;> linarith

lemma ex_le {t : ℝ} (h : t0 ≤ t) : 0 ≤ ex t ∧ ex t ≤ 1 := by
  refine ⟨(exp_pos _).le, ?_⟩
  unfold ex
  rw [exp_le_one_iff]
  linarith

lemma c0s0 : |c0| ≤ 1 ∧ |s0| ≤ 1 := ⟨abs_cos_le_one _, abs_sin_le_one _⟩

lemma dr_bound {α β t : ℝ} (h : t0 ≤ t) : |dr α β t| ≤ |α| + |β| := by
  obtain ⟨e0, e1⟩ := ex_le h
  unfold dr
  rw [abs_mul, abs_of_nonneg (exp_pos _).le]
  have hc := abs_cos_le_one (2 * (t - t0))
  have hs := abs_sin_le_one (2 * (t - t0))
  have h1 : |α * cos (2 * (t - t0)) + β * sin (2 * (t - t0))| ≤ |α| + |β| := by
    calc _ ≤ |α * cos (2 * (t - t0))| + |β * sin (2 * (t - t0))| := abs_add_le _ _
      _ ≤ |α| * 1 + |β| * 1 := by
        rw [abs_mul, abs_mul]
        gcongr
      _ = _ := by ring
  have : exp (-2 * (t - t0)) ≤ 1 := e1
  calc exp (-2 * (t - t0)) * |α * cos (2 * (t - t0)) + β * sin (2 * (t - t0))|
      ≤ 1 * (|α| + |β|) := by
        apply mul_le_mul this h1 (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _

lemma AB_bound (i : ℕ) (t : ℝ) : |A i t| ≤ 4 ∧ |B i t| ≤ 4 := by
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  obtain ⟨hc, hs⟩ := c0s0
  have h25 : |c0 - √2 * s0| ≤ 3 ∧ |√2 * c0 - s0| ≤ 3 := by
    constructor
    · calc |c0 - √2 * s0| ≤ |c0| + |√2 * s0| := abs_sub _ _
        _ ≤ 1 + 1.5 * 1 := by
          rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < √2)]
          nlinarith [abs_nonneg s0]
        _ ≤ 3 := by norm_num
    · calc |√2 * c0 - s0| ≤ |√2 * c0| + |s0| := abs_sub _ _
        _ ≤ 1.5 * 1 + 1 := by
          rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < √2)]
          nlinarith [abs_nonneg c0]
        _ ≤ 3 := by norm_num
  by_cases ht : t ≤ t0
  · simp only [A, B, ht, eq_self_iff_true, ↓reduceIte, if_true]
    exact ⟨(abs_cos_le_one _).trans (by norm_num), (abs_sin_le_one _).trans (by norm_num)⟩
  · have ht' : t0 ≤ t := (not_le.mp ht).le
    simp only [A, B, ht, if_false]
    obtain ⟨e0, e1⟩ := ex_le ht'
    have hq : |ex t * (√2 / 2)| ≤ 4 := by
      rw [abs_mul, abs_of_nonneg e0, abs_of_pos (by linarith : (0:ℝ) < √2 / 2)]
      nlinarith
    by_cases hi : i = 0
    · simp only [pa, pb, hi, eq_self_iff_true, ↓reduceIte, if_true]
      exact ⟨hq, hq⟩
    · simp only [pa, pb, hi, if_false]
      constructor
      · exact (dr_bound ht').trans (by linarith [h25.1])
      · exact (dr_bound ht').trans (by linarith [h25.2])

/-! ## Gram data -/

/-- Level amplitudes: level 0 carries `A`, level 1 carries `B`, level 2 is empty. -/
def xv (l : Fin 3) (t : ℝ) (i : Cp l) : ℝ := if l = 0 then A i.val t else if l = 1 then B i.val t else 0

/-- Rotation velocity of the level amplitudes (the action of `gen`). -/
def yv (l : Fin 3) (t : ℝ) (i : Cp l) : ℝ :=
  if l = 0 then -(om i.val * B i.val t) else if l = 1 then om i.val * A i.val t else 0

def Gam (t : ℝ) : Data := fun l => Matrix.of fun i j => xv l t i * xv l t j / 2
def Fv (t : ℝ) : Data := fun l => Matrix.of fun i j => (yv l t i * xv l t j + xv l t i * yv l t j) / 2
def Yv (t : ℝ) : Data := fun l => init l + Matrix.of fun i j => ∫ s in (0:ℝ)..t, Fv s l i j
def Gcv (t : ℝ) : Data := Yv t - Gam t

lemma xv_cont (l : Fin 3) (i : Cp l) : Continuous fun t => xv l t i := by
  unfold xv
  split_ifs
  exacts [A_cont _, B_cont _, continuous_const]

lemma yv_cont (l : Fin 3) (i : Cp l) : Continuous fun t => yv l t i := by
  unfold yv
  split_ifs
  exacts [((B_cont _).const_smul (om i.val)).neg, (A_cont _).const_smul (om i.val), continuous_const]

lemma Fv_cont (l : Fin 3) (i j : Cp l) : Continuous fun t => Fv t l i j := by
  simp only [Fv, of_apply]
  exact (((yv_cont l i).mul (xv_cont l j)).add ((xv_cont l i).mul (yv_cont l j))).div_const 2

lemma xv_bound (l : Fin 3) (t : ℝ) (i : Cp l) : |xv l t i| ≤ 4 := by
  unfold xv
  split_ifs
  exacts [(AB_bound _ t).1, (AB_bound _ t).2, by norm_num]

lemma yv_bound (l : Fin 3) (t : ℝ) (i : Cp l) : |yv l t i| ≤ 12 := by
  obtain ⟨o0, o1⟩ := om_bounds i.val
  obtain ⟨a, b⟩ := AB_bound i.val t
  unfold yv
  split_ifs
  · rw [abs_neg, abs_mul, abs_of_nonneg o0]
    nlinarith [abs_nonneg (B i.val t)]
  · rw [abs_mul, abs_of_nonneg o0]
    nlinarith [abs_nonneg (A i.val t)]
  · norm_num

lemma Fv_bound (l : Fin 3) (t : ℝ) (i j : Cp l) : |Fv t l i j| ≤ 48 := by
  simp only [Fv, of_apply]
  have h1 := xv_bound l t i
  have h2 := xv_bound l t j
  have h3 := yv_bound l t i
  have h4 := yv_bound l t j
  rw [abs_div, abs_two]
  have : |yv l t i * xv l t j + xv l t i * yv l t j| ≤ 96 := by
    calc _ ≤ |yv l t i * xv l t j| + |xv l t i * yv l t j| := abs_add_le _ _
      _ ≤ 12 * 4 + 4 * 12 := by
        rw [abs_mul, abs_mul]
        gcongr
      _ = 96 := by norm_num
  linarith

/-! ## Positive semidefiniteness through quadratic forms -/

lemma psd_of_quad {n : Type} [Fintype n] (M : Matrix n n ℝ) (hs : ∀ i j, M i j = M j i)
    (hq : ∀ v : n → ℝ, 0 ≤ ∑ i, ∑ j, v i * M i j * v j) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp [conjTranspose_apply, hs j i]
  · have e : star v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, v i * M i j * v j := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact hq v

lemma rank_one_quad {n : Type} [Fintype n] (x v : n → ℝ) :
    ∑ i, ∑ j, v i * (x i * x j / 2) * v j = (∑ i, v i * x i) ^ 2 / 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Gam_psd (t : ℝ) : Psd (Gam t) := by
  intro l
  apply psd_of_quad
  · intro i j
    simp only [Gam, of_apply]
    ring
  · intro v
    simp only [Gam, of_apply]
    rw [rank_one_quad]
    positivity

lemma Gam_zero : Gam 0 = init := by
  funext l
  ext i j
  fin_cases l <;> simp [Gam, init, xv, A, B, t0, pi_pos.le, show (0:ℝ) ≤ π / 8 by positivity]

/-! ## The velocity is in the velocity set -/

/-- The slot vector: level amplitude `/√2` on the first active coordinate, zero elsewhere. -/
def wv (t : ℝ) : S → ℝ :=
  fun x => Option.elim x.2.1 0 (fun j => if j.val = 0 then xv x.1 t x.2.2 / √2 else 0)

lemma sum_first {n : ℕ} (hn : 0 < n) (f : ℝ) :
    ∑ c : Fin n, (if c.val = 0 then f else 0) = f := by
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

lemma coords_pos (l : Fin 3) : 0 < coords l := by
  fin_cases l <;> decide

lemma wv_mul (t : ℝ) (l : Fin 3) (c : Option (Co l)) (i j : Cp l) (U V : ℝ) :
    wv t ⟨l, c, i⟩ * U + V * wv t ⟨l, c, j⟩ =
      Option.elim c 0 (fun k => if k.val = 0 then
        (xv l t i / √2 * U + V * (xv l t j / √2)) else 0) := by
  cases c with
  | none => simp [wv]
  | some k =>
    simp only [wv, Option.elim]
    split_ifs <;> ring

lemma readout_wv (t : ℝ) : readout (vecMulVec (wv t) (wv t)) = Gam t := by
  funext l
  ext i j
  simp only [readout, of_apply, vecMulVec_apply, Gam]
  rw [Fintype.sum_option]
  have h2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : ∀ k : Co l, wv t ⟨l, some k, i⟩ * wv t ⟨l, some k, j⟩ =
      if k.val = 0 then xv l t i * xv l t j / 2 else 0 := by
    intro k
    simp only [wv, Option.elim]
    split_ifs
    · field_simp
      rw [h2]
      ring
    · ring
  simp only [e, sum_first (coords_pos l)]
  simp [wv]

/-- The generator applied to the slot vector, `U = wᵀ gen`. -/
def U (t : ℝ) (y : S) : ℝ := ∑ z, wv t z * gen z y

lemma U_eq (t : ℝ) (y : S) : U t y =
    2 * (ind y s10 * wv t s00 - ind y s00 * wv t s10) +
    2 * √2 * (ind y s11 * wv t s01 - ind y s01 * wv t s11) +
    2 * (ind y t2 * wv t t11 - ind y t11 * wv t t2) := by
  have he : ∀ (w : ℝ) (i j : S), ∑ z, wv t z * edge w i j z y =
      w * (ind y j * wv t i - ind y i * wv t j) := by
    intro w i j
    have : ∀ z, wv t z * edge w i j z y =
        (w * ind y j) * (ind z i * wv t z) - (w * ind y i) * (ind z j * wv t z) := fun z => by
      simp only [edge, of_apply]
      ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind]
    ring
  simp only [U, gen, Matrix.add_apply, mul_add, Finset.sum_add_distrib, he]

lemma wv_slots (t : ℝ) : wv t s00 = A 0 t / √2 ∧ wv t s01 = A 1 t / √2 ∧
    wv t s10 = B 0 t / √2 ∧ wv t s11 = B 1 t / √2 ∧ wv t t11 = 0 ∧ wv t t2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wv, s00, s01, s10, s11, t11, t2, xv]

lemma U_first (t : ℝ) (l : Fin 3) (i : Cp l) (h : 0 < coords l) :
    U t ⟨l, some ⟨0, h⟩, i⟩ = yv l t i / √2 := by
  obtain ⟨w00, w01, w10, w11, wt11, wt2⟩ := wv_slots t
  rw [U_eq, w00, w01, w10, w11, wt11, wt2]
  have h2 : (0:ℝ) < √2 := by positivity
  fin_cases l <;> fin_cases i <;>
    simp (config := { decide := true }) [ind, s00, s01, s10, s11, t11, t2, yv, om] <;>
    field_simp <;> ring

lemma flow_wv (t : ℝ) : flow gen (vecMulVec (wv t) (wv t)) = Fv t := by
  funext l
  ext i j
  have h2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hm1 : ∀ x y : S, (genᵀ * vecMulVec (wv t) (wv t)) x y = U t x * wv t y := by
    intro x y
    simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, U, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hm2 : ∀ x y : S, (vecMulVec (wv t) (wv t) * gen) x y = wv t x * U t y := by
    intro x y
    simp only [Matrix.mul_apply, vecMulVec_apply, U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp only [flow, readout, of_apply, Matrix.add_apply, hm1, hm2]
  rw [Fintype.sum_option]
  have e : ∀ k : Co l, U t ⟨l, some k, i⟩ * wv t ⟨l, some k, j⟩ +
      wv t ⟨l, some k, i⟩ * U t ⟨l, some k, j⟩ =
      if k.val = 0 then (yv l t i * xv l t j + xv l t i * yv l t j) / 2 else 0 := by
    intro k
    by_cases hk : k.val = 0
    · have hk' : k = ⟨0, coords_pos l⟩ := Fin.ext hk
      subst hk'
      rw [U_first, U_first]
      simp only [wv, Option.elim, eq_self_iff_true, ↓reduceIte, if_true]
      field_simp
      rw [h2]
      ring
    · simp [wv, hk]
  simp only [e, sum_first (coords_pos l)]
  simp [wv, Fv]

theorem vel_mem (t : ℝ) : Fv t ∈ vel gen (Gam t) := by
  refine ⟨vecMulVec (wv t) (wv t), ?_, readout_wv t, flow_wv t⟩
  apply psd_of_quad
  · intro i j
    simp [vecMulVec_apply, mul_comm]
  · intro v
    have : ∑ i, ∑ j, v i * vecMulVec (wv t) (wv t) i j * v j = (∑ i, v i * wv t i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [vecMulVec_apply]
      ring
    rw [this]
    positivity

/-! ## `Y` and its derivative -/

lemma Yv_apply (t : ℝ) (l : Fin 3) (i j : Cp l) :
    Yv t l i j = init l i j + ∫ s in (0:ℝ)..t, Fv s l i j := by
  simp [Yv]

lemma Yv_deriv (t : ℝ) (l : Fin 3) (i j : Cp l) :
    HasDerivAt (fun s => Yv s l i j) (Fv t l i j) t := by
  simp only [Yv_apply]
  exact ((Fv_cont l i j).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

lemma Yv_lip (l : Fin 3) (i j : Cp l) : Paper3.Lip (Ici 0) (fun t => Yv t l i j) 48 := by
  intro x _ y _
  simp only [Yv_apply]
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
    ((Fv_cont l i j).intervalIntegrable _ _) ((Fv_cont l i j).intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := y) (b := x) (C := 48) (f := fun s => Fv s l i j) (fun s _ => by
      rw [Real.norm_eq_abs]; exact Fv_bound l s i j)
  rw [Real.norm_eq_abs] at this
  rw [abs_sub_comm x y] at this ⊢
  linarith [this]

/-! ## The halts -/

lemma Gam_apply (t : ℝ) (l : Fin 3) (i j : Cp l) : Gam t l i j = xv l t i * xv l t j / 2 := rfl

/-- On level 0 there are no halts: `Y = Γ`. -/
lemma Gcv_zero_level (t : ℝ) (i j : Cp 0) : Gcv t 0 i j = 0 := by
  have hd : ∀ s, HasDerivAt (fun s => Gam s 0 i j) (Fv s 0 i j) s := by
    intro s
    simp only [Gam_apply, Fv, of_apply, xv, yv, eq_self_iff_true, ↓reduceIte, if_true]
    have := ((A_deriv i.val s).mul (A_deriv j.val s)).div_const 2
    convert this using 1 <;> ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) ((Fv_cont 0 i j).intervalIntegrable _ _)
  simp only [Gcv, Pi.sub_apply, Matrix.sub_apply, Yv_apply, hftc, ← Gam_zero]
  ring

lemma Gam_two (t : ℝ) (i j : Cp 2) : Gam t 2 i j = 0 := by
  simp [Gam, xv]

lemma Gcv_two (t : ℝ) (i j : Cp 2) : Gcv t 2 i j = 0 := by
  have hF : ∀ s, Fv s 2 i j = 0 := fun s => by simp [Fv, xv, yv]
  simp [Gcv, Yv_apply, hF, Gam_two, init]

/-- Before `t₀` there are no halts on level 1 either. -/
lemma Gcv_one_early {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t0) (i j : Cp 1) : Gcv t 1 i j = 0 := by
  have hd : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt (fun s => Gam s 1 i j) (Fv s 1 i j) s := by
    intro s hs
    have hst : s < t0 := lt_of_lt_of_le hs.2 ht
    simp only [Gam_apply, Fv, of_apply, xv, yv, eq_self_iff_true, ↓reduceIte, if_true, show (1:Fin 3) ≠ 0 by decide, if_false]
    have := ((B_deriv_lt i.val hst).mul (B_deriv_lt j.val hst)).div_const 2
    convert this using 1 <;> ring
  have hc : ContinuousOn (fun s => Gam s 1 i j) (Icc 0 t) := by
    simp only [Gam_apply]
    exact (((xv_cont 1 i).mul (xv_cont 1 j)).div_const 2).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hc hd
    ((Fv_cont 1 i j).intervalIntegrable _ _)
  simp only [Gcv, Pi.sub_apply, Matrix.sub_apply, Yv_apply, hftc, ← Gam_zero]
  ring

/-- The quadratic form of the level-1 halts. -/
def phiQ (v : Cp 1 → ℝ) (t : ℝ) : ℝ := ∑ i, ∑ j, v i * Gcv t 1 i j * v j

lemma phiQ_cont (v : Cp 1 → ℝ) : Continuous (phiQ v) := by
  unfold phiQ
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  simp only [Gcv, Pi.sub_apply, Matrix.sub_apply, Yv_apply, Gam_apply]
  have h1 : Continuous fun t => ∫ s in (0:ℝ)..t, Fv s 1 i j :=
    continuous_iff_continuousAt.mpr fun t =>
      ((Fv_cont 1 i j).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  exact ((continuous_const.mul ((continuous_const.add h1).sub
    (((xv_cont 1 i).mul (xv_cont 1 j)).div_const 2))).mul continuous_const)

lemma phiQ_deriv (v : Cp 1 → ℝ) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (phiQ v) (4 * (∑ i, v i * B i.val t) ^ 2) t := by
  have hG : ∀ i j : Cp 1, HasDerivAt (fun s => Gcv s 1 i j) (4 * B i.val t * B j.val t) t := by
    intro i j
    have hY := Yv_deriv t 1 i j
    have hB := ((B_deriv_gt i.val ht).mul (B_deriv_gt j.val ht)).div_const 2
    have e : (fun s => Gcv s 1 i j) = fun s => Yv s 1 i j - B i.val s * B j.val s / 2 := by
      funext s
      simp [Gcv, Gam_apply, xv]
    rw [e]
    convert hY.sub hB using 1
    simp only [Fv, of_apply, xv, yv, show (1:Fin 3) ≠ 0 by decide, eq_self_iff_true, ↓reduceIte, if_true, if_false]
    ring
  have : HasDerivAt (phiQ v) (∑ i, ∑ j, v i * (4 * B i.val t * B j.val t) * v j) t := by
    unfold phiQ
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hG i j).const_mul (v i)).mul_const (v j)
  convert this using 1
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma phiQ_mono (v : Cp 1 → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phiQ v a ≤ phiQ v b := by
  have hzero : ∀ t, 0 ≤ t → t ≤ t0 → phiQ v t = 0 := by
    intro t h0 h1
    simp [phiQ, Gcv_one_early h0 h1]
  have hmono : MonotoneOn (phiQ v) (Ici t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici t0) (phiQ_cont v).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (phiQ_deriv v hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(phiQ_deriv v hx).deriv]
      positivity
  have ht0 : 0 ≤ t0 := by unfold t0; positivity
  rcases le_total b t0 with hb | hb
  · rw [hzero a ha (hab.trans hb), hzero b (ha.trans hab) hb]
  · rcases le_total a t0 with ha' | ha'
    · rw [hzero a ha ha', ← hzero t0 ht0 le_rfl]
      exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb) hb
    · exact hmono (mem_Ici.mpr ha') (mem_Ici.mpr hb) hab

lemma Gcv_symm (t : ℝ) (l : Fin 3) (i j : Cp l) : Gcv t l i j = Gcv t l j i := by
  have hF : ∀ s, Fv s l i j = Fv s l j i := fun s => by simp only [Fv, of_apply]; ring
  have hI : init l i j = init l j i := by
    simp only [init]
    split_ifs <;> simp
  simp only [Gcv, Pi.sub_apply, Matrix.sub_apply, Yv_apply, Gam_apply, hF, hI]
  ring

/-- Level 1 of an increment of the halts is positive semidefinite. -/
lemma incr_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ((Gcv b - Gcv a) 1).PosSemidef := by
  apply psd_of_quad
  · intro i j
    simp only [Pi.sub_apply, Matrix.sub_apply]
    rw [Gcv_symm b 1 i j, Gcv_symm a 1 i j]
  · intro v
    have e : ∑ i, ∑ j, v i * (Gcv b - Gcv a) 1 i j * v j = phiQ v b - phiQ v a := by
      simp only [phiQ, Pi.sub_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    linarith [phiQ_mono v ha hab]

theorem incr_cone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Cone (Gcv b - Gcv a) := by
  refine ⟨fun l => ?_, ?_⟩
  · fin_cases l
    · have : (Gcv b - Gcv a) 0 = 0 := by
        ext i j
        simp [Gcv_zero_level]
      simpa [this] using PosSemidef.zero
    · exact incr_one ha hab
    · have : (Gcv b - Gcv a) 2 = 0 := by
        ext i j
        simp [Gcv_two]
      simpa [this] using PosSemidef.zero
  · ext i j
    simp [Gcv_zero_level]

/-! ## The trajectory -/

theorem traj : Traj Gam Yv Gcv where
  initial := by
    funext l
    ext i j
    simp [Yv_apply]
  lip := ⟨48, by norm_num, fun l a b => Yv_lip l a b⟩
  split := fun t _ => by simp [Gcv]
  psd := fun t _ => Gam_psd t
  start := by
    have : Gcv 0 = 0 := by
      funext l
      ext i j
      simp [Gcv, Yv_apply, Gam_zero]
    rw [this]
    exact ⟨fun l => PosSemidef.zero, rfl⟩
  incr := fun a b ha hab => incr_cone ha hab
  velocity := Filter.Eventually.of_forall fun t _ =>
    ⟨Fv t, vel_mem t, fun l a b => Yv_deriv t l a b⟩

/-! ## Costs -/

lemma mass1_eq (t : ℝ) : mass1 (Gam t) = A 0 t ^ 2 + B 0 t ^ 2 := by
  simp [mass1, Gam, xv, o1, o1']
  ring

lemma mass2_eq (t : ℝ) : mass2 (Gam t) = A 1 t ^ 2 + B 1 t ^ 2 := by
  simp [mass2, Gam, xv]
  ring

/-- Continuum Lyapunov bound on `(t₁, ∞)`. -/
lemma lyap_cont {a b : ℝ → ℝ} {ω p q r T : ℝ}
    (ha : ∀ t, HasDerivAt a (-(ω * b t)) t) (hb : ∀ t, HasDerivAt b (ω * a t - 4 * b t) t)
    (hp : 0 < p) (hd : q ^ 2 ≤ p * r) (h11 : 2 * q * ω + 1 ≤ 0) (h22 : -2 * q * ω - 8 * r + 1 ≤ 0)
    (h12 : (ω * (r - p) - 4 * q) ^ 2 ≤ (2 * q * ω + 1) * (-2 * q * ω - 8 * r + 1)) :
    IntegrableOn (fun t => a t ^ 2 + b t ^ 2) (Ioi T) ∧
      ∫ t in Ioi T, (a t ^ 2 + b t ^ 2) ≤ qf p q r (a T) (b T) := by
  have hac : Continuous a := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  set h' : ℝ → ℝ := fun t => 2 * p * a t * (-(ω * b t)) +
    2 * q * ((-(ω * b t)) * b t + a t * (ω * a t - 4 * b t)) +
    2 * r * b t * (ω * a t - 4 * b t) with hh'
  have hder : ∀ t, HasDerivAt (fun t => qf p q r (a t) (b t)) (h' t) t := by
    intro t
    have := ((((ha t).pow 2).const_mul p).add ((((ha t).mul (hb t))).const_mul (2 * q))).add
      (((hb t).pow 2).const_mul r)
    unfold qf
    convert this using 1
    · funext s
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    · simp only [hh']
      norm_num
      ring
  have hkey : ∀ t, a t ^ 2 + b t ^ 2 ≤ -h' t := by
    intro t
    have := quad_nonpos (b := ω * (r - p) - 4 * q) (x := a t) (y := b t) h11 h22 h12
    simp only [hh']
    linarith [this]
  have hfc : Continuous fun t => a t ^ 2 + b t ^ 2 := (hac.pow 2).add (hbc.pow 2)
  have hh'c : Continuous h' := by
    simp only [hh']
    fun_prop
  have hint : ∀ x, T ≤ x → ∫ t in T..x, (a t ^ 2 + b t ^ 2) ≤ qf p q r (a T) (b T) := by
    intro x hx
    have h1 : ∫ t in T..x, (a t ^ 2 + b t ^ 2) ≤ ∫ t in T..x, -h' t :=
      intervalIntegral.integral_mono_on hx (hfc.intervalIntegrable _ _)
        (hh'c.neg.intervalIntegrable _ _) fun t _ => hkey t
    have h2 : ∫ t in T..x, -h' t = qf p q r (a T) (b T) - qf p q r (a x) (b x) := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
          (hh'c.intervalIntegrable _ _)]
      ring
    have h3 := qf_nonneg hp hd (a x) (b x)
    linarith
  have hI : IntegrableOn (fun t => a t ^ 2 + b t ^ 2) (Ioi T) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (qf p q r (a T) (b T)) T
      (fun i => hfc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop T] with x hx
    have : ∀ t, ‖a t ^ 2 + b t ^ 2‖ = a t ^ 2 + b t ^ 2 := fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [this, id]
    exact hint x hx
  refine ⟨hI, ?_⟩
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi T hI tendsto_id)
    (by filter_upwards [eventually_ge_atTop T] with x hx; exact hint x hx)

lemma t0_nonneg : 0 ≤ t0 := by unfold t0; positivity

/-- The cost of orbit `i` is at most `π/8 + w`, where `w` bounds the phase-2 integral. -/
lemma orbit_bound {i : ℕ} {w : ℝ}
    (hI : IntegrableOn (fun t => pa i t ^ 2 + pb i t ^ 2) (Ioi t0))
    (hw : ∫ t in Ioi t0, (pa i t ^ 2 + pb i t ^ 2) ≤ w) :
    IntegrableOn (fun t => A i t ^ 2 + B i t ^ 2) (Ici 0) ∧
      ∫ t in Ici 0, (A i t ^ 2 + B i t ^ 2) ≤ π / 8 + w := by
  have hU : Ici (0:ℝ) = Icc 0 t0 ∪ Ioi t0 := (Icc_union_Ioi_eq_Ici t0_nonneg).symm
  have hc : Continuous fun t => A i t ^ 2 + B i t ^ 2 := ((A_cont i).pow 2).add ((B_cont i).pow 2)
  have h1 : IntegrableOn (fun t => A i t ^ 2 + B i t ^ 2) (Icc 0 t0) := hc.integrableOn_Icc
  have eq2 : EqOn (fun t => A i t ^ 2 + B i t ^ 2) (fun t => pa i t ^ 2 + pb i t ^ 2) (Ioi t0) := by
    intro t ht
    simp [A, B, not_le.mpr (mem_Ioi.mp ht)]
  have h2 : IntegrableOn (fun t => A i t ^ 2 + B i t ^ 2) (Ioi t0) := hI.congr_fun eq2.symm measurableSet_Ioi
  have eq1 : EqOn (fun t => A i t ^ 2 + B i t ^ 2) (fun _ => (1:ℝ)) (Icc 0 t0) := by
    intro t ht
    simp only [A, B, ht.2, eq_self_iff_true, ↓reduceIte, if_true]
    exact cos_sq_add_sin_sq _
  have hdis : Disjoint (Icc (0:ℝ) t0) (Ioi t0) :=
    (Iic_disjoint_Ioi le_rfl).mono_left Icc_subset_Iic_self
  refine ⟨by rw [hU]; exact h1.union h2, ?_⟩
  rw [hU, setIntegral_union hdis measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Icc eq1, setIntegral_congr_fun measurableSet_Ioi eq2,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le t0_nonneg]
  have ht : t0 = π / 8 := rfl
  linarith

lemma cost1 : IntegrableOn (fun t => mass1 (Gam t)) (Ici 0) ∧
    ∫ t in Ici 0, mass1 (Gam t) ≤ π / 8 + 1 / 4 := by
  have hl := lyap_cont (T := t0) (a := pa 0) (b := pb 0) (ω := 2) (p := 3/2) (q := -1) (r := 1)
    (fun t => by simpa [om] using pa_deriv 0 t) (fun t => by simpa [om] using pb_deriv 0 t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq : qf (3/2) (-1) 1 (pa 0 t0) (pb 0 t0) = 1 / 4 := by
    rw [pa_t0, pb_t0]
    have := Q1_limit
    simp only [Nat.cast_one, sqrt_one, one_mul] at this
    simp only [om, eq_self_iff_true, ↓reduceIte, if_true, show 2 * t0 = π / 4 by unfold t0; ring]
    exact this
  obtain ⟨h1, h2⟩ := orbit_bound hl.1 (hl.2.trans hq.le)
  simp only [mass1_eq]
  exact ⟨h1, h2⟩

lemma cost2 : IntegrableOn (fun t => mass2 (Gam t)) (Ici 0) ∧
    ∫ t in Ici 0, mass2 (Gam t) ≤ π / 8 + 1 / 4 := by
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  have hl := lyap_cont (T := t0) (a := pa 1) (b := pb 1) (ω := 2 * √2) (p := 3/5) (q := -9/40)
    (r := 3/10) (fun t => by simpa [om] using pa_deriv 1 t) (fun t => by simpa [om] using pb_deriv 1 t)
    (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by
      have a1 : 2 * (-9/40) * (2 * √2) + 1 ≤ -0.27 := by nlinarith
      have a2 : -2 * (-9/40) * (2 * √2) - 8 * (3/10) + 1 ≤ -0.12 := by nlinarith
      have a3 : (2 * √2 * (3/10 - 3/5) - 4 * (-9/40)) ^ 2 ≤ 0.003 := by
        nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      nlinarith)
  have hq : qf (3/5) (-9/40) (3/10) (pa 1 t0) (pb 1 t0) ≤ 1 / 4 := by
    rw [pa_t0, pb_t0]
    have := Q2_limit
    have e : ((2:ℕ):ℝ) = 2 := by norm_num
    rw [e] at this
    simp only [om, show (1:ℕ) ≠ 0 by decide, ↓reduceIte, if_false,
      show 2 * √2 * t0 = √2 * (π / 4) by unfold t0; ring]
    exact this.le
  obtain ⟨h1, h2⟩ := orbit_bound hl.1 (hl.2.trans hq)
  simp only [mass2_eq]
  exact ⟨h1, h2⟩

/-- `J_rel ≤ γ`. -/
theorem jrel_le_gamma : Jrel ≤ ((π/8 + 1/4 : ℝ) : EReal) := by
  obtain ⟨i1, c1⟩ := cost1
  obtain ⟨i2, c2⟩ := cost2
  unfold Jrel
  refine sInf_le_of_le ⟨Gam, Yv, Gcv, traj, i1, i2, rfl⟩ ?_
  exact EReal.coe_le_coe_iff.mpr (max_le c1 c2)

/-- `J_rel = γ`: the one-mark orbit is binding. -/
theorem jrel_eq_gamma : Jrel = ((π/8 + 1/4 : ℝ) : EReal) :=
  le_antisymm jrel_le_gamma jrel_ge_gamma

end Paper.OneTwo.RelaxedUpper
