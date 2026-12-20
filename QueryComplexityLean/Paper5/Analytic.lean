import Mathlib

/-! Paper 5. All norms on the state space use the real Hilbert structure
(in particular a complex Hilbert space can be regarded as a real one). -/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Paper5

/-! ### The backup schedule -/

/-- Number of reserved two-call slots through the first n complete stages. -/
def slots : ℕ → ℕ
  | 0 => 0
  | n + 1 => slots n + 8 * (2 ^ n + 1)

lemma slots_bounds (n : ℕ) : n ≤ slots n ∧ slots (n+1) ≤ 24 * 2 ^ n := by
  induction n with
  | zero => norm_num [slots]
  | succ n ih =>
    have hp : 1 ≤ (2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
    constructor
    · change n + 1 ≤ slots n + 8 * (2^n + 1)
      omega
    · change slots (n+1) + 8 * (2^(n+1) + 1) ≤ 24 * 2^(n+1)
      rw [pow_succ]
      omega

def success (θ : ℝ) (b : ℕ) : ℝ :=
  (∑ r ∈ Finset.range b, sin ((2 * (r:ℝ) + 1) * θ) ^ 2) / b

lemma attempt_sum (θ : ℝ) (b : ℕ) :
    4 * sin (2 * θ) * (∑ r ∈ Finset.range b, sin ((2 * (r:ℝ) + 1) * θ) ^ 2) =
      2 * b * sin (2 * θ) - sin (4 * b * θ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    let x := (2 * (b:ℝ) + 1) * θ
    rw [show 4 * ((b:ℝ)+1) * θ = 2*x + 2*θ by dsimp [x]; ring,
        show 4 * (b:ℝ) * θ = 2*x - 2*θ by dsimp [x]; ring,
        sin_add, sin_sub, cos_two_mul_eq_one_sub x]
    dsimp [x]
    ring

theorem attempt_mean {θ : ℝ} (hθ : 0 < θ) (ht : θ < π/4) {b : ℕ} (hb : 0 < b) :
    success θ b = 1/2 - sin (4*b*θ) / (4*b*sin (2*θ)) := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*θ by linarith) (by linarith)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold success
  field_simp
  have hh := attempt_sum θ b
  ring_nf at hh ⊢
  linarith

lemma stage_failure {θ : ℝ} (hθ : 0 < θ) (ht : θ < π/4) {b : ℕ} (hb : 0 < b)
    (h : 1 ≤ b * sin (2 * θ)) : (1 - success θ b)^8 ≤ 1/4 := by
  have hp : 0 < 4 * b * sin (2 * θ) := by linarith
  have hlo : 1/4 ≤ success θ b := by
    rw [attempt_mean hθ ht hb]
    have := (div_le_iff₀ hp).2 (show sin (4*b*θ) ≤ 1/4 * (4*b*sin (2*θ)) by
      linarith [sin_le_one (4*b*θ)])
    linarith
  have hhi : success θ b ≤ 1 := by
    rw [attempt_mean hθ ht hb]
    have := (le_div_iff₀ hp).2 (show -(1/4) * (4*b*sin (2*θ)) ≤ sin (4*b*θ) by
      linarith [neg_one_le_sin (4*b*θ)])
    linarith
  calc
    _ ≤ ((3:ℝ)/4)^8 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ _ := by norm_num

/-- Survival may drop at any time within a stage. At a stage boundary
the eight independent uniform attempts multiply the survival probability. -/
structure Backup (θ : ℝ) (F : ℕ → ℝ) : Prop where
  start : F 0 = 1
  nonneg : ∀ t, 0 ≤ F t
  mono : Antitone F
  step : ∀ n : ℕ, F (slots (n+1)) = F (slots n) * (1 - success θ (2^n))^8

lemma early_bound {a : ℝ} (ha : 0 ≤ a) (hs : a ≤ π/4) :
    (1 + 48*a)^2 ≤ 169 * π^2 := by
  nlinarith [pi_gt_three, sq_nonneg (1 + 48*a),
    pow_le_pow_left₀ (show 0 ≤ 1+48*a by linarith)
      (show 1+48*a ≤ 13*π by linarith [pi_gt_three]) 2]

lemma stage_bound {θ : ℝ} (hθ : 0 < θ) (ht : θ < π/4)
    {F : ℕ → ℝ} (hF : Backup θ F) (n : ℕ) :
    F (slots n) * (1 + 24 * (2:ℝ)^n * θ)^2 ≤ 169 * π^2 := by
  induction n with
  | zero =>
    rw [slots, hF.start, one_mul, pow_zero]
    exact le_trans (pow_le_pow_left₀ (by positivity) (show 1+24*1*θ ≤ 1+48*θ by linarith) 2)
      (early_bound hθ.le ht.le)
  | succ n ih =>
    rw [pow_succ]
    by_cases h : 1 ≤ (↑((2:ℕ)^n) : ℝ) * sin (2*θ)
    · rw [hF.step]
      have hsq : (1+24*((2:ℝ)^n*2)*θ)^2 ≤ 4 * (1+24*2^n*θ)^2 := by
        have h0 : 0 ≤ (2:ℝ)^n * θ := by positivity
        nlinarith only [h0]
      calc
        _ ≤ F (slots n) * (1/4) * (4 * (1+24*2^n*θ)^2) := by
          apply mul_le_mul _ hsq (sq_nonneg _) (by have := hF.nonneg (slots n); positivity)
          exact mul_le_mul_of_nonneg_left (stage_failure hθ ht (by positivity) h) (hF.nonneg _)
        _ = F (slots n) * (1+24*2^n*θ)^2 := by ring
        _ ≤ _ := ih
    · push_cast at h
      have hj := mul_le_sin (show 0 ≤ 2*θ by linarith) (by linarith)
      have hsmall : (2:ℝ)^n*θ ≤ π/4 := by
        have hc := (mul_le_mul_of_nonneg_left hj (show 0 ≤ (2:ℝ)^n by positivity)).trans
          (le_of_not_ge h)
        have hd : 4 * (2:ℝ)^n * θ / π ≤ 1 := by
          convert hc using 1
          ring
        linarith [(div_le_iff₀ pi_pos).mp hd]
      calc
        _ ≤ 1 * (1+24*((2:ℝ)^n*2)*θ)^2 :=
          mul_le_mul_of_nonneg_right ((hF.mono (Nat.zero_le _)).trans_eq hF.start) (sq_nonneg _)
        _ = (1+48*(2^n*θ))^2 := by ring
        _ ≤ _ := early_bound (by positivity) hsmall

theorem backup_tail {θ : ℝ} (hθ : 0 < θ) (ht : θ < π/4)
    {F : ℕ → ℝ} (hF : Backup θ F) (t : ℕ) :
    F t ≤ 169 * π^2 / (1 + t*θ)^2 ∧ 169 * π^2 < 1700 := by
  have hx : ∃ n : ℕ, t < slots (n+1) := ⟨t, (slots_bounds (t+1)).1⟩
  let n := Nat.find hx
  have hn : t < slots (n+1) := Nat.find_spec hx
  have hl : slots n ≤ t := by
    have hmin : ∀ k < n, ¬ t < slots (k+1) := fun k hk => Nat.find_min hx hk
    revert hmin
    cases n with
    | zero => simp [slots]
    | succ k => exact fun h => le_of_not_gt (h k (by omega))
  have hu : (t:ℝ) ≤ 24 * (2:ℝ)^n := by exact_mod_cast hn.le.trans (slots_bounds n).2
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    apply le_trans _ (stage_bound hθ ht hF n)
    exact mul_le_mul (hF.mono hl)
      (pow_le_pow_left₀ (by positivity) (by gcongr) _) (sq_nonneg _) (hF.nonneg _)
  · nlinarith [pi_lt_d2, pi_pos]

end Paper5

namespace Paper5
section ODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A dissipative homogeneous part contributes nothing to the upper
bound on radial growth. The square root regularises zeros of f. -/
lemma radial {a b C : ℝ} {f d : ℝ → E} (hab : a ≤ b) (hC : 0 ≤ C)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hp : ∀ x ∈ Ioo a b, ⟪f x, d x⟫ ≤ ‖f x‖ * C) :
    ‖f b‖ ≤ ‖f a‖ + C * (b - a) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  let r := fun x => √(‖f x‖^2 + ε^2)
  have hr (x : ℝ) : ‖f x‖ ≤ r x := by
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hra : r a ≤ ‖f a‖ + ε := by
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [norm_nonneg (f a)]⟩
  have hrp (x : ℝ) : 0 < ‖f x‖^2 + ε^2 := by positivity
  let g := fun x => r x - C*x
  have hder (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt g (2 * ⟪f x,d x⟫ / (2 * r x) - C) x := by
    simpa [g, r] using!
      (((hd x hx).norm_sq.add_const (ε^2)).sqrt (hrp x).ne').sub
        ((hasDerivAt_id' x).const_mul C)
  have hg : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact (((hc.norm.pow 2).add continuousOn_const).sqrt).sub
        (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]
      exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hder x hx).deriv, sub_nonpos, div_le_iff₀ (mul_pos (by norm_num)
        (Real.sqrt_pos.2 (hrp x)))]
      nlinarith [hp x hx, mul_le_mul_of_nonneg_right (hr x) hC]
  have hh := hg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp [g] at hh
  linarith [hr b]

variable [CompleteSpace E]

/-- Picard terms for a bounded continuous time-dependent linear system. -/
private def term (L : ℝ → E →L[ℝ] E) (a : ℝ) (u : E) : ℕ → ℝ → E
  | 0 => fun _ => u
  | n+1 => fun x => ∫ t in a..x, L t (term L a u n t)

private lemma term_cont {L : ℝ → E →L[ℝ] E} (hL : Continuous L) (a : ℝ) (u : E)
    (n : ℕ) : Continuous (term L a u n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := hL.clm_apply ih
    exact continuous_iff_continuousAt.2 fun x =>
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

private lemma term_deriv {L : ℝ → E →L[ℝ] E} (hL : Continuous L) (a : ℝ) (u : E)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (term L a u (n+1)) (L x (term L a u n x)) x := by
  have hc := hL.clm_apply (term_cont hL a u n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma term_bound {L : ℝ → E →L[ℝ] E} (hL : Continuous L)
    {K : ℝ} (hK : ∀ t, ‖L t‖ ≤ K) (a : ℝ) (u : E) (n : ℕ) (x : ℝ) (hx : a ≤ x) :
    ‖term L a u n x‖ ≤ (K*(x-a))^n / n.factorial * ‖u‖ := by
  induction n generalizing x with
  | zero => simp [term]
  | succ n ih =>
    let B := fun t => (K*(t-a))^(n+1) / ↑(n+1).factorial * ‖u‖
    let D := fun t => K * ((K*(t-a))^n / ↑n.factorial * ‖u‖)
    have hB (t : ℝ) : HasDerivAt B (D t) t := by
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hs : (n:ℝ)+1 ≠ 0 := by positivity
      have h := (((((hasDerivAt_id' t).sub_const a).const_mul K).pow (n+1)).div_const
        (↑(n+1).factorial : ℝ)).mul_const ‖u‖
      convert h using 1
      dsimp [D]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (term_cont hL a u (n+1)).continuousOn
      (f' := fun t => L t (term L a u n t))
      (fun t _ => (term_deriv hL a u n t).hasDerivWithinAt)
      (by simp [B, term]) hB ?_ (right_mem_Icc.mpr hx)
    intro t ht
    have hk := (norm_nonneg _).trans (hK t)
    exact ((L t).le_of_opNorm_le (hK t) _).trans
      (mul_le_mul_of_nonneg_left (ih t ht.1) hk)

/-- Existence on an arbitrary forward half-line, via a normally convergent series. -/
private theorem bounded_flow {L : ℝ → E →L[ℝ] E} (hL : Continuous L)
    {K : ℝ} (hK : ∀ t, ‖L t‖ ≤ K) (a : ℝ) (u : E) :
    ∃ f : ℝ → E, f a = u ∧ ContinuousOn f (Ici a) ∧
      ∀ x, a < x → HasDerivAt f (L x (f x)) x := by
  let p := term L a u
  let f := fun x => ∑' n, p n x
  let M := fun b (n : ℕ) => (K*(b-a))^n / ↑n.factorial * ‖u‖
  have hk := (norm_nonneg _).trans (hK a)
  have hs (b : ℝ) : Summable (M b) :=
    (Real.summable_pow_div_factorial (K*(b-a))).mul_right _
  have hb (b : ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ Icc a b) : ‖p n x‖ ≤ M b n := by
    refine (term_bound hL hK a u n x hx.1).trans ?_
    dsimp [M]
    have hax := hx.1
    have hxb := hx.2
    gcongr
  have hsum (x : ℝ) (hx : a ≤ x) : Summable (fun n => p n x) :=
    .of_norm_bounded (hs x) fun n => hb x n x ⟨hx, le_rfl⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · unfold f
    rw [(hsum a le_rfl).tsum_eq_zero_add]
    simp [p, term]
  · intro x hx
    have hc : ContinuousOn f (Icc a (x+1)) :=
      continuousOn_tsum (fun n => (term_cont hL a u n).continuousOn) (hs _) (hb _)
    exact (hc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : x < x+1)))
  · intro x hx
    have hx' : x ∈ Ioo a (x+1) := ⟨hx, by linarith⟩
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun n => p (n+1)) (g' := fun n t => L t (p n t))
      ((hs (x+1)).mul_left K) isOpen_Ioo isPreconnected_Ioo
      (fun n t _ => term_deriv hL a u n t)
      (fun n t ht => ((L t).le_of_opNorm_le (hK t) _).trans
        (mul_le_mul_of_nonneg_left (hb (x+1) n t (Ioo_subset_Icc_self ht)) hk))
      hx' ((summable_nat_add_iff 1).mpr (hsum x hx.le)) hx'
    rw [← (L x).map_tsum (hsum x hx.le)] at hd
    have he : (fun t => u + ∑' n, p (n+1) t) =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hsum t (le_of_lt ht)).tsum_eq_zero_add.symm
    exact (hd.const_add u).congr_of_eventuallyEq he.symm

section Energy
omit [CompleteSpace E]

def Diss (A : E →L[ℝ] E) : Prop := ∀ z, ⟪z, A z⟫ ≤ 0

def field (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := A + t⁻¹ • B

structure Curve (L : ℝ → E →L[ℝ] E) (a : ℝ) (w : ℝ → E) : Prop where
  cont : ContinuousOn w (Ici a)
  deriv : ∀ t, a < t → HasDerivAt w (L t (w t)) t

variable {A B : E →L[ℝ] E} {u : E} {a b : ℝ} {w v : ℝ → E} {L : ℝ → E →L[ℝ] E}

lemma field_diss (hA : Diss A) (hB : Diss B) {x : ℝ} (hx : 0 ≤ x) :
    Diss (field A B x) := by
  intro z
  simp only [field, add_apply, smul_apply,
    inner_add_right, real_inner_smul_right]
  exact add_nonpos (hA z) (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx) (hB z))

lemma Curve.restrict (hw : Curve L a w) (h : a ≤ b) : Curve L b w :=
  ⟨hw.cont.mono (Ici_subset_Ici.mpr h), fun x hx => hw.deriv x (h.trans_lt hx)⟩

lemma Curve.sub (hw : Curve L a w) (hv : Curve L a v) :
    Curve L a (fun x => w x - v x) := by
  refine ⟨hw.cont.sub hv.cont, fun x hx => ?_⟩
  rw [map_sub]
  exact (hw.deriv x hx).sub (hv.deriv x hx)

lemma Curve.bound (hw : Curve L a w) (hL : ∀ x, a < x → Diss (L x)) (hab : a ≤ b) :
    ‖w b‖ ≤ ‖w a‖ := by
  simpa using radial (d := fun x => L x (w x)) hab (le_refl (0:ℝ))
    (hw.cont.mono Icc_subset_Ici_self) (fun x hx => hw.deriv x hx.1)
    (fun x hx => by simpa using hL x hx.1 (w x))

lemma Curve.unique (hw : Curve L a w) (hv : Curve L a v)
    (hL : ∀ x, a < x → Diss (L x)) (h : w a = v a) : EqOn w v (Ici a) := by
  intro b hb
  have hle := (hw.sub hv).bound hL hb
  simpa [h, sub_eq_zero] using hle

lemma Curve.move (hw : Curve L a w) (hL : ∀ x, a < x → Diss (L x))
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ x, a < x → ‖L x u‖ ≤ C) (hab : a ≤ b) :
    ‖w b - u‖ ≤ ‖w a - u‖ + C * (b-a) := by
  refine radial (f := fun t => w t - u) (d := fun t => L t (w t)) hab hC
    ((hw.cont.sub continuousOn_const).mono Icc_subset_Ici_self)
    (fun x hx => (hw.deriv x hx.1).sub_const _) ?_
  intro x hx
  have h := hL x hx.1 (w x - u)
  rw [map_sub, inner_sub_right] at h
  exact (sub_nonpos.mp h).trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hu x hx.1) (norm_nonneg _)))

end Energy

variable {A B : E →L[ℝ] E} {u : E} {a b : ℝ} {w v : ℝ → E}

/-- Cut off the singularity below y. -/
def clipped (A B : E →L[ℝ] E) (y t : ℝ) := field A B (max y t)

lemma clipped_flow (A B : E →L[ℝ] E) (a : ℝ) (u : E) {y : ℝ} (hy : 0 < y) :
    ∃ f, f a = u ∧ Curve (clipped A B y) a f := by
  have hc : Continuous (clipped A B y) := by
    unfold clipped field
    exact continuous_const.add (((continuous_const.max continuous_id).inv₀
      fun t => (hy.trans_le (le_max_left y t)).ne').smul continuous_const)
  have hk (t : ℝ) : ‖clipped A B y t‖ ≤ ‖A‖ + y⁻¹ * ‖B‖ := by
    have ht := hy.trans_le (le_max_left y t)
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (inv_anti₀ hy (le_max_left y t))
      (norm_nonneg _))
  obtain ⟨f, he, hf, hd⟩ := bounded_flow hc hk a u
  exact ⟨f, he, hf, hd⟩

omit [CompleteSpace E] in
lemma unclipped {c y : ℝ} (hw : Curve (clipped A B y) a w)
    (ha : a ≤ c) (hy : y ≤ c) : Curve (field A B) c w := by
  refine ⟨(hw.restrict ha).cont, fun t ht => ?_⟩
  simpa only [clipped, max_eq_right (hy.trans ht.le)] using hw.deriv t (ha.trans_lt ht)

omit [CompleteSpace E] in
/-- The initial datum is fixed by B. The same estimate works for every cutoff. -/
lemma clipped_move (hA : Diss A) (hB : Diss B) (hu : B u = 0) (hAu : ‖A u‖ ≤ 2)
    {y : ℝ} (hy : 0 < y) (hw : Curve (clipped A B y) 0 w) (h0 : w 0 = u)
    {x : ℝ} (hx : 0 ≤ x) : ‖w x - u‖ ≤ 2*x := by
  have h := hw.move (u := u)
    (fun t _ => field_diss hA hB (hy.le.trans (le_max_left y t))) (by norm_num : (0:ℝ) ≤ 2)
    (fun t _ => by simpa [clipped, field, hu] using hAu) hx
  simpa [h0] using h

omit [CompleteSpace E] in
lemma cutoff_dist (hA : Diss A) (hB : Diss B) (hu : B u = 0) (hAu : ‖A u‖ ≤ 2)
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hw : Curve (clipped A B y) 0 w) (hw0 : w 0 = u)
    (hv : Curve (clipped A B z) 0 v) (hv0 : v 0 = u)
    {x : ℝ} (hx : 0 ≤ x) : dist (w x) (v x) ≤ 4 * max y z := by
  have he (t : ℝ) (ht : 0 ≤ t) : dist (w t) (v t) ≤ 4*t := by
    have hw' := clipped_move hA hB hu hAu hy hw hw0 ht
    have hv' := clipped_move hA hB hu hAu hz hv hv0 ht
    rw [← dist_eq_norm] at hw' hv'
    linarith [dist_triangle_right (w t) (v t) u]
  rcases le_total x (max y z) with h | h
  · exact (he x hx).trans (by gcongr)
  have hm := hy.le.trans (le_max_left y z)
  have hs := (unclipped hw hm (le_max_left y z)).sub (unclipped hv hm (le_max_right y z))
  rw [dist_eq_norm]
  exact (hs.bound (fun t ht => field_diss hA hB (hm.trans ht.le)) h).trans
    (by rw [← dist_eq_norm]; exact he _ hm)

private lemma limit_cutoff (hA : Diss A) (hB : Diss B) (hu : B u = 0) (hAu : ‖A u‖ ≤ 2) :
    ∃ w, w 0 = u ∧ Curve (field A B) 0 w := by
  classical
  have he (y : ℝ) : ∃ f : ℝ → E, f 0 = u ∧ (0 < y → Curve (clipped A B y) 0 f) := by
    by_cases hy : 0 < y
    · obtain ⟨f, h0, hf⟩ := clipped_flow A B 0 u hy
      exact ⟨f, h0, fun _ => hf⟩
    · exact ⟨fun _ => u, rfl, fun h => (hy h).elim⟩
  choose p hp0 hp using he
  have hdist (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
      dist (p y x) (p z x) ≤ 4 * max y z :=
    cutoff_dist hA hB hu hAu hy hz (hp y hy) (hp0 y) (hp z hz) (hp0 z) hx
  have hex (x : ℝ) : ∃ z : E, 0 ≤ x → Tendsto (fun y => p y x) (𝓝[>] 0) (𝓝 z) := by
    by_cases hx : 0 ≤ x
    · suffices ∃ z, Tendsto (fun y => p y x) (𝓝[>] 0) (𝓝 z) by
        exact ⟨this.choose, fun _ => this.choose_spec⟩
      apply cauchy_map_iff_exists_tendsto.mp
      refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
      have hmem : Ioo (0:ℝ) (ε/4) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by positivity)
      refine ⟨(fun y => p y x) '' Ioo (0:ℝ) (ε/4), image_mem_map hmem, ?_⟩
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact (hdist x y z hx hy.1 hz.1).trans_lt (by linarith [max_lt hy.2 hz.2])
    · exact ⟨u, fun h => (hx h).elim⟩
  choose w hw using hex
  have herr (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : dist (w x) (p y x) ≤ 4*y := by
    apply le_of_tendsto ((hw x hx).dist (tendsto_const_nhds (x := p y x)))
    filter_upwards [Ioo_mem_nhdsGT hy] with z hz
    simpa [max_eq_right hz.2.le] using hdist x z y hx hz.1 hy
  have hul : TendstoUniformlyOn p w (𝓝[>] 0) (Ici 0) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ε/4)] with y hy
    exact fun x hx => (herr x y hx hy.1).trans_lt (by linarith [hy.2])
  have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  refine ⟨w, tendsto_nhds_unique (hw 0 le_rfl) (by simpa only [hp0] using
    (tendsto_const_nhds (x := u) (f := 𝓝[>] (0:ℝ)))), hul.continuousOn
      (hpos.mono fun y hy => (hp y hy).cont).frequently, ?_⟩
  intro x hx
  let c := x/2
  have hcx : c < x := by dsimp [c]; linarith
  have hc : 0 < c := half_pos hx
  let K := ‖A‖ + c⁻¹ * ‖B‖ + 1
  have hk : 0 < K := by unfold K; positivity
  have hbound (t : ℝ) (ht : c < t) : ‖field A B t‖ ≤ K := by
    unfold field K
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc.trans ht))]
    linarith [mul_le_mul_of_nonneg_right (inv_anti₀ hc ht.le) (norm_nonneg B)]
  have hud : TendstoUniformlyOn (fun y t => field A B t (p y t))
      (fun t => field A B t (w t)) (𝓝[>] 0) (Ioi c) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hul (ε/K) (by positivity)] with y hy
    intro t ht
    have h := hy t (hc.le.trans (le_of_lt ht))
    rw [dist_eq_norm] at h
    rw [dist_eq_norm, ← map_sub]
    exact ((field A B t).le_of_opNorm_le (hbound t ht) _).trans_lt
      ((lt_div_iff₀' hk).mp h)
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hud ?_
    (fun t ht => hw t (hc.le.trans (le_of_lt ht))) hcx
  filter_upwards [Ioo_mem_nhdsGT hc] with y hy
  exact fun t ht => (unclipped (hp y hy.1) hc.le hy.2.le).deriv t ht

/-- At each positive starting time y, there is a linear contraction
propagator for every later time. The order of arguments is x, y. -/
structure Propagates (L : ℝ → E →L[ℝ] E) (Φ : ℝ → ℝ → E →L[ℝ] E) : Prop where
  initial : ∀ y, 0 < y → ∀ z, Φ y y z = z
  solves : ∀ y, 0 < y → ∀ z, Curve L y (fun x => Φ x y z)
  contract : ∀ y, 0 < y → ∀ x, y ≤ x → ‖Φ x y‖ ≤ 1
  compose : ∀ y, 0 < y → ∀ t, y ≤ t → ∀ x, t ≤ x → ∀ z, Φ x t (Φ t y z) = Φ x y z

theorem propagator (hA : Diss A) (hB : Diss B) : ∃ Φ, Propagates (field A B) Φ := by
  classical
  have he (y : ℝ) (z : E) : ∃ f : ℝ → E, f y = z ∧
      (0 < y → Curve (field A B) y f) := by
    by_cases hy : 0 < y
    · obtain ⟨f, h0, hf⟩ := clipped_flow A B y z hy
      exact ⟨f, h0, fun _ => unclipped hf le_rfl le_rfl⟩
    · exact ⟨fun _ => z, rfl, fun h => (hy h).elim⟩
  choose p h0 hp using he
  have hd {y : ℝ} (hy : 0 < y) : ∀ x, y < x → Diss (field A B x) :=
    fun _ hx => field_diss hA hB (hy.trans hx).le
  have eh (x y : ℝ) : ∃ T : E →L[ℝ] E,
      (0 < y → y ≤ x → ∀ z, T z = p y z x) := by
    by_cases h : 0 < y ∧ y ≤ x
    · let M : E →ₗ[ℝ] E := {
        toFun := fun z => p y z x
        map_add' := by
          intro z z'
          have ha : Curve (field A B) y (fun t => p y z t + p y z' t) := by
            refine ⟨(hp y z h.1).cont.add (hp y z' h.1).cont, fun t ht => ?_⟩
            rw [map_add]
            exact ((hp y z h.1).deriv t ht).add ((hp y z' h.1).deriv t ht)
          exact (hp y (z+z') h.1).unique ha (hd h.1) (by simp [h0]) h.2
        map_smul' := by
          intro c z
          have ha : Curve (field A B) y (fun t => c • p y z t) := by
            refine ⟨continuousOn_const.smul (hp y z h.1).cont, fun t ht => ?_⟩
            rw [map_smul]
            exact ((hp y z h.1).deriv t ht).const_smul c
          exact (hp y (c • z) h.1).unique ha (hd h.1) (by simp [h0]) h.2 }
      have hb (z : E) : ‖M z‖ ≤ 1 * ‖z‖ := by
        change ‖p y z x‖ ≤ _
        simpa [h0] using (hp y z h.1).bound (hd h.1) h.2
      exact ⟨M.mkContinuous 1 hb, fun _ _ _ => rfl⟩
    · exact ⟨0, fun hy hx => (h ⟨hy,hx⟩).elim⟩
  choose Φ hΦ using eh
  have hi (y : ℝ) (hy : 0 < y) (z : E) : Φ y y z = z := (hΦ y y hy le_rfl z).trans (h0 y z)
  have hf (y : ℝ) (hy : 0 < y) (z : E) : Curve (field A B) y (fun x => Φ x y z) := by
    refine ⟨(hp y z hy).cont.congr (fun x hx => hΦ x y hy hx z), fun x hx => ?_⟩
    rw [hΦ x y hy hx.le]
    exact ((hp y z hy).deriv x hx).congr_of_eventuallyEq
      ((eventually_ge_nhds hx).mono fun t ht => hΦ t y hy ht z)
  refine ⟨Φ, hi, hf, ?_, ?_⟩
  · intro y hy x hx
    exact (Φ x y).opNorm_le_bound zero_le_one fun z => by
      simpa [hi y hy] using (hf y hy z).bound (hd hy) hx
  · intro y hy t ht x hx z
    have ht' := hy.trans_le ht
    exact (hf t ht' _).unique ((hf y hy z).restrict ht) (hd ht') (hi t ht' _) hx

theorem regular (hA : Diss A) (hB : Diss B) (hu : B u = 0) (hAu : ‖A u‖ ≤ 2) :
    ∃ w : ℝ → E, w 0 = u ∧ Curve (field A B) 0 w ∧
      (∀ v, v 0 = u → Curve (field A B) 0 v → EqOn v w (Ici 0)) ∧
      (∀ x, 0 ≤ x → ‖w x - u‖ ≤ 2*x) ∧
      ContinuousOn (fun x => ‖w x‖^2) (Ici 0) ∧
      AntitoneOn (fun x => ‖w x‖^2) (Ici 0) := by
  obtain ⟨w, hw0, hw⟩ := limit_cutoff hA hB hu hAu
  have hd : ∀ x : ℝ, 0 < x → Diss (field A B x) := fun _ hx => field_diss hA hB hx.le
  refine ⟨w, hw0, hw, fun v h0 hv => hv.unique hw hd (h0.trans hw0.symm), ?_,
    hw.cont.norm.pow 2, ?_⟩
  · intro x hx
    simpa [hw0] using hw.move (u := u) hd (by norm_num : (0:ℝ) ≤ 2)
      (fun t _ => by simpa [field, hu] using hAu) hx
  · intro x hx y _ hxy
    exact pow_le_pow_left₀ (norm_nonneg _) ((hw.restrict hx).bound
      (fun t ht => hd t (lt_of_le_of_lt hx ht)) hxy) 2

end ODE
end Paper5

namespace Paper5
section Convergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A B J G : E →L[ℝ] E} {a b θ : ℝ} {u : E} {w : ℝ → E}

/-- The diagonal weight and its quarter-turn in the real Hilbert space.
For G = diag(g,g), J(X,Z) = (-gZ,gX). -/
structure Modes (G J : E →L[ℝ] E) : Prop where
  skew : ∀ z, ⟪z, J z⟫ = 0
  ortho : ∀ z, ⟪G z, J z⟫ = 0
  same : ∀ z, ‖J z‖ = ‖G z‖
  unit : ∀ z, ‖G z‖ ≤ ‖z‖
  pos : ∀ z, ‖G z‖^2 ≤ ⟪z, G z⟫

def primary (G J : E →L[ℝ] E) (θ : ℝ) : E →L[ℝ] E :=
  1 + ((cos (2*θ) - 1) • G + sin (2*θ) • J)

lemma Modes.diss (h : Modes G J) : Diss ((2:ℝ) • J) := by
  intro z
  simp [real_inner_smul_right, h.skew]

lemma Modes.norm (h : Modes G J) (z : E) : ‖((2:ℝ) • J) z‖ ≤ 2*‖z‖ := by
  simp only [smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    h.same]
  exact mul_le_mul_of_nonneg_left (h.unit z) (by norm_num)

lemma Modes.change_sq (h : Modes G J) (z : E) (θ : ℝ) :
    ‖(cos (2*θ) - 1) • G z + sin (2*θ) • J z‖^2 =
      (2 - 2 * cos (2*θ)) * ‖G z‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h.ortho,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, h.same]
  linear_combination ‖G z‖^2 * sin_sq_add_cos_sq (2*θ)

theorem Modes.contract (h : Modes G J) (θ : ℝ) (z : E) : ‖primary G J θ z‖ ≤ ‖z‖ := by
  have h1 : 0 ≤ 2 - 2 * cos (2*θ) := by linarith [cos_le_one (2*θ)]
  suffices ‖primary G J θ z‖^2 ≤ ‖z‖^2 by nlinarith [norm_nonneg z]
  simp only [primary, add_apply, one_apply_eq_self,
    smul_apply]
  rw [norm_add_sq_real, h.change_sq, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, h.skew]
  linarith [mul_le_mul_of_nonneg_left (h.pos z) h1]

theorem Modes.near (h : Modes G J) (hθ : 0 ≤ θ) (z : E) (hz : ‖z‖ ≤ 1) :
    ‖primary G J θ z - z‖ ≤ 2*θ := by
  have h1 : 0 ≤ 2 - 2 * cos (2*θ) := by linarith [cos_le_one (2*θ)]
  suffices ‖primary G J θ z - z‖^2 ≤ (2*θ)^2 by nlinarith
  simp only [primary, add_apply, one_apply_eq_self,
    smul_apply, add_sub_cancel_left]
  rw [h.change_sq]
  have hs := pow_le_pow_left₀ (norm_nonneg _) ((h.unit z).trans hz) 2
  nlinarith [mul_le_mul_of_nonneg_left hs h1, one_sub_sq_div_two_le_cos (x := 2*θ)]

end Convergence
end Paper5

namespace Paper5
section Splitting
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A B J G : E →L[ℝ] E} {a b θ : ℝ} {u : E} {w : ℝ → E}

theorem Modes.linearize (h : Modes G J) (hθ : 0 ≤ θ) (ht : θ ≤ 1)
    (z : E) (hz : ‖z‖ ≤ 1) :
    ‖primary G J θ z - (z + θ • ((2:ℝ) • J) z)‖ ≤ 4*θ^2 := by
  have hc : |cos (2*θ) - 1| ≤ 2*θ^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x := 2*θ)]
  have hs : |sin (2*θ) - 2*θ| ≤ 2*θ^2 := by
    rw [abs_sub_comm]
    apply (abs_sub_sin_le _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*θ)]
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg θ)]
  have he : primary G J θ z - (z + θ • ((2:ℝ) • J) z) =
      (cos (2*θ) - 1) • G z + (sin (2*θ) - 2*θ) • J z := by
    simp only [primary, add_apply, one_apply_eq_self,
      smul_apply]
    module
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h.same]
  have hz' := (h.unit z).trans hz
  linarith [mul_le_mul hc hz' (norm_nonneg _) (by positivity),
    mul_le_mul hs hz' (norm_nonneg _) (by positivity)]

variable [CompleteSpace E]

def drift (B : E →L[ℝ] E) (a t : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp ((log t - log a) • B)

omit [CompleteSpace E] in
@[simp] lemma drift_initial (B : E →L[ℝ] E) (a : ℝ) (z : E) : drift B a a z = z := by
  simp [drift, NormedSpace.exp_zero]

omit [CompleteSpace E] in
lemma drift_grid (B : E →L[ℝ] E) (hθ : 0 < θ) {j : ℕ} (hj : 0 < j) :
    drift B (j*θ) (((j:ℝ)+1)*θ) = NormedSpace.exp (log (1 + 1/(j:ℝ)) • B) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  unfold drift
  rw [← log_div (by positivity) (by positivity),
    show ((j:ℝ)+1)*θ / (j*θ) = 1 + 1/(j:ℝ) by field_simp]

lemma drift_deriv (B : E →L[ℝ] E) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (drift B a) (t⁻¹ • (B * drift B a t)) t :=
  by
    have he := hasDerivAt_exp_smul_const' B (log t - log a)
    have h := he.scomp (h := fun x => log x - log a) t
      ((hasDerivAt_log ht.ne').sub_const (log a))
    exact h

lemma drift_curve (B : E →L[ℝ] E) (ha : 0 < a) (z : E) :
    Curve (field 0 B) a (fun t => drift B a t z) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => drift B a s z) (field 0 B t (drift B a t z)) t := by
    have h := (drift_deriv B a ht).clm_apply (hasDerivAt_const t z)
    simpa only [field, zero_add, map_zero, add_zero] using! h
  exact ⟨fun t ht => (hd t (ha.trans_le ht)).continuousAt.continuousWithinAt,
    fun t ht => hd t (ha.trans ht)⟩

omit [CompleteSpace E] in
lemma drift_diss (hB : Diss B) (ha : 0 < a) (t : ℝ) (ht : a < t) :
    Diss (field 0 B t) :=
  field_diss (by intro z; simp) hB (ha.trans ht).le

lemma drift_contract (hB : Diss B) (ha : 0 < a) {t : ℝ} (ht : a ≤ t) (z : E) :
    ‖drift B a t z‖ ≤ ‖z‖ := by
  simpa using (drift_curve B ha z).bound (drift_diss hB ha) ht

lemma drift_fixed (hB : Diss B) (ha : 0 < a) {t : ℝ} (ht : a ≤ t)
    (hu : B u = 0) : drift B a t u = u := by
  have hc : Curve (field 0 B) a (fun _ => u) :=
    ⟨continuousOn_const, fun x _ => by simpa [field, hu] using hasDerivAt_const x u⟩
  exact (drift_curve B ha u).unique hc (drift_diss hB ha) (drift_initial B a u) ht

omit [CompleteSpace E] in
lemma pole_bound (B : E →L[ℝ] E) (hb : 0 < b) {t : ℝ} (ht : b ≤ t) (z : E) :
    ‖t⁻¹ • B z‖ ≤ (b⁻¹ * ‖B‖) * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hb.trans_le ht)), mul_assoc]
  exact mul_le_mul (inv_anti₀ hb ht) (B.le_opNorm z) (norm_nonneg _) (by positivity)

/-- Compare the true curve with Ψ(t,a)(w(a)+(t-a)A w(a)).
Only the forcing term of the error needs to be estimated. -/
theorem splitting (hA : Diss A) (hB : Diss B) (hAn : ∀ z, ‖A z‖ ≤ 2*‖z‖)
    (hw : Curve (field A B) 0 w) (hw0 : ‖w 0‖ ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hθ : 0 < θ) :
    ‖w (a+θ) - drift B a (a+θ) (w a + θ • A (w a))‖ ≤
      (4+4*(b⁻¹*‖B‖))*θ^2 := by
  let R := b⁻¹ * ‖B‖
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have ha := hb.trans_le hba
  have hd : ∀ t, 0 < t → Diss (field A B t) := fun _ ht => field_diss hA hB ht.le
  have hz := (hw.bound hd ha.le).trans hw0
  have hAz : ‖A (w a)‖ ≤ 2 := by linarith [hAn (w a)]
  have hmove (t : ℝ) (ht : a ≤ t) : ‖w t - w a‖ ≤ (2+R)*(t-a) := by
    have hle (s : ℝ) (hs : a < s) : ‖field A B s (w a)‖ ≤ 2 + R := by
      apply (norm_add_le (A (w a)) (s⁻¹ • B (w a))).trans
      apply add_le_add hAz
      exact (pole_bound B hb (hba.trans hs.le) _).trans (mul_le_of_le_one_right hr hz)
    simpa using (hw.restrict ha.le).move (fun s hs => hd s (ha.trans hs))
      (by positivity : 0 ≤ 2+R) hle ht
  have hfree (t : ℝ) (ht : a ≤ t) :
      ‖drift B a t (A (w a)) - A (w a)‖ ≤ R*2*(t-a) := by
    have hle (s : ℝ) (hs : a < s) : ‖field 0 B s (A (w a))‖ ≤ R*2 := by
      rw [field, zero_add, smul_apply]
      exact (pole_bound B hb (hba.trans hs.le) _).trans (mul_le_mul_of_nonneg_left hAz hr)
    simpa using (drift_curve B ha (A (w a))).move (drift_diss hB ha)
      (by positivity : 0 ≤ R*2) hle ht
  let v := fun t => drift B a t (w a + (t-a) • A (w a))
  have hv (t : ℝ) (ht : 0 < t) :
      HasDerivAt v (t⁻¹ • B (v t) + drift B a t (A (w a))) t := by
    have h := (drift_deriv B a ht).clm_apply
      ((((hasDerivAt_id' t).sub_const a).smul_const (A (w a))).const_add (w a))
    simpa only [one_smul] using! h
  let e := fun t => w t - v t
  let d := fun t => t⁻¹ • B (e t) + (A (w t) - drift B a t (A (w a)))
  have he (t : ℝ) (ht : 0 < t) : HasDerivAt e (d t) t := by
    have h := (hw.deriv t ht).sub (hv t ht)
    convert h using 1
    simp only [d, e, field, add_apply, smul_apply,
      map_sub, smul_sub]
    abel
  have hrad (t : ℝ) (ht : t ∈ Ioo a (a+θ)) :
      ⟪e t, d t⟫ ≤ ‖e t‖ * ((4+4*R)*θ) := by
    have hdiss : t⁻¹ * ⟪e t, B (e t)⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ha.trans ht.1).le) (hB _)
    dsimp only [d]
    rw [inner_add_right, real_inner_smul_right]
    apply (add_le_of_nonpos_left hdiss).trans
    apply (real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A (w a)) _).trans
    rw [← map_sub, norm_sub_rev (A (w a))]
    have h1 := hAn (w t - w a)
    have h2 := hmove t ht.1.le
    have h3 := hfree t ht.1.le
    linarith [mul_le_mul_of_nonneg_left (show t-a ≤ θ by linarith [ht.2])
      (show 0 ≤ 4+4*R by positivity)]
  have hh := radial (f := e) (d := d) (by linarith : a ≤ a+θ)
    (by positivity : 0 ≤ (4+4*R)*θ)
    (fun t ht => (he t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => he t (ha.trans ht.1)) hrad
  simpa [e, v, R, pow_two, mul_assoc] using hh

def grid (θ : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)*θ
@[simp] lemma grid_zero (θ : ℝ) : grid θ 0 = θ := by simp [grid]
lemma grid_succ (θ : ℝ) (n : ℕ) : grid θ (n+1) = grid θ n + θ := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

lemma grid_pos (hθ : 0 < θ) (n : ℕ) : 0 < grid θ n := by unfold grid; positivity

/-- Index n denotes the pre-step state v_{n+1}. -/
def run (G J B : E →L[ℝ] E) (θ : ℝ) (z : E) : ℕ → E
  | 0 => z
  | n+1 => drift B (grid θ n) (grid θ n + θ) (primary G J θ (run G J B θ z n))

omit [CompleteSpace E] in
theorem run_step (G J B : E →L[ℝ] E) (hθ : 0 < θ) (z : E) (n : ℕ) :
    run G J B θ z (n+1) = NormedSpace.exp (log (1 + 1/((n:ℝ)+1)) • B)
      (primary G J θ (run G J B θ z n)) := by
  rw [run, ← grid_succ]
  have h := drift_grid B hθ (Nat.succ_pos n)
  push_cast at h
  rw [grid, grid, Nat.cast_add, Nat.cast_one, h]

lemma run_bounds (h : Modes G J) (hB : Diss B) (hu : B u = 0)
    (hθ : 0 < θ) {z : E} (hz : ‖z‖ ≤ 1) (hzu : ‖z-u‖ ≤ θ) (n : ℕ) :
    ‖run G J B θ z n‖ ≤ 1 ∧ ‖run G J B θ z n - u‖ ≤ 2 * grid θ n := by
  induction n with
  | zero => rw [grid_zero, run]; exact ⟨hz, by linarith⟩
  | succ n ih =>
    have ha := grid_pos hθ n
    have ht : grid θ n ≤ grid θ n + θ := by linarith
    rw [run, grid_succ]
    constructor
    · exact (drift_contract hB ha ht _).trans ((h.contract θ _).trans ih.1)
    · calc
        _ = ‖drift B (grid θ n) (grid θ n + θ) (primary G J θ (run G J B θ z n) - u)‖ := by
          rw [map_sub, drift_fixed hB ha ht hu]
        _ ≤ _ := (drift_contract hB ha ht _).trans
          ((norm_sub_le_norm_sub_add_norm_sub _ (run G J B θ z n) _).trans
            (by linarith [h.near hθ.le _ ih.1, ih.2]))

lemma one_step_error (h : Modes G J) (hB : Diss B)
    (hw : Curve (field ((2:ℝ) • J) B) 0 w) (hw0 : ‖w 0‖ ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) (hθ : 0 < θ) (ht : θ ≤ 1) (z : E) :
    ‖drift B a (a+θ) (primary G J θ z) - w (a+θ)‖ ≤
      ‖z - w a‖ + (8+4*(b⁻¹*‖B‖))*θ^2 := by
  have ha := hb.trans_le hba
  have hl : a ≤ a+θ := by linarith
  have hw' := (hw.bound (fun t h' => field_diss h.diss hB h'.le) ha.le).trans hw0
  let p := w a + θ • ((2:ℝ) • J) (w a)
  have hd (v v' : E) : ‖drift B a (a+θ) v - drift B a (a+θ) v'‖ ≤ ‖v-v'‖ := by
    rw [← map_sub]
    exact drift_contract hB ha hl _
  have hpr : ‖primary G J θ z - primary G J θ (w a)‖ ≤ ‖z - w a‖ := by
    rw [← map_sub]
    exact h.contract θ _
  have hs := splitting h.diss hB h.norm hw hw0 hb hba hθ
  have hp : ‖primary G J θ (w a) - p‖ ≤ 4*θ^2 := h.linearize hθ.le ht _ hw'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (drift B a (a+θ) p) _).trans
  rw [norm_sub_rev (drift B a (a+θ) p)]
  have hil := (hd (primary G J θ z) p).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (primary G J θ (w a)) _).trans (add_le_add hpr hp))
  exact (add_le_add hil hs).trans (by apply le_of_eq; ring)

theorem global_error (h : Modes G J) (hB : Diss B)
    (hw : Curve (field ((2:ℝ) • J) B) 0 w) (hw0 : w 0 = u) (hu : B u = 0) (hn : ‖u‖ ≤ 1)
    (hb : 0 < b) (hθ : 0 < θ) (ht : θ ≤ 1) {z : E} (hz : ‖z‖ ≤ 1) (hzu : ‖z-u‖ ≤ θ)
    (n : ℕ) :
    ‖run G J B θ z n - w (grid θ n)‖ ≤
      4*(b+θ) + (8+4*(b⁻¹*‖B‖))*grid θ n*θ := by
  have h0 : ‖w 0‖ ≤ 1 := hw0.symm ▸ hn
  have hsmall (k : ℕ) (hk : grid θ k ≤ b+θ) :
      ‖run G J B θ z k - w (grid θ k)‖ ≤
        4*(b+θ) + (8+4*(b⁻¹*‖B‖))*grid θ k*θ := by
    have hAu : ‖((2:ℝ) • J) u‖ ≤ 2 := by linarith [h.norm u]
    have hm : ‖w (grid θ k) - u‖ ≤ 2 * grid θ k := by
      simpa [hw0] using hw.move (u := u)
        (fun _ hx => field_diss h.diss hB hx.le) (by norm_num : (0:ℝ) ≤ 2)
        (fun _ _ => by simpa [field, hu] using hAu) (grid_pos hθ k).le
    apply (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
    rw [norm_sub_rev u]
    have hp := grid_pos hθ k
    have hc : 0 ≤ (8+4*(b⁻¹*‖B‖))*grid θ k*θ := by positivity
    linarith [(run_bounds h hB hu hθ hz hzu k).2]
  induction n with
  | zero => exact hsmall 0 (by rw [grid_zero]; linarith)
  | succ n ih =>
    rcases le_total b (grid θ n) with hb' | hb'
    · rw [run, grid_succ]
      apply (one_step_error h hB hw h0 hb hb' hθ ht _).trans
      linarith
    · exact hsmall _ (by rw [grid_succ]; linarith)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma survival_diff {z v : E} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |‖z‖^2 - ‖v‖^2| ≤ 2*‖z-v‖ := by
  rw [show ‖z‖^2 - ‖v‖^2 = (‖z‖+‖v‖)*(‖z‖-‖v‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le z v) (abs_nonneg _) (by norm_num)

/-- Uniform over all allowed initial perturbations, with the same δ
for amplitudes and squared norms. -/
theorem convergence (h : Modes G J) (hB : Diss B)
    (hw : Curve (field ((2:ℝ) • J) B) 0 w) (hw0 : w 0 = u) (hu : B u = 0) (hn : ‖u‖ ≤ 1)
    {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ z : E, ‖z‖ ≤ 1 → ‖z-u‖ ≤ θ → ∀ n : ℕ, grid θ n ≤ X →
      ‖run G J B θ z n - w (grid θ n)‖ < ε ∧
      |‖run G J B θ z n‖^2 - ‖w (grid θ n)‖^2| < ε := by
  let b := ε/32
  have hb : 0 < b := by dsimp [b]; positivity
  let C := 8+4*(b⁻¹*‖B‖)
  have hc : 0 < C := by dsimp [C]; positivity
  have hd : 0 < 4*(4+C*X) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1),
    Ioo_mem_nhdsGT (by positivity : 0 < ε/(4*(4+C*X)))] with θ ht ht'
  intro z hz hzu n hx
  have hθ := ht.1
  have he := global_error h hB hw hw0 hu hn hb hθ ht.2.le hz hzu n
  have hle : ‖run G J B θ z n - w (grid θ n)‖ < ε/2 := by
    change _ ≤ 4*(b+θ) + C * grid θ n * θ at he
    have h1 := (lt_div_iff₀ hd).mp ht'.2
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) hθ.le
    linarith [show b = ε/32 from rfl]
  have hw' : ‖w (grid θ n)‖ ≤ 1 := by
    apply (hw.bound (fun _ hx => field_diss h.diss hB hx.le) (grid_pos hθ n).le).trans
    rwa [hw0]
  exact ⟨by linarith, (survival_diff (run_bounds h hB hu hθ hz hzu n).1 hw').trans_lt
    (by linarith)⟩

def prep (u v : E) (θ : ℝ) := cos θ • u + sin θ • v

omit [CompleteSpace E] in
theorem prep_bounds {v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    (ht : 0 ≤ θ) : ‖prep u v θ‖ = 1 ∧ ‖prep u v θ - u‖ ≤ θ := by
  have hn : ‖prep u v θ‖^2 = 1 := by
    unfold prep
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
      norm_smul, norm_smul, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
      sq_abs, sq_abs]
    linarith [sin_sq_add_cos_sq θ]
  have hi : ⟪u,prep u v θ⟫ = cos θ := by
    simp [prep, inner_add_right, real_inner_smul_right, ho, hu]
  have he : ‖prep u v θ - u‖^2 ≤ θ^2 := by
    rw [norm_sub_sq_real, hn, hu, real_inner_comm, hi]
    linarith [one_sub_sq_div_two_le_cos (x := θ)]
  constructor <;> nlinarith [norm_nonneg (prep u v θ)]

end Splitting
end Paper5

namespace Paper5

/-! ### Theorem B, real scalar profile on successive calls -/

theorem projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r s : E} (hr : ‖r‖ = 1) (hs : ‖s‖ ≤ 1) (ho : ⟪r,s⟫ = 0) (u : E) :
    ⟪r,u⟫^2 + (-⟪s,u⟫)^2 ≤ ‖u‖^2 := by
  have hh := sq_nonneg ‖u - (⟪r,u⟫ • r + ⟪s,u⟫ • s)‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      ho, real_inner_comm r u, real_inner_comm s u, norm_smul, norm_smul, hr,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, sq_abs, mul_pow, sq_abs] at hh
  have hs' := pow_le_pow_left₀ (norm_nonneg _) hs 2
  linarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg ⟪s,u⟫)]

namespace Energy

def c := cos (π/4)
lemma c_sq : c^2 = 1/2 := by
  unfold c
  linarith [cos_two_mul (π/4), show cos (2*(π/4)) = 0 by
    rw [show 2*(π/4) = π/2 by ring, cos_pi_div_two]]

lemma c_pos : 0 < c := by unfold c; rw [cos_pi_div_four]; positivity
lemma c_lt : c < 1 := by nlinarith [c_sq]

/-- Value function for the energy budget x² + d² ≤ 1.
The low branch pays the tail and the high branch pays the rotation. -/
def V (x : ℝ) := if x ≤ c then x^2 else π/4 + 1/2 - arccos x

def slopeV (x : ℝ) := if x ≤ c then 2*x else 1 / √(1-x^2)

lemma seam : c^2 = π/4 + 1/2 - arccos c := by
  have he : arccos c = π/4 :=
    arccos_cos (by positivity) (by linarith [pi_pos])
  linarith [c_sq]

lemma continuous_V : Continuous V := by
  unfold V
  exact (continuous_id.pow 2).if_le (continuous_const.sub continuous_arccos)
    continuous_id continuous_const (fun x hx => by change x = c at hx; subst x; exact seam)

lemma deriv_high {x : ℝ} (hx : c ≤ x) (hx' : x < 1) :
    HasDerivAt (fun y => π/4 + 1/2 - arccos y) (1 / √(1-x^2)) x := by
  simpa only [neg_neg] using
    (hasDerivAt_arccos (by linarith [c_pos] : x ≠ -1) hx'.ne).const_sub (π/4+1/2)

lemma deriv_low (x : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
  simpa using! (hasDerivAt_id' x).pow 2

lemma deriv_V {x : ℝ} (hx : x < 1) : HasDerivAt V (slopeV x) x := by
  rcases lt_trichotomy x c with hl | rfl | hg
  · simp only [slopeV, hl.le, ↓reduceIte]
    apply (deriv_low x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with y hy
    simp [V, (mem_Iio.mp hy).le]
  · simp only [slopeV, le_refl, ↓reduceIte]
    have hl : HasDerivWithinAt V (2*c) (Iic c) c :=
      (deriv_low c).hasDerivWithinAt.congr (fun _ hy => by simp [V, mem_Iic.mp hy]) (by simp [V])
    have hr : HasDerivWithinAt V (2*c) (Ici c) c := by
      have e : √(1-c^2) = c := by
        rw [show 1 - c^2 = c^2 by linarith [c_sq], sqrt_sq c_pos.le]
      have hder := deriv_high (le_refl c) c_lt
      rw [e, show 1/c = 2*c by field_simp [c_pos.ne']; nlinarith [c_sq]] at hder
      apply hder.hasDerivWithinAt.congr
      · intro y hy
        rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h
        · simpa [V] using seam
        · simp [V, not_le.mpr h]
      · simpa [V] using seam
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · simp only [slopeV, not_le.mpr hg, ↓reduceIte]
    apply (deriv_high hg.le hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hg] with y hy
    simp [V, not_le.mpr (mem_Ioi.mp hy)]

lemma energy_inequality {x d : ℝ} (hx : x < 1) (h : x^2+d^2 ≤ 1) :
    0 ≤ x^2 + d^2 + slopeV x * d := by
  unfold slopeV
  split_ifs with hc
  · nlinarith [sq_nonneg (x+d)]
  · let a := √(1-x^2)
    have hcx : c < x := lt_of_not_ge hc
    have ha : 0 < a := Real.sqrt_pos.mpr (by nlinarith [c_pos])
    have he : a^2 = 1-x^2 := Real.sq_sqrt (by nlinarith)
    have h1 : 0 ≤ a+d := by nlinarith
    have h2 : 0 ≤ x^2+a*d := by nlinarith [c_sq, c_pos, mul_nonneg ha.le h1]
    change 0 ≤ x^2 + d^2 + 1/a * d
    rw [one_div, inv_mul_eq_div, ← neg_le_iff_add_nonneg', le_div_iff₀ ha]
    linarith only [mul_nonneg h1 h2, congrArg (fun s : ℝ => s*d) he]

lemma V_upper (x : ℝ) : V x ≤ 4*x^2 := by
  unfold V
  split_ifs with h
  · nlinarith
  · nlinarith [c_pos, c_sq, arccos_nonneg x, pi_lt_d2, lt_of_not_ge h]

/-- One scaled call. Regularise by multiplying the profile by k < 1
and let k increase to 1 after using the mean value inequality. -/
theorem call {f : ℝ → ℝ} {θ W : ℝ} (hθ : 0 < θ) (hW : W ≤ 1)
    (hc : ContinuousOn f (Icc 0 θ))
    (hd : ∀ t ∈ Ioo 0 θ, ∃ d, HasDerivAt f d t ∧ f t ^ 2 + d^2 ≤ W) :
    V (f 0) ≤ θ*W + V (f θ) := by
  have hreg (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) :
      V (k*f 0) ≤ θ*W + V (k*f θ) := by
    let g := fun t => t*W + V (k*f t)
    have hg (t : ℝ) (ht : t ∈ Ioo 0 θ) : ∃ d, HasDerivAt g d t ∧ 0 ≤ d := by
      obtain ⟨d, hd', he⟩ := hd t ht
      have hk2 : k^2 < 1 := by nlinarith [hk.1, hk.2]
      have hsq : (k*f t)^2 + (k*d)^2 ≤ W := by
        rw [mul_pow, mul_pow, ← mul_add]
        exact (mul_le_of_le_one_left (by positivity) hk2.le).trans he
      have hx : k*f t < 1 := by
        have h1 : f t ≤ 1 := by nlinarith
        nlinarith [hk.1, hk.2]
      have hv := (deriv_V hx).comp t (hd'.const_mul k)
      refine ⟨_, ((hasDerivAt_id' t).mul_const W).add hv, ?_⟩
      linarith [energy_inequality hx (hsq.trans hW)]
    have hmono : MonotoneOn g (Icc 0 θ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (continuousOn_id.mul continuousOn_const).add
          (continuous_V.comp_continuousOn (continuousOn_const.mul hc))
      · rw [interior_Icc]
        intro t ht
        obtain ⟨d, hd', _⟩ := hg t ht
        exact hd'.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        obtain ⟨d, hd', hnn⟩ := hg t ht
        exact hd'.deriv.symm ▸ hnn
    simpa [g] using hmono (left_mem_Icc.mpr hθ.le) (right_mem_Icc.mpr hθ.le) hθ.le
  have hlim (t : ℝ) : Tendsto (fun k => V (k*f t)) (𝓝[<] 1) (𝓝 (V (f t))) := by
    simpa using! (continuous_V.comp (continuous_id.mul (continuous_const (y := f t)))).continuousWithinAt
      (s := Iio 1) (x := 1) |>.tendsto
  exact le_of_tendsto_of_tendsto (hlim 0) (tendsto_const_nhds.add (hlim θ))
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hreg)

end Energy

/-- A separate continuous profile on each closed scaled call. No
derivative is required at an integer call boundary. -/
structure Profile (θ : ℝ) (f : ℕ → ℝ → ℝ) (W : ℕ → ℝ) : Prop where
  initial : f 0 0 = 1
  match_call : ∀ n, f n θ = f (n+1) 0
  cont : ∀ n, ContinuousOn (f n) (Icc 0 θ)
  mass : ∀ n, ∀ t ∈ Ioo 0 θ, ∃ d, HasDerivAt (f n) d t ∧ f n t ^ 2 + d^2 ≤ W n
  unit : ∀ n, W n ≤ 1

open Energy in
theorem pointwise {θ : ℝ} (hθ : 0 < θ) {f : ℕ → ℝ → ℝ} {W : ℕ → ℝ}
    (h : Profile θ f W) {T : ℝ} (hT : ∀ n, ∑ i ∈ Finset.range n, W i ≤ T) :
    (π/4+1/2)/θ ≤ T := by
  have hend (n : ℕ) : f n 0 ^ 2 ≤ W n := by
    have hc : Tendsto (fun t => f n t ^ 2) (𝓝[>] 0) (𝓝 (f n 0 ^ 2)) := by
      apply (((h.cont n).pow 2) 0 (left_mem_Icc.mpr hθ.le)).mono_of_mem_nhdsWithin
      exact mem_of_superset (Ioo_mem_nhdsGT hθ) Ioo_subset_Icc_self
    apply le_of_tendsto hc
    filter_upwards [Ioo_mem_nhdsGT hθ] with t ht
    obtain ⟨d, _, hd⟩ := h.mass n t ht
    nlinarith
  have hp (n : ℕ) : π/4+1/2 ≤ θ * (∑ i ∈ Finset.range n, W i) + V (f n 0) := by
    induction n with
    | zero => simp [h.initial, V, not_le.mpr c_lt]
    | succ n ih =>
      have he := Energy.call hθ (h.unit n) (h.cont n) (h.mass n)
      rw [h.match_call] at he
      rw [Finset.sum_range_succ]
      linarith
  have hnn (n : ℕ) := (sq_nonneg _).trans (hend n)
  have hs := summable_of_sum_range_le hnn hT
  have hle (n : ℕ) : π/4+1/2 ≤ θ*T + 4*W n := by
    linarith [hp n, V_upper (f n 0), hend n, mul_le_mul_of_nonneg_left (hT n) hθ.le]
  rw [div_le_iff₀ hθ, mul_comm T]
  simpa using ge_of_tendsto' (tendsto_const_nhds.add (hs.tendsto_atTop_zero.const_mul 4)) hle

end Paper5

namespace Paper5.Cost

/-- Charge the whole slot, including idle time. -/
def step (q : ℕ → ℝ) (θ x : ℝ) : ℝ := q ⌊x/θ⌋₊

lemma measurable_step (q : ℕ → ℝ) (θ : ℝ) : Measurable (step q θ) :=
  (measurable_of_countable q).comp ((measurable_id.div_const θ).nat_floor)

theorem slot_cost {q : ℕ → ℝ} {θ : ℝ} (ht : 0 < θ)
    (hi : IntegrableOn (step q θ) (Ioi 0)) :
    Summable q ∧ θ * (1 + 2 * ∑' n, q n) = θ + 2 * ∫ x in Ioi 0, step q θ x := by
  let s := fun n : ℕ => Ico ((n:ℝ)*θ) (((n:ℝ)+1)*θ)
  have he (n : ℕ) (x : ℝ) (hx : x ∈ s n) : ⌊x/θ⌋₊ = n := by
    have hx0 : 0 ≤ x := le_trans (by positivity : 0 ≤ (n:ℝ)*θ) hx.1
    exact (Nat.floor_eq_iff (div_nonneg hx0 ht.le)).mpr
      ⟨(le_div_iff₀ ht).mpr hx.1, (div_lt_iff₀ ht).mpr hx.2⟩
  have hu : (⋃ n, s n) = Ici 0 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact le_trans (by positivity : 0 ≤ (n:ℝ)*θ) hn.1
    · intro hx
      exact ⟨⌊x/θ⌋₊, (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le)),
        (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)⟩
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi' hj' => hij ((he i x hi').symm.trans (he j x hj'))
  have hi' : IntegrableOn (step q θ) (⋃ n, s n) := by
    rw [hu]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hi
  have hs : HasSum (fun n => ∫ x in s n, step q θ x) (∫ x in ⋃ n, s n, step q θ x) :=
    hasSum_integral_iUnion (s := s) (fun _ => measurableSet_Ico) hd hi'
  have hcell (n : ℕ) : (∫ x in s n, step q θ x) = θ * q n := by
    have hconst : EqOn (step q θ) (fun _ => q n) (s n) := by
      intro x hx
      exact congrArg q (he n x hx)
    rw [setIntegral_congr_fun measurableSet_Ico hconst, setIntegral_const, smul_eq_mul]
    change volume.real (Ico ((n:ℝ)*θ) (((n:ℝ)+1)*θ)) * q n = _
    rw [Real.volume_real_Ico_of_le (by linarith)]
    ring
  rw [show (fun n => ∫ x in s n, step q θ x) = (fun n => θ*q n) from funext hcell,
    hu, integral_Ici_eq_integral_Ioi] at hs
  have hq : Summable q := (summable_mul_left_iff ht.ne').mp hs.summable
  have hI := hs.unique (hq.hasSum.mul_left θ)
  exact ⟨hq, by rw [hI]; ring⟩

def rate (m : ℕ) : ℝ := (m:ℝ)/(m+1)

lemma rate_pos {m : ℕ} (hm : 1 ≤ m) : 0 < rate m := by
  have : 0 < m := hm
  unfold rate
  positivity

theorem cost_identity {m : ℕ} (hm : 1 ≤ m) (W : ℝ → ℝ) :
    2 * (∫ x in Ioi 0, W (rate m * x)) =
    2 * (1 + 1/(m:ℝ)) * ∫ x in Ioi 0, W x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  rw [integral_comp_mul_left_Ioi W 0 (rate_pos hm), mul_zero, smul_eq_mul]
  unfold rate
  field_simp

def backups (m T : ℕ) := T / (m+1)
def primaries (m T : ℕ) := T - backups m T

lemma counts (m : ℕ) {θ x : ℝ} (ht : 0 < θ) (hx : 0 ≤ x) :
    let T := ⌊x/θ⌋₊
    x/((m:ℝ)+1) - θ ≤ (backups m T:ℝ)*θ ∧
    (backups m T:ℝ)*θ ≤ x/((m:ℝ)+1) ∧
    rate m * x ≤ grid θ (primaries m T) ∧
    grid θ (primaries m T) ≤ rate m * x + 2*θ ∧
    (primaries m T:ℝ)*θ ≤ x := by
  let T := ⌊x/θ⌋₊
  have hTm : backups m T ≤ T := Nat.div_le_self _ _
  have hc : (primaries m T:ℝ) = (T:ℝ) - (backups m T:ℝ) := Nat.cast_sub hTm
  have he : backups m T = ⌊(x/((m:ℝ)+1))/θ⌋₊ := by
    rw [div_right_comm, ← Nat.cast_add_one, Nat.floor_div_natCast]
    rfl
  have heq : rate m * x = x - x/((m:ℝ)+1) := by unfold rate; field_simp; ring
  have hT : (T:ℝ)*θ ≤ x := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le))
  have hT' : x < ((T:ℝ)+1)*θ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hq : (backups m T:ℝ)*θ ≤ x/((m:ℝ)+1) := by
    rw [he]
    exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hq' : x/((m:ℝ)+1) < ((backups m T:ℝ)+1)*θ := by
    rw [he]
    exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hnn : 0 ≤ (backups m T:ℝ)*θ := by positivity
  dsimp only [grid]
  rw [hc, heq]
  constructor
  · linarith
  exact ⟨hq, by linarith, by linarith, by linarith⟩

def envelope (m : ℕ) (x : ℝ) := 4 * (169 * π^2) / (1+x/((m:ℝ)+1))^2

theorem envelope_integrable (m : ℕ) : IntegrableOn (envelope m) (Ioi 0) := by
  have h := integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : -(1:ℝ) < 0)
  have h' : IntegrableOn (fun x : ℝ => ((x+1)^2)⁻¹) (Ioi 0) := by
    refine h.congr_fun ?_ measurableSet_Ioi
    intro x hx
    change (x+1)^(-2:ℝ) = _
    rw [Real.rpow_neg (by linarith [mem_Ioi.mp hx]), Real.rpow_two]
  have hi := (integrableOn_Ioi_comp_mul_right_iff (fun x : ℝ => ((x+1)^2)⁻¹) 0
      (by positivity : 0 < ((m:ℝ)+1)⁻¹)).mpr (by simpa using h')
  have hscaled : IntegrableOn
      (fun x : ℝ => 4*(169*π^2) * ((x * ((m:ℝ)+1)⁻¹ + 1)^2)⁻¹) (Ioi 0) :=
    hi.const_mul _
  apply hscaled.congr_fun _ measurableSet_Ioi
  intro x _
  simp only [envelope, div_eq_mul_inv]
  rw [add_comm (1:ℝ) (x * ((m:ℝ)+1)⁻¹)]

theorem dominated {m : ℕ} {θ x : ℝ} (ht : 0 < θ) (hu : θ < π/4) (hs : θ ≤ 1)
    {F : ℕ → ℝ} (hF : Backup θ F) (hx : 0 ≤ x) :
    F (backups m ⌊x/θ⌋₊) ≤ envelope m x := by
  have hc := (counts m ht hx).1
  let t := backups m ⌊x/θ⌋₊
  have h1 : 0 ≤ (t:ℝ)*θ := by positivity
  have h2 : 1+x/((m:ℝ)+1) ≤ 2*(1+(t:ℝ)*θ) := by linarith
  apply (backup_tail ht hu hF t).1.trans
  unfold envelope
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 169*π^2)]

end Paper5.Cost

namespace Paper5.Cost

/-- Cumulative transfer to the backup. H j counts the first j attempts
of the primary process, with the probability unconditional. -/
structure Handover (θ : ℝ) (H : ℕ → ℝ) : Prop where
  initial : H 0 = 0
  nonneg : ∀ j, 0 ≤ H j
  increment : ∀ j, H (j+1) ≤ H j + sin θ ^ 2

theorem handover_le {θ : ℝ} {H : ℕ → ℝ} (h : Handover θ H) (j : ℕ) :
    H j ≤ (j:ℝ)*θ^2 := by
  induction j with
  | zero => simp [h.initial]
  | succ j ih =>
    push_cast
    linarith [h.increment j, sin_sq_le_sq (x := θ)]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G J B : E →L[ℝ] E} {u : E} {w : ℝ → E} {m : ℕ}

def upper (G J B : E →L[ℝ] E) (z : E) (m : ℕ) (θ : ℝ) (T : ℕ) :=
  ‖run G J B θ z (primaries m T)‖^2 + (primaries m T:ℝ)*θ^2

/-- The probabilistic input to the cost calculation. Each q is a
pre-slot survival probability; the two registers are independent. -/
structure Slots (G J B : E →L[ℝ] E) (z : E) (m : ℕ) (θ : ℝ)
    (q F H : ℕ → ℝ) : Prop where
  backup : Backup θ F
  transfer : Handover θ H
  unit : ∀ j, ‖run G J B θ z j‖^2 + H j ≤ 1
  factor : ∀ T, q T = (‖run G J B θ z (primaries m T)‖^2 + H (primaries m T)) * F (backups m T)

theorem slot_bounds {z : E} {θ : ℝ} (ht : 0 < θ) (hu : θ < π/4) {q F H : ℕ → ℝ}
    (s : Slots G J B z m θ q F H) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ step q θ x ∧
    step q θ x ≤ min (step (upper G J B z m θ) θ x) (envelope m x) := by
  let T := ⌊x/θ⌋₊
  let j := primaries m T
  let t := backups m T
  have hF := s.backup.nonneg t
  have hF' : F t ≤ 1 := (s.backup.mono (Nat.zero_le t)).trans_eq s.backup.start
  have hP := add_nonneg (sq_nonneg ‖run G J B θ z j‖) (s.transfer.nonneg j)
  unfold step
  rw [s.factor]
  refine ⟨mul_nonneg hP hF, le_min ?_ ?_⟩
  · exact (mul_le_of_le_one_right hP hF').trans (add_le_add le_rfl (handover_le s.transfer j))
  · exact (mul_le_of_le_one_left hF (s.unit j)).trans
      (dominated ht hu (by linarith [pi_lt_d2]) s.backup hx)

theorem finite_slots {z : E} {θ : ℝ} (ht : 0 < θ) (hu : θ < π/4) {q F H : ℕ → ℝ}
    (s : Slots G J B z m θ q F H) :
    IntegrableOn (step q θ) (Ioi 0) ∧ Summable q ∧ Tendsto q atTop (𝓝 0) := by
  have hi : IntegrableOn (step q θ) (Ioi 0) := by
    apply Integrable.mono' (envelope_integrable m) (measurable_step q θ).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    obtain ⟨hl, hb⟩ := slot_bounds ht hu s (mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, abs_of_nonneg hl]
    exact hb.trans (min_le_right _ _)
  have hs := (slot_cost ht hi).1
  exact ⟨hi, hs, hs.tendsto_atTop_zero⟩

variable [CompleteSpace E]

/-- The primary upper bound at a moving slot converges, including
the one-slot offset between j completed steps and the state v_{j+1}. -/
theorem upper_limit (hm : 1 ≤ m) (h : Modes G J) (hB : Diss B)
    (hw : Curve (field ((2:ℝ) • J) B) 0 w) (hw0 : w 0 = u) (hu : B u = 0) (hn : ‖u‖ ≤ 1)
    {z : ℝ → E} (hz : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖z θ‖ ≤ 1 ∧ ‖z θ - u‖ ≤ θ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun θ => step (upper G J B (z θ) m θ) θ x)
      (𝓝[>] 0) (𝓝 (‖w (rate m*x)‖^2)) := by
  let j := fun θ : ℝ => primaries m ⌊x/θ⌋₊
  let a := fun θ => grid θ (j θ)
  let y := rate m*x
  have hy : 0 < y := mul_pos (rate_pos hm) hx
  have hθ : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  have ha : Tendsto a (𝓝[>] 0) (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < ε/2)] with θ ht
    have hc := counts m ht.1 hx.le
    rw [Real.dist_eq, abs_lt]
    change -ε < a θ - y ∧ a θ - y < ε
    have hl : y ≤ a θ := hc.2.2.1
    have hh : a θ ≤ y + 2*θ := hc.2.2.2.1
    constructor <;> linarith [ht.2]
  have hv := (((hw.deriv y hy).continuousAt.tendsto.comp ha).norm.pow 2)
  have herr : Tendsto (fun θ => ‖run G J B θ (z θ) (j θ)‖^2 - ‖w (a θ)‖^2)
      (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hz, ha.eventually (Iio_mem_nhds (by linarith : y < y+1)),
      convergence h hB hw hw0 hu hn (by linarith : 0 < y+1) hε] with θ ht ha' he
    rw [Real.dist_eq, sub_zero]
    exact (he (z θ) ht.1 ht.2 (j θ) (mem_Iio.mp ha').le).2
  have hH : Tendsto (fun θ => (j θ:ℝ)*θ^2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (by simpa using! hθ.const_mul x : Tendsto (fun θ => x*θ) (𝓝[>] 0) (𝓝 0))
    filter_upwards [hpos] with θ ht
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (counts m ht hx.le).2.2.2.2 ht.le
  simpa only [Function.comp_def, sub_add_cancel, zero_add, add_zero] using! (herr.add hv).add hH

/-- Analytic bound of Theorem D. This is the eventual ε formulation of
the upper limit with m fixed. T may be any actual expected cost below
the charged cost. The stationarity assumptions and W-integrability
are explicit. No limit is interchanged with an infimum over m. -/
theorem upper_cost (hm : 1 ≤ m) (h : Modes G J) (hB : Diss B)
    (hw : Curve (field ((2:ℝ) • J) B) 0 w) (hw0 : w 0 = u) (hu : B u = 0) (hn : ‖u‖ ≤ 1)
    (hW : IntegrableOn (fun x => ‖w x‖^2) (Ioi 0))
    {z : ℝ → E} (hz : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖z θ‖ ≤ 1 ∧ ‖z θ - u‖ ≤ θ)
    {q F H : ℝ → ℕ → ℝ} {T : ℝ → ℝ}
    (hs : ∀ θ ∈ Ioo (0:ℝ) (π/4), Slots G J B (z θ) m θ (q θ) (F θ) (H θ))
    (hT : ∀ θ ∈ Ioo (0:ℝ) (π/4), 0 ≤ T θ ∧ T θ ≤ 1 + 2 * ∑' n, q θ n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, sin θ * T θ <
      2 * (1 + 1/(m:ℝ)) * (∫ x in Ioi 0, ‖w x‖^2) + ε := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let U := fun θ x => min (step (upper G J B (z θ) m θ) θ x) (envelope m x)
  let W := fun x => ‖w (rate m*x)‖^2
  let V := fun x => min (W x) (envelope m x)
  have hw' : Integrable W μ :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x => ‖w x‖^2) 0 (rate_pos hm)).mpr
      (by simpa using hW)
  have henv : Integrable (envelope m) μ := envelope_integrable m
  have hv : Integrable V μ := hw'.inf henv
  have hvw : (∫ x, V x ∂μ) ≤ ∫ x, W x ∂μ :=
    integral_mono hv hw' fun _ => min_le_left _ _
  have hmU (θ : ℝ) : AEStronglyMeasurable (U θ) μ := by
    have hmE : Measurable (envelope m) := by unfold envelope; fun_prop
    exact ((measurable_step _ θ).inf hmE).aestronglyMeasurable
  have hp : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hb (θ : ℝ) : ∀ᵐ x ∂μ, ‖U θ x‖ ≤ envelope m x := by
    filter_upwards [hp] with x hx
    have hnon : 0 ≤ U θ x := by
      unfold U step upper envelope
      exact le_min (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    exact min_le_right _ _
  have hl : ∀ᵐ x ∂μ, Tendsto (fun θ => U θ x) (𝓝[>] 0) (𝓝 (V x)) := by
    filter_upwards [hp] with x hx
    have hmin : Continuous (fun t : ℝ => min t (envelope m x)) :=
      continuous_id.inf continuous_const
    exact hmin.continuousAt.tendsto.comp (upper_limit hm h hB hw hw0 hu hn hz hx)
  have hc : Tendsto (fun θ => ∫ x, U θ x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, V x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (envelope m) (Eventually.of_forall hmU)
      (Eventually.of_forall hb) henv hl
  have ht : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc' := ht.add (hc.const_mul 2)
  have hid : 2 * (∫ x, W x ∂μ) =
      2 * (1 + 1/(m:ℝ)) * (∫ x in Ioi 0, ‖w x‖^2) :=
    cost_identity hm (fun x => ‖w x‖^2)
  have hlt : 0 + 2*(∫ x, V x ∂μ) < 2*(∫ x, W x ∂μ) + ε := by linarith
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < π/4),
      hc'.eventually (Iio_mem_nhds hlt)] with θ hθ hlt'
  obtain ⟨hi, _, _⟩ := finite_slots hθ.1 hθ.2 (hs θ hθ)
  have hmono : (∫ x, step (q θ) θ x ∂μ) ≤ ∫ x, U θ x ∂μ := by
    apply integral_mono_ae hi (henv.mono' (hmU θ) (hb θ))
    filter_upwards [hp] with x hx using (slot_bounds hθ.1 hθ.2 (hs θ hθ) hx.le).2
  rw [← hid]
  calc
    _ ≤ θ * T θ := mul_le_mul_of_nonneg_right (sin_le hθ.1.le) (hT θ hθ).1
    _ ≤ θ * (1 + 2*∑' n, q θ n) := mul_le_mul_of_nonneg_left (hT θ hθ).2 hθ.1.le
    _ = θ + 2*(∫ x, step (q θ) θ x ∂μ) := (slot_cost hθ.1 hi).2
    _ ≤ θ + 2*(∫ x, U θ x ∂μ) := by linarith
    _ < _ := hlt'

end

/-- Parameterise the positive integers by n+1. -/
theorem infimum {A : ℝ} (ha : 0 ≤ A) :
    IsGLB (Set.range fun n : ℕ => 2 * (1 + 1/((n:ℝ)+1)) * A) (2*A) := by
  apply isGLB_of_tendsto_atTop
  · intro i j hij
    have h : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) := by gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h) (by norm_num : (0:ℝ) ≤ 2)) ha
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using! (((h.const_add 1).const_mul 2).mul_const A)

theorem decimal_bound {A : ℝ} (ha : A ≤ 1.003059516469448676296105) :
    2*A ≤ 2.006119032938897352592210 := by linarith

end Paper5.Cost

namespace Paper5
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A B : E →L[ℝ] E} {w : ℝ → E}

/-- Dilating time preserves B/t and only changes the constant part. -/
lemma dilate (hw : Curve (field A B) 0 w) {a : ℝ} (ha : 0 < a) :
    Curve (field (a • A) B) 0 (fun t => w (t*a)) := by
  refine ⟨hw.cont.comp (continuousOn_id.mul continuousOn_const)
    (fun t ht => mul_nonneg ht ha.le), fun t ht => ?_⟩
  have hd := (hw.deriv (t*a) (mul_pos ht ha)).scomp (h := fun s => s*a) t
    ((hasDerivAt_id' t).mul_const a)
  have he : a * (t*a)⁻¹ = t⁻¹ := by field_simp
  simpa only [Function.comp_def, one_mul, field, add_apply, smul_apply, smul_add, smul_smul,
    he] using! hd

lemma dilation_bound (hA : Diss A) (hB : Diss B) (hn : ∀ z, ‖A z‖ ≤ 2*‖z‖)
    (hw : Curve (field A B) 0 w) (hw0 : ‖w 0‖ ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖w b - w a‖ ≤ 2 * |b-a| := by
  let f := fun t => w (t*b) - w (t*a)
  let d := fun t => field (b • A) B t (f t) + (b-a) • A (w (t*a))
  have hda := dilate hw ha
  have hdb := dilate hw hb
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (d t) t := by
    convert (hdb.deriv t ht).sub (hda.deriv t ht) using 1
    simp only [d, f, field, add_apply, smul_apply, map_sub]
    module
  have hi (t : ℝ) (ht : t ∈ Ioo 0 1) : ⟪f t,d t⟫ ≤ ‖f t‖ * (2 * |b-a|) := by
    have hbA : Diss (b • A) := by
      intro z
      rw [smul_apply, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hb.le (hA z)
    have hz := (hw.bound (fun _ hx => field_diss hA hB hx.le)
      (mul_pos ht.1 ha).le).trans hw0
    have hle : ‖A (w (t*a))‖ ≤ 2 := by linarith [hn (w (t*a))]
    dsimp only [d]
    rw [inner_add_right]
    apply (add_le_of_nonpos_left (field_diss hbA hB ht.1.le _)).trans
    apply (real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h := radial (f := f) (d := d) zero_le_one (by positivity : 0 ≤ 2 * |b-a|)
    ((hdb.cont.sub hda.cont).mono Icc_subset_Ici_self) (fun t ht => hd t ht.1) hi
  simpa [f] using h

theorem regular_speed (hA : Diss A) (hB : Diss B) (hn : ∀ z, ‖A z‖ ≤ 2*‖z‖)
    (hw : Curve (field A B) 0 w) (hw0 : ‖w 0‖ ≤ 1) {x : ℝ} (hx : 0 < x) :
    ‖deriv (fun t => w t - w 0) x‖ ≤ 2 := by
  have hd := (hw.deriv x hx).sub_const (w 0)
  rw [hd.deriv]
  apply le_of_tendsto (hw.deriv x hx).tendsto_slope_zero_right.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht'), inv_mul_le_iff₀ ht']
  simpa only [add_sub_cancel_left, abs_of_pos ht', mul_comm t] using
    dilation_bound hA hB hn hw hw0 hx (add_pos hx ht')

end
end Paper5

namespace Paper5.Stationary
open WithLp
set_option maxHeartbeats 800000

/-! The two flag blocks with their Hilbert direct-sum norm. -/
abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι
abbrev State (ι : Type*) := WithLp 2 (Vec ι × Vec ι)
variable {ι : Type*} [Fintype ι]

def diag (g : ι → ℝ) : Vec ι →L[ℝ] Vec ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => toLp 2 (fun i => g i * v i)
    map_add' := by intro v w; ext i; exact mul_add _ _ _
    map_smul' := by
      intro r v
      ext i
      change g i * (r * v i) = r * (g i * v i)
      ring }

def pairOf (X Z : State ι →L[ℝ] Vec ι) : State ι →L[ℝ] State ι :=
  (prodContinuousLinearEquiv 2 ℝ (Vec ι) (Vec ι)).symm.toContinuousLinearMap.comp (X.prod Z)

def block (S C : Vec ι →L[ℝ] Vec ι) : State ι →L[ℝ] State ι :=
  pairOf (S.comp (fstL 2 ℝ (Vec ι) (Vec ι))) (C.comp (sndL 2 ℝ (Vec ι) (Vec ι)))

def turn (D : Vec ι →L[ℝ] Vec ι) : State ι →L[ℝ] State ι :=
  pairOf (-(D.comp (sndL 2 ℝ (Vec ι) (Vec ι)))) (D.comp (fstL 2 ℝ (Vec ι) (Vec ι)))

lemma inner_diag (g : ι → ℝ) (x y : Vec ι) :
    ⟪x,diag g y⟫ = ∑ i, g i * y i * x i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪x i, g i * y i⟫ = _
  simp [RCLike.inner_apply]

theorem modes {g : ι → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) :
    Modes (block (diag g) (diag g)) (turn (diag g)) := by
  let D := diag g
  have hpos (x : Vec ι) : ‖D x‖^2 ≤ ⟪x,D x⟫ := by
    rw [EuclideanSpace.real_norm_sq_eq, inner_diag]
    refine Finset.sum_le_sum fun i _ => ?_
    change (g i * x i)^2 ≤ g i * x i * x i
    have h : g i ^ 2 ≤ g i := by nlinarith [(hg i).1, (hg i).2]
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (x i))]
  have hn (x : Vec ι) : ‖D x‖^2 ≤ ‖x‖^2 := by
    have h := (hpos x).trans (real_inner_le_norm x (D x))
    nlinarith [sq_nonneg (‖D x‖-‖x‖)]
  constructor
  · intro z
    change ⟪z.fst,-D z.snd⟫ + ⟪z.snd,D z.fst⟫ = 0
    rw [inner_neg_right, inner_diag, inner_diag]
    have he : (∑ i, g i * z.snd i * z.fst i) = ∑ i, g i * z.fst i * z.snd i :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [he, neg_add_cancel]
  · intro z
    change ⟪D z.fst,-D z.snd⟫ + ⟪D z.snd,D z.fst⟫ = 0
    rw [inner_neg_right, real_inner_comm, neg_add_cancel]
  · intro z
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    change ‖-D z.snd‖^2 + ‖D z.fst‖^2 = ‖D z.fst‖^2 + ‖D z.snd‖^2
    rw [norm_neg, add_comm]
  · intro z
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    exact add_le_add (hn z.fst) (hn z.snd)
  · intro z
    rw [prod_norm_sq_eq_of_L2]
    exact add_le_add (hpos z.fst) (hpos z.snd)

lemma dissipative {S C : Vec ι →L[ℝ] Vec ι}
    (hs : ∀ z, ⟪z,S z⟫ = 0) (hc : Diss C) : Diss (block S C) := by
  intro z
  change ⟪z.fst,S z.fst⟫ + ⟪z.snd,C z.snd⟫ ≤ 0
  rw [hs, zero_add]
  exact hc _

/-- The mode formula is exactly (1-g)I + g Rot(2θ) on each pair. -/
theorem rotation (g : ι → ℝ) (θ : ℝ) (z : State ι) (i : ι) :
    let w := primary (block (diag g) (diag g)) (turn (diag g)) θ z
    w.fst i = (1-g i)*z.fst i + g i*(cos (2*θ)*z.fst i - sin (2*θ)*z.snd i) ∧
    w.snd i = (1-g i)*z.snd i + g i*(sin (2*θ)*z.fst i + cos (2*θ)*z.snd i) := by
  constructor
  · change z.fst i + ((cos (2*θ)-1)*(g i*z.fst i) + sin (2*θ)*(-(g i*z.snd i))) = _
    ring
  · change z.snd i + ((cos (2*θ)-1)*(g i*z.snd i) + sin (2*θ)*(g i*z.fst i)) = _
    ring

/-- A single instantiation of the regular solution and both starts of
the grid convergence theorem, for every finite real stationary schedule. -/
theorem stationary {g : ι → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    {S C : Vec ι →L[ℝ] Vec ι} (hs : ∀ x, ⟪x,S x⟫ = 0) (hc : Diss C)
    {u : Vec ι} (hu : ‖u‖ = 1) (hsu : S u = 0) :
    let G := block (diag g) (diag g)
    let J := turn (diag g)
    let B := block S C
    let u₀ : State ι := toLp 2 (u,0)
    let u₁ : State ι := toLp 2 (0,u)
    let L := field ((2:ℝ) • J) B
    (∃ Φ, Propagates L Φ) ∧
    ∃ w : ℝ → State ι, w 0 = u₀ ∧ Curve L 0 w ∧
      (∀ v, v 0 = u₀ → Curve L 0 v → EqOn v w (Ici 0)) ∧
      (∀ x, 0 ≤ x → ‖w x - u₀‖ ≤ 2*x) ∧
      ContinuousOn (fun x => ‖w x‖^2) (Ici 0) ∧
      AntitoneOn (fun x => ‖w x‖^2) (Ici 0) ∧
      ∀ X > 0, ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0,
        ∀ z ∈ ({u₀, prep u₀ u₁ θ} : Set (State ι)), ∀ n, grid θ n ≤ X →
          ‖run G J B θ z n - w (grid θ n)‖ < ε ∧
          |‖run G J B θ z n‖^2 - ‖w (grid θ n)‖^2| < ε := by
  intro G J B u₀ u₁ L
  have h : Modes G J := modes hg
  have hB : Diss B := dissipative hs hc
  have h0 : B u₀ = 0 := by
    apply WithLp.ofLp_injective
    change (S u, C 0) = (0,0)
    rw [hsu, map_zero]
  have hn : ‖u₀‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖u‖^2 + ‖(0:Vec ι)‖^2 = _
    simp [hu]
  have hn' : ‖u₁‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖(0:Vec ι)‖^2 + ‖u‖^2 = _
    simp [hu]
  have ho : ⟪u₀,u₁⟫ = 0 := by
    change ⟪u,(0:Vec ι)⟫ + ⟪(0:Vec ι),u⟫ = 0
    simp
  obtain ⟨w, hw0, hw, huniq, hmove, hcont, hanti⟩ :=
    regular h.diss hB h0 (by linarith [h.norm u₀])
  refine ⟨propagator h.diss hB, w, hw0, hw, huniq, hmove, hcont, hanti, ?_⟩
  intro X hX ε he
  filter_upwards [convergence h hB hw hw0 h0 hn.le hX he,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with θ hconv ht
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with heq | heq
  · rw [heq]
    exact hconv _ hn.le (by simpa using ht.1.le)
  · rw [heq]
    have hp := prep_bounds hn hn' ho ht.1.le
    exact hconv _ hp.1.le hp.2

end Paper5.Stationary

namespace Paper5

/-- Attempt k of stage n has a fixed allocation of 2^n+1 slots. The
fresh draw is uniform, independent of survival to the attempt. -/
structure Attempts (θ : ℝ) (F : ℕ → ℝ) : Prop where
  start : F 0 = 1
  nonneg : ∀ t, 0 ≤ F t
  mono : Antitone F
  attempt : ∀ n k : ℕ, k < 8 →
    F (slots n + (k+1)*(2^n+1)) =
      F (slots n + k*(2^n+1)) * (1 - success θ (2^n))

theorem Attempts.backup {θ : ℝ} {F : ℕ → ℝ} (h : Attempts θ F) : Backup θ F := by
  refine ⟨h.start, h.nonneg, h.mono, fun n => ?_⟩
  have he (k : ℕ) (hk : k ≤ 8) :
      F (slots n + k*(2^n+1)) = F (slots n) * (1-success θ (2^n))^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h.attempt n k hk, ih (by omega), pow_succ, mul_assoc]
  exact he 8 le_rfl

theorem attempt_slots (b r : ℕ) (hr : r < b) :
    1+2*r ≤ 2*b-1 ∧ 2*b-1 < 2*(b+1) := by omega

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G J B : E →L[ℝ] E} {θ : ℝ}

/-- The other control outcome accounts for precisely the norm drop
before the free instrument. No coordinatewise estimate is needed. -/
theorem transfer_bound (h : Modes G J) (θ : ℝ) (z : E) :
    0 ≤ ‖z‖^2 - ‖primary G J θ z‖^2 ∧
    ‖z‖^2 - ‖primary G J θ z‖^2 ≤ sin θ ^ 2 * ‖z‖^2 := by
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h.contract θ z) 2)
  have hpos := sq_nonneg ‖z - (2:ℝ) • G z‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at hpos
  simp only [primary, add_apply, one_apply_eq_self, smul_apply]
  rw [norm_add_sq_real, h.change_sq, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, h.skew, cos_two_mul_eq_one_sub θ]
  linarith only [mul_nonneg (sq_nonneg (sin θ)) hpos]

namespace Cost

def handed (G J B : E →L[ℝ] E) (θ : ℝ) (z : E) : ℕ → ℝ
  | 0 => 0
  | n+1 => handed G J B θ z n +
      (‖run G J B θ z n‖^2 - ‖primary G J θ (run G J B θ z n)‖^2)

def reach (G J B : E →L[ℝ] E) (z : E) (m : ℕ) (θ : ℝ) (F : ℕ → ℝ) (T : ℕ) :=
  let j := primaries m T
  (‖run G J B θ z j‖^2 + handed G J B θ z j) * F (backups m T)

variable [CompleteSpace E]

theorem schedule (h : Modes G J) (hB : Diss B) (ht : 0 < θ) {z : E} (hz : ‖z‖ ≤ 1)
    {F : ℕ → ℝ} (hF : Attempts θ F) (m : ℕ) :
    Slots G J B z m θ (reach G J B z m θ F) F (handed G J B θ z) := by
  have h0 (n : ℕ) : 0 ≤ handed G J B θ z n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact add_nonneg ih (transfer_bound h θ _).1
  have hu (n : ℕ) : ‖run G J B θ z n‖^2 + handed G J B θ z n ≤ 1 := by
    induction n with
    | zero =>
      rw [run, handed, add_zero]
      simpa using pow_le_pow_left₀ (norm_nonneg _) hz 2
    | succ n ih =>
      rw [run, handed]
      have hd := drift_contract hB (grid_pos ht n)
        (le_add_of_nonneg_right ht.le) (primary G J θ (run G J B θ z n))
      linarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  refine ⟨hF.backup, ⟨rfl, h0, ?_⟩, hu, fun _ => rfl⟩
  intro n
  rw [handed]
  have hv : ‖run G J B θ z n‖^2 ≤ 1 := by linarith [hu n, h0 n]
  exact add_le_add le_rfl ((transfer_bound h θ _).2.trans
    (mul_le_of_le_one_right (sq_nonneg _) hv))

end Cost
end
end Paper5

namespace Paper5.Interval

/-- Exactness on an interval suffices for the analytic identity
theorem. This applies to each wrong-output component and to lost mass. -/
lemma zero_at_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b B : ℝ} (hb : b < B) {f : ℝ → E} (ha : AnalyticOnNhd ℝ f univ)
    (he : ∀ t ∈ Icc b B, f t = 0) : f 0 = 0 := by
  obtain ⟨z, hz, hz'⟩ := exists_between hb
  have he' : f =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [Icc_mem_nhds hz hz'] with t ht using he t ht
  exact congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he') 0

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For each cut n, halt k n collects the halting branches before the
next query for label k. lost n is the missing probability on free paths.
The two wrong-output projections have trivial common kernel. -/
structure NullData (b B : ℝ) (r : ℕ → E) (halt : Bool → ℕ → ℝ → H)
    (wrong : Bool → H →L[ℝ] H) (lost : ℕ → ℝ → ℝ) : Prop where
  common : ∀ n, halt false n 0 = halt true n 0
  disjoint : ∀ z, wrong false z = 0 → wrong true z = 0 → z = 0
  analytic : ∀ k n, AnalyticOnNhd ℝ (fun t => wrong k (halt k n t)) univ
  exactness : ∀ k n, ∀ t ∈ Icc b B, wrong k (halt k n t) = 0
  loss_analytic : ∀ n, AnalyticOnNhd ℝ (lost n) univ
  loss_zero : ∀ n, ∀ t ∈ Icc b B, lost n t = 0
  mass : ∀ n, ‖r n‖^2 + ‖halt false n 0‖^2 + lost n 0 = 1

omit [InnerProductSpace ℝ E] in
theorem null_norm {b B : ℝ} (hb : b < B) {r : ℕ → E}
    {halt : Bool → ℕ → ℝ → H} {wrong : Bool → H →L[ℝ] H} {lost : ℕ → ℝ → ℝ}
    (h : NullData b B r halt wrong lost) (n : ℕ) : ‖r n‖ = 1 := by
  have he (k : Bool) : wrong k (halt k n 0) = 0 :=
    zero_at_null hb (h.analytic k n) (h.exactness k n)
  have hhalt := h.disjoint (halt false n 0) (he false) (by rw [h.common]; exact he true)
  have hl := zero_at_null hb (h.loss_analytic n) (h.loss_zero n)
  have hm := h.mass n
  rw [hhalt, norm_zero, hl] at hm
  nlinarith [norm_nonneg (r n)]

variable [CompleteSpace E]

/-- An isometric direction of a contraction preserves the corresponding
matrix element at the boundary between calls. -/
lemma preserves {C : E →L[ℝ] E} (hc : ‖C‖ ≤ 1) {r : E}
    (hr : ‖r‖ = 1) (hr' : ‖C r‖ = 1) (v : E) : ⟪C r,C v⟫ = ⟪r,v⟫ := by
  have hn : ‖ContinuousLinearMap.adjoint C‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hc
  have h1 := (ContinuousLinearMap.adjoint C).le_of_opNorm_le hn (C r)
  rw [hr', one_mul] at h1
  have h2 : ContinuousLinearMap.adjoint C (C r) = r := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs := norm_sub_sq_real (ContinuousLinearMap.adjoint C (C r)) r
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, hr', hr] at hs
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  rw [← ContinuousLinearMap.adjoint_inner_left, h2]

def rotate (J : E →L[ℝ] E) (v : E) (t : ℝ) := NormedSpace.exp (t • J) v

lemma rotate_deriv (J : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (rotate J v) (J (rotate J v t)) t := by
  simpa only [map_zero, add_zero] using!
    (hasDerivAt_exp_smul_const' J t).clm_apply (hasDerivAt_const t v)

omit [CompleteSpace E] in
@[simp] lemma rotate_zero (J : E →L[ℝ] E) (v : E) : rotate J v 0 = v := by
  simp [rotate, NormedSpace.exp_zero]

lemma rotate_norm {J : E →L[ℝ] E} (hs : ∀ z, ⟪z,J z⟫ = 0)
    (v : E) {t : ℝ} (ht : 0 ≤ t) : ‖rotate J v t‖ = ‖v‖ := by
  have hder (s : ℝ) : HasDerivAt (fun x => ‖rotate J v x‖^2) 0 s := by
    simpa only [hs, mul_zero] using! (rotate_deriv J v s).norm_sq
  have h1 := monotone_of_hasDerivAt_nonneg (f' := fun _ => 0) hder (fun _ => le_rfl)
  have h2 := antitone_of_hasDerivAt_nonpos (f' := fun _ => 0) hder (fun _ => le_rfl)
  have he := le_antisymm (h2 ht) (h1 ht)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [rotate_zero] using he

/-- The query-space form of B. The label reduction supplies the analytic
data, a skew contraction per call, and a free contraction between calls. -/
theorem interval_lower {b B θ : ℝ} (hb : 0 < b) (hB : b < B) (ht : θ ∈ Icc b B)
    {r v : ℕ → E} {halt : Bool → ℕ → ℝ → H} {wrong : Bool → H →L[ℝ] H}
    {lost : ℕ → ℝ → ℝ} (h : NullData b B r halt wrong lost)
    (J C : ℕ → E →L[ℝ] E) (hj : ∀ n, ‖J n‖ ≤ 1) (hc : ∀ n, ‖C n‖ ≤ 1)
    (hs : ∀ n x y, ⟪x,J n y⟫ = -⟪J n x,y⟫)
    (h0 : v 0 = r 0) (hr : ∀ n, r (n+1) = C n (r n))
    (hv : ∀ n, v (n+1) = C n (rotate (J n) (v n) θ))
    {T : ℝ} (hT : ∀ n, ∑ i ∈ Finset.range n, ‖v i‖^2 ≤ T) :
    (π/4+1/2)/θ ≤ T := by
  have hθ := hb.trans_le ht.1
  have hn := null_norm hB h
  have hsk (n : ℕ) (z : E) : ⟪z,J n z⟫ = 0 := by
    have hh := hs n z z
    rw [real_inner_comm z (J n z)] at hh
    linarith
  have hu (n : ℕ) : ‖v n‖ ≤ 1 := by
    induction n with
    | zero => rw [h0, hn]
    | succ n ih =>
      rw [hv]
      apply ((C n).le_of_opNorm_le (hc n) _).trans
      rwa [one_mul, rotate_norm (hsk n) _ hθ.le]
  let f := fun n t => ⟪r n, rotate (J n) (v n) t⟫
  have hd (n : ℕ) (t : ℝ) :
      HasDerivAt (f n) (-⟪J n (r n),rotate (J n) (v n) t⟫) t := by
    simpa only [inner_zero_left, add_zero, hs] using!
      (hasDerivAt_const t (r n)).inner ℝ (rotate_deriv (J n) (v n) t)
  refine pointwise (f := f) (W := fun n => ‖v n‖^2) hθ ?_ hT
  constructor
  · simp [f, h0, hn]
  · intro n
    have hcn : ‖C n (r n)‖ = 1 := by rw [← hr, hn]
    dsimp only [f]
    rw [rotate_zero, hv, hr, preserves (hc n) (hn n) hcn]
  · exact fun n t _ => (hd n t).continuousAt.continuousWithinAt
  · intro n t htime
    have hJ : ‖J n (r n)‖ ≤ 1 := by
      simpa only [hn, mul_one] using (J n).le_of_opNorm_le (hj n) (r n)
    refine ⟨_, hd n t, ?_⟩
    have hproj := projection (hn n) hJ (hsk n _) (rotate (J n) (v n) t)
    rw [rotate_norm (hsk n) _ htime.1.le] at hproj
    exact hproj
  · intro n
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hu n) 2

end Paper5.Interval

namespace Paper5.Cost
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The cost bound for the prepared start and explicit independent backup.
The charged cost itself can be used, with no hypothesis about its limit
or summability and no separate handover hypothesis. -/
theorem charged_cost {m : ℕ} (hm : 1 ≤ m) {G J B : E →L[ℝ] E}
    (h : Modes G J) (hB : Diss B)
    {u v : E} (hu : B u = 0) (hn : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    {w : ℝ → E} (hw : Curve (field ((2:ℝ) • J) B) 0 w) (hw0 : w 0 = u)
    (hW : IntegrableOn (fun x => ‖w x‖^2) (Ioi 0))
    {F : ℝ → ℕ → ℝ} (hF : ∀ θ ∈ Ioo (0:ℝ) (π/4), Attempts θ (F θ))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0,
      √(sin θ ^ 2) * (1 + 2 * ∑' n, reach G J B (prep u v θ) m θ (F θ) n) <
      2 * (1 + 1/(m:ℝ)) * (∫ x in Ioi 0, ‖w x‖^2) + ε := by
  let z := fun θ => prep u v θ
  let q := fun θ => reach G J B (z θ) m θ (F θ)
  let H := fun θ => handed G J B θ (z θ)
  let T := fun θ => 1 + 2 * ∑' n, q θ n
  have hs (θ : ℝ) (ht : θ ∈ Ioo (0:ℝ) (π/4)) : Slots G J B (z θ) m θ (q θ) (F θ) (H θ) :=
    schedule h hB ht.1 (prep_bounds hn hv ho ht.1.le).1.le (hF θ ht) m
  have hz : ∀ᶠ θ : ℝ in 𝓝[>] 0, ‖z θ‖ ≤ 1 ∧ ‖z θ - u‖ ≤ θ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < π/4)] with θ ht
    have hp := prep_bounds hn hv ho ht.1.le
    exact ⟨hp.1.le, hp.2⟩
  have hT (θ : ℝ) (ht : θ ∈ Ioo (0:ℝ) (π/4)) : 0 ≤ T θ ∧ T θ ≤ 1 + 2 * ∑' n, q θ n := by
    have hnq (n : ℕ) : 0 ≤ q θ n := by
      have s := hs θ ht
      rw [s.factor]
      exact mul_nonneg (add_nonneg (sq_nonneg _) (s.transfer.nonneg _)) (s.backup.nonneg _)
    exact ⟨add_nonneg zero_le_one (mul_nonneg (by norm_num) (tsum_nonneg hnq)), le_rfl⟩
  filter_upwards [upper_cost hm h hB hw hw0 hu hn.le hW hz hs hT he,
    Ioo_mem_nhdsGT (by positivity : (0:ℝ) < π/4)] with θ ht hθ
  rw [sqrt_sq (sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith only [pi_pos] : π/4 < π))).le]
  exact ht

end Paper5.Cost

#print axioms Paper5.attempt_mean
#print axioms Paper5.backup_tail
#print axioms Paper5.propagator
#print axioms Paper5.regular
#print axioms Paper5.Modes.contract
#print axioms Paper5.Modes.near
#print axioms Paper5.Modes.linearize
#print axioms Paper5.drift_grid
#print axioms Paper5.splitting
#print axioms Paper5.run_step
#print axioms Paper5.global_error
#print axioms Paper5.convergence
#print axioms Paper5.prep_bounds
#print axioms Paper5.projection
#print axioms Paper5.Energy.energy_inequality
#print axioms Paper5.Energy.call
#print axioms Paper5.pointwise
#print axioms Paper5.Cost.slot_cost
#print axioms Paper5.Cost.cost_identity
#print axioms Paper5.Cost.counts
#print axioms Paper5.Cost.envelope_integrable
#print axioms Paper5.Cost.dominated
#print axioms Paper5.Cost.handover_le
#print axioms Paper5.Cost.finite_slots
#print axioms Paper5.Cost.upper_limit
#print axioms Paper5.Cost.upper_cost
#print axioms Paper5.Cost.infimum
#print axioms Paper5.Cost.decimal_bound
#print axioms Paper5.regular_speed
#print axioms Paper5.Stationary.modes
#print axioms Paper5.Stationary.rotation
#print axioms Paper5.Stationary.stationary
#print axioms Paper5.Cost.slot_bounds
#print axioms Paper5.Attempts.backup
#print axioms Paper5.attempt_slots
#print axioms Paper5.transfer_bound
#print axioms Paper5.Cost.schedule
#print axioms Paper5.Interval.null_norm
#print axioms Paper5.Interval.interval_lower
#print axioms Paper5.Cost.charged_cost
