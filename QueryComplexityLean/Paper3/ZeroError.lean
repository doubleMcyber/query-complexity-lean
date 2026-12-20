import Mathlib

/-! Paper 3, zero-error continuum problem and finite rounds. -/
open Set Filter MeasureTheory
open scoped Topology NNReal Interval ENat
noncomputable section
namespace Paper3

/-- Real-valued Lipschitz estimate, useful also for the two coordinate functions. -/
def Lip (I : Set ℝ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ L * |x - y|

variable {I : Set ℝ} {f g : ℝ → ℝ} {a b L M s : ℝ}

lemma Lip.toLib (h : Lip I f L) (hL : 0 ≤ L) :
    LipschitzOnWith ⟨L, hL⟩ f I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  exact h x hx y hy

lemma Lip.ac (h : Lip I f L) (hL : 0 ≤ L) (hi : uIcc a b ⊆ I) :
    AbsolutelyContinuousOnInterval f a b :=
  ((h.toLib hL).mono hi).absolutelyContinuousOnInterval

lemma Lip.diff (h : Lip (Icc a b) f L) (hL : 0 ≤ L) (hab : a ≤ b) :
    ∀ᵐ t : ℝ, t ∈ Icc a b → DifferentiableAt ℝ f t := by
  have ha := h.ac (a := a) (b := b) hL (by rw [uIcc_of_le hab])
  simpa only [uIcc_of_le hab] using ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc

lemma ac_bound (h : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t : ℝ, t ∈ uIcc a b → |deriv f t| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  rw [← h.integral_deriv_eq_sub, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hd] with t ht ht'
  rw [Real.norm_eq_abs]
  exact ht (uIoc_subset_uIcc ht')

lemma shiftedLip (h : Lip I f L) (hf : ∀ t ∈ I, 0 ≤ f t) {e : ℝ} (he : 0 < e) :
    Lip I (fun t => √(f t + e)) (L / √e) := by
  intro x hx y hy
  have h1 := hf x hx
  have h2 := hf y hy
  have hp := Real.sqrt_pos.2 he
  have hm : √e ≤ √(f x + e) + √(f y + e) :=
    (Real.sqrt_le_sqrt (show e ≤ f x + e by linarith)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  dsimp
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  calc
    _ ≤ |√(f x + e) - √(f y + e)| * (√(f x + e) + √(f y + e)) :=
      mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ = |f x - f y| := by
      rw [← abs_of_nonneg (hp.le.trans hm), ← abs_mul,
        show ∀ x y : ℝ, (x-y)*(x+y) = x^2-y^2 from fun x y => by ring,
        Real.sq_sqrt (by linarith : 0 ≤ f x + e), Real.sq_sqrt (by linarith : 0 ≤ f y + e)]
      ring_nf
    _ ≤ _ := h x hx y hy

/-- Lemma sqrtlip, on any interval, including unbounded or open intervals. -/
theorem sqrtlip (hI : OrdConnected I) (h : Lip I f L) (hL : 0 ≤ L)
    (hf : ∀ t ∈ I, 0 ≤ f t) (hM : 0 ≤ M)
    (hd : ∀ᵐ t : ℝ, t ∈ I → |deriv f t| ≤ M * √(f t)) :
    Lip I (fun t => √(f t)) (M / 2) := by
  intro x hx y hy
  have hi := hI.uIcc_subset hy hx
  have ha := h.ac hL hi
  have bound (e : ℝ) (he : 0 < e) :
      |√(f x + e) - √(f y + e)| ≤ M / 2 * |x - y| := by
    apply ac_bound ((shiftedLip h hf he).ac (by positivity) hi)
    filter_upwards [hd, ha.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht dt hi'
    have ht0 := hf t (hi hi')
    have hp : 0 < f t + e := by linarith
    rw [(((dt hi').hasDerivAt.add_const e).sqrt hp.ne').deriv, abs_div,
      abs_of_pos (show 0 < 2 * √(f t + e) by positivity), div_le_iff₀ (by positivity)]
    calc
      _ ≤ M * √(f t) := ht (hi hi')
      _ ≤ M * √(f t + e) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) hM
      _ = _ := by ring
  have lim (z : ℝ) : Tendsto (fun e : ℝ => √(f z + e)) (𝓝[>] 0) (𝓝 (√(f z))) := by
    have hi0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := f z)).add hi0).sqrt
  exact le_of_tendsto ((lim x).sub (lim y)).abs (eventually_mem_nhdsWithin.mono bound)

def U (s : ℝ) (p q : ℝ → ℝ) (t : ℝ) := √(p t) + √(q t) / s
def V (s : ℝ) (p q : ℝ → ℝ) (t : ℝ) := √(p t) - √(q t) / s

/-- The two independent velocity bounds of lem:velocity.
    The third mass and its velocity are determined by conservation. -/
structure Path (s : ℝ) (p q r : ℝ → ℝ) (a b : ℝ) : Prop where
  pos : 0 < s
  time : a ≤ b
  simplex : ∀ t ∈ Icc a b, 0 ≤ p t ∧ 0 ≤ q t ∧ 0 ≤ r t ∧ p t + q t + r t = 1
  lip : ∃ L : ℝ, 0 ≤ L ∧ Lip (Icc a b) p L ∧ Lip (Icc a b) q L
  vel : ∀ᵐ t : ℝ, t ∈ Icc a b →
    |deriv p t| ≤ 4 * √(p t * r t) ∧ |deriv q t| ≤ 4 * s * √(q t * r t)

lemma component {r : ℝ → ℝ} (hab : a ≤ b) (h : Lip (Icc a b) f L)
    (hL : 0 ≤ L) (hf : ∀ t ∈ Icc a b, 0 ≤ f t ∧ r t ≤ 1) (hM : 0 ≤ M)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc a b → |deriv f t| ≤ M * √(f t * r t)) :
    Lip (Icc a b) (fun t => √(f t)) (M / 2) ∧
    ∀ᵐ t : ℝ, t ∈ Icc a b → DifferentiableAt ℝ (fun z => √(f z)) t ∧
      |deriv (fun z => √(f z)) t| ≤ M / 2 * √(r t) := by
  have hd' : ∀ᵐ t : ℝ, t ∈ Icc a b → |deriv f t| ≤ M * √(f t) * √(r t) := by
    filter_upwards [hd] with t ht hi
    simpa only [Real.sqrt_mul (hf t hi).1, mul_assoc] using ht hi
  have hs := sqrtlip ordConnected_Icc h hL (fun t ht => (hf t ht).1) hM (by
    filter_upwards [hd'] with t ht hi
    exact (ht hi).trans (mul_le_of_le_one_right (by positivity)
      (by simpa using Real.sqrt_le_sqrt (hf t hi).2)))
  refine ⟨hs, ?_⟩
  filter_upwards [hs.diff (by positivity) hab, h.diff hL hab, hd'] with t ds df ht hi
  refine ⟨ds hi, ?_⟩
  rcases (hf t hi).1.eq_or_lt with hz | hp
  · have hm : IsLocalMin (fun z => √(f z)) t := by
      exact Eventually.of_forall fun z => by
        dsimp
        rw [← hz, Real.sqrt_zero]
        exact Real.sqrt_nonneg _
    rw [hm.hasDerivAt_eq_zero (ds hi).hasDerivAt, abs_zero]
    positivity
  · rw [((df hi).hasDerivAt.sqrt hp.ne').deriv, abs_div,
      abs_of_pos (show 0 < 2 * √(f t) by positivity), div_le_iff₀ (by positivity)]
    exact (ht hi).trans_eq (by ring)

lemma diamond {x y c : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c) :
    |x + y| + |x - y| ≤ 2 * c := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  obtain ⟨h3, h4⟩ := abs_le.mp hy
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [add_max, max_add, max_le_iff]
  constructor <;>
    constructor <;> linarith

/-- Lemma ampl, with explicit Lipschitz constants. -/
theorem ampl {p q r : ℝ → ℝ} (h : Path s p q r a b) :
    Lip (Icc a b) (U s p q) 4 ∧ Lip (Icc a b) (V s p q) 4 ∧
    ∀ᵐ t : ℝ, t ∈ Icc a b → DifferentiableAt ℝ (U s p q) t ∧
      DifferentiableAt ℝ (V s p q) t ∧
      |deriv (U s p q) t| + |deriv (V s p q) t| ≤ 4 * √(r t) := by
  obtain ⟨L, hL, hp, hq⟩ := h.lip
  have hs := h.pos
  have hr (t) (ht : t ∈ Icc a b) : r t ≤ 1 := by
    obtain ⟨h1, h2, _, h3⟩ := h.simplex t ht
    linarith
  obtain ⟨lp, dp⟩ := component (r := r) (M := 4) h.time hp hL
    (fun t ht => ⟨(h.simplex t ht).1, hr t ht⟩) (by norm_num)
    (h.vel.mono fun t ht hi => (ht hi).1)
  obtain ⟨lq, dq⟩ := component (r := r) (M := 4*s) h.time hq hL
    (fun t ht => ⟨(h.simplex t ht).2.1, hr t ht⟩) (by positivity)
    (h.vel.mono fun t ht hi => (ht hi).2)
  have both (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) :
      |U s p q x - U s p q y| + |V s p q x - V s p q y| ≤ 4 * |x-y| := by
    have h1 := lp x hx y hy
    have h2 := lq x hx y hy
    dsimp at h1 h2
    unfold U V
    rw [add_sub_add_comm, sub_sub_sub_comm, ← sub_div]
    apply (diamond (c := 2 * |x-y|) (by linarith) ?_).trans_eq (by ring)
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith
  refine ⟨fun x hx y hy => (le_add_of_nonneg_right (abs_nonneg _)).trans (both x hx y hy),
    fun x hx y hy => (le_add_of_nonneg_left (abs_nonneg _)).trans (both x hx y hy), ?_⟩
  filter_upwards [dp,dq] with t dt et hi
  obtain ⟨d0,h0⟩ := dt hi
  obtain ⟨d1,h1⟩ := et hi
  have db := d1.hasDerivAt.div_const s
  have du := d0.hasDerivAt.add db
  have dv := d0.hasDerivAt.sub db
  refine ⟨du.differentiableAt, dv.differentiableAt, ?_⟩
  change HasDerivAt (U s p q) _ t at du
  change HasDerivAt (V s p q) _ t at dv
  rw [du.deriv, dv.deriv]
  apply (diamond (c := 2 * √(r t)) (by linarith) ?_).trans_eq (by ring)
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  linarith

/-! A primitive in the second variable.  Symmetry supplies the horizontal primitive.
At Q = 1 only continuity of A is used. -/
variable {k u v x y c t : ℝ}

def Q (k x y : ℝ) := (k * (x^2 + y^2) - 2*(k-2)*x*y) / 4
def W (q : ℝ) := 1 / (4 * √(1-q))
def w (k x y : ℝ) := W (Q k x y)
def R (k x : ℝ) := k - (k-1)*x^2
def Z (k x y : ℝ) := (k*y - (k-2)*x) / (2 * √(R k x))
def A (k x y : ℝ) := Real.arcsin (Z k x y) / (2 * √k)
def B (k x y : ℝ) := w k x y * ((k-1)*x*y - (k-2)) / R k x
def wx (k x y : ℝ) := (k*x - (k-2)*y) / (16 * (√(1-Q k x y))^3)

lemma qsym (k x y : ℝ) : Q k x y = Q k y x := by unfold Q; ring
lemma wsym (k x y : ℝ) : w k x y = w k y x := by unfold w; rw [qsym]
@[simp] lemma qdiag (k x : ℝ) : Q k x x = x^2 := by unfold Q; ring
lemma qscale (k x y t : ℝ) : Q k (t*x) (t*y) = t^2 * Q k x y := by unfold Q; ring
lemma qnonneg (hk : 2 ≤ k) (x y : ℝ) : 0 ≤ Q k x y := by
  unfold Q
  nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (sq_nonneg (x-y)), sq_nonneg (x+y)]

lemma qmono (hk : 2 ≤ k) (hv : 0 ≤ v) (h1 : v ≤ x) (h2 : x ≤ u) :
    Q k x v ≤ Q k u v := by
  have hh : 0 ≤ k*(u+x-2*v) + 4*v := by
    have : 0 ≤ u+x-2*v := by linarith
    have : 0 ≤ k := by linarith
    positivity
  unfold Q
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hh]

lemma qconvex (hk : 2 ≤ k) (x y u v : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Q k ((1-t)*x + t*u) ((1-t)*y + t*v) ≤ (1-t)*Q k x y + t*Q k u v := by
  have hn := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (qnonneg hk (u-x) (v-y))
  unfold Q at *
  linarith only [hn]

lemma wpos (h : Q k x y < 1) : 0 < w k x y := by
  unfold w W
  have := sub_pos.mpr h
  positivity

lemma wle (h : Q k x y ≤ t) (ht : t < 1) : w k x y ≤ W t := by
  unfold w W
  have := sub_pos.mpr ht
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))

lemma completeSq (k x y : ℝ) :
    4*R k x - (k*y - (k-2)*x)^2 = 4*k*(1-Q k x y) := by unfold Q R; ring

lemma rpos (hk : 2 ≤ k) (h : Q k x y < 1) : 0 < R k x := by
  nlinarith [completeSq k x y, sq_nonneg (k*y - (k-2)*x),
    mul_pos (show 0 < k by linarith) (sub_pos.mpr h)]

lemma zIdentity (hr : 0 < R k x) (y : ℝ) :
    1 - (Z k x y)^2 = k * (1-Q k x y) / R k x := by
  unfold Z
  rw [div_pow, mul_pow, Real.sq_sqrt hr.le]
  field_simp
  unfold Q R
  ring

lemma dAsin {z : ℝ} (hz : 0 < 1 - z^2) :
    HasDerivAt Real.arcsin (1 / √(1-z^2)) z :=
  Real.hasDerivAt_arcsin (by intro h; rw [h] at hz; norm_num at hz)
    (by intro h; rw [h] at hz; norm_num at hz)

set_option maxHeartbeats 800000 in
lemma dA {dx dy : ℝ} (hk : 2 ≤ k) (hf : HasDerivAt f dx t) (hg : HasDerivAt g dy t)
    (h : Q k (f t) (g t) < 1) :
    HasDerivAt (fun z => A k (f z) (g z))
      (B k (f t) (g t)*dx + w k (f t) (g t)*dy) t := by
  have hk0 : 0 < k := by linarith
  have hr := rpos hk h
  have hq := sub_pos.mpr h
  have dR : HasDerivAt (fun z => R k (f z)) (-(k-1)*(2*f t*dx)) t := by
    convert (((hf.pow 2).const_mul (k-1)).const_sub k) using 1
    <;> simp [R]
    ring
  have dZ := ((hg.const_mul k).sub (hf.const_mul (k-2))).div
    ((dR.sqrt hr.ne').const_mul 2) (by dsimp; positivity)
  have hz : 0 < 1 - Z k (f t) (g t)^2 := by rw [zIdentity hr]; positivity
  have da := ((dAsin hz).comp t dZ).div_const (2 * √k)
  change HasDerivAt (fun z => A k (f z) (g z)) _ t at da
  convert da using 1
  rw [zIdentity hr, Real.sqrt_div (by positivity), Real.sqrt_mul hk0.le]
  unfold B w W
  have h1 := Real.sqrt_pos.mpr hr
  have h2 := Real.sqrt_pos.mpr hk0
  have h3 := Real.sqrt_pos.mpr hq
  field_simp
  simp only [Pi.sub_apply, Real.sq_sqrt hr.le, Real.sq_sqrt hk0.le]
  unfold R
  ring

lemma dAy (hk : 2 ≤ k) (h : Q k x y < 1) :
    HasDerivAt (A k x) (w k x y) y := by
  simpa using dA hk (hasDerivAt_const y x) (hasDerivAt_id' y) h

lemma dAx (hk : 2 ≤ k) (h : Q k x y < 1) :
    HasDerivAt (fun z => A k z y) (B k x y) x := by
  simpa using dA hk (hasDerivAt_id' x) (hasDerivAt_const x y) h

lemma contA (hr : 0 < R k x) : ContinuousAt (fun p : ℝ × ℝ => A k p.1 p.2) (x,y) := by
  unfold A Z
  apply ContinuousAt.div_const
  apply Real.continuous_arcsin.continuousAt.comp
  apply ContinuousAt.div
  · fun_prop
  · unfold R; fun_prop
  · dsimp; positivity

lemma vertical (hk : 2 ≤ k) (hy : 0 ≤ y) (hr : 0 < R k x)
    (h0 : Q k x 0 ≤ 1) (h1 : Q k x y ≤ 1) :
    IntervalIntegrable (w k x) volume 0 y ∧
    (∫ z in (0:ℝ)..y, w k x z) = A k x y - A k x 0 := by
  have hc : ContinuousOn (A k x) (Icc 0 y) := by
    intro z _
    exact ((contA (y := z) hr).comp (f := fun u : ℝ => (x,u)) (by fun_prop)).continuousWithinAt
  have hd : ∀ z ∈ Ioo 0 y, HasDerivAt (A k x) (w k x z) z := by
    intro z hz
    apply dAy hk
    have hp := mul_pos (show 0 < k by linarith) (mul_pos hz.1 (sub_pos.mpr hz.2))
    have hz' : 0 < y := hz.1.trans hz.2
    apply lt_of_mul_lt_mul_left _ hz'.le
    have ha := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hz.2.le)
    have hb := mul_le_mul_of_nonneg_left h1 hz.1.le
    unfold Q at *
    linarith only [ha,hb, mul_pos hz' hp]
  have hi : IntervalIntegrable (w k x) volume 0 y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun z _ => by unfold w W; positivity)
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hc hd hi⟩

lemma dWy (h : Q k x y < 1) :
    HasDerivAt (w k x) (wx k y x) y := by
  have hq := sub_pos.mpr h
  have dq : HasDerivAt (Q k x) ((k*y - (k-2)*x)/2) y := by
    convert (((((hasDerivAt_id' y).pow 2).const_add (x^2)).const_mul k).sub
      ((hasDerivAt_id' y).const_mul (2*(k-2)*x))).div_const 4 using 1
    <;> first | rfl | (simp; ring)
  have dd := (((dq.const_sub 1).sqrt hq.ne').const_mul 4).inv (by dsimp; positivity)
  unfold w W wx
  rw [qsym k y x]
  simp only [one_div]
  convert dd using 1
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma dBy (hk : 2 ≤ k) (h : Q k x y < 1) :
    HasDerivAt (B k x) (wx k x y) y := by
  have hr := rpos hk h
  have hq := sub_pos.mpr h
  have db := ((dWy h).mul (((hasDerivAt_id' y).const_mul ((k-1)*x)).sub_const (k-2))).div_const
    (R k x)
  convert db using 1 <;> try rfl
  unfold wx w W
  rw [qsym k y x]
  field_simp
  rw [Real.sq_sqrt hq.le]
  unfold R Q
  ring

lemma intGrad (hk : 2 ≤ k) (hv : 0 ≤ v) (hx : v ≤ x) (hu : x ≤ u)
    (h : Q k u v < 1) :
    B k v u - B k v x = (∫ z in x..u, wx k v z) ∧
    |w k v x + (∫ z in x..u, wx k v z)| ≤ w k u v := by
  have hh (z) (hz : z ∈ Icc x u) : Q k v z < 1 := by
    rw [qsym]; exact (qmono hk hv (hx.trans hz.1) hz.2).trans_lt h
  have hi : IntervalIntegrable (wx k v) volume x u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    intro z hz
    have hp := sub_pos.mpr (hh z hz)
    apply ContinuousAt.continuousWithinAt
    unfold wx; unfold Q at *
    fun_prop (disch := positivity)
  have hj : IntervalIntegrable (fun z => wx k z v) volume x u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    intro z hz
    have hp := sub_pos.mpr (hh z hz)
    rw [qsym] at hp
    apply ContinuousAt.continuousWithinAt
    unfold wx; unfold Q at *
    fun_prop (disch := positivity)
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := B k v)
    (fun z hz => dBy hk (hh z (by rwa [uIcc_of_le hu] at hz))) hi
  have hw := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w k v)
    (fun z hz => dWy (hh z (by rwa [uIcc_of_le hu] at hz))) hj
  refine ⟨hb.symm, ?_⟩
  have hm : |∫ z in x..u, wx k v z| ≤ w k v u - w k v x := by
    rw [← hw]
    apply (intervalIntegral.abs_integral_le_integral_abs hu).trans
    apply intervalIntegral.integral_mono_on hu hi.abs hj
    intro z hz
    have hzv := hx.trans hz.1
    unfold wx
    rw [qsym k z v, abs_div, abs_of_nonneg (by positivity : 0 ≤ 16 * (√(1-Q k v z))^3)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply abs_le.mpr
    constructor <;> nlinarith
  rw [wsym k u v]
  exact (abs_add_le _ _).trans (by rw [abs_of_pos (wpos (hh x ⟨le_rfl,hu⟩))]; linarith)

/-! Fixed switch cost, with the horizontal primitive separated. -/
def E (k c v : ℝ) :=
  if v < c then A k c v - A k v c
  else (Real.arcsin v - Real.arcsin c)/2 + A k c c - A k v v

def G (k c u v : ℝ) := A k v u + E k c v - A k c 0
def Ev (k c v : ℝ) := w k v (max c v) - B k v (max c v)
def Gv (k c u v : ℝ) := B k v u + Ev k c v

lemma eLeft (hv : v ≤ c) : E k c v = A k c v - A k v c := by
  rcases hv.eq_or_lt with rfl|h
  · simp [E]
  · simp [E,h]

lemma eRight (hv : c ≤ v) :
    E k c v = (Real.arcsin v - Real.arcsin c)/2 + A k c c - A k v v := by
  simp [E,not_lt.mpr hv]

lemma dE (hk : 2 ≤ k) (h : Q k v (max c v) < 1) :
    HasDerivAt (E k c) (Ev k c v) v := by
  have left (hl : v ≤ c) : HasDerivWithinAt (E k c) (Ev k c v) (Iic c) v := by
    unfold Ev
    rw [max_eq_left hl] at h ⊢
    rw [wsym]
    have h' : Q k c v < 1 := by rwa [qsym]
    exact ((dAy hk h').sub (dAx hk h)).hasDerivWithinAt.congr
      (fun _ hz => eLeft hz) (eLeft hl)
  have right (hr : c ≤ v) : HasDerivWithinAt (E k c) (Ev k c v) (Ici c) v := by
    rw [max_eq_right hr] at h
    have dh := dA hk (hasDerivAt_id' v) (hasDerivAt_id' v) h
    rw [qdiag] at h
    have dd := ((((dAsin (sub_pos.mpr h)).sub_const (Real.arcsin c)).div_const 2).add_const
      (A k c c)).sub dh
    have he : Ev k c v = 1 / √(1-v^2) / 2 - (B k v v*1 + w k v v*1) := by
      unfold Ev w W
      rw [max_eq_right hr, qdiag]
      ring
    rw [he]
    exact dd.hasDerivWithinAt.congr (fun _ hz => eRight hz) (eRight hr)
  rcases lt_trichotomy v c with hl|he|hr
  · exact (left hl.le).hasDerivAt (Iic_mem_nhds hl)
  · apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := c)]
    exact (left he.le).union (right he.ge)
  · exact (right hr.le).hasDerivAt (Ici_mem_nhds hr)

lemma smoothE (hk : 2 ≤ k) (h : Q k v (max c v) < 1) :
    ContDiffAt ℝ 1 (E k c) v := by
  let S : Set ℝ := {z | Q k z (max c z) < 1}
  have ho : IsOpen S := isOpen_lt (by unfold Q; fun_prop) continuous_const
  have hs : ContDiffOn ℝ 1 (E k c) S := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨fun z hz => (dE hk hz).differentiableAt.differentiableWithinAt,
      fun hh => by simp at hh, ?_⟩
    rw [contDiffOn_zero]
    have hc : ContinuousOn (Ev k c) S := by
      intro z hz
      change Q k z (max c z) < 1 at hz
      have hr := rpos hk hz
      have hq := sub_pos.mpr hz
      apply ContinuousAt.continuousWithinAt
      unfold Ev B w W; unfold R Q at *
      fun_prop (disch := positivity)
    exact hc.congr fun z hz => (dE hk hz).deriv
  exact hs.contDiffAt (ho.mem_nhds h)

lemma smoothA (hk : 2 ≤ k) (h : Q k x y < 1) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => A k p.1 p.2) (x,y) := by
  have hr := rpos hk h
  have h0 : 0 < k := by linarith
  have hq := sub_pos.mpr h
  have hz : 0 < 1 - Z k x y ^ 2 := by rw [zIdentity hr]; positivity
  have da : ContDiffAt ℝ 1 Real.arcsin (Z k x y) :=
    Real.contDiffAt_arcsin (by intro hh; rw [hh] at hz; norm_num at hz)
      (by intro hh; rw [hh] at hz; norm_num at hz)
  have dz : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Z k p.1 p.2) (x,y) := by
    unfold Z; unfold R at *
    fun_prop (disch := first | positivity | exact hr.ne')
  exact (da.comp (x,y) dz).div_const _

structure Inside (k u v : ℝ) : Prop where
  nonneg : 0 ≤ v
  ord : v ≤ u
  strict : Q k u v < 1

def Feasible (k u c : ℝ) := 0 ≤ c ∧ c ≤ u ∧ Q k c 0 ≤ 1

lemma Below (hk : 2 ≤ k) (h : Inside k u v) (hc : c ≤ u) :
    Q k v (max c v) < 1 := by
  rw [qsym]
  exact (qmono hk h.nonneg (le_max_right _ _) (max_le hc h.ord)).trans_lt h.strict

lemma dG {du dv : ℝ} (hk : 2 ≤ k) (hf : HasDerivAt f du t) (hg : HasDerivAt g dv t)
    (h : Inside k (f t) (g t)) (hc : c ≤ f t) :
    HasDerivAt (fun z => G k c (f z) (g z))
      (w k (f t) (g t)*du + Gv k c (f t) (g t)*dv) t := by
  have ha := dA hk hg hf (show Q k (g t) (f t) < 1 by rw [qsym]; exact h.strict)
  have he := (dE hk (Below hk h hc)).comp t hg
  convert (ha.add he).sub_const (A k c 0) using 1 <;> try rfl
  unfold Gv
  rw [wsym k (g t) (f t)]
  ring

/-- Gradient box, including the seam and a C¹ extension at each feasible point. -/
theorem box (hk : 2 ≤ k) (h : Inside k u v) (hc : c ≤ u) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ => G k c z.1 z.2) (u,v) ∧
    HasDerivAt (fun z => G k c z v) (w k u v) u ∧
    HasDerivAt (G k c u) (Gv k c u v) v ∧
    Gv k c u v = w k (max c v) v + (∫ z in max c v..u, wx k v z) ∧
    |Gv k c u v| ≤ w k u v := by
  have hv : Q k v u < 1 := by rw [qsym]; exact h.strict
  have ha := (smoothA hk hv).comp (u,v)
    (f := fun z : ℝ × ℝ => (z.2,z.1)) (by fun_prop)
  have he := (smoothE hk (Below hk h hc)).comp (u,v)
    (f := fun z : ℝ × ℝ => z.2) (by fun_prop)
  refine ⟨(ha.add he).sub contDiffAt_const, ?_, ?_, ?_⟩
  · simpa using dG hk (hasDerivAt_id' u) (hasDerivAt_const u v) h hc
  · simpa using dG hk (hasDerivAt_const v u) (hasDerivAt_id' v) h hc
  · obtain ⟨h1,h2⟩ := intGrad hk h.nonneg (le_max_right c v) (max_le hc h.ord) h.strict
    unfold Gv Ev
    rw [wsym k (max c v) v]
    have heq : B k v u + (w k v (max c v) - B k v (max c v)) =
        w k v (max c v) + (∫ z in max c v..u, wx k v z) := by linarith
    exact ⟨heq, by rw [heq]; exact h2⟩

lemma qcmin (hk : 2 ≤ k) (h : Inside k u v) (hc : Feasible k u c) :
    Q k c (min c v) < 1 := by
  rcases le_total c v with hcv|hvc
  · rw [min_eq_left hcv,qdiag]
    have h1 := (qmono hk h.nonneg le_rfl h.ord).trans_lt h.strict
    rw [qdiag] at h1
    exact lt_of_le_of_lt (pow_le_pow_left₀ hc.1 hcv 2) h1
  · rw [min_eq_right hvc]
    exact (qmono hk h.nonneg hvc hc.2.1).trans_lt h.strict

lemma Gformula (hk : 2 ≤ k) (h : Inside k u v) (hc : Feasible k u c) :
    G k c u v = (∫ z in max c v..u, w k z v) +
      (Real.arcsin v - Real.arcsin (min c v))/2 + (∫ z in (0:ℝ)..min c v, w k c z) := by
  have hq := qcmin hk h hc
  have hv := (vertical hk (le_min hc.1 h.nonneg) (rpos hk hq) hc.2.2 hq.le).2
  have hm := max_le hc.2.1 h.ord
  have hd (z) (hz : z ∈ uIcc (max c v) u) : HasDerivAt (A k v) (w k z v) z := by
    rw [uIcc_of_le hm] at hz
    rw [wsym]
    apply dAy hk
    rw [qsym]
    exact (qmono hk h.nonneg ((le_max_right c v).trans hz.1) hz.2).trans_lt h.strict
  have hi : IntervalIntegrable (fun z => w k z v) volume (max c v) u := by
    apply ContinuousOn.intervalIntegrable
    intro z hz
    rw [uIcc_of_le hm] at hz
    have hq' := sub_pos.mpr ((qmono hk h.nonneg ((le_max_right c v).trans hz.1)
      hz.2).trans_lt h.strict)
    apply ContinuousAt.continuousWithinAt
    unfold w W; unfold Q at *
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hv]
  unfold G
  rcases le_total c v with h'|h'
  · rw [max_eq_right h',min_eq_left h',eRight h']; ring
  · rw [max_eq_left h',min_eq_right h',eLeft h']; ring

lemma Gpos (hk : 2 ≤ k) (h : Inside k u v) (hc : Feasible k u c) :
    0 ≤ G k c u v := by
  rw [Gformula hk h hc]
  exact add_nonneg (add_nonneg
    (intervalIntegral.integral_nonneg (max_le hc.2.1 h.ord) (fun z _ => by unfold w W; positivity))
    (div_nonneg (sub_nonneg.mpr (Real.arcsin_le_arcsin (min_le_right _ _))) (by norm_num)))
    (intervalIntegral.integral_nonneg (le_min hc.1 h.nonneg) (fun z _ => by unfold w W; positivity))

def V1 (k u v : ℝ) := sInf {d : ℝ | ∃ c, Feasible k u c ∧ G k c u v = d}

lemma vle (hk : 2 ≤ k) (h : Inside k u v) (hc : Feasible k u c) :
    V1 k u v ≤ G k c u v := by
  unfold V1
  refine csInf_le ?_ ⟨c,hc,rfl⟩
  exact ⟨0, by rintro _ ⟨z,hz,rfl⟩; exact Gpos hk h hz⟩

lemma vmin (hk : 2 ≤ k) (h : Inside k u v) :
    ∃ c, Feasible k u c ∧ V1 k u v = G k c u v := by
  let S := {c | Feasible k u c}
  have hs : IsCompact S := by
    have he : S = Icc 0 u ∩ {z | Q k z 0 ≤ 1} := by
      ext; simp [S,Feasible,and_assoc]
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_le (by unfold Q; fun_prop) continuous_const)
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl,h.nonneg.trans h.ord,by simp⟩
  have hc : ContinuousOn (fun z => G k z u v) S := by
    have he : (fun z => G k z u v) = fun z => A k v u +
        ((Real.arcsin v - Real.arcsin (min z v))/2 + A k z (min z v) - A k v (max z v)) -
        A k z 0 := by
      ext z
      unfold G
      rcases le_total z v with hz|hz
      · rw [eRight hz, min_eq_left hz, max_eq_right hz]
      · rw [eLeft hz, min_eq_right hz, max_eq_left hz]; ring
    rw [he]
    intro z hz
    have hr := rpos hk (qcmin hk h hz)
    have hv := rpos hk (Below hk h (c := z) hz.2.1)
    have h1 := (contA (y := min z v) hr).comp (x := z)
      (f := fun d => (d,min d v)) (by fun_prop)
    have h2 := (contA (y := max z v) hv).comp (x := z)
      (f := fun d => (v,max d v)) (by fun_prop)
    have h3 := (contA (y := 0) hr).comp (x := z)
      (f := fun d => (d,0)) (by fun_prop)
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.add ((((continuousAt_const.sub
      (Real.continuous_arcsin.continuousAt.comp (continuousAt_id.min continuousAt_const))).div_const
        2).add h1).sub h2)).sub h3
  obtain ⟨c,hc',hm⟩ := hs.exists_isMinOn ⟨0,h0⟩ hc
  refine ⟨c,hc',le_antisymm (vle hk h hc') (le_csInf ⟨_, c,hc',rfl⟩ ?_)⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hm hz

lemma lineD (x u t : ℝ) :
    HasDerivAt (fun z => (1-z)*x + z*u) (u-x) t := by
  convert (((hasDerivAt_id' t).const_sub 1).mul_const x).add
    ((hasDerivAt_id' t).mul_const u) using 1
  ring

lemma Gbound (hk : 2 ≤ k) (h : Inside k u v) (h' : Inside k x y)
    (hc : c ≤ u) (hc' : c ≤ x) (hq : Q k u v ≤ M) (hq' : Q k x y ≤ M) (hM : M < 1) :
    |G k c u v - G k c x y| ≤ W M * (|u-x| + |v-y|) := by
  let F := fun z : ℝ => (1-z)*x + z*u
  let H := fun z : ℝ => (1-z)*y + z*v
  let D := fun z : ℝ => w k (F z) (H z)*(u-x) + Gv k c (F z) (H z)*(v-y)
  have ht (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      Inside k (F z) (H z) ∧ c ≤ F z ∧ Q k (F z) (H z) ≤ M := by
    have hl := sub_nonneg.mpr hz.2
    have hp := hz.1
    have hh : Q k (F z) (H z) ≤ M := (qconvex hk x y u v hz).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hq hp, mul_le_mul_of_nonneg_left hq' hl])
    refine ⟨⟨add_nonneg (mul_nonneg hl h'.nonneg) (mul_nonneg hp h.nonneg),
      add_le_add (mul_le_mul_of_nonneg_left h'.ord hl) (mul_le_mul_of_nonneg_left h.ord hp),
      hh.trans_lt hM⟩, ?_, hh⟩
    unfold F
    nlinarith [mul_le_mul_of_nonneg_left hc hp,mul_le_mul_of_nonneg_left hc' hl]
  have hd (z) (hz : z ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => G k c (F t) (H t)) (D z) (Icc 0 1) z :=
    (dG hk (lineD x u z) (lineD y v z) (ht z hz).1 (ht z hz).2.1).hasDerivWithinAt
  have hb (z) (hz : z ∈ Ico (0 : ℝ) 1) : ‖D z‖ ≤ W M * (|u-x| + |v-y|) := by
    obtain ⟨hi,hc0,hq0⟩ := ht z (Ico_subset_Icc_self hz)
    have hg := (box hk hi hc0).2.2.2.2
    have hw := wle hq0 hM
    unfold D
    rw [Real.norm_eq_abs,mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (wpos hi.strict)]
    exact add_le_add (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hg.trans hw) (abs_nonneg _))
  simpa [F,H,Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb

/-- Compare against a minimizing switch at (x,y). If it exceeds u, clip it
to u and compare the common part of the two vertical segments. -/
lemma vcompare (hk : 2 ≤ k) (h : Inside k u v) (h' : Inside k x y)
    (hq : Q k u v ≤ M) (hq' : Q k x y ≤ M) (hM : M < 1) :
    V1 k u v - V1 k x y ≤ W M * (|u-x| + |v-y|) := by
  obtain ⟨c,hc,he⟩ := vmin hk h'
  rw [he]
  rcases le_total c u with hcu|huc
  · have ha := vle hk h (c := c) ⟨hc.1,hcu,hc.2.2⟩
    exact (sub_le_sub ha (le_refl (G k c x y))).trans ((le_abs_self _).trans
      (Gbound hk h h' hcu hc.2.1 hq hq' hM))
  have hu := h.nonneg.trans h.ord
  have hu0 := (qmono hk le_rfl hu huc).trans hc.2.2
  have hf : Feasible k u u := ⟨hu,le_rfl,hu0⟩
  let m := min v y
  have hm := le_min h.nonneg h'.nonneg
  have hm1 : m ≤ u := (min_le_left _ _).trans h.ord
  have hm2 : m ≤ y := min_le_right _ _
  have hqm : Q k u m ≤ M := by
    unfold m
    rcases le_total v y with hh|hh
    · rwa [min_eq_left hh]
    rw [min_eq_right hh]
    exact (qmono hk h'.nonneg (hh.trans h.ord) (huc.trans hc.2.1)).trans hq'
  have hi : Inside k u m := ⟨hm,hm1,hqm.trans_lt hM⟩
  have hg : G k u u m ≤ G k c x y := by
    rw [Gformula hk hi hf, Gformula hk h' hc, max_eq_left hm1, min_eq_right hm1]
    simp only [intervalIntegral.integral_same,sub_self,zero_div,zero_add]
    have hl := qcmin hk hi hf
    rw [min_eq_right hm1] at hl
    have hr := qcmin hk h' hc
    have h0 := le_min hc.1 h'.nonneg
    have il := (vertical hk hm (rpos hk hl) hu0 hl.le).1
    have ir := (vertical hk h0 (rpos hk hr) hc.2.2 hr.le).1
    have hmc := hm1.trans huc
    have hmy : m ≤ min c y := le_min hmc hm2
    have ic : IntervalIntegrable (w k c) volume 0 m :=
      ir.mono_set (by rw [uIcc_of_le hm,uIcc_of_le h0]; exact Icc_subset_Icc_right hmy)
    have hmle : (∫ z in (0:ℝ)..m, w k u z) ≤ ∫ z in (0:ℝ)..m, w k c z := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hm il ic
      intro z hz
      have hcz : Q k c z < 1 := by
        have hp := mul_pos (show 0 < k by linarith) (mul_pos hz.1 (sub_pos.mpr (hz.2.trans_le hmy)))
        have hy0 := hz.1.trans (hz.2.trans_le hmy)
        apply lt_of_mul_lt_mul_left _ hy0.le
        have ha := mul_le_mul_of_nonneg_left hc.2.2 (sub_nonneg.mpr (hz.2.le.trans hmy))
        have hb := mul_le_mul_of_nonneg_left hr.le hz.1.le
        unfold Q at ha hb ⊢
        linarith only [ha,hb,mul_pos hy0 hp]
      exact wle (qmono hk hz.1.le (hz.2.le.trans hm1) huc) hcz
    have hle : (∫ z in (0:ℝ)..m, w k c z) ≤ ∫ z in (0:ℝ)..min c y, w k c z :=
      intervalIntegral.integral_mono_interval le_rfl hm hmy
        (Eventually.of_forall fun z => by change 0 ≤ w k c z; unfold w W; positivity) ir
    exact (hmle.trans hle).trans (le_add_of_nonneg_left
      (add_nonneg (intervalIntegral.integral_nonneg (max_le hc.2.1 h'.ord)
        (fun z _ => by unfold w W; positivity))
        (div_nonneg (sub_nonneg.mpr (Real.arcsin_le_arcsin (min_le_right _ _))) (by norm_num))))
  have hb := Gbound hk h hi le_rfl le_rfl hq hqm hM
  have hmabs : |v-m| ≤ |v-y| := by
    unfold m
    rcases le_total v y with hh|hh
    · rw [min_eq_left hh,sub_self,abs_zero]; exact abs_nonneg _
    · rw [min_eq_right hh]
  calc
    _ ≤ G k u u v - G k u u m := sub_le_sub (vle hk h hf) hg
    _ ≤ _ := (le_abs_self _).trans (hb.trans
      (mul_le_mul_of_nonneg_left (add_le_add (by simp [abs_nonneg]) hmabs)
        (by unfold W; positivity)))

lemma pairBound (hk : 2 ≤ k) (h : Inside k u v) (h' : Inside k x y)
    (hq : Q k u v ≤ M) (hq' : Q k x y ≤ M) (hM : M < 1) :
    |V1 k u v - V1 k x y| ≤ W M * (|u-x| + |v-y|) := by
  apply abs_sub_le_iff.mpr
  exact ⟨vcompare hk h h' hq hq' hM, by
    rw [abs_sub_comm u x, abs_sub_comm v y]
    exact vcompare hk h' h hq' hq hM⟩

theorem Vlip (hk : 2 ≤ k) :
    (∀ u v, Inside k u v → 0 ≤ V1 k u v) ∧
    (∀ u, Inside k u 0 → V1 k u 0 = 0) ∧
    ∀ ρ : ℝ, ρ^2 < 1 → ∀ u v x y, Inside k u v → Inside k x y →
      Q k u v ≤ ρ^2 → Q k x y ≤ ρ^2 →
      |V1 k u v - V1 k x y| ≤ W (ρ^2) * (|u-x| + |v-y|) := by
  have hp (u v) (h : Inside k u v) : 0 ≤ V1 k u v := by
    obtain ⟨c,hc,he⟩ := vmin hk h
    rw [he]; exact Gpos hk h hc
  refine ⟨hp,?_,fun _ hr _ _ _ _ h h' h1 h2 => pairBound hk h h' h1 h2 hr⟩
  intro u h
  apply le_antisymm _ (hp _ _ h)
  apply (vle hk h (c := u) ⟨h.ord,le_rfl,h.strict.le⟩).trans
  unfold G
  rw [eLeft h.ord]
  linarith

/-- A bound on both sides of the incremental quotient. -/
lemma quotient (hk : 2 ≤ k) (h : Inside k u v) (h' : Inside k x y)
    (ht : 0 < t) :
    |(V1 k x y - V1 k u v) / t| ≤
    W (max (Q k x y) (Q k u v)) * (|(x-u)/t| + |(y-v)/t|) := by
  rw [abs_div,abs_div,abs_div,abs_of_pos ht,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (pairBound hk h' h (le_max_left _ _) (le_max_right _ _) (max_lt h'.strict h.strict)) ht.le

set_option maxHeartbeats 650000 in
lemma diniAux {ι : Type} {l : Filter ι} [l.NeBot] {X Y T : ι → ℝ}
    (hk : 2 ≤ k) (h : Inside k u v)
    (hp : ∀ᶠ i in l, 0 < T i ∧ Inside k (X i) (Y i))
    (hx : Tendsto X l (𝓝 u)) (hy : Tendsto Y l (𝓝 v))
    (hd : Tendsto (fun i => (X i-u)/T i) l (𝓝 x))
    (he : Tendsto (fun i => (Y i-v)/T i) l (𝓝 y)) :
    -w k u v * (|x|+|y|) ≤ liminf (fun i => (V1 k (X i) (Y i)-V1 k u v)/T i) l := by
  have hc : ContinuousAt W (Q k u v) := by
    have := sub_pos.mpr h.strict
    unfold W
    fun_prop (disch := positivity)
  have hq : Tendsto (fun i => Q k (X i) (Y i)) l (𝓝 (Q k u v)) := by
    have ck : Tendsto (fun _ : ι => k) l (𝓝 k) := tendsto_const_nhds
    have ck' : Tendsto (fun _ : ι => 2*(k-2)) l (𝓝 (2*(k-2))) := tendsto_const_nhds
    exact ((ck.mul ((hx.pow 2).add (hy.pow 2))).sub ((ck'.mul hx).mul hy)).div_const 4
  have hm : Tendsto (fun i => max (Q k (X i) (Y i)) (Q k u v)) l (𝓝 (Q k u v)) := by
    simpa using hq.max (tendsto_const_nhds (x := Q k u v))
  let bound := fun i => W (max (Q k (X i) (Y i)) (Q k u v)) *
    (|(X i-u)/T i| + |(Y i-v)/T i|)
  let inc := fun i => (V1 k (X i) (Y i)-V1 k u v)/T i
  have hb : Tendsto bound l (𝓝 (w k u v * (|x|+|y|))) :=
    (hc.tendsto.comp hm).mul (hd.abs.add he.abs)
  have hi : ∀ᶠ i in l, -bound i ≤ inc i ∧ inc i ≤ bound i :=
    hp.mono fun _ hi => abs_le.mp (quotient hk h hi.2 hi.1)
  have hb' := hb.isBoundedUnder_le.mono_le (v := inc) (hi.mono fun _ h' => h'.2)
  rw [neg_mul, ← hb.neg.liminf_eq]
  exact liminf_le_liminf (hi.mono fun _ h' => h'.1) hb.neg.isBoundedUnder_ge hb'.isCobounded_flip

/-- Lemma dini with variable directions, in coordinates. -/
theorem dini {T D F : ℕ → ℝ} (hk : 2 ≤ k) (h : Inside k u v)
    (hp : ∀ i, 0 < T i) (ht : Tendsto T atTop (𝓝 0))
    (hd : Tendsto D atTop (𝓝 x)) (he : Tendsto F atTop (𝓝 y))
    (hi : ∀ i, Inside k (u+T i*D i) (v+T i*F i)) :
    -w k u v * (|x|+|y|) ≤
      liminf (fun i => (V1 k (u+T i*D i) (v+T i*F i)-V1 k u v)/T i) atTop := by
  apply diniAux (X := fun i => u+T i*D i) (Y := fun i => v+T i*F i) (T := T) hk h
    (Eventually.of_forall fun i => ⟨hp i,hi i⟩)
  · simpa using (tendsto_const_nhds (x := u)).add (ht.mul hd)
  · simpa using (tendsto_const_nhds (x := v)).add (ht.mul he)
  · exact hd.congr (fun i => by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hp i).ne'])
  · exact he.congr (fun i => by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hp i).ne'])

/-! The zero-error objective, including the two possibly singular endpoints. -/
def tau (k c : ℝ) := Real.arccos c / 2 + ∫ z in (0:ℝ)..c, w k c z
def Tform (k c : ℝ) := Real.arccos c / 2 + A k c c - A k c 0
def Xstar (k : ℝ) := 1 - (k-2)^2/(k*(k-1))
def Cstar (k : ℝ) := √(Xstar k)
def Poly (k x : ℝ) := (k-1)^2*(1-x)*(4-k*x)

lemma qzero (k x : ℝ) : Q k x 0 = k*x^2/4 := by unfold Q; ring

lemma rdiag (hk : 2 ≤ k) (hc : Feasible k 1 c) : 0 < R k c := by
  have h2 := pow_le_pow_left₀ hc.1 hc.2.1 2
  unfold R
  nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (show 0 ≤ 1-c^2 by linarith)]

lemma tauEq (hk : 2 ≤ k) (hc : Feasible k 1 c) :
    tau k c = Tform k c := by
  have h1 : Q k c c ≤ 1 := by
    rw [qdiag]; nlinarith [hc.1,hc.2.1]
  unfold tau Tform
  rw [(vertical hk hc.1 (rdiag hk hc) hc.2.2 h1).2]
  ring

theorem closedform (hk : 2 ≤ k) (hc : Feasible k 1 c) :
    tau k c = Real.arccos c / 2 + 1 / (2*√k) *
      (Real.arcsin (c/√(R k c)) + Real.arcsin ((k-2)*c/(2*√(R k c)))) := by
  rw [tauEq hk hc]
  have he : Z k c c = c/√(R k c) := by unfold Z; ring
  have he' : Z k c 0 = -((k-2)*c/(2*√(R k c))) := by unfold Z; ring
  unfold Tform A
  rw [he,he',Real.arcsin_neg]
  ring

lemma rootData (hk : 2 ≤ k) :
    0 < Xstar k ∧ Xstar k ≤ 1 ∧ k*Xstar k ≤ 4 ∧ Poly k (Xstar k) = (k-2)^2 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hp : 4-k*Xstar k = k/(k-1) := by unfold Xstar; field_simp; ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold Xstar
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  · exact sub_le_self _ (by positivity)
  · have := div_pos hk0 hk1; linarith
  · unfold Poly
    rw [hp]; unfold Xstar; field_simp; ring

lemma polyAnti (hk : 2 ≤ k) (hlt : x < y) (hy : y ≤ 1) (hy' : k*y ≤ 4) :
    Poly k y < Poly k x := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  unfold Poly
  rw [mul_assoc,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hp : 0 < 1-x := by linarith
  have ha : 4-k*y < 4-k*x := by nlinarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : 1-y ≤ 1-x)
    (by linarith : 0 ≤ 4-k*y)) (mul_lt_mul_of_pos_left ha hp)

theorem uniqueRoot (hk : 2 ≤ k) :
    0 < Xstar k ∧ Xstar k ≤ 1 ∧ k*Xstar k ≤ 4 ∧
    ∀ z : ℝ, 0 < z → z ≤ 1 → k*z ≤ 4 → (Poly k z = (k-2)^2 ↔ z = Xstar k) := by
  obtain ⟨h1,h2,h3,h4⟩ := rootData hk
  refine ⟨h1,h2,h3,fun z _ hz hz' => ⟨?_,fun he => he.symm ▸ h4⟩⟩
  intro he
  rcases lt_trichotomy z (Xstar k) with hl|he'|hr
  · linarith [polyAnti hk hl h2 h3]
  · exact he'
  · linarith [polyAnti hk hr hz hz']

lemma starData (hk : 2 ≤ k) :
    Feasible k 1 (Cstar k) ∧ (Cstar k)^2 = Xstar k := by
  obtain ⟨h1,h2,h3,_⟩ := rootData hk
  have he : (Cstar k)^2 = Xstar k := Real.sq_sqrt h1.le
  refine ⟨⟨Real.sqrt_nonneg _, by nlinarith, ?_⟩,he⟩
  rw [qzero,he]; linarith

def Tprime (k c : ℝ) :=
  ((k-2) - (k-1)*√(1-c^2)*√(4-k*c^2)) / (2*R k c*√(4-k*c^2))

lemma dT (hk : 2 ≤ k) (hc : 0 ≤ c) (h1 : c < 1) (h4 : k*c^2 < 4) :
    HasDerivAt (Tform k) (Tprime k c) c := by
  have hq : Q k c c < 1 := by rw [qdiag]; nlinarith
  have hq' : Q k c 0 < 1 := by rw [qzero]; linarith
  have hr := rpos hk hq
  have hd := Real.hasDerivAt_arccos (x := c) (by linarith) h1.ne
  have da := dA hk (hasDerivAt_id' c) (hasDerivAt_id' c) hq
  have db := dAx hk hq'
  have hs : 0 < 1-c^2 := by nlinarith
  have hp : 0 < 4-k*c^2 := by linarith
  have he : √(1-Q k c 0) = √(4-k*c^2)/2 := by
    rw [qzero,show 1-k*c^2/4 = (4-k*c^2)/4 by ring,Real.sqrt_div hp.le]
    norm_num
  convert ((hd.div_const 2).add da).sub db using 1 <;> try rfl
  unfold Tprime B w W
  rw [qdiag,he]
  field_simp
  unfold R
  linear_combination -4*(k-1)*√(4-k*c^2) * Real.sq_sqrt hs.le

lemma slopeT (hk : 2 ≤ k) (ha : 0 ≤ a) (hb : Feasible k 1 b) (hab : a < b) :
    ∃ z ∈ Ioo a b, Tprime k z = (tau k b - tau k a) / (b-a) ∧
      z^2 < 1 ∧ k*z^2 < 4 := by
  have hk0 : 0 < k := by linarith
  have hb' := hb.2.2
  rw [qzero] at hb'
  have hf (z) (hz : z ∈ Icc a b) : Feasible k 1 z := by
    refine ⟨ha.trans hz.1,hz.2.trans hb.2.1,?_⟩
    rw [qzero]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hz.1) hz.2 2) hk0.le]
  have hc : ContinuousOn (Tform k) (Icc a b) := by
    intro z hz
    have hr := rdiag hk (hf z hz)
    have hh := (contA (y := z) hr).comp (x := z) (f := fun d => (d,d)) (by fun_prop)
    have h0 := (contA (y := 0) hr).comp (x := z) (f := fun d => (d,0)) (by fun_prop)
    exact (((Real.continuous_arccos.continuousAt.div_const 2).add hh).sub h0).continuousWithinAt
  have hi (z) (hz : z ∈ Ioo a b) : z^2 < 1 ∧ k*z^2 < 4 := by
    have hl := ha.trans_lt hz.1
    have hz2 := hz.2
    have hz1 := hz.2.trans_le hb.2.1
    constructor
    · nlinarith
    · linarith [mul_lt_mul_of_pos_left (show z^2 < b^2 by nlinarith) hk0]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (Tform k) (Tprime k) hab hc
    (fun z hz => dT hk (ha.trans hz.1.le) (hz.2.trans_le hb.2.1) (hi z hz).2)
  rw [tauEq hk hb, tauEq hk (hf a ⟨le_rfl,hab.le⟩)]
  exact ⟨z,hz,he,hi z hz⟩

theorem uniqueMin (hk : 2 ≤ k) :
    Feasible k 1 (Cstar k) ∧ (Cstar k)^2 = Xstar k ∧
    ∀ c, Feasible k 1 c → c ≠ Cstar k → tau k (Cstar k) < tau k c := by
  obtain ⟨hf,he⟩ := starData hk
  obtain ⟨_,hx,hx',hp⟩ := rootData hk
  refine ⟨hf,he,?_⟩
  intro c hc hn
  have sign (z : ℝ) (h1 : z^2 < 1) (h4 : k*z^2 < 4) :
      (z^2 < Xstar k → Tprime k z < 0) ∧ (Xstar k < z^2 → 0 < Tprime k z) := by
    have hq := sub_pos.mpr h1
    have hq' := sub_pos.mpr h4
    have hr : 0 < R k z := rpos (y := z) hk (by rwa [qdiag])
    have hn' : 0 ≤ (k-1)*√(1-z^2)*√(4-k*z^2) := by
      have : 0 < k-1 := by linarith
      positivity
    have hs : ((k-1)*√(1-z^2)*√(4-k*z^2))^2 = Poly k (z^2) := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hq.le,Real.sq_sqrt hq'.le]; rfl
    unfold Tprime
    constructor
    · intro hl
      apply div_neg_of_neg_of_pos _ (by positivity)
      nlinarith only [hk,hn',hs,hp,polyAnti hk hl hx hx']
    · intro hl
      apply div_pos _ (by positivity)
      nlinarith only [hk,hn',hs,hp,polyAnti hk hl h1.le h4.le]
  rcases lt_or_gt_of_ne hn with hl|hr
  · obtain ⟨z,hz,hs,h1,h4⟩ := slopeT hk hc.1 hf hl
    have hneg := (sign z h1 h4).1 (by nlinarith [hz.1,hz.2,hc.1])
    rw [hs,div_lt_iff₀ (by linarith)] at hneg
    linarith
  · obtain ⟨z,hz,hs,h1,h4⟩ := slopeT hk hf.1 hc hr
    have hpos := (sign z h1 h4).2 (by nlinarith [hz.1,hf.1])
    rw [hs,lt_div_iff₀ (by linarith)] at hpos
    linarith

theorem twoBlocks : Cstar 2 = 1 ∧ tau 2 1 = Real.pi / (4*√2) := by
  constructor
  · norm_num [Cstar,Xstar]
  · rw [closedform (by norm_num : (2:ℝ) ≤ 2) (by norm_num [Feasible,Q])]
    norm_num [R,Real.arcsin_one, Real.arccos_one]
    ring

/-! Integrating the verification inequality along an arbitrary path. -/
lemma firstHit (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    ∃ d ∈ Icc a b, f d = 0 ∧ ∀ z ∈ Icc a d, 0 ≤ f z := by
  let S := Icc a b ∩ f ⁻¹' {0}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' hab hf (show 0 ∈ Icc (f b) (f a) from ⟨hb,ha⟩)
  obtain ⟨d,hmin⟩ := hs.exists_isLeast ⟨z,hz,hz0⟩
  refine ⟨d,hmin.1.1,hmin.1.2,?_⟩
  intro x hx
  by_contra! hneg
  have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right (hx.2.trans hmin.1.1.2)
  obtain ⟨w,hw,h0⟩ := intermediate_value_Icc' hx.1 (hf.mono sub)
    (show 0 ∈ Icc (f x) (f a) from ⟨hneg.le,ha⟩)
  have hw' := hmin.2 (show w ∈ S from ⟨sub hw,h0⟩)
  have he : w = x := le_antisymm hw.2 (hx.2.trans hw')
  exact hneg.ne (he ▸ h0)

lemma diffQuot {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d t) :
    Tendsto (fun z => (f (t+z)-f t)/z) (𝓝[>] 0) (𝓝 d) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using hf.tendsto_slope_zero_right

lemma valSpeed (hk : 2 ≤ k) (ht : t < b)
    (hi : ∀ z ∈ Icc t b, Inside k (f z) (g z))
    (df : DifferentiableAt ℝ f t) (dg : DifferentiableAt ℝ g t)
    (dv : DifferentiableAt ℝ (fun z => V1 k (f z) (g z)) t) :
    |deriv (fun z => V1 k (f z) (g z)) t| ≤
      w k (f t) (g t) * (|deriv f t| + |deriv g t|) := by
  have h := hi t ⟨le_rfl,ht.le⟩
  have hc : ContinuousAt (fun z => W (max (Q k (f (t+z)) (g (t+z))) (Q k (f t) (g t)))) 0 := by
    have cf : ContinuousAt (fun z => f (t+z)) 0 :=
      ContinuousAt.comp (f := fun z => t+z) (by simpa using df.continuousAt) (by fun_prop)
    have cg : ContinuousAt (fun z => g (t+z)) 0 :=
      ContinuousAt.comp (f := fun z => t+z) (by simpa using dg.continuousAt) (by fun_prop)
    have cw : ContinuousAt W (Q k (f t) (g t)) := by
      have := sub_pos.mpr h.strict
      unfold W; fun_prop (disch := positivity)
    apply ContinuousAt.comp (g := W)
    · simpa using cw
    · have cq : ContinuousAt (fun z : ℝ × ℝ => Q k z.1 z.2) (f (t+0),g (t+0)) := by
        unfold Q
        fun_prop
      exact (cq.comp (x := (0:ℝ)) (f := fun z => (f (t+z),g (t+z)))
        (cf.prodMk cg)).max continuousAt_const
  have hw : Tendsto (fun z => W (max (Q k (f (t+z)) (g (t+z))) (Q k (f t) (g t))))
      (𝓝[>] 0) (𝓝 (w k (f t) (g t))) := by
    simpa [w] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply le_of_tendsto_of_tendsto (diffQuot dv.hasDerivAt).abs
    (hw.mul ((diffQuot df.hasDerivAt).abs.add (diffQuot dg.hasDerivAt).abs))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (sub_pos.mpr ht))] with z hz hz'
  change 0 < z at hz
  change z < b-t at hz'
  exact quotient hk h (hi (t+z) ⟨by linarith,by linarith⟩) hz

lemma valTravel (hk : 2 ≤ k) (hab : a ≤ b) (hM : M < 1)
    (hL : 0 ≤ L) (hf : Lip (Icc a b) f L) (hg : Lip (Icc a b) g L)
    (hi : ∀ z ∈ Icc a b, Inside k (f z) (g z) ∧ Q k (f z) (g z) ≤ M)
    (hs : ∀ᵐ z : ℝ, z ∈ Icc a b →
      |deriv f z| + |deriv g z| ≤ 4 * √(1 - Q k (f z) (g z))) :
    |V1 k (f b) (g b) - V1 k (f a) (g a)| ≤ b-a := by
  let φ := fun z => V1 k (f z) (g z)
  have hw : 0 ≤ W M := by unfold W; positivity
  have hl : Lip (Icc a b) φ (W M*(L+L)) := by
    intro z hz w hw'
    apply (pairBound hk (hi z hz).1 (hi w hw').1 (hi z hz).2 (hi w hw').2 hM).trans
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hf z hz w hw') (hg z hz w hw')) hw
  have hd : ∀ᵐ z : ℝ, z ∈ uIcc a b → |deriv φ z| ≤ 1 := by
    rw [uIcc_of_le hab]
    have hne : ∀ᵐ z : ℝ, z ≠ b := by simp [ae_iff,measure_singleton]
    filter_upwards [hl.diff (by positivity) hab, hf.diff hL hab, hg.diff hL hab, hs,hne]
      with z dφ df dg hh hn hz
    have hm := (hi z hz).1
    have hq := sub_pos.mpr hm.strict
    apply (valSpeed hk (lt_of_le_of_ne hz.2 hn)
      (fun w hw => (hi w ⟨hz.1.trans hw.1, hw.2⟩).1) (df hz) (dg hz) (dφ hz)).trans
    apply (mul_le_mul_of_nonneg_left (hh hz) (wpos hm.strict).le).trans
    unfold w W
    rw [one_div,inv_mul_cancel₀ (by positivity)]
  simpa only [one_mul,abs_of_nonneg (sub_nonneg.mpr hab)] using
    ac_bound (hl.ac (by positivity) (by rw [uIcc_of_le hab])) hd

lemma qmass (hs : 0 < s) (hk : k = 1+s^2) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p+q+r = 1) : Q k (√p + √q/s) (√p - √q/s) = 1-r := by
  rw [hk,show 1-r = p+q by linarith]
  unfold Q
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp,Real.sq_sqrt hq]

lemma startCost (hk : 2 ≤ k) (hr : 0 ≤ x) (hx : x < 1) :
    tau k (Cstar k) ≤ V1 k x x + Real.arccos x / 2 := by
  have hi : Inside k x x := ⟨hr,le_rfl,by rw [qdiag]; nlinarith⟩
  obtain ⟨c,hc,hv⟩ := vmin hk hi
  have hc' : Feasible k 1 c := ⟨hc.1,hc.2.1.trans hx.le,hc.2.2⟩
  have hmin : tau k (Cstar k) ≤ tau k c := by
    rcases eq_or_ne c (Cstar k) with he|hne
    · rw [he]
    · exact ((uniqueMin hk).2.2 c hc' hne).le
  apply hmin.trans
  rw [tauEq hk hc',hv]
  unfold Tform G
  rw [eRight hc.2.1,Real.arccos_eq_pi_div_two_sub_arcsin,Real.arccos_eq_pi_div_two_sub_arcsin]
  exact le_of_eq (by ring)

lemma shrink {p q r : ℝ → ℝ} {d ρ : ℝ} (hk : 2 ≤ k) (he : k = 1+s^2)
    (h : Path s p q r 0 b) (hd : d ∈ Icc 0 b) (h0 : U s p q 0 = 1)
    (h1 : V s p q 0 = 1) (hend : V s p q d = 0) (hv : ∀ z ∈ Icc 0 d, 0 ≤ V s p q z)
    (hr : 0 < ρ) (hr1 : ρ < 1) : V1 k ρ ρ ≤ d := by
  obtain ⟨lu,lv,da⟩ := ampl h
  have hs := h.pos
  let F := fun z => ρ * U s p q z
  let H := fun z => ρ * V s p q z
  have hm : ρ^2 < 1 := by nlinarith
  have sub : Icc 0 d ⊆ Icc 0 b := Icc_subset_Icc_right hd.2
  have scale {f : ℝ → ℝ} (hl : Lip (Icc 0 b) f 4) :
      Lip (Icc 0 d) (fun z => ρ*f z) (ρ*4) := by
    intro x hx y hy
    dsimp
    rw [← mul_sub,abs_mul,abs_of_pos hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x (sub hx) y (sub hy)) hr.le
  have hq (z) (hz : z ∈ Icc 0 d) : Q k (F z) (H z) = ρ^2*(1-r z) := by
    obtain ⟨hp,hq,_,he'⟩ := h.simplex z (sub hz)
    exact (qscale _ _ _ _).trans (congrArg (ρ^2 * ·) (qmass hs he hp hq he'))
  have hi (z) (hz : z ∈ Icc 0 d) :
      Inside k (F z) (H z) ∧ Q k (F z) (H z) ≤ ρ^2 := by
    have hrz := (h.simplex z (sub hz)).2.2.1
    have hl : Q k (F z) (H z) ≤ ρ^2 := by
      rw [hq z hz]
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    refine ⟨⟨mul_nonneg hr.le (hv z hz),mul_le_mul_of_nonneg_left ?_ hr.le,hl.trans_lt hm⟩,hl⟩
    unfold U V
    linarith [div_nonneg (Real.sqrt_nonneg (q z)) hs.le]
  have vel : ∀ᵐ z : ℝ, z ∈ Icc 0 d →
      |deriv F z| + |deriv H z| ≤ 4 * √(1-Q k (F z) (H z)) := by
    filter_upwards [da] with z dz hz
    obtain ⟨df,dg,hb⟩ := dz (sub hz)
    have d1 : HasDerivAt F _ z := df.hasDerivAt.const_mul ρ
    have d2 : HasDerivAt H _ z := dg.hasDerivAt.const_mul ρ
    rw [d1.deriv,d2.deriv,abs_mul,abs_mul,abs_of_pos hr,← mul_add,hq z hz]
    apply (mul_le_mul_of_nonneg_left hb hr.le).trans
    rw [mul_left_comm,← Real.sqrt_sq hr.le,← Real.sqrt_mul (sq_nonneg ρ),Real.sq_sqrt (sq_nonneg ρ)]
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by norm_num)
    nlinarith
  have ht := valTravel (f := F) (g := H) hk hd.1 hm (by positivity) (scale lu) (scale lv) hi vel
  have hdi := (hi d ⟨hd.1,le_rfl⟩).1
  have he0 : H d = 0 := by simp [H,hend]
  rw [he0] at hdi ht
  rw [(Vlip hk).2.1 _ hdi] at ht
  simpa [F,H,h0,h1] using (neg_le_abs (0 - V1 k (F 0) (H 0))).trans ht

/-- Continuum lower bound with the actual minimizing switch. -/
theorem continuumlb {p q r : ℝ → ℝ} (hk : 2 ≤ k) (he : k = 1+s^2)
    (h : Path s p q r 0 b) (hp : p 0 = 1) (hq : q 0 = 0)
    (hout : (k-1)*p b ≤ q b) :
    tau k (Cstar k) ≤ b := by
  have h0 : U s p q 0 = 1 := by simp [U,hp,hq]
  have h1 : V s p q 0 = 1 := by simp [V,hp,hq]
  have hs := h.pos
  have hb : V s p q b ≤ 0 := by
    unfold V
    rw [sub_nonpos,le_div_iff₀ hs,mul_comm]
    have ht := Real.sqrt_le_sqrt hout
    rwa [he,add_sub_cancel_left,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le] at ht
  have hc := ((ampl h).2.1.toLib (by norm_num)).continuousOn
  obtain ⟨d,hd,hend,hv⟩ := firstHit h.time hc (by rw [h1]; norm_num) hb
  have hl : Tendsto (fun z : ℝ => b + Real.arccos z/2) (𝓝[<] 1) (𝓝 b) := by
    have ht : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [Real.arccos_one] using (tendsto_const_nhds (x := b)).add
      ((Real.continuous_arccos.continuousAt.tendsto.comp ht).div_const 2)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with ρ hρ' hρ
  exact (startCost hk (le_of_lt hρ) hρ').trans
    (add_le_add ((shrink hk he h hd h0 h1 hend hv hρ hρ').trans hd.2) le_rfl)

/-! The finite reduced program in the paper's level basis. -/
open Matrix
abbrev Mass := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def reflect (r : Mass) : Mat3 := Matrix.of fun i j =>
  ((Pi.single i 1 : Mass) + (-2*r i) • r : Mass) j

lemma reflect_entry (r : Mass) (i j : Fin 3) :
    reflect r i j = (if i = j then 1 else 0) - 2*r i*r j := by
  by_cases h : i = j
  · subst j; simp [reflect]; ring
  · simp [reflect, Pi.single_apply, h, Ne.symm h]

def X (H : Mat3) (r : Mass) := √(r ⬝ᵥ (H *ᵥ r))
def U0 (s : ℝ) (p : Mass) := √(p 0) + √(p 1)/s
def V0 (s : ℝ) (p : Mass) := √(p 0) - √(p 1)/s
def length1 (s : ℝ) (p q : Mass) := |U0 s q - U0 s p| + |V0 s q - V0 s p|

structure Round (s ε : ℝ) (r p q : Mass) (H : Mat3) : Prop where
  hs : 0 < s
  eps : 0 ≤ ε
  r0 : r 0 = ε
  r1 : r 1 = s * ε
  r2 : 0 < r 2
  psd : H.PosSemidef
  cap : ∀ i, H i i ≤ p i
  step : ∀ i, q i = p i + (reflect r * H * reflect r) i i - H i i

variable {r p q : Mass} {H : Mat3} {ε : ℝ}

lemma psdEval (h : H.PosSemidef) (f : Mass) : 0 ≤ f ⬝ᵥ (H *ᵥ f) := by
  simpa using h.dotProduct_mulVec_nonneg f

/-- Restrict the PSD quadratic form to a line through the ith coordinate vector.
At z = -2 rᵢ this gives the reflected diagonal entry. -/
lemma quadLine (H : Mat3) (r : Mass) (i : Fin 3) :
    ∃ B : ℝ, ∀ z : ℝ, let e : Mass := Pi.single i 1 + z • r
      e ⬝ᵥ (H *ᵥ e) = (r ⬝ᵥ (H *ᵥ r)) * (z*z) + B*z + H i i := by
  let ei : Mass := Pi.single i 1
  refine ⟨ei ⬝ᵥ (H *ᵥ r) + r ⬝ᵥ (H *ᵥ ei),?_⟩
  intro z
  have he : ei ⬝ᵥ (H *ᵥ ei) = H i i := by simp [ei]
  change (ei + z • r) ⬝ᵥ (H *ᵥ (ei + z • r)) = _
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,he]
  ring

lemma oneRow (h : Round s ε r p q H) (i : Fin 3) (hr : 0 ≤ r i) :
    0 ≤ q i ∧ |√(q i)-√(p i)| ≤ 2*r i*X H r ∧ 2*r i*X H r ≤ √(p i)+√(q i) := by
  obtain ⟨B,hB⟩ := quadLine H r i
  have h0 : 0 ≤ r ⬝ᵥ (H *ᵥ r) := psdEval h.psd r
  have hp : 0 ≤ p i := h.psd.diag_nonneg.trans (h.cap i)
  have hx : 0 ≤ X H r := Real.sqrt_nonneg _
  have hx2 : X H r ^ 2 = r ⬝ᵥ (H *ᵥ r) := Real.sq_sqrt h0
  have hdis : B^2 ≤ 4*(r ⬝ᵥ (H *ᵥ r))*p i := by
    have hpoly (z : ℝ) : 0 ≤ (r ⬝ᵥ (H *ᵥ r)) * (z*z) + B*z + p i := by
      apply le_trans (psdEval h.psd (Pi.single i 1 + z • r))
      rw [hB z]; exact add_le_add le_rfl (h.cap i)
    exact sub_nonpos.mp (discrim_le_zero hpoly)
  have hcross : |B| ≤ 2*X H r*√(p i) := by
    have he : 4*(r ⬝ᵥ (H *ᵥ r))*p i = (2*X H r*√(p i))^2 := by
      rw [mul_pow,mul_pow,hx2,Real.sq_sqrt hp]; ring
    have hh := Real.abs_le_sqrt hdis
    rw [he,Real.sqrt_sq (by positivity)] at hh
    exact hh
  have hs : (fun j => reflect r j i) = reflect r i := by
    ext j
    rw [reflect_entry,reflect_entry]
    by_cases he : i = j
    · subst j; rfl
    · simp [he,Ne.symm he]; ring
  have hstep := h.step i
  rw [Matrix.mul_apply',hs,Matrix.mul_apply_eq_vecMul,← Matrix.dotProduct_mulVec] at hstep
  have eq : reflect r i = Pi.single i 1 + (-2*r i) • r := rfl
  rw [eq,hB (-2*r i),← hx2] at hstep
  obtain ⟨hlo,hhi⟩ := abs_le.mp hcross
  have hl : (√(p i)-2*r i*X H r)^2 ≤ q i := by
    nlinarith only [hstep,Real.sq_sqrt hp,mul_le_mul_of_nonneg_left hhi hr]
  have hu : q i ≤ (√(p i)+2*r i*X H r)^2 := by
    nlinarith only [hstep,Real.sq_sqrt hp,mul_le_mul_of_nonneg_left hlo hr]
  obtain ⟨ha,hb⟩ := abs_le.mp (Real.abs_le_sqrt hl)
  have hc := (Real.sqrt_le_left (by positivity : 0 ≤ √(p i)+2*r i*X H r)).mpr hu
  exact ⟨(sq_nonneg _).trans hl,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

theorem discretebox (h : Round s ε r p q H) :
    |√(q 0)-√(p 0)| ≤ 2*ε*X H r ∧ |√(q 1)-√(p 1)| ≤ 2*s*ε*X H r ∧
    2*r 2*X H r ≤ √(p 2)+√(q 2) ∧
    length1 s p q ≤ 2*ε*(√(p 2)+√(q 2))/r 2 := by
  have hs := h.hs
  have he := h.eps
  have h2 := h.r2
  have h0 := (oneRow h 0 (by rw [h.r0]; exact he)).2.1
  have h1 := (oneRow h 1 (by rw [h.r1]; positivity)).2.1
  have h3 := (oneRow h 2 h2.le).2.2
  rw [h.r0] at h0
  rw [h.r1,← mul_assoc] at h1
  refine ⟨h0,h1,h3,?_⟩
  unfold length1 U0 V0
  rw [add_sub_add_comm,sub_sub_sub_comm,← sub_div]
  apply (diamond h0 ?_).trans
  · rw [le_div_iff₀ h2]
    linarith only [mul_le_mul_of_nonneg_left h3 he]
  · rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]; linarith

lemma sumMass (h : Round s ε r p q H) (hr : r ⬝ᵥ r = 1) :
    q 0 + q 1 + q 2 = p 0 + p 1 + p 2 := by
  have he : reflect r = (1 : Mat3) - 2 * vecMulVec r r := by
    rw [two_mul]
    ext i j
    rw [reflect_entry]
    simp only [Matrix.sub_apply,Matrix.one_apply, Matrix.add_apply,vecMulVec_apply]
    ring
  have hd : reflect r * reflect r = 1 := by
    have hp : vecMulVec r r * vecMulVec r r = vecMulVec r r := by
      rw [vecMulVec_mul_vecMulVec,hr,one_smul]
    rw [he,two_mul,sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,hp]
    abel
  have ht : (reflect r * H * reflect r).trace = H.trace := by
    rw [trace_mul_cycle,hd,one_mul]
  simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply] at ht
  rw [h.step 0,h.step 1,h.step 2]; linarith only [ht]

/-! Reciprocal square root of the affine interpolant of two squared amplitudes. -/
def gap (a b z : ℝ) := (1-z)*a^2 + z*b^2
def density (a b z : ℝ) := 1 / √(gap a b z)

lemma gapPos (ha : 0 ≤ a) (_hb : 0 ≤ b) (hs : 0 < a+b) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < gap a b t := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  unfold gap
  rcases ha.eq_or_lt with h|h
  · have : 0 < b := by linarith
    positivity
  · positivity

lemma inverseMean (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) :
    IntervalIntegrable (density a b) volume 0 1 ∧
    (∫ z in (0:ℝ)..1, density a b z) = 2/(a+b) := by
  rcases eq_or_ne a b with he|hne
  · subst b
    have hh : density a a = fun _ => 1/a := by
      funext z; unfold density gap
      rw [show (1-z)*a^2 + z*a^2 = a^2 by ring, Real.sqrt_sq ha]
    rw [hh,intervalIntegral.integral_const]
    refine ⟨intervalIntegrable_const,?_⟩
    have hp : 0 < a := by linarith
    simp only [sub_zero,one_smul]
    field_simp; ring
  have hdiff : b^2-a^2 ≠ 0 := by
    rw [show b^2-a^2 = (b-a)*(a+b) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne.symm) hs.ne'
  let F := fun z => 2*√(gap a b z)/(b^2-a^2)
  have hc : ContinuousOn F (Icc 0 1) := by unfold F gap; fun_prop
  have hd (z) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt F (density a b z) z := by
    have hg := gapPos ha hb hs hz
    have dg : HasDerivAt (gap a b) (b^2-a^2) z := by
      convert (((hasDerivAt_id' z).const_sub 1).mul_const (a^2)).add
        ((hasDerivAt_id' z).mul_const (b^2)) using 1 <;> first | rfl | ring
    convert ((dg.sqrt hg.ne').const_mul 2).div_const (b^2-a^2) using 1
    unfold density
    field_simp
  have hi : IntervalIntegrable (density a b) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun _ _ => by unfold density; positivity)
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  simp [F,gap,Real.sqrt_sq ha,Real.sqrt_sq hb]
  field_simp
  ring

def roundQ (k s ρ : ℝ) (p q : Mass) (z : ℝ) :=
  Q k (ρ*((1-z)*U0 s p + z*U0 s q)) (ρ*((1-z)*V0 s p + z*V0 s q))

lemma gapBound {ρ : ℝ} (hk : 2 ≤ k) (he : k = 1+s^2) (hr : r ⬝ᵥ r = 1)
    (h : Round s ε r p q H) (hp : p 0 + p 1 + p 2 = 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ρ^2 * gap (√(p 2)) (√(q 2)) t ≤ 1 - roundQ k s ρ p q t := by
  have pn (i) : 0 ≤ p i := h.psd.diag_nonneg.trans (h.cap i)
  have q0 := (oneRow h 0 (by rw [h.r0]; exact h.eps)).1
  have q1 := (oneRow h 1 (by rw [h.r1]; exact mul_nonneg h.hs.le h.eps)).1
  have q2 := (oneRow h 2 h.r2.le).1
  have h1 : Q k (U0 s p) (V0 s p) = 1-p 2 := qmass h.hs he (pn 0) (pn 1) hp
  have h2 : Q k (U0 s q) (V0 s q) = 1-q 2 :=
    qmass h.hs he q0 q1 ((sumMass h hr).trans hp)
  have hc := qconvex hk (U0 s p) (V0 s p) (U0 s q) (V0 s q) ht
  rw [h1,h2] at hc
  unfold roundQ gap
  rw [qscale,Real.sq_sqrt (pn 2), Real.sq_sqrt q2]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg ρ),show ρ^2 ≤ 1 by nlinarith]

theorem weightround {ρ : ℝ} (hk : 2 ≤ k) (he : k = 1+s^2) (hr : r ⬝ᵥ r = 1)
    (h : Round s ε r p q H) (hp : p 0 + p 1 + p 2 = 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hi : ∀ z ∈ Icc (0:ℝ) 1, roundQ k s ρ p q z < 1) :
    (∫ z in (0:ℝ)..1, W (roundQ k s ρ p q z) * ρ * length1 s p q) ≤ ε / r 2 := by
  have h2 := h.r2
  have he' := h.eps
  have hl := (discretebox h).2.2.2
  have hn : 0 ≤ length1 s p q := by unfold length1; positivity
  rcases (show 0 ≤ √(p 2)+√(q 2) by positivity).eq_or_lt with hs|hs
  · rw [← hs,mul_zero,zero_div] at hl
    rw [le_antisymm hl hn]
    simpa using div_nonneg he' h2.le
  let F := fun z => W (roundQ k s ρ p q z) * ρ * length1 s p q
  have hf : IntervalIntegrable F volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro z hz
    have hz' := sub_pos.mpr (hi z hz)
    apply ContinuousAt.continuousWithinAt
    unfold F W; unfold roundQ Q at *
    fun_prop (disch := positivity)
  obtain ⟨hd,heq⟩ := inverseMean (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs
  have hcomp (z) (hz : z ∈ Ioo (0:ℝ) 1) :
      F z ≤ density (√(p 2)) (√(q 2)) z * (length1 s p q/4) := by
    have hu := gapBound hk he hr h hp hρ hρ' (mem_Icc_of_Ioo hz)
    have hg := gapPos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs hz
    have hsqrt := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hρ.le] at hsqrt
    have hz' := sub_pos.mpr (hi z (mem_Icc_of_Ioo hz))
    unfold F W density
    calc
      _ ≤ 1 / (4*(ρ*√(gap (√(p 2)) (√(q 2)) z))) * ρ * length1 s p q := by
        apply mul_le_mul_of_nonneg_right _ hn
        apply mul_le_mul_of_nonneg_right _ hρ.le
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
      _ = _ := by field_simp
  apply (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf
    (hd.mul_const (length1 s p q/4)) hcomp).trans
  rw [intervalIntegral.integral_mul_const,heq]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ 2/(√(p 2)+√(q 2)))).trans
  exact le_of_eq (by field_simp; ring)

/-! Match the paper's interval and velocity-set notation explicitly. -/
theorem feasible_iff (hk : 2 ≤ k) :
    Feasible k u c ↔ c ∈ Icc 0 (min u (2/√k)) := by
  have h0 : 0 < k := by linarith
  have h1 := Real.sqrt_pos.mpr h0
  rw [Feasible,qzero,mem_Icc,le_min_iff,le_div_iff₀ h1]
  refine and_congr_right fun hc => and_congr_right fun _ => ?_
  have hh : (c*√k)^2 = k*c^2 := by rw [mul_pow,Real.sq_sqrt h0.le]; ring
  have hp := mul_nonneg hc h1.le
  constructor <;> intro he <;> nlinarith

/-- The explicit velocity set in lem:velocity, written coordinatewise. -/
def InVelocity (s p q r dp dq dr : ℝ) : Prop :=
  ∃ x y : ℝ, |x| ≤ √(p*r) ∧ |y| ≤ √(q*r) ∧
    dp = -4*x ∧ dq = -4*s*y ∧ dr = 4*x + 4*s*y

theorem Path.ofVelocity {p q r : ℝ → ℝ} (hs : 0 < s) (ht : a ≤ b)
    (hm : ∀ z ∈ Icc a b, 0 ≤ p z ∧ 0 ≤ q z ∧ 0 ≤ r z ∧ p z + q z + r z = 1)
    (hL : 0 ≤ L) (hp : Lip (Icc a b) p L) (hq : Lip (Icc a b) q L)
    (hv : ∀ᵐ z : ℝ, z ∈ Icc a b → InVelocity s (p z) (q z) (r z)
      (deriv p z) (deriv q z) (deriv r z)) :
    Path s p q r a b := by
  refine ⟨hs,ht,hm,⟨L,hL,hp,hq⟩,?_⟩
  filter_upwards [hv] with z hz hi
  obtain ⟨x,y,hx,hy,h1,h2,_⟩ := hz hi
  rw [h1,h2,abs_mul,abs_mul,abs_mul,abs_of_pos hs]
  norm_num
  exact ⟨by linarith, mul_le_mul_of_nonneg_left hy (by positivity)⟩

theorem continuumMinimum {p q r : ℝ → ℝ} (hk : 2 ≤ k)
    (h : Path (√(k-1)) p q r 0 b) (hp : p 0 = 1) (hq : q 0 = 0)
    (hout : (k-1)*p b ≤ q b) :
    ∃ c ∈ Icc (0:ℝ) (min 1 (2/√k)), tau k c ≤ b ∧
      ∀ z ∈ Icc (0:ℝ) (min 1 (2/√k)), tau k c ≤ tau k z := by
  have he : k = 1 + (√(k-1))^2 := by rw [Real.sq_sqrt (by linarith)]; ring
  refine ⟨Cstar k,(feasible_iff hk).mp (starData hk).1,continuumlb hk he h hp hq hout,?_⟩
  intro z hz
  rcases eq_or_ne z (Cstar k) with hz'|hz'
  · rw [hz']
  · exact ((uniqueMin hk).2.2 z ((feasible_iff hk).mpr hz) hz').le

theorem levelUnit (h : Round s ε r p q H) (he : k = 1+s^2)
    (hβ : k*ε^2 ≤ 1) (h2 : r 2 = √(1-k*ε^2)) : r ⬝ᵥ r = 1 := by
  simp only [dotProduct,Fin.sum_univ_three,h.r0,h.r1,h2,Real.mul_self_sqrt (sub_nonneg.mpr hβ)]
  rw [he]
  ring

end Paper3
#print axioms Paper3.sqrtlip
#print axioms Paper3.ampl
#print axioms Paper3.dWy
#print axioms Paper3.box
#print axioms Paper3.Gformula
#print axioms Paper3.vmin
#print axioms Paper3.Vlip
#print axioms Paper3.dini
#print axioms Paper3.closedform
#print axioms Paper3.uniqueRoot
#print axioms Paper3.uniqueMin
#print axioms Paper3.twoBlocks
#print axioms Paper3.continuumlb
#print axioms Paper3.reflect_entry
#print axioms Paper3.sumMass
#print axioms Paper3.discretebox
#print axioms Paper3.inverseMean
#print axioms Paper3.weightround
#print axioms Paper3.feasible_iff
#print axioms Paper3.Path.ofVelocity
#print axioms Paper3.continuumMinimum
#print axioms Paper3.levelUnit
