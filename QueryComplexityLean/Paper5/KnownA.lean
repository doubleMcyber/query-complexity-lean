import Mathlib

set_option maxRecDepth 3000

/-!
# Zero-error amplitude amplification

## Main statements in namespace Paper5.KnownA

* Lemma 2 (lem:call) appears in Controls.hidden_query and one_call.
* Theorem A appears in known_qubits.
* Corollary A appears in corollary_a, constant_qubits and Loop.cost_formula.
* Proposition 4 (prop:d2) appears in Two.proposition_two and Two.calls_limit.

Reg d is a finite complex register. Algorithms may use arbitrary separable
workspaces, countably many Kraus outcomes and unbounded stopping times.
All expected costs take values in the extended nonnegative reals.

## One call

A subsystem with coherent controls is described
by a unital star representation of the algebra of block diagonal matrices.
The index of a block can also include the reference label.  Multiplicity
spaces (including infinite dimensional ones) are left implicit.
-/
noncomputable section
open NormedSpace InnerProductSpace Real
open scoped InnerProductSpace ComplexConjugate
namespace Paper5.KnownA

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable {H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def rot (J : Op H) (t : ℝ) : Op H :=
  1 + sin t • J + (1 - cos t) • (J ^ 2)

structure Generator (J : Op H) : Prop where
  skew : star J = -J
  cubic : J ^ 3 = -J

def plane (s w : R) : Op R := rankOne ℂ w s - rankOne ℂ s w

omit [CompleteSpace R] in
lemma plane_s {s w : R} (hs : ‖s‖ = 1) (h : ⟪s, w⟫_ℂ = 0) : plane s w s = w := by
  simp [plane, inner_self_eq_norm_sq_to_K, hs, inner_eq_zero_symm.mp h]

omit [CompleteSpace R] in
lemma plane_w {s w : R} (hw : ‖w‖ = 1) (h : ⟪s, w⟫_ℂ = 0) : plane s w w = -s := by
  simp [plane, inner_self_eq_norm_sq_to_K, hw, h]

lemma plane_generator {s w : R} (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (h : ⟪s, w⟫_ℂ = 0) :
    Generator (plane s w) := by
  refine ⟨by simp [plane, star_sub, ContinuousLinearMap.star_eq_adjoint], ?_⟩
  ext x
  change plane s w (plane s w (plane s w x)) = -(plane s w x)
  have act : plane s w x = ⟪s, x⟫_ℂ • w - ⟪w, x⟫_ℂ • s := rfl
  simp only [act, map_sub, map_smul, plane_s hs h, plane_w hw h, map_neg, smul_neg]
  abel

omit [CompleteSpace R] in
lemma rot_plane_s {s w : R} (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (h : ⟪s, w⟫_ℂ = 0) (t : ℝ) :
    rot (plane s w) t s = cos t • s + sin t • w := by
  simp only [rot, sq, add_apply, one_apply_eq_self,
    smul_apply, mul_apply_eq_comp, plane_s hs h, plane_w hw h]
  module

variable {J : Op H}

lemma Generator.exp_eq (h : Generator J) (t : ℝ) : NormedSpace.exp (t • J) = rot J t := by
  let _ : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
  have hd (u : ℝ) : HasDerivAt (rot J) (J * rot J u) u := by
    have e : J * rot J u = cos u • J + sin u • (J ^ 2) := by
      have hc : J * J ^ 2 = -J := by rw [← pow_succ', h.cubic]
      rw [rot, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, hc, ← sq]
      module
    rw [e]
    simpa only [neg_neg] using! (((Real.hasDerivAt_sin u).smul_const J).const_add (1 : Op H)).add
      (((Real.hasDerivAt_cos u).const_sub (1 : ℝ)).smul_const (J ^ 2))
  let g (u : ℝ) := NormedSpace.exp (u • (-J)) * rot J u
  have dg (u : ℝ) : HasDerivAt g 0 u := by
    simpa only [mul_neg, neg_mul, mul_assoc, neg_add_cancel, g] using!
      (hasDerivAt_exp_smul_const (-J) u).mul (hd u)
  have eq : g t = g 0 := is_const_of_deriv_eq_zero
    (fun u => (dg u).differentiableAt) (fun u => (dg u).deriv) _ _
  have eg : NormedSpace.exp (-(t • J)) * rot J t = 1 := by
    simpa [g, rot] using eq
  calc
    _ = NormedSpace.exp (t • J) * (NormedSpace.exp (-(t • J)) * rot J t) := by rw [eg, mul_one]
    _ = _ := by
      rw [← mul_assoc, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
        NormedSpace.exp_zero, one_mul]

lemma Generator.unitary_rot (h : Generator J) (t : ℝ) : rot J t ∈ unitary (Op H) := by
  let _ : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
  rw [← h.exp_eq]
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, h.skew, smul_neg]

lemma Generator.norm_le (h : Generator J) : ‖J‖ ≤ 1 := by
  have idp : star (star J * J) * (star J * J) = star J * J := by
    have jj : star J * J = -(J * J) := by rw [h.skew, neg_mul]
    rw [star_mul, star_star, jj, neg_mul_neg,
      ← mul_assoc, ← sq, ← pow_succ, h.cubic, neg_mul, sq]
  have e := congrArg norm idp
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at e
  nlinarith [sq_nonneg (‖J‖ * ‖J‖ - 1)]

open Polynomial in
lemma Generator.spectrum_le (h : Generator J) : spectrum ℂ J ⊆ {0, Complex.I, -Complex.I} := by
  nontriviality Op H
  apply Set.image_subset_iff.mp (spectrum.subset_polynomial_aeval J (X ^ 3 + X)) |>.trans
  intro z hz
  have p : z ^ 3 + z = 0 := by simpa [h.cubic] using hz
  have q : z * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination p - z * Complex.I_sq
  simpa [mul_eq_zero, sub_eq_zero, or_assoc, eq_neg_iff_add_eq_zero.symm] using q

omit [CompleteSpace H] in
lemma self_re (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

lemma unitary_norm {U : Op H} (hu : U ∈ unitary (Op H)) (v : H) : ‖U v‖ = ‖v‖ := by
  have e : ⟪U v, U v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
      (Unitary.mem_iff.mp hu).1, one_apply_eq_self]
  nlinarith [self_re (U v), self_re v, congrArg Complex.re e, norm_nonneg (U v), norm_nonneg v]

lemma Generator.overlap (h : Generator J) (t : ℝ) (v : H) :
    cos t * ‖v‖ ^ 2 ≤ (⟪v, rot J t v⟫_ℂ).re := by
  have skew (x : H) : ⟪J v, x⟫_ℂ = -⟪v, J x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      h.skew, neg_apply, inner_neg_right]
  have z : (⟪v, J v⟫_ℂ).re = 0 := by
    have e := congrArg Complex.re (skew v)
    rw [← inner_conj_symm, Complex.conj_re, Complex.neg_re] at e
    linarith
  have e : (⟪v, J (J v)⟫_ℂ).re = -‖J v‖ ^ 2 := by
    rw [← self_re, skew (J v), Complex.neg_re, neg_neg]
  have n : ‖J v‖ ≤ ‖v‖ := (J.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.norm_le)
  simp only [rot, sq, add_apply, one_apply_eq_self,
    smul_apply, mul_apply_eq_comp, inner_add_right,
    inner_smul_right_eq_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, z, self_re, e]
  nlinarith [mul_nonneg (sub_nonneg.mpr (cos_le_one t))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) n 2))]

inductive Dir | fwd | inv | idle

def useBox (A : Op R) : Dir → Op R
  | .fwd => A
  | .inv => star A
  | .idle => 1

def signed (K : Op R) : Dir → Op R
  | .fwd => K
  | .inv => -K
  | .idle => 0

lemma Generator.signed_gen {K : Op R} (h : Generator K) (b : Dir) : Generator (signed K b) := by
  cases b with
  | fwd => exact h
  | inv => exact ⟨by simp [signed, h.skew], by rw [signed, pow_succ, neg_sq, mul_neg, ← pow_succ, h.cubic]⟩
  | idle => exact ⟨by simp [signed], by simp [signed]⟩

lemma Generator.use_rot {K : Op R} (h : Generator K) (b : Dir) (t : ℝ) :
    useBox (rot K t) b = rot (signed K b) t := by
  cases b <;> simp [useBox, signed, rot, star_smul, star_pow, h.skew]

/-- Matrix coefficient of a degree-at-most-one trigonometric polynomial. -/
def DegreeOne (f : ℝ → ℂ) : Prop :=
  ∃ a b c : ℂ, ∀ t : ℝ, f t = a + (sin t : ℂ) * b + (cos t : ℂ) * c

structure CallSpec (U : ℝ → Op H) (J : Op H) : Prop where
  generator : Generator J
  norm_le : ‖J‖ ≤ 1
  spectrum_le : spectrum ℂ J ⊆ {0, Complex.I, -Complex.I}
  exponential : ∀ t, U t = NormedSpace.exp (t • J)
  formula : ∀ t, U t = 1 + sin t • J + (1 - cos t) • (J ^ 2)
  isUnitary : ∀ t, U t ∈ unitary (Op H)
  overlap : ∀ t v, cos t * ‖v‖ ^ 2 ≤ (⟪v, U t v⟫_ℂ).re
  entries : ∀ v w, DegreeOne (fun t => ⟪v, U t w⟫_ℂ)

/-- A single coherent query, or a direct sum using different planes on different blocks. -/
theorem one_call {ι : Type*} (π₀ : (ι → Op R) →⋆ₐ[ℂ] Op H) (b : ι → Dir)
    (K : ι → Op R) (hk : ∀ i, Generator (K i)) :
    CallSpec (fun t => π₀ (fun i => useBox (rot (K i) t) (b i)))
      (π₀ (fun i => signed (K i) (b i))) := by
  let D : ι → Op R := fun i => signed (K i) (b i)
  have sk : star D = -D := funext fun i => ((hk i).signed_gen (b i)).skew
  have cu : D ^ 3 = -D := by
    ext i : 1
    simpa only [Pi.pow_apply, Pi.neg_apply] using ((hk i).signed_gen (b i)).cubic
  have h : Generator (π₀ D) :=
    ⟨by rw [← map_star, sk, map_neg], by rw [← map_pow, cu, map_neg]⟩
  have hf (t : ℝ) : π₀ (fun i => useBox (rot (K i) t) (b i)) = rot (π₀ D) t := by
    have f : (fun i => useBox (rot (K i) t) (b i)) = 1 + sin t • D + (1 - cos t) • (D ^ 2) := by
      funext i
      simpa only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.pow_apply, D, rot] using
        (hk i).use_rot (b i) t
    have lin (r : ℝ) (y : ι → Op R) : π₀ (r • y) = r • π₀ y :=
      map_smul (π₀.toAlgHom.toLinearMap.restrictScalars ℝ) r y
    rw [f, map_add, map_add, map_one, lin, lin, map_pow]
    rfl
  refine ⟨h, h.norm_le, h.spectrum_le, fun t => (hf t).trans (h.exp_eq t).symm, hf,
    fun t => by rw [hf]; exact h.unitary_rot t,
    fun t v => by rw [hf]; exact h.overlap t v, ?_⟩
  intro v w
  let a := ⟪v, (π₀ D ^ 2) w⟫_ℂ
  refine ⟨⟪v, w⟫_ℂ + a, ⟪v, π₀ D w⟫_ℂ, -a, fun t => ?_⟩
  dsimp only
  rw [hf]
  simp only [rot, add_apply, one_apply_eq_self,
    smul_apply, inner_add_right, inner_smul_right_eq_smul,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, a]
  ring

end Paper5.KnownA
end

/-! The flag register, legal inputs and countably branching algorithms of Definition 1.
Paths are written with the newest edge first. We pad absent children by zero. -/
noncomputable section
open Real InnerProductSpace
open scoped InnerProductSpace ENNReal
namespace Paper5.KnownA

abbrev Reg (d : ℕ) := EuclideanSpace ℂ (Bool × Fin d)

variable {d : ℕ} [NeZero d]

def start (d : ℕ) [NeZero d] : Reg d := EuclideanSpace.single (false, 0) 1
def target (j : Fin d) : Reg d := EuclideanSpace.single (true, j) 1

@[simp] lemma start_norm : ‖start d‖ = 1 := by simp [start, PiLp.norm_single]
omit [NeZero d] in
@[simp] lemma target_norm (j : Fin d) : ‖target j‖ = 1 := by simp [target, PiLp.norm_single]

@[simp] lemma start_target (j : Fin d) : ⟪start d, target j⟫_ℂ = 0 := by
  simp [start, target, EuclideanSpace.inner_single_left]

omit [NeZero d] in
lemma targets_orth {i j : Fin d} (h : i ≠ j) : ⟪target i, target j⟫_ℂ = 0 := by
  simp [target, EuclideanSpace.inner_single_left, h]

def amplitude (t : ℝ) := sin t ^ 2
def angle (a : ℝ) := arcsin (√a)

/-- The angle is fixed externally. Only A or star A is accessible to a call. -/
structure Box (d : ℕ) [NeZero d] (t : ℝ) where
  A : Op (Reg d)
  unit : A ∈ unitary (Op (Reg d))
  bad : Reg d
  good : Reg d
  bad_unit : ‖bad‖ = 1
  good_unit : ‖good‖ = 1
  bad_flag : ∀ j, bad (true, j) = 0
  good_flag : ∀ j, good (false, j) = 0
  prepare : A (start d) = cos t • bad + sin t • good

def hidden (j : Fin d) (t : ℝ) : Box d t where
  A := rot (plane (start d) (target j)) t
  unit := (plane_generator start_norm (target_norm j) (start_target j)).unitary_rot t
  bad := start d
  good := target j
  bad_unit := start_norm
  good_unit := target_norm j
  bad_flag := by simp [start]
  good_flag := by simp [target]
  prepare := rot_plane_s start_norm (target_norm j) (start_target j) t

abbrev Path := List ℕ

variable (R H : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A representation of the three blocks groups together all controls with the
same exponent. On halt the representation embeds the output subsystem. -/
inductive Stage where
  | op (M : ℕ → Op H) (total : ∀ x : H, HasSum (fun i => ‖M i x‖ ^ 2) (‖x‖ ^ 2))
  | query (ρ : (Dir → Op R) →⋆ₐ[ℂ] Op H)
  | halt (ρ : Op R →⋆ₐ[ℂ] Op H)

structure Algorithm where
  init : H
  norm_init : ‖init‖ = 1
  node : Path → Stage R H

variable {R H}

namespace Stage

def child (A : Op R) (x : H) (i : ℕ) : Stage R H → H
  | .op M _ => M i x
  | .query ρ => if i = 0 then ρ (useBox A) x else 0
  | .halt _ => 0

def charge (x : H) : Stage R H → ℝ
  | .query _ => ‖x‖ ^ 2
  | _ => 0

def stopped (x : H) : Stage R H → ℝ
  | .halt _ => ‖x‖ ^ 2
  | _ => 0

def correct (g : R) (x : H) : Stage R H → Prop
  | .halt ρ => ρ (rankOne ℂ g g) x = x
  | _ => True

end Stage

namespace Algorithm

variable (P : Algorithm R H)

def branch (A : Op R) : Path → H
  | [] => P.init
  | i :: v => (P.node v).child A (branch A v) i

def cost (A : Op R) : ℝ≥0∞ :=
  ∑' v : Path, ENNReal.ofReal ((P.node v).charge (P.branch A v))

def zeroError (A : Op R) (g : R) : Prop :=
  (∑' v : Path, ENNReal.ofReal ((P.node v).stopped (P.branch A v))) = 1 ∧
  ∀ v, (P.node v).correct g (P.branch A v)

def exactAt (P : Algorithm (Reg d) H) (t : ℝ) : Prop :=
  ∀ B : Box d t, P.zeroError B.A B.good

def worst (P : Algorithm (Reg d) H) (t : ℝ) : ℝ≥0∞ :=
  ⨆ B : Box d t, P.cost B.A

def average (P : Algorithm (Reg d) H) (t : ℝ) : ℝ≥0∞ :=
  (∑ j : Fin d, P.cost (hidden j t).A) / d

end Algorithm

/-- Orthogonality of different exact outputs holds even with entangled garbage. -/
lemma halt_orth (ρ : Op R →⋆ₐ[ℂ] Op H) {s t : R} (hst : ⟪s, t⟫_ℂ = 0) {x y : H}
    (hx : ρ (rankOne ℂ s s) x = x) (hy : ρ (rankOne ℂ t t) y = y) : ⟪x, y⟫_ℂ = 0 := by
  have z : star (rankOne ℂ s s) * rankOne ℂ t t = 0 := by
    ext v
    simp [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      hst]
  rw [← hx, ← hy, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
    ← map_star, ← map_mul, z, map_zero, zero_apply, inner_zero_right]

lemma angle_spec {a : ℝ} (h : 0 < a) (u : a < 1/2) :
    0 < angle a ∧ angle a < π / 4 ∧ amplitude (angle a) = a := by
  have z := sqrt_pos_of_pos h
  have e := sq_sqrt h.le
  refine ⟨arcsin_pos.mpr z, ?_, ?_⟩
  · rw [angle, ← not_le, pi_div_four_le_arcsin]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  · rw [amplitude, angle, sin_arcsin (by linarith) (by nlinarith), e]

end Paper5.KnownA
end

/-! The deficit from the initial potential, in unnormalised probability units.
A family of supporting lines gives the free-step inequality for countably
many outcomes, including the singular endpoint of the perspective. -/
noncomputable section
open Real Set
namespace Paper5.KnownA

def cap : ℝ := π / 4 + 1 / 2

def loss (a : ℝ) : ℝ := if a ≤ π / 4 then a else cap - cos a ^ 2

lemma cq : cos (π / 4) ^ 2 = 1 / 2 := by
  rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma loss_hi {a : ℝ} (ha : π / 4 ≤ a) : loss a = cap - cos a ^ 2 := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [loss, ite_eq_left le_rfl, cq, cap]
    ring
  · rw [loss, ite_eq_right (not_le.mpr h)]

lemma cos_sq_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    cos b ^ 2 ≤ cos a ^ 2 :=
  pow_le_pow_left₀ (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hb)
    (cos_le_cos_of_nonneg_of_le_pi ha (by linarith [pi_pos]) hab) _

lemma loss_nonneg {a : ℝ} (ha : a ∈ Icc 0 (π / 2)) : 0 ≤ loss a := by
  unfold loss
  split
  · exact ha.1
  · rename_i h
    have := cos_sq_anti (by linarith [pi_pos] : (0 : ℝ) ≤ π / 4) (le_of_not_ge h) ha.2
    rw [cq] at this
    unfold cap
    linarith [pi_pos]

lemma cos_sq_drop {a b : ℝ} (h : a ≤ b) : cos a ^ 2 - cos b ^ 2 ≤ b - a := by
  have e := (le_abs_self _).trans (abs_cos_sub_cos_le (2*a) (2*b))
  rw [abs_of_nonpos (by linarith : 2*a - 2*b ≤ 0), cos_two_mul, cos_two_mul] at e
  linarith

lemma loss_step {a b t : ℝ} (ha : a ∈ Icc 0 (π / 2)) (hb : b ∈ Icc 0 (π / 2))
    (ht : 0 ≤ t) (hab : b ≤ a + t) : loss b ≤ loss a + t := by
  rcases le_total a (π / 4) with h|h
  · rw [show loss a = a from ite_eq_left h]
    rcases le_total b (π / 4) with k|k
    · rw [loss, ite_eq_left k]; linarith
    · rw [loss_hi k, cap]
      linarith [cos_sq_drop k, cq]
  · rw [loss_hi h]
    rcases le_total b (π / 4) with k|k
    · rw [loss, ite_eq_left k, cap]
      linarith [cos_sq_anti (by linarith [pi_pos]) h ha.2, cq]
    · rw [loss_hi k]
      rcases le_total a b with u|u
      · linarith [cos_sq_drop u]
      · linarith [cos_sq_anti hb.1 u ha.2]

lemma cos_sq_mvt {a b : ℝ} (h : a < b) :
    ∃ c ∈ Ioo a b, cos a ^ 2 - cos b ^ 2 = sin (2*c) * (b-a) := by
  have d (x : ℝ) : HasDerivAt (fun u => cos u ^ 2) (-sin (2*x)) x := by
    convert (Real.hasDerivAt_cos x).pow 2 using 1
    rw [sin_two_mul]
    norm_num
    ring
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (fun x => cos x ^ 2)
    (fun x => -sin (2*x)) h (by fun_prop) (fun x _ => d x)
  exact ⟨c, hc, by linarith [(eq_div_iff (sub_pos.mpr h).ne').mp e]⟩

lemma cos_sq_tangent {p b : ℝ} (hp : p ∈ Icc 0 (π/4)) (hb : b ∈ Icc 0 (π/4)) :
    sin (2*p) * (b-p) ≤ cos p ^ 2 - cos b ^ 2 := by
  rcases lt_trichotomy p b with h|h|h
  · obtain ⟨c, hc, e⟩ := cos_sq_mvt h
    rw [e]
    exact mul_le_mul_of_nonneg_right (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hp.1, pi_pos]) (by linarith [hc.2, hb.2]) (by linarith [hc.1]))
      (by linarith)
  · subst p; simp
  · obtain ⟨c, hc, e⟩ := cos_sq_mvt h
    have g : sin (2*c) ≤ sin (2*p) := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hc.1, hb.1, pi_pos]) (by linarith [hp.2]) (by linarith [hc.2])
    linarith [mul_le_mul_of_nonneg_right g (sub_pos.mpr h).le]

lemma supporting {p b : ℝ} (hp : p ∈ Icc 0 (π/4)) (hb : b ∈ Icc 0 (π/2)) :
    sin (2*p) * (loss b - p) ≤ cos p ^ 2 - cos b ^ 2 := by
  rcases le_total b (π/4) with h|h
  · rw [loss, ite_eq_left h]
    exact cos_sq_tangent hp ⟨hb.1, h⟩
  · rw [loss_hi h, cap]
    have m := cos_sq_anti (by linarith [pi_pos]) h hb.2
    have u := cos_sq_tangent hp ⟨by linarith [pi_pos], le_rfl⟩
    rw [cq] at m u
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr m) (sin_le_one (2*p))]

structure Mass where
  w : ℝ
  a : ℝ
  hw : 0 ≤ w
  ha : a ∈ Icc 0 (π / 2)

namespace Mass

def c (m : Mass) : ℝ := m.w * cos m.a ^ 2
def debt (m : Mass) : ℝ := m.w * loss m.a

lemma nonneg (m : Mass) : 0 ≤ m.debt := mul_nonneg m.hw (loss_nonneg m.ha)

lemma c_le (m : Mass) : m.c ≤ m.w :=
  mul_le_of_le_one_right m.hw (by nlinarith [sin_sq_add_cos_sq m.a, sq_nonneg (sin m.a)])

lemma at_start (m : Mass) (h : m.c = m.w) : m.debt = 0 := by
  rcases m.hw.eq_or_lt with hw|hw
  · simp [debt, ← hw]
  have e : cos m.a ^ 2 = 1 := by
    apply mul_left_cancel₀ hw.ne'
    simpa [c] using h
  have hb : cos m.a = 1 := by
    have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos, m.ha.1]) m.ha.2
    nlinarith
  have az : m.a = 0 := by
    rw [← arccos_cos m.ha.1 (by linarith [pi_pos, m.ha.2]), hb, arccos_one]
  simp [debt, az, loss, show (0 : ℝ) ≤ π / 4 by linarith [pi_pos]]

lemma terminal (m : Mass) (u : ℝ) (hu : u ≤ 1/2) (h : m.c = m.w * u) :
    m.debt = m.w * (cap - u) := by
  rcases m.hw.eq_or_lt with hw|hw
  · simp [debt, ← hw]
  have e : cos m.a ^ 2 = u := mul_left_cancel₀ hw.ne' h
  have hq : π / 4 ≤ m.a := by
    by_contra! lt
    have z := cos_lt_cos_of_nonneg_of_le_pi m.ha.1 (by linarith [pi_pos]) lt
    nlinarith [cq, cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [pi_pos] : -(π / 2) ≤ π / 4) (by linarith [pi_pos])]
  rw [debt, loss_hi hq, e]

lemma step (m n : Mass) (t : ℝ) (ht : 0 ≤ t) (hw : n.w = m.w)
    (h : cos t * m.w ≤ m.w * cos (n.a - m.a)) :
    n.debt ≤ m.debt + t * m.w := by
  rw [debt, debt, hw]
  rcases m.hw.eq_or_lt with h0|h0
  · simp [← h0]
  have b : n.a ≤ m.a + t := by
    by_contra! lt
    have k := cos_lt_cos_of_nonneg_of_le_pi ht (by linarith [pi_pos, m.ha.1, n.ha.2])
      (show t < n.a - m.a by linarith)
    linarith [mul_lt_mul_of_pos_left k h0]
  linarith [mul_le_mul_of_nonneg_left (loss_step m.ha n.ha ht b) m.hw]

def line (p : ℝ) (m : Mass) : ℝ :=
  (sin (2*p) * p + cos p ^ 2) * m.w - m.c

lemma below (m : Mass) {p : ℝ} (hp : p ∈ Icc 0 (π/4)) :
    sin (2*p) * m.debt ≤ line p m := by
  unfold line c debt
  linarith [mul_le_mul_of_nonneg_left (supporting hp m.ha) m.hw]

lemma touch (m : Mass) (ha : 0 < m.a) :
    ∃ p ∈ Icc 0 (π/4), 0 < sin (2*p) ∧ line p m = sin (2*p) * m.debt := by
  rcases le_total m.a (π / 4) with h|h
  · refine ⟨m.a, ⟨ha.le, h⟩, sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [pi_pos]), ?_⟩
    rw [line, c, debt, loss, ite_eq_left h]
    ring
  · refine ⟨π / 4, ⟨by linarith [pi_pos], le_rfl⟩, ?_, ?_⟩
    · exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [line, c, debt, loss_hi h, cq, cap, show 2 * (π / 4) = π / 2 by ring,
      sin_pi_div_two]
    ring

lemma free {ι : Type*} (m : Mass) (x : ι → Mass) (hw : HasSum (fun i => (x i).w) m.w)
    (hc : HasSum (fun i => (x i).c) m.c) (F : Finset ι) :
    ∑ i ∈ F, (x i).debt ≤ m.debt := by
  classical
  rcases m.ha.1.eq_or_lt with h|h
  · have e : m.c = m.w := by simp [c, ← h]
    have z (i : ι) : (x i).c = (x i).w := by
      have u := sum_le_hasSum {i} (fun j _ => sub_nonneg.mpr (x j).c_le) (hw.sub hc)
      simp only [Finset.sum_singleton, e, sub_self] at u
      exact le_antisymm (x i).c_le (by linarith)
    simp only [fun i => (x i).at_start (z i), m.at_start e, Finset.sum_const_zero, le_refl]
  · obtain ⟨p,hp,pos,touch⟩ := m.touch h
    have hl : HasSum (fun i => line p (x i)) (line p m) :=
      (hw.mul_left (sin (2*p) * p + cos p ^ 2)).sub hc
    apply le_of_mul_le_mul_left _ pos
    rw [Finset.mul_sum, ← touch]
    exact (Finset.sum_le_sum (fun i _ => (x i).below hp)).trans
      (sum_le_hasSum F (fun i _ => (mul_nonneg pos.le (x i).nonneg).trans ((x i).below hp)) hl)

end Mass
end Paper5.KnownA
end

/-! Coupling. We multiply both W and C by d throughout. -/
noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Paper5.KnownA.Coupling
variable {d : ℕ} [NeZero d]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def total (x : Fin d → H) : ℝ := ∑ i, ‖x i‖ ^ 2

def common (x : Fin d → H) (_ : Fin d) : H := (d : ℂ)⁻¹ • ∑ i, x i

def residual (x : Fin d → H) (i : Fin d) : H := x i - common x i

def pair (x y : Fin d → H) : ℂ := ∑ i, ⟪x i, y i⟫_ℂ

omit [NeZero d] [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma total_nn (x : Fin d → H) : 0 ≤ total x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace H] in
lemma sum_common (x : Fin d → H) : ∑ i, common x i = ∑ i, x i := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [common, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h]

omit [CompleteSpace H] in
lemma common_const (u : H) : common (fun _ : Fin d => u) = fun _ => u := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  funext i
  simp only [common, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ h]

omit [CompleteSpace H] in
lemma pair_split (x y : Fin d → H) :
    pair x y = pair (common x) (common y) + pair (residual x) (residual y) := by
  have ex : pair (common x) y = pair (common x) (common y) := by
    change (∑ i, ⟪common x 0, y i⟫_ℂ) = ∑ i, ⟪common x 0, common y i⟫_ℂ
    rw [← inner_sum, ← inner_sum, sum_common]
  have ey : pair x (common y) = pair (common x) (common y) := by
    change (∑ i, ⟪x i, common y 0⟫_ℂ) = ∑ i, ⟪common x i, common y 0⟫_ℂ
    rw [← sum_inner, ← sum_inner, sum_common]
  have e : pair (residual x) (residual y) =
      (pair x y - pair x (common y)) - (pair (common x) y - pair (common x) (common y)) := by
    simp only [pair, residual, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
    abel
  rw [e, ex, ey]
  abel

omit [NeZero d] [CompleteSpace H] in
lemma pair_self (x : Fin d → H) : (pair x x).re = total x := by
  simp only [pair, Complex.re_sum, self_re, total]

omit [CompleteSpace H] in
lemma total_split (x : Fin d → H) : total x = total (common x) + total (residual x) := by
  simpa only [Complex.add_re, pair_self] using congrArg Complex.re (pair_split x x)

omit [NeZero d] [CompleteSpace H] in
lemma pair_cs (x y : Fin d → H) : (pair x y).re ≤ √(total x) * √(total y) := by
  rw [pair, Complex.re_sum]
  exact (Finset.sum_le_sum (fun i _ => re_inner_le_norm (𝕜 := ℂ) (x i) (y i))).trans
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖))

def mass (x : Fin d → H) : Mass where
  w := total x
  a := arccos (√(total (common x) / total x))
  hw := total_nn x
  ha := ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (sqrt_nonneg _)⟩

omit [CompleteSpace H] in
lemma mass_c (x : Fin d → H) : (mass x).c = total (common x) := by
  have hc := total_nn (common x)
  have hw := total_nn x
  have le : total (common x) ≤ total x := by linarith [total_split x, total_nn (residual x)]
  rcases hw.eq_or_lt with e|e
  · change total x * _ = _
    rw [← e, zero_mul]
    linarith
  have h := div_nonneg hc hw
  have hu : √(total (common x) / total x) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_iff₀ e).mpr (by simpa using le))
  change total x * cos (arccos (√(total (common x) / total x))) ^ 2 = _
  rw [cos_arccos (by linarith [sqrt_nonneg (total (common x) / total x)]) hu, sq_sqrt h,
    mul_div_cancel₀ _ e.ne']

omit [CompleteSpace H] in
lemma mass_root (u : H) : (mass (fun _ : Fin d => u)).debt = 0 := by
  apply Mass.at_start
  rw [mass_c, common_const]
  rfl

omit [CompleteSpace H] in
lemma mass_halt (x : Fin d → H) (h : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    (mass x).c = (mass x).w * (1 / d) := by
  have hz : ‖∑ i, x i‖ ^ 2 = total x := by
    rw [← self_re, sum_inner]
    simp only [inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i, self_re]
    · intro j _ ne
      rw [h i j ne.symm, Complex.zero_re]
    · simp
  rw [mass_c]
  change (∑ i : Fin d, ‖(d : ℂ)⁻¹ • ∑ j, x j‖ ^ 2) = total x * (1 / d)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_smul,
    norm_inv, Complex.norm_natCast, mul_pow, hz]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

omit [CompleteSpace H] in
lemma mass_free (x : Fin d → H) (M : ℕ → Op H)
    (hm : ∀ u, HasSum (fun i => ‖M i u‖ ^ 2) (‖u‖ ^ 2)) (F : Finset ℕ) :
    ∑ i ∈ F, (mass (fun j => M i (x j))).debt ≤ (mass x).debt := by
  apply Mass.free
  · change HasSum (fun i => ∑ j, ‖M i (x j)‖ ^ 2) (∑ j, ‖x j‖ ^ 2)
    exact hasSum_sum (fun j _ => hm (x j))
  · simp only [mass_c]
    have eq (i : ℕ) : common (fun j => M i (x j)) = fun j => M i (common x j) := by
      ext j : 1
      simp [common, map_sum]
    simp only [eq, total]
    exact hasSum_sum (fun j _ => hm (common x j))

omit [CompleteSpace H] in
lemma common_sqrt (x : Fin d → H) :
    √(total (common x)) = √(total x) * cos (mass x).a := by
  let a := (mass x).a
  have ca : 0 ≤ cos a := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos, (mass x).ha.1, show a = (mass x).a from rfl]) (mass x).ha.2
  rw [← mass_c, Mass.c, sqrt_mul (mass x).hw, sqrt_sq ca]
  rfl

omit [CompleteSpace H] in
lemma residual_sqrt (x : Fin d → H) :
    √(total (residual x)) = √(total x) * sin (mass x).a := by
  have sa := sin_nonneg_of_nonneg_of_le_pi (mass x).ha.1
    (by linarith [pi_pos, (mass x).ha.2])
  have eq : total (residual x) = total x * sin (mass x).a ^ 2 := by
    have c : total x * cos (mass x).a ^ 2 = total (common x) := mass_c x
    linarith [total_split x, congrArg (total x * ·) (sin_sq_add_cos_sq (mass x).a)]
  rw [eq, sqrt_mul (total_nn x), sqrt_sq sa]

omit [CompleteSpace H] in
lemma mass_query (x y : Fin d → H) {t : ℝ} (ht : 0 ≤ t)
    (norms : ∀ j, ‖y j‖ = ‖x j‖)
    (overlap : ∀ j, cos t * ‖x j‖ ^ 2 ≤ (⟪x j, y j⟫_ℂ).re) :
    (mass y).debt ≤ (mass x).debt + t * total x := by
  have eq : total y = total x := by simp only [total, norms]
  apply Mass.step (mass x) (mass y) t ht eq
  change cos t * total x ≤ total x * _
  calc
    _ ≤ (pair x y).re := by
      rw [total, Finset.mul_sum, pair, Complex.re_sum]
      exact Finset.sum_le_sum fun j _ => overlap j
    _ ≤ √(total (common x)) * √(total (common y)) +
        √(total (residual x)) * √(total (residual y)) := by
      rw [pair_split, Complex.add_re]
      exact add_le_add (pair_cs _ _) (pair_cs _ _)
    _ = _ := by
      rw [common_sqrt, common_sqrt, residual_sqrt, residual_sqrt, eq, cos_sub]
      linear_combination (cos (mass y).a * cos (mass x).a + sin (mass y).a * sin (mass x).a) *
        (sq_sqrt (total_nn x))

end Paper5.KnownA.Coupling
end

/-! Telescoping on finite ancestor-closed subtrees. Taking a supremum over
finite sets of halts also works for infinite expected query count. -/
noncomputable section
open scoped ENNReal
namespace Paper5.KnownA

def ancestors : Path → Finset Path
  | [] => {[]}
  | i :: v => insert (i :: v) (ancestors v)

lemma self_ancestor (v : Path) : v ∈ ancestors v := by cases v <;> simp [ancestors]

lemma parent_ancestor {i : ℕ} {v u : Path} (h : i :: v ∈ ancestors u) : v ∈ ancestors u := by
  induction u with
  | nil => simp [ancestors] at h
  | cons j w ih =>
    rw [ancestors, Finset.mem_insert] at h ⊢
    rcases h with e|e
    · cases e; exact Or.inr (self_ancestor v)
    · exact Or.inr (ih e)

lemma tree_bound (D S Q : Path → ℝ) (hd : ∀ v, 0 ≤ D v)
    (hs : ∀ v, 0 ≤ S v) (hq : ∀ v, 0 ≤ Q v) (root : D [] = 0)
    (step : ∀ v (F : Finset ℕ), S v + ∑ i ∈ F, D (i :: v) ≤ D v + Q v) :
    (∑' v, ENNReal.ofReal (S v)) ≤ ∑' v, ENNReal.ofReal (Q v) := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro T
  let U := T.biUnion ancestors
  let I := U.image (fun v => v.headD 0)
  let child : Path × ℕ → Path := fun p => p.2 :: p.1
  have tu : T ⊆ U := fun v hv => Finset.mem_biUnion.mpr ⟨v, hv, self_ancestor v⟩
  have sub : U.erase [] ⊆ (U ×ˢ I).image child := by
    intro v hv
    obtain ⟨n, h⟩ := Finset.mem_erase.mp hv
    cases v with
    | nil => exact False.elim (n rfl)
    | cons i v =>
      have hi : i ∈ I := Finset.mem_image.mpr ⟨i :: v, h, rfl⟩
      obtain ⟨w, hw, a⟩ := Finset.mem_biUnion.mp h
      have hv : v ∈ U := Finset.mem_biUnion.mpr ⟨w, hw, parent_ancestor a⟩
      exact Finset.mem_image.mpr ⟨(v, i), Finset.mem_product.mpr ⟨hv, hi⟩, rfl⟩
  have cover : ∑ v ∈ U, D v ≤ ∑ v ∈ U, ∑ i ∈ I, D (i :: v) := by
    have inj : Function.Injective child := by
      rintro ⟨v,i⟩ ⟨w,j⟩ e
      simp [child] at e
      exact Prod.ext e.2 e.1
    have a := Finset.sum_le_sum_of_subset_of_nonneg sub (f := D) (fun v _ _ => hd v)
    have er : ∑ v ∈ U.erase [], D v = ∑ v ∈ U, D v := by
      by_cases he : [] ∈ U
      · simpa only [root, add_zero] using Finset.sum_erase_add _ D he
      · rw [Finset.erase_eq_of_notMem he]
    rw [er, Finset.sum_image inj.injOn, Finset.sum_product] at a
    exact a
  have z := Finset.sum_le_sum (s := U) (fun v _ => step v I)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at z
  have a : ∑ v ∈ T, S v ≤ ∑ v ∈ U, Q v :=
    (Finset.sum_le_sum_of_subset_of_nonneg tu (fun v _ _ => hs v)).trans (by linarith)
  refine le_trans ?_ (ENNReal.sum_le_tsum U)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hs v),
    ← ENNReal.ofReal_sum_of_nonneg (fun v _ => hq v)]
  exact ENNReal.ofReal_le_ofReal a

lemma aggregate {d : ℕ} (f : Path → Fin d → ℝ) (hf : ∀ v i, 0 ≤ f v i) :
    (∑' v, ENNReal.ofReal (∑ i, f v i)) = ∑ i, ∑' v, ENNReal.ofReal (f v i) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf _ i)]
  simpa only [tsum_fintype] using (ENNReal.tsum_comm (f := fun v i => ENNReal.ofReal (f v i)))

end Paper5.KnownA
end

/-! Applying the local inequalities to an adaptive tree. -/
noncomputable section
open Real Paper5.KnownA.Coupling
open scoped ENNReal InnerProductSpace
namespace Paper5.KnownA

variable {d : ℕ} [NeZero d] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

def lower (d : ℕ) (t : ℝ) := (cap - 1 / d) / t

omit [NeZero d] in
lemma inv_labels (hd : 2 ≤ d) : 1 / (d : ℝ) ≤ 1 / 2 := by
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)

omit [NeZero d] in
lemma lower_nn (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) : 0 ≤ lower d t :=
  div_nonneg (by unfold cap; linarith [pi_pos, inv_labels hd]) ht.le

lemma local_bound (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (x : Fin d → H)
    (s : Stage (Reg d) H) (hc : ∀ j, s.correct (target j) (x j)) (F : Finset ℕ) :
    (cap - 1 / d) * (∑ j, s.stopped (x j)) +
      (∑ i ∈ F, (mass (fun j => s.child (hidden j t).A (x j) i)).debt) ≤
    (mass x).debt + t * (∑ j, s.charge (x j)) := by
  cases s with
  | op M hm =>
    simpa only [Stage.stopped, Stage.charge, Stage.child, Finset.sum_const_zero,
      mul_zero, zero_add, add_zero] using mass_free x M hm F
  | halt ρ =>
    have ort : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0 :=
      fun i j ne => halt_orth ρ (targets_orth ne) (hc i) (hc j)
    have e := (mass x).terminal _ (inv_labels hd) (mass_halt x ort)
    simp only [Stage.stopped, Stage.child, Stage.charge, mass_root, Finset.sum_const_zero,
      mul_zero, add_zero, e]
    exact le_of_eq (mul_comm _ (total x))
  | query ρ =>
    let y (j : Fin d) := ρ (useBox (hidden j t).A) (x j)
    have h (j : Fin d) := one_call ρ id (fun _ => plane (start d) (target j))
      (fun _ => plane_generator start_norm (target_norm j) (start_target j))
    have hy : (mass y).debt ≤ (mass x).debt + t * total x :=
      mass_query x y ht.le (fun j => unitary_norm ((h j).isUnitary t) _)
        (fun j => (h j).overlap t (x j))
    have app (i : ℕ) :
        (mass (fun j => (Stage.query ρ).child (hidden j t).A (x j) i)).debt =
        if i = 0 then (mass y).debt else 0 := by
      by_cases hi : i = 0
      · simp [Stage.child, hi, y]
      · simp [Stage.child, hi, mass_root]
    simp only [Stage.stopped, Stage.charge, Finset.sum_const_zero,
      mul_zero, zero_add, app, Finset.sum_ite_eq']
    split
    · exact hy
    · exact (mass y).nonneg.trans hy

namespace Algorithm

variable (P : Algorithm (Reg d) H)

def runs (t : ℝ) (v : Path) (j : Fin d) := P.branch (hidden j t).A v

lemma hidden_bound (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t)
    (exactH : ∀ j, P.zeroError (hidden j t).A (target j)) :
    ENNReal.ofReal (lower d t) ≤ P.average t := by
  let w (v : Path) := mass (P.runs t v)
  let s (v : Path) (j : Fin d) := (P.node v).stopped (P.runs t v j)
  let q (v : Path) (j : Fin d) := (P.node v).charge (P.runs t v j)
  have ns (v j) : 0 ≤ s v j := by unfold s; cases P.node v <;> simp [Stage.stopped]
  have nq (v j) : 0 ≤ q v j := by unfold q; cases P.node v <;> simp [Stage.charge]
  have nl := lower_nn hd ht
  have e := tree_bound (fun v => (w v).debt / t)
    (fun v => lower d t * (∑ j, s v j)) (fun v => ∑ j, q v j)
    (fun v => div_nonneg (w v).nonneg ht.le)
    (fun v => mul_nonneg nl (Finset.sum_nonneg (fun j _ => ns v j)))
    (fun v => Finset.sum_nonneg (fun j _ => nq v j))
    (by change (mass (fun _ : Fin d => P.init)).debt / t = 0; rw [mass_root, zero_div])
    (by
      intro v F
      have a := local_bound hd ht (P.runs t v) (P.node v)
        (fun j => (exactH j).2 v) F
      change (cap - 1 / d) * (∑ j, s v j) + (∑ i ∈ F, (w (i :: v)).debt) ≤
        (w v).debt + t * (∑ j, q v j) at a
      rw [← Finset.sum_div, lower, div_mul_eq_mul_div, ← add_div]
      apply (div_le_iff₀ ht).mpr
      rw [add_mul, div_mul_cancel₀ _ ht.ne', mul_comm _ t]
      exact a)
  have stop : (∑' v, ENNReal.ofReal (∑ j, s v j)) = (d : ℝ≥0∞) := by
    rw [aggregate s ns]
    have one (j : Fin d) : (∑' v, ENNReal.ofReal (s v j)) = 1 := (exactH j).1
    simp [one]
  simp_rw [ENNReal.ofReal_mul nl] at e
  rw [ENNReal.tsum_mul_left, stop, aggregate q nq] at e
  rw [average, ENNReal.le_div_iff_mul_le (by simp [NeZero.ne d]) (by simp)]
  exact e

lemma average_le_worst (t : ℝ) : P.average t ≤ P.worst t := by
  rw [average, ENNReal.div_le_iff_le_mul (by simp [NeZero.ne d]) (by simp)]
  calc
    _ ≤ ∑ _j : Fin d, P.worst t := Finset.sum_le_sum fun j _ =>
      le_iSup (fun B : Box d t => P.cost B.A) (hidden j t)
    _ = _ := by simp [mul_comm]

end Algorithm

/-- Theorem A. The register has d states per flag. In particular d = 2^(n-1). -/
theorem known_a (P : Algorithm (Reg d) H) (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (hu : a < 1/2) (he : P.exactAt (angle a)) :
    ENNReal.ofReal ((π / 4 + 1 / 2 - 1 / d) / angle a) ≤ P.average (angle a) ∧
    P.average (angle a) ≤ P.worst (angle a) :=
  ⟨P.hidden_bound hd (angle_spec ha hu).1 (fun j => he (hidden j _)), P.average_le_worst _⟩

end Paper5.KnownA
end

/-! The known-angle loop. This is the ceiling in the paper, including the
preparation call. The squared attenuation is the probability of repeating. -/
noncomputable section
open Real
namespace Paper5.KnownA

def warm (t : ℝ) : ℕ := ⌈π / (8*t) - 1/2⌉₊
def checkpoint (t : ℝ) := (2 * (warm t : ℝ) + 1) * t
def attenuation (t : ℝ) := cos (checkpoint t) / cos (checkpoint t - 2*t)
def loopCost (t : ℝ) :=
  1 + 2 * (warm t : ℝ) + 2 * attenuation t ^ 2 / (1 - attenuation t ^ 2)
def upper (t : ℝ) := (π / 4 + 2*t / sin (4*t) + t) / t

lemma checkpoint_range {t : ℝ} (ht : 0 < t) (hu : t ≤ π / 8) :
    π / 4 ≤ checkpoint t ∧ checkpoint t < π / 4 + 2*t := by
  have h₀ : 0 ≤ π / (8*t) - 1/2 :=
    sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have h₁ : π / (8*t) ≤ (warm t : ℝ) + 1/2 := by
    unfold warm; linarith [Nat.le_ceil (π / (8*t) - 1/2)]
  have h₂ : (warm t : ℝ) - 1/2 < π / (8*t) := by
    unfold warm; linarith [Nat.ceil_lt_add_one h₀]
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [lt_div_iff₀ (by positivity)] at h₂
  unfold checkpoint
  constructor <;> linarith

lemma atten_range {t : ℝ} (ht : 0 < t) (hu : t ≤ π / 8) :
    0 < attenuation t ∧ attenuation t < 1 ∧
      attenuation t * cos (checkpoint t - 2*t) = cos (checkpoint t) := by
  obtain ⟨hl,hr⟩ := checkpoint_range ht hu
  have a : 0 < cos (checkpoint t) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b := cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ checkpoint t - 2*t by linarith) (show checkpoint t ≤ π by linarith)
    (by linarith)
  have p := a.trans b
  exact ⟨div_pos a p, (div_lt_one p).mpr b, div_mul_cancel₀ _ p.ne'⟩

lemma sin4_pos {t : ℝ} (ht : 0 < t) (hu : t ≤ π / 8) : 0 < sin (4*t) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma denom {t r : ℝ} :
    cos (r-2*t) ^ 2 - cos r ^ 2 = sin (2*r-2*t) * sin (2*t) := by
  have e := cos_sub_cos (2*r) (2*(r-2*t))
  rw [show (2*r + 2*(r-2*t))/2 = 2*r-2*t by ring,
    show (2*r - 2*(r-2*t))/2 = 2*t by ring, cos_two_mul, cos_two_mul] at e
  linarith

lemma loop_tail {t : ℝ} (ht : 0 < t) (hu : t ≤ π / 8) :
    2 * attenuation t ^ 2 / (1 - attenuation t ^ 2) ≤ 4 * cos (checkpoint t) ^ 2 / sin (4*t) := by
  obtain ⟨hl,hr⟩ := checkpoint_range ht hu
  obtain ⟨pa,pb,e⟩ := atten_range ht hu
  have less : 0 < 1 - attenuation t ^ 2 := by nlinarith
  have c : cos (2*t) ≤ sin (2*checkpoint t - 2*t) := by
    rw [← cos_pi_div_two_sub]
    conv_rhs => rw [← cos_abs]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have d : sin (4*t) ≤ 2 * (cos (checkpoint t - 2*t) ^ 2 - cos (checkpoint t) ^ 2) := by
    rw [denom, show 4*t = 2*(2*t) by ring, sin_two_mul]
    linarith [mul_le_mul_of_nonneg_right c
      (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*t) (by linarith))]
  rw [div_le_div_iff₀ less (sin4_pos ht hu)]
  have v : attenuation t ^ 2 * cos (checkpoint t - 2*t) ^ 2 = cos (checkpoint t) ^ 2 := by
    rw [← mul_pow, e]
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg (attenuation t))]

lemma loop_upper {t : ℝ} (ht : 0 < t) (hu : t ≤ π / 8) : loopCost t < upper t := by
  obtain ⟨hl,hr⟩ := checkpoint_range ht hu
  let δ := checkpoint t - π / 4
  have hδ : 0 ≤ δ := by unfold δ; linarith
  have uδ : δ < 2*t := by unfold δ; linarith
  have e : δ ≤ sin (2*δ) := by
    refine le_trans ?_ (mul_le_sin (by linarith) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
    nlinarith [pi_le_four]
  have c : 2 * cos (checkpoint t) ^ 2 - 1 = -sin (2*δ) := by
    rw [← cos_two_mul, show 2 * checkpoint t = 2*δ + π/2 by unfold δ; ring,
      cos_add_pi_div_two]
  have m : (δ - t) * sin (4*t) < 2*t * sin (2*δ) := by
    have u := mul_lt_mul_of_pos_right (show δ - t < δ / 2 by linarith) (sin4_pos ht hu)
    linarith [mul_le_mul_of_nonneg_left (sin_le (by linarith : 0 ≤ 4*t)) hδ,
      mul_le_mul_of_nonneg_left e ht.le]
  rw [upper, lt_div_iff₀ ht, loopCost, add_mul, show (1 + 2 * (warm t : ℝ)) * t =
    checkpoint t by unfold checkpoint; ring]
  have a := mul_le_mul_of_nonneg_right (loop_tail ht hu) ht.le
  refine lt_of_le_of_lt (add_le_add (le_refl _) a) ?_
  have hp := sin4_pos ht hu
  field_simp
  unfold δ at m c
  linarith [congrArg (fun x : ℝ => t*x) c]

/-- A concrete constant in the O(t) remainder of the additive cost gap. -/
lemma additive_gap {t : ℝ} (ht : 0 < t) (hu : t ≤ π / 8) {d : ℕ}
    (h : 1 / t ≤ (d : ℝ)) : upper t - lower d t ≤ 2 + 6*t := by
  have a : 1 / (d : ℝ) ≤ t := by
    have hd := (one_div_pos.mpr ht).trans_le h
    rw [div_le_iff₀ hd]
    simpa [mul_comm] using (div_le_iff₀ ht).mp h
  have b : 2*t ≤ sin (4*t) := by
    refine le_trans ?_ (mul_le_sin (by linarith) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
    nlinarith [pi_le_four]
  have c : 2*t / sin (4*t) ≤ 1/2 + 6*t^2 := by
    rw [div_le_iff₀ (sin4_pos ht hu)]
    linarith [sin_ge_sub_cube (by linarith : 0 ≤ 4*t),
      mul_le_mul_of_nonneg_left b (sq_nonneg t), pow_pos ht 3]
  rw [upper, lower, cap, ← sub_div, div_le_iff₀ ht]
  linarith

end Paper5.KnownA
end

/-! Two tree identities used to certify programs. -/
noncomputable section
open scoped ENNReal
namespace Paper5.KnownA

lemma tree_upper (D S : Path → ℝ) (hd : ∀ v, 0 ≤ D v) (hs : ∀ v, 0 ≤ S v)
    (step : ∀ v (F : Finset ℕ), S v + ∑ i ∈ F, D (i :: v) ≤ D v) :
    (∑' v, ENNReal.ofReal (S v)) ≤ ENNReal.ofReal (D []) := by
  have a := tree_bound (fun v => if v = [] then 0 else D v) S
    (fun v => if v = [] then D [] else 0)
    (fun v => by split <;> simp [hd]) hs (fun v => by split <;> simp [hd]) (by simp)
    (fun v F => by cases v with
      | nil => simpa using step [] F
      | cons i v => simpa using step (i :: v) F)
  simpa [apply_ite ENNReal.ofReal] using a

lemma path_sum (f : Path → ℝ≥0∞) : ∑' v, f v = f [] + ∑' v, ∑' i, f (i :: v) := by
  classical
  let g (p : Path × ℕ) : Path := p.2 :: p.1
  have inj : Function.Injective g := by
    rintro ⟨v,i⟩ ⟨w,j⟩ e
    simp [g] at e
    exact Prod.ext e.2 e.1
  let u := fun v : Path => if v = [] then (0 : ℝ≥0∞) else f v
  have sub : Function.support u ⊆ Set.range g := by
    intro v h
    cases v with
    | nil => exact False.elim (h (by simp [u]))
    | cons i v => exact ⟨(v,i), rfl⟩
  rw [ENNReal.tsum_eq_add_tsum_ite []]
  congr 1
  trans ∑' v, u v
  · apply tsum_congr
    intro v
    by_cases h : v = [] <;> simp [u, h]
  rw [← inj.tsum_eq sub, ENNReal.tsum_prod']
  simp [g, u]

lemma flow_sum (D S : Path → ℝ) (hd : ∀ v, 0 ≤ D v) (hs : ∀ v, 0 ≤ S v)
    (step : ∀ v, HasSum (fun i => D (i :: v)) (D v - S v))
    (finite : (∑' v, ENNReal.ofReal (D v)) ≠ ∞) :
    (∑' v, ENNReal.ofReal (S v)) = ENNReal.ofReal (D []) := by
  have e (v : Path) : ENNReal.ofReal (D v) =
      ENNReal.ofReal (S v) + ∑' i, ENNReal.ofReal (D (i :: v)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hd (i :: v)) (step v).summable,
      (step v).tsum_eq, ← ENNReal.ofReal_add (hs v) (by
        simpa using sum_le_hasSum ∅ (fun i _ => hd (i :: v)) (step v))]
    ring_nf
  have h := path_sum (fun v => ENNReal.ofReal (D v))
  have u : (∑' v, ∑' i, ENNReal.ofReal (D (i :: v))) ≠ ∞ := by
    intro he
    rw [he, add_top] at h
    exact finite h
  have a : (∑' v, ENNReal.ofReal (D v)) =
      ∑' v, (ENNReal.ofReal (S v) + ∑' i, ENNReal.ofReal (D (i :: v))) := tsum_congr e
  rw [ENNReal.tsum_add, h] at a
  exact (ENNReal.add_left_inj u).mp a.symm

end Paper5.KnownA
end

/-! Verification rules for a classical controller on a single register.
The two nonnegative budgets bound calls and total nodes, respectively. -/
noncomputable section
open scoped ENNReal InnerProductSpace
namespace Paper5.KnownA

variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def pay (s : Stage R R) (x : R) (k : Bool) : ℝ := if k then s.charge x else ‖x‖ ^ 2

structure Rule (A : Op R) (g : R) (s : Stage R R) (x : R) (y : ℕ → R)
    (b : Bool → ℝ) (c : ℕ → Bool → ℝ) : Prop where
  output : s.correct g x
  next : ∀ i, ∃ a : ℝ, s.child A x i = a • y i
  conserve : HasSum (fun i => ‖s.child A x i‖ ^ 2) (‖x‖ ^ 2 - s.stopped x)
  spend : ∀ k, HasSum (fun i => ‖s.child A x i‖ ^ 2 * c i k)
    (‖x‖ ^ 2 * b k - pay s x k)

omit [CompleteSpace R] in
lemma map_real (L : Op R) (r : ℝ) (x : R) : L (r • x) = r • L x :=
  map_smul (L.restrictScalars ℝ) r x

lemma child_scale (s : Stage R R) (A : Op R) (x : R) (r : ℝ) (i : ℕ) :
    s.child A (r • x) i = r • s.child A x i := by
  cases s <;> simp [Stage.child, apply_ite (fun y : R => r • y)]

lemma Rule.scale {A : Op R} {g : R} {s : Stage R R} {x : R} {y : ℕ → R}
    {b : Bool → ℝ} {c : ℕ → Bool → ℝ} (h : Rule A g s x y b c) (r : ℝ) :
    Rule A g s (r • x) y b c := by
  have hs : s.stopped (r • x) = ‖r‖ ^ 2 * s.stopped x := by
    cases s <;> simp [Stage.stopped, norm_smul, mul_pow]
  have hp (k) : pay s (r • x) k = ‖r‖ ^ 2 * pay s x k := by
    cases s <;> cases k <;> simp [pay, Stage.charge, norm_smul, mul_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := h.output
    cases s with
    | op => trivial
    | query => trivial
    | halt ρ =>
      change ρ (InnerProductSpace.rankOne ℂ g g) (r • x) = r • x
      rw [map_real, show ρ (InnerProductSpace.rankOne ℂ g g) x = x from e]
  · intro i
    obtain ⟨a,ha⟩ := h.next i
    exact ⟨r*a, by rw [child_scale, ha, mul_smul]⟩
  · simp only [child_scale, norm_smul, mul_pow, hs, ← mul_sub]
    exact h.conserve.mul_left _
  · intro k
    simp only [child_scale, norm_smul, mul_pow, hp, mul_assoc, ← mul_sub]
    exact (h.spend k).mul_left _

structure Controller (R S : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [CompleteSpace R] where
  entry : S
  action : S → Stage R R
  advance : S → ℕ → S

namespace Controller

variable (M : Controller R S)

def walk : Path → S
  | [] => M.entry
  | i :: v => M.advance (walk v) i

def alg (x : R) (hx : ‖x‖ = 1) : Algorithm R R :=
  ⟨x, hx, fun v => M.action (M.walk v)⟩

theorem verify {A : Op R} {g : R} (x : R) (hx : ‖x‖ = 1)
    (ray : S → R) (bill : S → Bool → ℝ) (pos : ∀ s k, 0 ≤ bill s k)
    (init : ray M.entry = x)
    (step : ∀ s, Rule A g (M.action s) (ray s) (fun i => ray (M.advance s i))
      (bill s) (fun i => bill (M.advance s i))) :
    (M.alg x hx).zeroError A g ∧ (M.alg x hx).cost A ≤ ENNReal.ofReal (bill M.entry true) ∧
    ((∃ K, ∀ v, bill (M.walk v) true ≤ K) →
      (M.alg x hx).cost A = ENNReal.ofReal (bill M.entry true)) := by
  let P := M.alg x hx
  let u := P.branch A
  have reach (v : Path) : ∃ a : ℝ, u v = a • ray (M.walk v) := by
    induction v with
    | nil => exact ⟨1, by rw [one_smul]; exact init.symm⟩
    | cons i v ih =>
      obtain ⟨a,ha⟩ := ih
      change ∃ z : ℝ, (M.action (M.walk v)).child A (u v) i = z • ray (M.advance (M.walk v) i)
      rw [ha]
      exact ((step _).scale a).next i
  have h (v : Path) : Rule A g (P.node v) (u v) (fun i => ray (M.walk (i :: v)))
      (bill (M.walk v)) (fun i => bill (M.walk (i :: v))) := by
    obtain ⟨a,ha⟩ := reach v
    rw [ha]
    exact (step _).scale a
  have bound (k : Bool) : (∑' v, ENNReal.ofReal (pay (P.node v) (u v) k)) ≤
      ENNReal.ofReal (bill M.entry k) := by
    let D (v : Path) := ‖u v‖ ^ 2 * bill (M.walk v) k
    have nn (v) : 0 ≤ D v := mul_nonneg (sq_nonneg _) (pos _ _)
    have root : D [] = bill M.entry k := by
      change ‖x‖ ^ 2 * bill M.entry k = _
      rw [hx, one_pow, one_mul]
    rw [← root]
    apply tree_upper D _ nn
    · intro v
      unfold pay
      cases P.node v <;> cases k <;> simp [Stage.charge]
    · intro v F
      have a : HasSum (fun i => D (i :: v)) (D v - pay (P.node v) (u v) k) := (h v).spend k
      linarith [sum_le_hasSum F (fun i _ => nn (i :: v)) a]
  have e : ‖u []‖ = 1 := hx
  have finite : (∑' v, ENNReal.ofReal (‖u v‖ ^ 2)) ≠ ∞ :=
    ne_of_lt ((bound false).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨?_, fun v => (h v).output⟩, bound true, ?_⟩
  · have eq := flow_sum (fun v => ‖u v‖ ^ 2) (fun v => (P.node v).stopped (u v))
      (fun v => sq_nonneg _) (fun v => by cases P.node v <;> simp [Stage.stopped])
      (fun v => (h v).conserve) finite
    rw [e, one_pow, ENNReal.ofReal_one] at eq
    exact eq
  · rintro ⟨K, hk⟩
    let D (v : Path) := ‖u v‖ ^ 2 * bill (M.walk v) true
    have f : (∑' v, ENNReal.ofReal (D v)) ≠ ∞ := by
      have ub : (∑' v, ENNReal.ofReal (D v)) ≤
          (∑' v, ENNReal.ofReal (‖u v‖ ^ 2)) * ENNReal.ofReal K := by
        rw [← ENNReal.tsum_mul_right]
        apply ENNReal.tsum_le_tsum
        intro v
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hk v) (sq_nonneg _))
      exact ne_of_lt (ub.trans_lt (ENNReal.mul_lt_top finite.lt_top ENNReal.ofReal_lt_top))
    have eq := flow_sum D (fun v => (P.node v).charge (u v))
      (fun v => mul_nonneg (sq_nonneg _) (pos _ _))
      (fun v => by cases P.node v <;> simp [Stage.charge])
      (fun v => (h v).spend true) f
    have root : D [] = bill M.entry true := by
      change ‖x‖ ^ 2 * bill M.entry true = _
      rw [hx, one_pow, one_mul]
    rw [root] at eq
    exact eq

end Controller
end Paper5.KnownA
end

noncomputable section
open InnerProductSpace
open scoped InnerProductSpace
namespace Paper5.KnownA

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

lemma oneSum (f : ℕ → ℝ) (h : ∀ i, i ≠ 0 → f i = 0) : HasSum f (f 0) := by
  convert hasSum_ite_eq (0 : ℕ) (f 0) using 1
  funext i
  by_cases hi : i = 0
  · subst i; simp
  simp [hi, h i hi]

lemma twoSum (f : ℕ → ℝ) (h : ∀ i, i ≠ 0 → i ≠ 1 → f i = 0) :
    HasSum f (f 0 + f 1) := by
  convert (hasSum_ite_eq (0 : ℕ) (f 0)).add (hasSum_ite_eq (1 : ℕ) (f 1)) using 1
  funext i
  by_cases h₀ : i = 0
  · subst i; simp
  by_cases h₁ : i = 1
  · subst i; simp
  simp [h₀, h₁, h i h₀ h₁]

def finish : Stage R R := .halt (StarAlgHom.id ℂ _)

def call (dir : Dir) : Stage R R := .query (Pi.evalStarAlgHom ℂ (fun _ => Op R) dir)

def gate (L : Op R) (unit : ∀ x, ‖L x‖ = ‖x‖) : Stage R R :=
  .op (fun i => if i = 0 then L else 0) (fun x => by
    simpa [unit] using oneSum (fun i : ℕ => ‖(if i = 0 then L else (0 : Op R)) x‖ ^ 2)
      (fun i hi => by simp [hi]))

def splitGate (L M : Op R) (unit : ∀ x, ‖L x‖ ^ 2 + ‖M x‖ ^ 2 = ‖x‖ ^ 2) : Stage R R :=
  .op (fun i => if i = 0 then L else if i = 1 then M else 0) (fun x => by
    rw [← unit x]
    simpa using twoSum
      (fun i : ℕ => ‖(if i = 0 then L else if i = 1 then M else (0 : Op R)) x‖ ^ 2)
      (fun i hi hj => by simp [hi,hj]))

namespace Rule
variable {A : Op R} {g x : R} {y : ℕ → R} {b : Bool → ℝ} {c : ℕ → Bool → ℝ}

lemma done (hg : ‖g‖ = 1) (hb : ∀ k, b k = if k then 0 else 1) :
    Rule A g finish g y b c := by
  refine ⟨?_, fun i => ⟨0, by simp [finish, Stage.child]⟩, ?_, ?_⟩
  · change rankOne ℂ g g g = g
    simp [inner_self_eq_norm_sq_to_K, hg]
  · simp [finish, Stage.child, Stage.stopped]
  · intro k
    cases k <;> simp [finish, Stage.child, Stage.charge, pay, hb]

lemma single {s : Stage R R} (hp : s.correct g x) (hs : s.stopped x = 0)
    (hy : s.child A x 0 = y 0) (hn : ‖y 0‖ = ‖x‖)
    (hz : ∀ i, i ≠ 0 → s.child A x i = 0)
    (hb : ∀ k, ‖x‖ ^ 2 * b k = pay s x k + ‖x‖ ^ 2 * c 0 k) :
    Rule A g s x y b c := by
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i; exact ⟨1, by rw [one_smul, hy]⟩
    · exact ⟨0, by rw [zero_smul, hz i hi]⟩
  · simpa only [hy, hn, hs, sub_zero] using oneSum (fun i => ‖s.child A x i‖ ^ 2)
      (fun i hi => by simp [hz i hi])
  · intro k
    rw [hb, add_sub_cancel_left]
    simpa only [hy, hn] using oneSum (fun i => ‖s.child A x i‖ ^ 2 * c i k)
      (fun i hi => by simp [hz i hi])

lemma query (dir : Dir) (hu : ∀ u, ‖useBox A dir u‖ = ‖u‖)
    (hy : useBox A dir x = y 0) (hb : ∀ k, b k = 1 + c 0 k) :
    Rule A g (call dir) x y b c := by
  refine single (by trivial) rfl ?_ (by rw [← hy, hu]) ?_ ?_
  · change (if (0 : ℕ) = 0 then useBox A dir x else 0) = y 0
    simpa using hy
  · intro i hi; simp [call, Stage.child, hi]
  · intro k; cases k <;> simp [call, pay, Stage.charge, hb, mul_add]

lemma free {L : Op R} {unit : ∀ u, ‖L u‖ = ‖u‖}
    (hy : L x = y 0) (hb : ∀ k, b k = (if k then 0 else 1) + c 0 k) :
    Rule A g (gate L unit) x y b c := by
  refine single (by trivial) rfl ?_ (by rw [← hy, unit]) ?_ ?_
  · simpa [gate, Stage.child] using hy
  · intro i hi; simp [gate, Stage.child, hi]
  · intro k; cases k <;> simp [gate, pay, Stage.charge, hb, mul_add]

lemma binary {L M : Op R} {unit : ∀ u, ‖L u‖ ^ 2 + ‖M u‖ ^ 2 = ‖u‖ ^ 2}
    {a z : ℝ} (hl : L x = a • y 0) (hm : M x = z • y 1)
    (hb : ∀ k, ‖x‖ ^ 2 * b k = (if k then 0 else ‖x‖ ^ 2) +
      (‖L x‖ ^ 2 * c 0 k + ‖M x‖ ^ 2 * c 1 k)) :
    Rule A g (splitGate L M unit) x y b c := by
  let s := splitGate L M unit
  have h0 : s.child A x 0 = L x := by simp [s, splitGate, Stage.child]
  have h1 : s.child A x 1 = M x := by simp [s, splitGate, Stage.child]
  have hz : ∀ i, i ≠ 0 → i ≠ 1 → s.child A x i = 0 :=
    fun i hi hj => by simp [s, splitGate, Stage.child, hi, hj]
  refine ⟨by trivial, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i; exact ⟨a, h0.trans hl⟩
    by_cases hj : i = 1
    · subst i; exact ⟨z, h1.trans hm⟩
    exact ⟨0, by rw [zero_smul]; exact hz i hi hj⟩
  · change HasSum (fun i => ‖s.child A x i‖ ^ 2) (‖x‖ ^ 2 - 0)
    rw [sub_zero, ← unit x]
    simpa only [h0, h1] using twoSum (fun i => ‖s.child A x i‖ ^ 2)
      (fun i hi hj => by simp [hz i hi hj])
  · intro k
    have p : pay s x k = if k then 0 else ‖x‖ ^ 2 := by cases k <;> rfl
    change HasSum (fun i => ‖s.child A x i‖ ^ 2 * c i k) (‖x‖ ^ 2 * b k - pay s x k)
    rw [hb, p, add_sub_cancel_left]
    simpa only [h0, h1] using twoSum (fun i => ‖s.child A x i‖ ^ 2 * c i k)
      (fun i hi hj => by simp [hz i hi hj])

end Rule
end Paper5.KnownA
end

/-! Projection filters and the two-dimensional Grover evolution for an arbitrary box. -/
noncomputable section
open Real InnerProductSpace
open scoped InnerProductSpace
namespace Paper5.KnownA

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]

def OrthProj (P : Op R) := ∀ x, ⟪x - P x, P x⟫_ℂ = 0
def filterOp (P : Op R) (r : ℝ) : Op R := 1 - P + r • P

lemma rank_proj {x : R} (h : ‖x‖ = 1) : OrthProj (rankOne ℂ x x) := by
  intro u
  have a : ⟪x, u - rankOne ℂ x x u⟫_ℂ = 0 := by
    simp [inner_self_eq_norm_sq_to_K, h]
  exact inner_eq_zero_symm.mp (by rw [rankOne_apply, inner_smul_left]; rw [rankOne_apply] at a; simp [a])

lemma filter_apply (P : Op R) (r : ℝ) (x : R) :
    filterOp P r x = (x - P x) + r • P x := rfl

lemma filter_norm {P : Op R} (hp : OrthProj P) (r : ℝ) (x : R) :
    ‖filterOp P r x‖ ^ 2 = ‖x - P x‖ ^ 2 + r ^ 2 * ‖P x‖ ^ 2 := by
  rw [filter_apply, norm_add_sq (𝕜 := ℂ), inner_smul_right_eq_smul, hp x, smul_zero,
    map_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma filter_total {P : Op R} (hp : OrthProj P) {r z : ℝ} (h : r ^ 2 + z ^ 2 = 1) (x : R) :
    ‖filterOp P r x‖ ^ 2 + ‖(z • P) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have a := norm_add_sq (𝕜 := ℂ) (x - P x) (P x)
  rw [sub_add_cancel, hp, map_zero] at a
  rw [filter_norm hp, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith [congrArg (fun u : ℝ => u * ‖P x‖ ^ 2) h]

lemma flip_norm {P : Op R} (hp : OrthProj P) (x : R) : ‖filterOp P (-1) x‖ = ‖x‖ := by
  have e := filter_total hp (r := -1) (z := 0) (by norm_num) x
  simp only [zero_smul, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at e
  nlinarith [norm_nonneg (filterOp P (-1) x), norm_nonneg x]

variable {d : ℕ} [NeZero d] {t : ℝ}

def flag (d : ℕ) : Op (Reg d) := ∑ j : Fin d, rankOne ℂ (target j) (target j)

omit [NeZero d] in
lemma flag_coord (x : Reg d) (b : Bool) (j : Fin d) :
    flag d x (b,j) = if b then x (true,j) else 0 := by
  change EuclideanSpace.proj (b,j) (flag d x) = _
  rw [flag, sum_apply, map_sum]
  cases b <;> simp [target, EuclideanSpace.inner_single_left, PiLp.single_apply]

omit [NeZero d] in
lemma flag_proj : OrthProj (flag d) := by
  intro x
  have e (j : Fin d) : ⟪target j, x - flag d x⟫_ℂ = 0 := by
    rw [target, EuclideanSpace.inner_single_left, PiLp.sub_apply, flag_coord]
    simp
  apply inner_eq_zero_symm.mp
  conv_lhs => lhs; rw [flag, sum_apply]
  rw [sum_inner]
  exact Finset.sum_eq_zero fun j _ => by rw [rankOne_apply, inner_smul_left, e, mul_zero]

def reverseStart (d : ℕ) [NeZero d] : Op (Reg d) :=
  -filterOp (rankOne ℂ (start d) (start d)) (-1)

lemma reverse_norm (x : Reg d) : ‖reverseStart d x‖ = ‖x‖ := by
  rw [reverseStart, neg_apply, norm_neg, flip_norm (rank_proj start_norm)]

namespace Box
variable (B : Box d t)

def ray (u : ℝ) := cos u • B.bad + sin u • B.good

lemma orth : ⟪B.bad, B.good⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  rintro ⟨b,j⟩ _
  cases b <;> simp [B.bad_flag, B.good_flag]

lemma ray_norm (u : ℝ) : ‖B.ray u‖ = 1 := by
  have h : ‖B.ray u‖ ^ 2 = 1 := by
    rw [ray, norm_add_sq (𝕜 := ℂ), inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      B.orth, smul_zero, smul_zero, map_zero]
    simp [norm_smul, B.bad_unit, B.good_unit, sq_abs, cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (B.ray u)]

lemma projected (u : ℝ) : flag d (B.ray u) = sin u • B.good := by
  ext ⟨b,j⟩
  rw [flag_coord]
  cases b <;> simp [ray, B.good_flag, B.bad_flag]

lemma flip (u : ℝ) : filterOp (flag d) (-1) (B.ray u) = B.ray (-u) := by
  rw [filter_apply, B.projected, ray, ray, sin_neg, cos_neg]
  module

lemma inv_norm (u : Reg d) : ‖star B.A u‖ = ‖u‖ :=
  unitary_norm (by rw [Unitary.mem_iff, star_star]; exact (Unitary.mem_iff.mp B.unit).symm) u

lemma undo (u : Reg d) : B.A (star B.A u) = u := by
  rw [← mul_apply_eq_comp, (Unitary.mem_iff.mp B.unit).2, one_apply_eq_self]

lemma inner_start (u : ℝ) : ⟪start d, star B.A (B.ray (-u))⟫_ℂ = (cos (t+u) : ℂ) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, B.prepare,
    ray, sin_neg, cos_neg]
  simp only [inner_add_left, inner_add_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    B.orth, inner_eq_zero_symm.mp B.orth, inner_self_eq_norm_sq_to_K, B.bad_unit,
    B.good_unit, Complex.real_smul, cos_add]
  push_cast
  ring

lemma grover (u : ℝ) :
    B.A (reverseStart d (star B.A (B.ray (-u)))) = B.ray (u + 2*t) := by
  simp only [reverseStart, neg_apply, filter_apply, rankOne_apply, B.inner_start,
    map_neg, map_add, map_sub, map_real, map_smul, B.undo, B.prepare]
  have c : cos (u+2*t) = 2 * cos (t+u) * cos t - cos u := by
    rw [show u+2*t = (t+u)+t by ring, cos_add, sin_add, cos_add]
    linear_combination -cos u * (sin_sq_add_cos_sq t)
  have s : sin (u+2*t) = 2 * cos (t+u) * sin t + sin u := by
    rw [show u+2*t = (t+u)+t by ring, sin_add, sin_add, cos_add]
    linear_combination sin u * (sin_sq_add_cos_sq t)
  rw [ray, ray, c, s, cos_neg, sin_neg]
  simp only [Complex.coe_smul]
  module

end Box
end Paper5.KnownA
end

/-! The uncontrolled loop starts at |0>, warms up and retries a single
Grover iterate on each failure. A controller state records only the number
of remaining iterates and the position within an iterate. -/
noncomputable section
open Real
namespace Paper5.KnownA.Loop

variable {t : ℝ} {d : ℕ} [NeZero d]

def damp (t : ℝ) :=
  attenuation t * sin (checkpoint t - 2*t) / sin (checkpoint t)

def click (t : ℝ) := √(1 - damp t ^ 2)

lemma damping (ht : 0 < t) (hu : t ≤ π/8) :
    damp t ^ 2 + click t ^ 2 = 1 ∧
    damp t * sin (checkpoint t) = attenuation t * sin (checkpoint t - 2*t) := by
  obtain ⟨hl,hr⟩ := checkpoint_range ht hu
  obtain ⟨p,q,_⟩ := atten_range ht hu
  have a : 0 < sin (checkpoint t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have b : 0 ≤ sin (checkpoint t - 2*t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c : sin (checkpoint t - 2*t) ≤ sin (checkpoint t) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h0 : 0 ≤ damp t := div_nonneg (mul_nonneg p.le b) a.le
  have h1 : damp t ≤ 1 := (div_le_one a).mpr ((mul_le_of_le_one_left b q.le).trans c)
  exact ⟨by rw [click, sq_sqrt (by nlinarith)]; ring, div_mul_cancel₀ _ a.ne'⟩

lemma fail_ray (B : Box d t) (ht : 0 < t) (hu : t ≤ π/8) :
    filterOp (flag d) (damp t) (B.ray (checkpoint t)) =
      attenuation t • B.ray (checkpoint t - 2*t) := by
  rw [filter_apply, B.projected, Box.ray, Box.ray, smul_add (attenuation t),
    smul_smul, smul_smul, smul_smul, (atten_range ht hu).2.2, (damping ht hu).2]
  abel

inductive Phase
  | load | iterate (n : ℕ) | back (n : ℕ) | reflect (n : ℕ) | forward (n : ℕ) | output
open Phase

def ctrl (d : ℕ) [NeZero d] (ht : 0 < t) (hu : t ≤ π/8) : Controller (Reg d) Phase where
  entry := load
  action
    | load => call .fwd
    | iterate 0 => splitGate (filterOp (flag d) (damp t)) (click t • flag d)
        (filter_total flag_proj (damping ht hu).1)
    | iterate (_+1) => gate (filterOp (flag d) (-1)) (flip_norm flag_proj)
    | back _ => call .inv
    | reflect _ => gate (reverseStart d) reverse_norm
    | forward _ => call .fwd
    | output => finish
  advance s i := match s with
    | load => iterate (warm t)
    | iterate 0 => if i = 0 then iterate 1 else output
    | iterate (n+1) => back n
    | back n => reflect n
    | reflect n => forward n
    | forward n => iterate n
    | output => output

def u (t : ℝ) (n : ℕ) := checkpoint t - 2 * (n : ℝ) * t

def state (B : Box d t) : Phase → Reg d
  | load => start d
  | iterate n => B.ray (u t n)
  | back n => B.ray (-(u t (n+1)))
  | reflect n => star B.A (B.ray (-(u t (n+1))))
  | forward n => reverseStart d (star B.A (B.ray (-(u t (n+1)))))
  | output => B.good

def reserve (t : ℝ) (n : ℕ) (k : Bool) :=
  if k then 2*n + 2 * attenuation t ^ 2 / (1 - attenuation t ^ 2)
  else 4*n + (2 + 3 * attenuation t ^ 2) / (1 - attenuation t ^ 2)

def fee (k : Bool) : ℝ := if k then 0 else 1

def bill (t : ℝ) : Phase → Bool → ℝ
  | load, k => 1 + reserve t (warm t) k
  | iterate n, k => reserve t n k
  | back n, k => 1 + (fee k + (1 + reserve t n k))
  | reflect n, k => fee k + (1 + reserve t n k)
  | forward n, k => 1 + reserve t n k
  | output, k => fee k

lemma bill_pos (ht : 0 < t) (hu : t ≤ π/8) (s : Phase) (k : Bool) : 0 ≤ bill t s k := by
  obtain ⟨p,q,_⟩ := atten_range ht hu
  have h : 0 < 1 - attenuation t ^ 2 := by nlinarith
  cases s <;> cases k <;> simp only [bill, fee, reserve, Bool.false_eq_true, ↓reduceIte] <;> positivity

lemma balance (ht : 0 < t) (hu : t ≤ π/8) (k : Bool) :
    reserve t 0 k = fee k +
      (attenuation t ^ 2 * reserve t 1 k + (1 - attenuation t ^ 2) * fee k) := by
  obtain ⟨p,q,_⟩ := atten_range ht hu
  have h : 0 < 1 - attenuation t ^ 2 := by nlinarith
  cases k <;> simp [fee, reserve] <;> field_simp <;> ring

lemma valid (B : Box d t) (ht : 0 < t) (hu : t ≤ π/8) (s : Phase) :
    Rule B.A B.good ((ctrl d ht hu).action s) (state B s)
      (fun i => state B ((ctrl d ht hu).advance s i))
      (bill t s) (fun i => bill t ((ctrl d ht hu).advance s i)) := by
  have f : ∀ x, ‖useBox B.A .fwd x‖ = ‖x‖ := unitary_norm B.unit
  cases s with
  | load =>
    refine Rule.query .fwd f ?_ (fun _ => rfl)
    change B.A (start d) = B.ray (u t (warm t))
    rw [show u t (warm t) = t by unfold u checkpoint; ring]
    exact B.prepare
  | back n => exact Rule.query .inv B.inv_norm rfl (fun _ => rfl)
  | reflect n => exact Rule.free (unit := reverse_norm) rfl (fun _ => rfl)
  | forward n =>
    refine Rule.query .fwd f ?_ (fun _ => rfl)
    change B.A (reverseStart d (star B.A (B.ray (-(u t (n+1)))))) = B.ray (u t n)
    rw [B.grover, show u t (n+1) + 2*t = u t n by unfold u; push_cast; ring]
  | output => exact Rule.done B.good_unit (fun _ => rfl)
  | iterate n =>
    cases n with
    | succ n =>
      refine Rule.free (unit := flip_norm flag_proj) (B.flip (u t (n+1))) ?_
      intro k
      change reserve t (n+1) k = fee k + bill t (back n) k
      cases k <;> simp [bill, reserve, fee] <;> ring
    | zero =>
      have r0 : u t 0 = checkpoint t := by simp [u]
      have r1 : u t 1 = checkpoint t - 2*t := by simp [u]
      have fail := fail_ray B ht hu
      refine Rule.binary (unit := filter_total flag_proj (damping ht hu).1) (a := attenuation t) (z := click t * sin (checkpoint t)) ?_ ?_ ?_
      · change filterOp (flag d) (damp t) (B.ray (u t 0)) = attenuation t • B.ray (u t 1)
        rwa [r0, r1]
      · change (click t • flag d) (B.ray (u t 0)) = _ • B.good
        rw [r0, smul_apply, B.projected, smul_smul]
      · intro k
        have n : ‖filterOp (flag d) (damp t) (B.ray (checkpoint t))‖ ^ 2 = attenuation t ^ 2 := by
          rw [fail, norm_smul, B.ray_norm, mul_one, Real.norm_eq_abs, sq_abs]
        have m := filter_total flag_proj (damping ht hu).1 (B.ray (checkpoint t))
        rw [n, B.ray_norm, one_pow] at m
        have z : ‖(click t • flag d) (B.ray (checkpoint t))‖ ^ 2 = 1 - attenuation t ^ 2 := by
          linarith
        change ‖B.ray (u t 0)‖ ^ 2 * reserve t 0 k = (if k then 0 else ‖B.ray (u t 0)‖ ^ 2) +
          (‖filterOp (flag d) (damp t) (B.ray (u t 0))‖ ^ 2 * reserve t 1 k +
            ‖(click t • flag d) (B.ray (u t 0))‖ ^ 2 * fee k)
        rw [r0, n, z, B.ray_norm, one_pow, one_mul]
        exact balance ht hu k

def algorithm (d : ℕ) [NeZero d] (ht : 0 < t) (hu : t ≤ π/8) :=
  (ctrl d ht hu).alg (start d) start_norm

def counter : Phase → ℕ
  | load => 0
  | iterate n | back n | reflect n | forward n => n
  | output => 0

lemma bounded (d : ℕ) [NeZero d] (ht : 0 < t) (hu : t ≤ π/8) :
    ∃ K, ∀ v, bill t ((ctrl d ht hu).walk v) true ≤ K := by
  have bound (v : Path) : counter ((ctrl d ht hu).walk v) ≤ warm t + 1 := by
    induction v with
    | nil => exact Nat.zero_le _
    | cons i v ih =>
      rw [Controller.walk]
      generalize (ctrl d ht hu).walk v = s at ih ⊢
      cases s with
      | iterate n =>
        cases n with
        | zero => by_cases hi : i = 0 <;> simp [ctrl, counter, hi]
        | succ n => simp [ctrl, counter] at ih ⊢; omega
      | load => exact Nat.le_succ _
      | output => exact Nat.zero_le _
      | back | reflect | forward => exact ih
  refine ⟨reserve t (warm t + 1) true + 2, fun v => ?_⟩
  have h : (counter ((ctrl d ht hu).walk v) : ℝ) ≤ (↑(warm t + 1 : ℕ) : ℝ) := by
    exact_mod_cast bound v
  have p : 0 ≤ reserve t (warm t + 1) true := bill_pos ht hu (iterate _) true
  generalize (ctrl d ht hu).walk v = s at h ⊢
  cases s <;> simp [bill, counter, reserve, fee] at h p ⊢ <;> linarith

theorem exact_cost (ht : 0 < t) (hu : t ≤ π/8) (B : Box d t) :
    (algorithm d ht hu).cost B.A = ENNReal.ofReal (loopCost t) := by
  have h := (ctrl d ht hu).verify (start d) start_norm (state B) (bill t) (bill_pos ht hu)
    rfl (valid B ht hu)
  have e : bill t load true = loopCost t := by simp [bill, reserve, loopCost, add_assoc]
  rw [← e]
  exact h.2.2 (bounded d ht hu)

/-- The exact expected cost given below Corollary A, in calls, including preparation. -/
theorem cost_formula (ht : 0 < t) (hu : t ≤ π/8) (B : Box d t) :
    (algorithm d ht hu).cost B.A = ENNReal.ofReal (1 + 2 * (warm t : ℝ) +
      2 * cos (checkpoint t) ^ 2 / (sin (4 * (warm t : ℝ) * t) * sin (2*t))) := by
  obtain ⟨hl,hr⟩ := checkpoint_range ht hu
  have p : 0 < cos (checkpoint t - 2*t) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have q : attenuation t ^ 2 * cos (checkpoint t - 2*t) ^ 2 = cos (checkpoint t) ^ 2 := by
    rw [← mul_pow, (atten_range ht hu).2.2]
  rw [exact_cost ht hu B, loopCost,
    show 4 * (warm t : ℝ) * t = 2*checkpoint t - 2*t by unfold checkpoint; ring,
    ← denom, ← q, show cos (checkpoint t - 2*t) ^ 2 -
      attenuation t ^ 2 * cos (checkpoint t - 2*t) ^ 2 =
      (1 - attenuation t ^ 2) * cos (checkpoint t - 2*t) ^ 2 by ring,
    ← mul_assoc 2, mul_div_mul_right _ _ (pow_ne_zero 2 p.ne')]

theorem certified (ht : 0 < t) (hu : t ≤ π/8) (B : Box d t) :
    (algorithm d ht hu).zeroError B.A B.good ∧
    (algorithm d ht hu).cost B.A ≤ ENNReal.ofReal (loopCost t) := by
  have h := (ctrl d ht hu).verify (start d) start_norm (state B) (bill t) (bill_pos ht hu)
    rfl (valid B ht hu)
  have e : bill t load true = loopCost t := by simp [bill, reserve, loopCost, add_assoc]
  rw [← e]
  exact ⟨h.1, h.2.1⟩

end Paper5.KnownA.Loop
end

/-! The two infima and the small-amplitude limit. -/
noncomputable section
open Real Filter Topology
open scoped ENNReal
namespace Paper5.KnownA

variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Stage.plain : Stage R H → Prop
  | .query ρ => ∃ b : Dir, b ≠ .idle ∧ ∃ ι : Op R →⋆ₐ[ℂ] Op H, ∀ f, ρ f = ι (f b)
  | _ => True

def Algorithm.uncontrolled (P : Algorithm R H) := ∀ v, (P.node v).plain

variable {d : ℕ} [NeZero d] {t : ℝ}

lemma call_plain (b : Dir) (h : b ≠ .idle) : (call b : Stage R R).plain := by
  refine ⟨b, ?_⟩
  exact And.intro h ⟨StarAlgHom.id ℂ _, fun _ => rfl⟩

lemma Loop.uncontrolled (d : ℕ) [NeZero d] (ht : 0 < t) (hu : t ≤ π/8) :
    (Loop.algorithm d ht hu).uncontrolled := by
  intro v
  change ((Loop.ctrl d ht hu).action ((Loop.ctrl d ht hu).walk v)).plain
  cases (Loop.ctrl d ht hu).walk v with
  | load | forward => exact call_plain .fwd (by intro e; cases e)
  | back => exact call_plain .inv (by intro e; cases e)
  | iterate n => cases n <;> trivial
  | reflect | output => trivial

/-- Allow arbitrary separable workspace and optionally restrict every call to one direction. -/
def prices (d : ℕ) [NeZero d] (t : ℝ) (plainOnly : Bool) : Set ℝ≥0∞ :=
  {z | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E) (P : Algorithm (Reg d) E),
    P.exactAt t ∧ (plainOnly = true → P.uncontrolled) ∧ P.worst t = z}

def opt (d : ℕ) [NeZero d] (a : ℝ) (plainOnly : Bool) : ℝ≥0∞ :=
  sInf (prices d (angle a) plainOnly)

lemma small_angle {a : ℝ} (_ha : 0 < a) (hu : a ≤ sin (π/8) ^ 2) :
    a < 1/2 ∧ angle a ≤ π/8 := by
  have h : 0 < sin (π/8) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have e : sin (π/8) < sin (π/4) := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  constructor
  · nlinarith [sin_sq_add_cos_sq (π/4), cq]
  · rw [angle, arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
    exact (sqrt_le_iff.mpr ⟨h.le, hu⟩)

lemma loop_strict (ht : 0 < t) (hu : t ≤ π/8) :
    ENNReal.ofReal (loopCost t) < ENNReal.ofReal (upper t) := by
  have p := sin4_pos ht hu
  exact (ENNReal.ofReal_lt_ofReal_iff (by unfold upper; positivity)).mpr (loop_upper ht hu)

theorem known_bounds (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (hu : a ≤ sin (π/8) ^ 2)
    (plainOnly : Bool) :
    ENNReal.ofReal (lower d (angle a)) ≤ opt d a plainOnly ∧
    opt d a plainOnly < ENNReal.ofReal (upper (angle a)) := by
  obtain ⟨al,tu⟩ := small_angle ha hu
  have ht := (angle_spec ha al).1
  let Q := Loop.algorithm d ht tu
  constructor
  · apply le_sInf
    rintro z ⟨E, nE, iE, cE, sE, P, he, _, rfl⟩
    exact (known_a P hd ha al he).1.trans (known_a P hd ha al he).2
  · have mem : Q.worst (angle a) ∈ prices d (angle a) plainOnly :=
      ⟨Reg d, inferInstance, inferInstance, inferInstance, inferInstance, Q,
        fun B => (Loop.certified ht tu B).1, fun _ => Loop.uncontrolled d ht tu, rfl⟩
    apply lt_of_le_of_lt (sInf_le mem)
    exact lt_of_le_of_lt (iSup_le fun B => (Loop.certified ht tu B).2) (loop_strict ht tu)

lemma scaled_lower (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (hu : a ≤ sin (π/8) ^ 2)
    (plainOnly : Bool) :
    sinc (angle a) * (cap - 1 / d) ≤ √a * (opt d a plainOnly).toReal ∧
    √a * (opt d a plainOnly).toReal ≤
      sinc (angle a) * (π/4 + (1/2) / sinc (4*angle a) + angle a) := by
  obtain ⟨al,tu⟩ := small_angle ha hu
  obtain ⟨ht,_,_⟩ := angle_spec ha al
  obtain ⟨l,u⟩ := known_bounds hd ha hu plainOnly
  have bl := ENNReal.toReal_mono (ne_of_lt (u.trans_le le_top)) l
  have bu := ENNReal.toReal_mono ENNReal.ofReal_ne_top u.le
  have p := sin4_pos ht tu
  have st : sin (angle a) = √a := sin_arcsin (by linarith [sqrt_nonneg a])
    (by nlinarith [sq_sqrt ha.le])
  rw [ENNReal.toReal_ofReal (lower_nn hd ht)] at bl
  rw [ENNReal.toReal_ofReal (by unfold upper; positivity)] at bu
  rw [sinc_of_ne_zero ht.ne', sinc_of_ne_zero (show 4 * angle a ≠ 0 by positivity), st]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bl (sqrt_nonneg _))
    unfold lower; ring
  · refine le_trans (mul_le_mul_of_nonneg_left bu (sqrt_nonneg _)) (le_of_eq ?_)
    unfold upper
    field_simp
    ring

theorem known_constant (d : ℝ → ℕ) [∀ a, NeZero (d a)]
    (hd : Tendsto d (𝓝[>] 0) atTop) (plainOnly : Bool) :
    Tendsto (fun a => √a * (opt (d a) a plainOnly).toReal)
      (𝓝[>] 0) (𝓝 (π / 4 + 1 / 2)) := by
  have ta : Tendsto angle (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous angle := continuous_arcsin.comp continuous_sqrt
    simpa [angle] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have sa : Tendsto (fun a => sinc (angle a)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using! (continuous_sinc.tendsto 0).comp ta
  have sb : Tendsto (fun a => sinc (4*angle a)) (𝓝[>] 0) (𝓝 1) := by
    have z : Tendsto (fun a => 4*angle a) (𝓝[>] 0) (𝓝 0) := by
      simpa using ta.const_mul 4
    simpa [Function.comp_def] using! (continuous_sinc.tendsto 0).comp z
  have sd : Tendsto (fun a => 1 / (d a : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hd
  have l := sa.mul ((tendsto_const_nhds (x := cap)).sub sd)
  have u := sa.mul (((tendsto_const_nhds (x := π/4)).add
    ((tendsto_const_nhds (x := (1:ℝ)/2)).div sb one_ne_zero)).add ta)
  simp only [one_mul, div_one, sub_zero, add_zero, cap] at l u
  have ev : ∀ᶠ a : ℝ in 𝓝[>] 0, 2 ≤ d a ∧ 0 < a ∧ a ≤ sin (π/8) ^ 2 := by
    have pos : 0 < sin (π/8) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    filter_upwards [hd.eventually (eventually_ge_atTop 2), self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (pow_pos pos 2))] with a b c e
    exact ⟨b,c,e⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    (ev.mono fun _ h => (scaled_lower h.1 h.2.1 h.2.2 plainOnly).1)
    (ev.mono fun _ h => (scaled_lower h.1 h.2.1 h.2.2 plainOnly).2)

end Paper5.KnownA
end

/-! Interface to the paper's notation: tensor-factor actions commute with
the control projections. Finite controls with repeated exponents need
not be merged before using this construction. -/
noncomputable section
open Real Filter Topology
open scoped ENNReal
namespace Paper5.KnownA

variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι]

structure Controls (R H ι : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [CompleteSpace R] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] where
  reg : Op R →⋆ₐ[ℂ] Op H
  proj : ι → Op H
  selfAdj : ∀ i, star (proj i) = proj i
  idem : ∀ i, proj i * proj i = proj i
  orth : ∀ i j, i ≠ j → proj i * proj j = 0
  partition : ∑ i, proj i = 1
  comm : ∀ i L, reg L * proj i = proj i * reg L

namespace Controls
variable (C : Controls R H ι)

def blocks (L : ι → Op R) := ∑ i, C.proj i * C.reg (L i)

lemma blocks_mul (L M : ι → Op R) : C.blocks (L * M) = C.blocks L * C.blocks M := by
  classical
  unfold blocks
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Pi.mul_apply, map_mul, ← mul_assoc (C.proj i * C.reg (L i)) (C.proj i),
      mul_assoc (C.proj i) _ (C.proj i),
      C.comm, ← mul_assoc (C.proj i) (C.proj i), C.idem, mul_assoc]
  · intro j _ ne
    rw [← mul_assoc, mul_assoc (C.proj i) _ (C.proj j), C.comm, ← mul_assoc,
      C.orth _ _ ne.symm, zero_mul, zero_mul]
  · simp

def representation : (ι → Op R) →⋆ₐ[ℂ] Op H where
  toFun := C.blocks
  map_one' := by simp [blocks, C.partition]
  map_zero' := by simp [blocks]
  map_add' := by intros; simp [blocks, mul_add, Finset.sum_add_distrib]
  map_mul' := C.blocks_mul
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change C.blocks (z • (1 : ι → Op R)) = _
    simp only [blocks, Pi.smul_apply, Pi.one_apply, map_smul, map_one, mul_smul_comm,
      mul_one, ← Finset.smul_sum, C.partition]
  map_star' L := by
    simp only [blocks, Pi.star_apply, map_star, star_sum, star_mul, C.selfAdj]
    simp_rw [← map_star, C.comm]

/-- The exact operator sum from equation (query), allowing a different
hidden label per block for the direct-sum version of Lemma 2 (lem:call). -/
theorem hidden_query {d : ℕ} [NeZero d] (C : Controls (Reg d) H ι)
    (b : ι → Dir) (j : ι → Fin d) :
    CallSpec (fun t => ∑ i, C.proj i * C.reg (useBox (hidden (j i) t).A (b i)))
      (∑ i, C.proj i * C.reg (signed (plane (start d) (target (j i))) (b i))) :=
  one_call C.representation b (fun i => plane (start d) (target (j i)))
    (fun i => plane_generator start_norm (target_norm (j i)) (start_target (j i)))

end Controls

def goodWeight {d : ℕ} [NeZero d] (A : Op (Reg d)) : ℝ := ‖flag d (A (start d))‖ ^ 2

lemma Box.weight {d : ℕ} [NeZero d] {t : ℝ} (B : Box d t) : goodWeight B.A = amplitude t := by
  unfold goodWeight
  rw [show B.A (start d) = B.ray t from B.prepare, B.projected, norm_smul, B.good_unit,
    mul_one, Real.norm_eq_abs, sq_abs]
  rfl

abbrev labels (n : ℕ) := 2 ^ (n - 1)

lemma labels_ge {n : ℕ} (hn : 2 ≤ n) : 2 ≤ labels n := by
  change 2 ≤ 2 ^ (n-1)
  calc
    2 = (2 : ℕ)^1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Theorem A with the qubit count as parameter. -/
theorem known_qubits {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) (hu : a < 1/2)
    (P : Algorithm (Reg (labels n)) H) (he : P.exactAt (angle a)) :
    ENNReal.ofReal ((π/4 + 1/2 - 1/(2:ℝ)^(n-1)) / angle a) ≤ P.average (angle a) ∧
    P.average (angle a) ≤ P.worst (angle a) := by
  simpa only [labels, Nat.cast_pow, Nat.cast_ofNat] using known_a P (labels_ge hn) ha hu he

/-- Corollary A, including the upper witness and an explicit additive error. -/
theorem corollary_a {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) (hu : a ≤ sin (π/8) ^ 2) :
    (∃ P : Algorithm (Reg (labels n)) (Reg (labels n)),
      P.uncontrolled ∧ P.exactAt (angle a) ∧ P.worst (angle a) < ENNReal.ofReal (upper (angle a))) ∧
    (∀ plainOnly, ENNReal.ofReal (lower (labels n) (angle a)) ≤ opt (labels n) a plainOnly ∧
      opt (labels n) a plainOnly < ENNReal.ofReal (upper (angle a))) ∧
    (1 / angle a ≤ (labels n : ℝ) →
      upper (angle a) - lower (labels n) (angle a) ≤ 2 + 6*angle a) := by
  obtain ⟨l,u⟩ := small_angle ha hu
  have p := (angle_spec ha l).1
  refine ⟨⟨Loop.algorithm _ p u, Loop.uncontrolled _ p u,
    fun B => (Loop.certified p u B).1, ?_⟩, known_bounds (labels_ge hn) ha hu, additive_gap p u⟩
  exact lt_of_le_of_lt (iSup_le fun B => (Loop.certified p u B).2) (loop_strict p u)

theorem constant_qubits (n : ℝ → ℕ) (hn : Tendsto n (𝓝[>] 0) atTop) (plainOnly : Bool) :
    Tendsto (fun a => √a * (opt (labels (n a)) a plainOnly).toReal)
      (𝓝[>] 0) (𝓝 (π / 4 + 1 / 2)) := by
  have hd : Tendsto (fun a => labels (n a)) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)).comp
      ((tendsto_sub_atTop_nat 1).comp hn)
  exact known_constant (fun a => labels (n a)) hd plainOnly

end Paper5.KnownA
end

noncomputable section
open Real
namespace Paper5.KnownA

variable {R H ι : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]

def Controls.select (b : ι → Dir) : (Dir → Op R) →⋆ₐ[ℂ] (ι → Op R) where
  toFun f i := f (b i)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def Controls.query (C : Controls R H ι) (b : ι → Dir) : Stage R H :=
  .query (C.representation.comp (Controls.select b))

lemma Controls.query_action (C : Controls R H ι) (b : ι → Dir) (A : Op R) (x : H) :
    (C.query b).child A x 0 = (∑ i, C.proj i * C.reg (useBox A (b i))) x := by
  change (if (0 : ℕ) = 0 then (C.representation.comp (Controls.select b)) (useBox A) x else 0) = _
  rfl

lemma angle_amplitude {t : ℝ} (h : 0 < t) (u : t < π/4) : angle (amplitude t) = t := by
  rw [angle, amplitude, sqrt_sq (sin_nonneg_of_nonneg_of_le_pi h.le (by linarith)),
    arcsin_sin (by linarith) (by linarith)]

lemma promise {d : ℕ} [NeZero d] {t : ℝ} (B : Box d t) (h : 0 < t) (u : t < π/4) :
    0 < goodWeight B.A ∧ goodWeight B.A < 1/2 ∧ angle (goodWeight B.A) = t ∧
      useBox B.A .inv * B.A = 1 ∧ B.A * useBox B.A .inv = 1 := by
  rw [B.weight]
  have z := sin_pos_of_pos_of_lt_pi h (by linarith)
  have eq := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π/2) ≤ t)
    (by linarith : π/4 ≤ π/2) u
  refine ⟨pow_pos z 2, ?_, angle_amplitude h u, Unitary.mem_iff.mp B.unit⟩
  unfold amplitude
  nlinarith [sin_sq_add_cos_sq (π/4), cq]

end Paper5.KnownA
end

/-! Two hidden labels. A recurrence on their difference vector replaces
the eigenvalue and convex hull argument in Proposition 4 (prop:d2). -/
noncomputable section
open Real Filter Topology
namespace Paper5.KnownA.Two

def phaseCos (t : ℝ) := (cos t ^ 2 + 2 * cos t - 1) / 2
def phase (t : ℝ) := arccos (phaseCos t)
def calls (t : ℝ) : ℕ := ⌈π / (2 * phase t)⌉₊

variable {t : ℝ}

lemma phase_spec (h : 0 < t) (u : t < π/4) :
    0 < phase t ∧ phase t < π ∧ cos (phase t) = phaseCos t := by
  have a : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have b : cos t < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : t ≤ π) h
  have p : -1 < phaseCos t := by unfold phaseCos; nlinarith
  have q : phaseCos t < 1 := by unfold phaseCos; nlinarith
  exact ⟨arccos_pos.mpr q, arccos_lt_pi.mpr p, cos_arccos p.le q.le⟩

lemma calls_range (h : 0 < t) (u : t < π/4) :
    π / (2 * phase t) ≤ (calls t : ℝ) ∧ (calls t : ℝ) < π / (2 * phase t) + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by have := (phase_spec h u).1; positivity)⟩

lemma cosine_sign (h : 0 < t) (u : t < π/4) : cos (calls t * phase t) ≤ 0 := by
  obtain ⟨p,q,_⟩ := phase_spec h u
  obtain ⟨l,r⟩ := calls_range h u
  rw [div_le_iff₀ (by positivity)] at l
  have z := (lt_div_iff₀ (by positivity : 0 < 2 * phase t)).mp
    (show (calls t : ℝ) - 1 < π / (2 * phase t) by linarith)
  exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

lemma half_phase (h : 0 < t) (u : t < π/4) :
    sin (phase t / 2) = sin (t/2) * √((3 + cos t)/2) := by
  obtain ⟨p,q,c⟩ := phase_spec h u
  have a := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ phase t / 2) (by linarith)
  have b := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t / 2) (by linarith)
  have z (x : ℝ) : cos x = 1 - 2 * sin (x/2) ^ 2 := by
    have v := cos_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at v
    linarith [sin_sq_add_cos_sq (x/2)]
  apply (sq_eq_sq₀ a (mul_nonneg b (sqrt_nonneg _))).mp
  rw [mul_pow, sq_sqrt (by linarith [neg_one_le_cos t])]
  unfold phaseCos at c
  linear_combination (z (phase t) - c) / 2 - (3 + cos t) / 4 * z t

theorem phase_limit : Tendsto (fun t => phase t / t) (𝓝[>] 0) (𝓝 (√2)) := by
  have tp : Tendsto phase (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous phase := by unfold phase phaseCos; fun_prop
    simpa [phase, phaseCos] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have a : Tendsto (fun t : ℝ => sinc (t / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using! (continuous_sinc.tendsto (0/2)).comp (id0.div_const 2)
  have b : Tendsto (fun t => sinc (phase t / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using! (continuous_sinc.tendsto (0/2)).comp (tp.div_const 2)
  have c : Tendsto (fun t => √((3 + cos t)/2)) (𝓝[>] 0) (𝓝 (√2)) := by
    have ct : Continuous (fun x : ℝ => √((3 + cos x)/2)) := by fun_prop
    convert (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) using 2
    norm_num
  have r := (a.mul c).div b one_ne_zero
  rw [one_mul, div_one] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by linarith [pi_pos] : (0 : ℝ) < π/4))] with t h u
  change 0 < t at h
  have p := (phase_spec h u).1
  have q := sinc_pos (show |phase t / 2| < π by rw [abs_of_pos (by positivity)]; linarith [(phase_spec h u).2.1])
  simp only [Pi.div_apply]
  rw [div_eq_iff q.ne', sinc_of_ne_zero (by positivity : t/2 ≠ 0),
    sinc_of_ne_zero (by positivity : phase t/2 ≠ 0), half_phase h u]
  field_simp

theorem calls_limit : Tendsto (fun t : ℝ => t * calls t) (𝓝[>] 0) (𝓝 (π / (2 * √2))) := by
  have v := (tendsto_const_nhds (x := π)).div (phase_limit.const_mul 2) (by positivity)
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have w := v.add id0
  rw [add_zero] at w
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < π/4 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by linarith [pi_pos] : (0 : ℝ) < π/4))] with t a b
    exact ⟨a,b⟩
  have eq (t : ℝ) : π / (2 * (phase t / t)) = t * (π / (2 * phase t)) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, mul_comm π, mul_div_assoc]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v w
  · filter_upwards [ev] with t ht
    simp only [Pi.div_apply, eq]
    exact mul_le_mul_of_nonneg_left (calls_range ht.1 ht.2).1 ht.1.le
  · filter_upwards [ev] with t ht
    simp only [Pi.div_apply, eq]
    linarith [mul_lt_mul_of_pos_left (calls_range ht.1 ht.2).2 ht.1]

end Paper5.KnownA.Two
end

noncomputable section
open Real InnerProductSpace
open scoped InnerProductSpace
namespace Paper5.KnownA.Two

abbrev E := Reg 2
abbrev s := start 2
abbrev a := target (0 : Fin 2)
abbrev b := target (1 : Fin 2)
def v : E := a - b
def spare : E := EuclideanSpace.single (false,1) 1

lemma ab : ⟪a,b⟫_ℂ = 0 := targets_orth (by decide)
lemma ba : ⟪b,a⟫_ℂ = 0 := inner_eq_zero_symm.mp ab
lemma sv : ⟪s,v⟫_ℂ = 0 := by simp [s,v,a,b]

lemma plane_fixed {x y z : E} (hx : ⟪x,z⟫_ℂ = 0) (hy : ⟪y,z⟫_ℂ = 0) (t : ℝ) :
    rot (plane x y) t z = z := by
  have e : plane x y z = 0 := by simp [plane,hx,hy]
  simp [rot,sq,mul_apply_eq_comp,e]

def A (i : Fin 2) (t : ℝ) : Op E := (hidden i t).A

lemma A_unit (i : Fin 2) (t : ℝ) : A i t ∈ unitary (Op E) := (hidden i t).unit

lemma starA (i : Fin 2) (t : ℝ) : star (A i t) = A i (-t) := by
  have g := plane_generator start_norm (target_norm i) (start_target i)
  change star (rot (plane s (target i)) t) = rot (plane s (target i)) (-t)
  rw [← g.exp_eq, ← g.exp_eq, NormedSpace.star_exp, star_smul, star_trivial, g.skew,
    smul_neg, neg_smul]

lemma As (i : Fin 2) (t : ℝ) : A i t s = cos t • s + sin t • target i := (hidden i t).prepare

lemma At (i : Fin 2) (t : ℝ) : A i t (target i) = -sin t • s + cos t • target i := by
  change rot (plane s (target i)) t (target i) = _
  simp only [rot, sq, add_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp,
    plane_w (target_norm i) (start_target i), map_neg, plane_s start_norm (start_target i)]
  module

lemma other {i j : Fin 2} (h : i ≠ j) (t : ℝ) : A i t (target j) = target j :=
  plane_fixed (start_target j) (targets_orth h) t

def rel (t : ℝ) : Op E := star (A 0 t) * A 1 t

lemma rel_unit (t : ℝ) : rel t ∈ unitary (Op E) := by
  have h : star (A 0 t) ∈ unitary (Op E) := by rw [starA]; exact A_unit _ _
  exact (unitary (Op E)).mul_mem h (A_unit _ _)

lemma image_v (t : ℝ) : rel t v =
    (sin t + sin t*cos t) • s + (cos t - sin t ^ 2) • a - cos t • b := by
  rw [rel, starA, mul_apply_eq_comp, v, map_sub, other (show (1 : Fin 2) ≠ 0 by decide), At,
    map_sub, map_add, map_real, map_real, other (show (0 : Fin 2) ≠ 1 by decide), As, At,
    sin_neg, cos_neg]
  unfold a b
  module

lemma adj_image_v (t : ℝ) : star (rel t) v =
    -(sin t + sin t*cos t) • s + cos t • a - (cos t - sin t ^ 2) • b := by
  rw [rel, star_mul, star_star, starA, mul_apply_eq_comp, v, map_sub,
    other (show (0 : Fin 2) ≠ 1 by decide), At, map_sub,
    map_add, map_real, map_real, other (show (1 : Fin 2) ≠ 0 by decide), As, At, sin_neg, cos_neg]
  unfold a b
  module

lemma recurrence (t : ℝ) : rel t v + star (rel t) v = (2 * phaseCos t) • v := by
  rw [image_v, adj_image_v, v, phaseCos, show cos t ^ 2 = 1 - sin t ^ 2 by
    linarith [sin_sq_add_cos_sq t]]
  module

lemma step2 (t : ℝ) (n : ℕ) :
    (rel t ^ (n+2)) v = (2 * phaseCos t) • (rel t ^ (n+1)) v - (rel t ^ n) v := by
  have e := congrArg (fun x => (rel t ^ (n+1)) x) (recurrence t)
  have h : rel t ^ (n+1) * star (rel t) = rel t ^ n := by
    rw [pow_succ, mul_assoc, (Unitary.mem_iff.mp (rel_unit t)).2, mul_one]
  change (rel t ^ (n+1)) (rel t v + star (rel t) v) =
    (rel t ^ (n+1)) ((2 * phaseCos t) • v) at e
  rw [map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp, h, ← pow_succ, map_real] at e
  exact eq_sub_of_add_eq e

lemma vv : ⟪v,v⟫_ℂ = 2 := by
  have aa : ‖a‖ = 1 := target_norm _
  have bb : ‖b‖ = 1 := target_norm _
  rw [v, inner_sub_left, inner_sub_right, inner_sub_right, ab, ba,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, aa, bb]
  norm_num

lemma v1 (t : ℝ) : ⟪v,rel t v⟫_ℂ = ((2 * phaseCos t : ℝ) : ℂ) := by
  have va : ⟪v,a⟫_ℂ = 1 := by
    rw [v, inner_sub_left, ba, inner_self_eq_norm_sq_to_K, target_norm]; norm_num
  have vb : ⟪v,b⟫_ℂ = -1 := by
    rw [v, inner_sub_left, ab, inner_self_eq_norm_sq_to_K, target_norm]; norm_num
  rw [image_v, inner_sub_right, inner_add_right, inner_smul_right_eq_smul,
    inner_smul_right_eq_smul, inner_smul_right_eq_smul, va, vb, inner_eq_zero_symm.mp sv,
    phaseCos, show cos t ^ 2 = 1 - sin t ^ 2 by linarith [sin_sq_add_cos_sq t]]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma cos_rec (p : ℝ) (n : ℕ) : 2*cos ((↑(n+2 : ℕ) : ℝ)*p) =
    2 * cos p * (2 * cos ((↑(n+1 : ℕ) : ℝ)*p)) - 2 * cos (n*p) := by
  push_cast
  have h := cos_add_cos (((n:ℝ)+2)*p) (n*p)
  rw [show (((n:ℝ)+2)*p + n*p)/2 = (n+1)*p by ring,
    show (((n:ℝ)+2)*p - n*p)/2 = p by ring] at h
  linarith

lemma moments {t : ℝ} (h : 0 < t) (u : t < π/4) (n : ℕ) :
    ⟪v,(rel t ^ n) v⟫_ℂ = ((2 * cos (n * phase t) : ℝ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, one_apply_eq_self, vv]; norm_num
  | one => simp [v1, (phase_spec h u).2.2]
  | more n ih ih' =>
    rw [step2, inner_sub_right, inner_smul_right_eq_smul, ih', ih, cos_rec, (phase_spec h u).2.2]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub]

lemma spare_unit : ‖spare‖ = 1 := by simp [spare, PiLp.norm_single]

lemma spare_orth : ⟪spare,v⟫_ℂ = 0 := by
  simp [spare, v, a, b, target, EuclideanSpace.inner_single_left]

lemma fixed (t : ℝ) (n : ℕ) : (rel t ^ n) spare = spare := by
  have e (i : Fin 2) (r : ℝ) : A i r spare = spare :=
    plane_fixed (x := s) (y := target i)
      (by simp [s, start, spare, EuclideanSpace.inner_single_left])
      (by simp [target, spare, EuclideanSpace.inner_single_left]) r
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, rel, starA, mul_apply_eq_comp, e, e]

lemma spare_moment (t : ℝ) (n : ℕ) : ⟪spare,(rel t ^ n) v⟫_ℂ = 0 := by
  have e : star (rel t ^ n) spare = spare := by
    calc
      _ = star (rel t ^ n) ((rel t ^ n) spare) := by rw [fixed]
      _ = _ := by rw [← mul_apply_eq_comp,
        (Unitary.mem_iff.mp ((unitary (Op E)).pow_mem (rel_unit t) n)).1, one_apply_eq_self]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, e, spare_orth]

def raw (t : ℝ) := v + √(-(2 * cos (calls t * phase t))) • spare
def seed (t : ℝ) := ‖raw t‖⁻¹ • raw t

lemma seed_unit (t : ℝ) : ‖seed t‖ = 1 := by
  have hz : raw t ≠ 0 := by
    intro h
    have e : ⟪v,raw t⟫_ℂ = 2 := by
      rw [raw, inner_add_right, vv, inner_smul_right_eq_smul, inner_eq_zero_symm.mp spare_orth,
        smul_zero, add_zero]
    rw [h, inner_zero_right] at e
    norm_num at e
  rw [seed, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem distinguish {t : ℝ} (h : 0 < t) (u : t < π/4) :
    ⟪seed t,(rel t ^ calls t) (seed t)⟫_ℂ = 0 := by
  have e : ⟪raw t,(rel t ^ calls t) (raw t)⟫_ℂ = 0 := by
    rw [raw, map_add, map_real, fixed]
    simp only [inner_add_left, inner_add_right, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul, moments h u, spare_moment, inner_eq_zero_symm.mp spare_orth,
      inner_self_eq_norm_sq_to_K, spare_unit, Complex.real_smul]
    have p : 0 ≤ -(2 * cos (calls t * phase t)) := by linarith [cosine_sign h u]
    have sq := congrArg Complex.ofReal (sq_sqrt p)
    push_cast at sq ⊢
    linear_combination sq
  rw [seed, map_real, inner_smul_left_eq_smul, inner_smul_right_eq_smul, e, smul_zero, smul_zero]

end Paper5.KnownA.Two
end

/-! The last free instrument measures two orthogonal rays and resets the
register to the appropriate label. Outcome 2 covers the unused complement. -/
noncomputable section
open InnerProductSpace Real
open scoped InnerProductSpace
namespace Paper5.KnownA.Two

def instrument (x y : E) (i : ℕ) : Op E :=
  if i = 0 then rankOne ℂ a x else
  if i = 1 then rankOne ℂ b y else
  if i = 2 then (1 - rankOne ℂ y y) * (1 - rankOne ℂ x x) else 0

lemma split_ray {x g : E} (hx : ‖x‖ = 1) (hg : ‖g‖ = 1) (z : E) :
    ‖rankOne ℂ g x z‖ ^ 2 + ‖(1 - rankOne ℂ x x : Op E) z‖ ^ 2 = ‖z‖ ^ 2 := by
  have p := norm_add_sq (𝕜 := ℂ) (z - rankOne ℂ x x z) (rankOne ℂ x x z)
  rw [sub_add_cancel, rank_proj hx z, map_zero] at p
  have eq : ‖rankOne ℂ g x z‖ = ‖rankOne ℂ x x z‖ := by
    simp only [rankOne_apply, norm_smul, hg, hx]
  rw [eq, sub_apply, one_apply_eq_self]
  linarith

lemma instrument_total {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (orth : ⟪x,y⟫_ℂ = 0) (z : E) :
    HasSum (fun i => ‖instrument x y i z‖ ^ 2) (‖z‖ ^ 2) := by
  let f (i : ℕ) := ‖instrument x y i z‖ ^ 2
  have e : ‖z‖ ^ 2 = f 0 + f 1 + f 2 := by
    have e₁ := split_ray hx (show ‖a‖ = 1 from target_norm _) z
    have e₂ := split_ray hy (show ‖b‖ = 1 from target_norm _) ((1 - rankOne ℂ x x : Op E) z)
    have v : rankOne ℂ b y ((1 - rankOne ℂ x x : Op E) z) = rankOne ℂ b y z := by
      rw [sub_apply, one_apply_eq_self, map_sub]
      simp [inner_eq_zero_symm.mp orth]
    rw [v] at e₂
    change ‖z‖ ^ 2 = ‖rankOne ℂ a x z‖ ^ 2 + ‖rankOne ℂ b y z‖ ^ 2 +
      ‖(1 - rankOne ℂ y y : Op E) ((1 - rankOne ℂ x x : Op E) z)‖ ^ 2
    linarith
  change HasSum f _
  rw [e]
  convert ((hasSum_ite_eq (0 : ℕ) (f 0)).add (hasSum_ite_eq (1 : ℕ) (f 1))).add
    (hasSum_ite_eq (2 : ℕ) (f 2)) using 1
  funext i
  by_cases h0 : i = 0
  · subst i; simp
  by_cases h1 : i = 1
  · subst i; simp
  by_cases h2 : i = 2
  · subst i; simp
  simp [f, instrument, h0, h1, h2]

lemma picks {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (orth : ⟪x,y⟫_ℂ = 0) (i : ℕ) :
    instrument x y i x = (if i = 0 then a else 0) ∧
    instrument x y i y = (if i = 1 then b else 0) := by
  unfold instrument
  split_ifs <;> simp_all [mul_apply_eq_comp, inner_eq_zero_symm.mp orth,
    inner_self_eq_norm_sq_to_K]

def second (t : ℝ) := (rel t ^ calls t) (seed t)

lemma second_unit (t : ℝ) : ‖second t‖ = 1 := by
  rw [second, unitary_norm ((unitary (Op E)).pow_mem (rel_unit t) _), seed_unit]

def undoFirst (t : ℝ) := star (A 0 t)

lemma undo_norm (t : ℝ) (x : E) : ‖undoFirst t x‖ = ‖x‖ := (hidden 0 t).inv_norm x

inductive State
  | fire (n : ℕ) | undo (n : ℕ) | report
open State

variable {t : ℝ}

def machine (h : 0 < t) (u : t < π/4) : Controller E State where
  entry := fire (calls t)
  action
    | fire 0 => .op (instrument (seed t) (second t))
        (instrument_total (seed_unit t) (second_unit t) (distinguish h u))
    | fire (_+1) => call .fwd
    | undo _ => gate (undoFirst t) (undo_norm t)
    | report => finish
  advance s _ := match s with
    | fire 0 => report
    | fire (n+1) => undo n
    | undo n => fire n
    | report => report

def roundOp (t : ℝ) (j : Fin 2) := undoFirst t * A j t

lemma round_unit (t : ℝ) (j : Fin 2) : roundOp t j ∈ unitary (Op E) := by
  rw [roundOp, undoFirst, starA]
  exact (unitary (Op E)).mul_mem (A_unit _ _) (A_unit _ _)

def last (t : ℝ) (j : Fin 2) := (roundOp t j ^ calls t) (seed t)

/-- Describe a point by its number of remaining alternations. -/
def before (t : ℝ) (j : Fin 2) (n : ℕ) := (star (roundOp t j) ^ n) (last t j)

lemma first_state (t : ℝ) (j : Fin 2) : before t j (calls t) = seed t := by
  rw [before, last, ← star_pow, ← mul_apply_eq_comp,
    (Unitary.mem_iff.mp ((unitary (Op E)).pow_mem (round_unit t j) _)).1, one_apply_eq_self]

lemma forward_step (t : ℝ) (j : Fin 2) (n : ℕ) :
    undoFirst t (A j t (before t j (n+1))) = before t j n := by
  rw [← mul_apply_eq_comp, ← roundOp, before, pow_succ', mul_apply_eq_comp (star (roundOp t j)),
    ← mul_apply_eq_comp, (Unitary.mem_iff.mp (round_unit t j)).2, one_apply_eq_self]
  rfl

lemma labeled (h : 0 < t) (u : t < π/4) (j : Fin 2) (i : ℕ) :
    ∃ r : ℝ, instrument (seed t) (second t) i (before t j 0) = r • target j := by
  have p := picks (seed_unit t) (second_unit t) (distinguish h u) i
  rw [before, pow_zero, one_apply_eq_self]
  fin_cases j
  · have e : last t 0 = seed t := by
      rw [last, roundOp, undoFirst, (Unitary.mem_iff.mp (A_unit 0 t)).1, one_pow, one_apply_eq_self]
    change ∃ r : ℝ, instrument (seed t) (second t) i (last t 0) = r • a
    rw [e, p.1]
    split
    · exact ⟨1, (one_smul ℝ _).symm⟩
    · exact ⟨0, (zero_smul ℝ _).symm⟩
  · change ∃ r : ℝ, instrument (seed t) (second t) i (second t) = r • b
    rw [p.2]
    split
    · exact ⟨1, (one_smul ℝ _).symm⟩
    · exact ⟨0, (zero_smul ℝ _).symm⟩

def ray (t : ℝ) (j : Fin 2) : State → E
  | fire n => before t j n
  | undo n => A j t (before t j (n+1))
  | report => target j

def budget : State → Bool → ℝ
  | fire n, k => if k then n else 2*(n : ℝ) + 2
  | undo n, k => if k then n else 2*(n : ℝ) + 3
  | report, k => if k then 0 else 1

lemma correct (h : 0 < t) (u : t < π/4) (j : Fin 2) (s : State) :
    Rule (A j t) (target j) ((machine h u).action s) (ray t j s)
      (fun i => ray t j ((machine h u).advance s i))
      (budget s) (fun i => budget ((machine h u).advance s i)) := by
  cases s with
  | report => exact Rule.done (target_norm _) (fun _ => rfl)
  | undo n =>
    refine Rule.free (unit := undo_norm t) (forward_step t j n) ?_
    intro k
    cases k <;> simp [machine, budget]
    ring
  | fire n =>
    cases n with
    | succ n =>
      refine Rule.query .fwd (unitary_norm (A_unit j t)) rfl ?_
      intro k
      cases k <;> simp [machine, budget] <;> ring
    | zero =>
      have e := instrument_total (seed_unit t) (second_unit t) (distinguish h u) (before t j 0)
      refine ⟨by trivial, labeled h u j, ?_, ?_⟩
      · simpa only [machine, Stage.child, Stage.stopped, ray, sub_zero] using e
      · intro k
        cases k
        · simpa [machine, budget, ray, pay, Stage.child, show ∀ x : ℝ, x * 2 - x = x by
            intro x; ring] using e
        · simp [machine, budget, ray, pay, Stage.child, Stage.charge]

def algorithm (h : 0 < t) (u : t < π/4) := (machine h u).alg (seed t) (seed_unit t)

lemma exact_output (h : 0 < t) (u : t < π/4) (j : Fin 2) :
    (algorithm h u).zeroError (A j t) (target j) :=
  ((machine h u).verify (seed t) (seed_unit t) (ray t j) budget
    (by intro s k; cases s <;> cases k <;> simp [budget] <;> positivity)
    (first_state t j) (correct h u j)).1

end Paper5.KnownA.Two
end

noncomputable section
open Real
namespace Paper5.KnownA
variable {R H : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Stage.toll : Stage R H → ℕ
  | .query _ => 1
  | _ => 0

def Stage.isHalt : Stage R H → Prop
  | .halt _ => True
  | _ => False

def Algorithm.count (P : Algorithm R H) : Path → ℕ
  | [] => 0
  | _ :: v => P.count v + (P.node v).toll

/-- Applies even to padded paths of probability zero. -/
def Algorithm.fixed (P : Algorithm R H) (N : ℕ) : Prop :=
  ∀ v, (P.node v).isHalt → P.count v = N

namespace Two
open State

def remaining : State → ℕ
  | fire n | undo n => n
  | report => 0

variable {t : ℝ}

lemma count_invariant (h : 0 < t) (u : t < π/4) (v : Path) :
    (algorithm h u).count v + remaining ((machine h u).walk v) = calls t := by
  have cons (s : State) (i : ℕ) :
      ((machine h u).action s).toll + remaining ((machine h u).advance s i) = remaining s := by
    cases s with
    | fire n =>
      cases n <;> simp [machine, remaining, Stage.toll, call, Nat.add_comm]
    | undo n => simp [machine, gate, remaining, Stage.toll]
    | report => rfl
  induction v with
  | nil => exact Nat.zero_add _
  | cons i v ih =>
    rw [Algorithm.count, Controller.walk, Nat.add_assoc]
    change (algorithm h u).count v + (((machine h u).action ((machine h u).walk v)).toll +
      remaining ((machine h u).advance ((machine h u).walk v) i)) = _
    rw [cons]
    exact ih

lemma count_fixed (h : 0 < t) (u : t < π/4) : (algorithm h u).fixed (calls t) := by
  intro v hv
  change ((machine h u).action ((machine h u).walk v)).isHalt at hv
  have e := count_invariant h u v
  generalize (machine h u).walk v = z at hv e
  cases z with
  | report => simpa [remaining] using e
  | undo n => exact False.elim hv
  | fire n => cases n <;> exact False.elim hv

theorem two_labels (h : 0 < t) (u : t < π/4) :
    ∃ P : Algorithm (Reg 2) (Reg 2), P.fixed ⌈π / (2 * phase t)⌉₊ ∧
      ∀ j : Fin 2, P.zeroError (hidden j t).A (target j) :=
  ⟨algorithm h u, count_fixed h u, exact_output h u⟩

end Two
end Paper5.KnownA
end

noncomputable section
open Real
namespace Paper5.KnownA.Two
open State

def left (q : State) : ℕ :=
  match q with
  | fire n => 2*n + 1
  | undo n => 2*n + 2
  | report => 0

variable {t : ℝ}

lemma duration (h : 0 < t) (u : t < π/4) (v : Path) :
    left ((machine h u).walk v) = 2*calls t + 1 - v.length := by
  have next (q : State) (i : ℕ) :
      left ((machine h u).advance q i) = left q - 1 := by
    cases q with
    | fire n =>
      cases n <;> simp [machine, left]
      omega
    | undo n => simp [machine, left]
    | report => rfl
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [Controller.walk, next, ih, List.length_cons]
    omega

lemma all_paths (h : 0 < t) (u : t < π/4) (v : Path) :
    (algorithm h u).count v ≤ calls t ∧
    (((algorithm h u).node v).isHalt ↔ 2*calls t + 1 ≤ v.length) := by
  refine ⟨Nat.le.intro (count_invariant h u v), ?_⟩
  have e (q : State) : ((machine h u).action q).isHalt ↔ left q = 0 := by
    cases q with
    | fire n => cases n <;> simp [machine, left, Stage.isHalt, call]
    | undo n => simp [machine, left, Stage.isHalt, gate]
    | report => simp [machine, left, Stage.isHalt, finish]
  rw [← Nat.sub_eq_zero_iff_le, ← duration h u v]
  exact e _

lemma plain (h : 0 < t) (u : t < π/4) : (algorithm h u).uncontrolled := by
  intro v
  change ((machine h u).action ((machine h u).walk v)).plain
  cases (machine h u).walk v with
  | fire n =>
    cases n with
    | zero => trivial
    | succ => exact call_plain .fwd (by intro e; cases e)
  | undo | report => trivial

lemma cost_exact (h : 0 < t) (u : t < π/4) (j : Fin 2) :
    (algorithm h u).cost (A j t) = (calls t : ENNReal) := by
  have e := (machine h u).verify (seed t) (seed_unit t) (ray t j) budget
    (by intro s k; cases s <;> cases k <;> simp [budget] <;> positivity)
    (first_state t j) (correct h u j)
  have b (q : State) : budget q true = (remaining q : ℝ) := by cases q <;> simp [budget, remaining]
  have eq := e.2.2 ⟨(calls t : ℝ), fun v => by
    rw [b]
    have a : remaining ((machine h u).walk v) ≤ calls t := by
      have r := count_invariant h u v
      omega
    exact_mod_cast a⟩
  change (algorithm h u).cost (A j t) = ENNReal.ofReal (calls t : ℝ) at eq
  simpa using eq

/-- This also bounds the depth of *every* path, independently of the
oracle. The last, free measurement is followed by the halt node. -/
theorem proposition_two (h : 0 < t) (u : t < π/4) :
    0 < phase t ∧ phase t < π ∧
    cos (phase t) = (cos t ^ 2 + 2 * cos t - 1) / 2 ∧
    ∃ P : Algorithm (Reg 2) (Reg 2),
      P.uncontrolled ∧ P.fixed (calls t) ∧
      (∀ v, P.count v ≤ calls t ∧ ((P.node v).isHalt ↔ 2*calls t + 1 ≤ v.length)) ∧
      ∀ j : Fin 2, P.zeroError (hidden j t).A (target j) ∧ P.cost (hidden j t).A = calls t := by
  obtain ⟨p,q,c⟩ := phase_spec h u
  exact ⟨p,q,c,algorithm h u,plain h u,count_fixed h u,all_paths h u,
    fun j => ⟨exact_output h u j, cost_exact h u j⟩⟩

end Paper5.KnownA.Two
end

#print axioms Paper5.KnownA.plane_generator
#print axioms Paper5.KnownA.rot_plane_s
#print axioms Paper5.KnownA.one_call
#print axioms Paper5.KnownA.hidden
#print axioms Paper5.KnownA.halt_orth
#print axioms Paper5.KnownA.angle_spec
#print axioms Paper5.KnownA.Mass.free
#print axioms Paper5.KnownA.Mass.step
#print axioms Paper5.KnownA.Mass.terminal
#print axioms Paper5.KnownA.Mass.at_start
#print axioms Paper5.KnownA.Coupling.mass_root
#print axioms Paper5.KnownA.Coupling.mass_free
#print axioms Paper5.KnownA.Coupling.mass_query
#print axioms Paper5.KnownA.Coupling.mass_halt
#print axioms Paper5.KnownA.tree_bound
#print axioms Paper5.KnownA.local_bound
#print axioms Paper5.KnownA.Algorithm.hidden_bound
#print axioms Paper5.KnownA.known_a
#print axioms Paper5.KnownA.checkpoint_range
#print axioms Paper5.KnownA.atten_range
#print axioms Paper5.KnownA.loop_upper
#print axioms Paper5.KnownA.additive_gap
#print axioms Paper5.KnownA.tree_upper
#print axioms Paper5.KnownA.flow_sum
#print axioms Paper5.KnownA.Controller.verify
#print axioms Paper5.KnownA.Rule.done
#print axioms Paper5.KnownA.Rule.query
#print axioms Paper5.KnownA.Rule.free
#print axioms Paper5.KnownA.Rule.binary
#print axioms Paper5.KnownA.filter_total
#print axioms Paper5.KnownA.flag_proj
#print axioms Paper5.KnownA.Box.ray_norm
#print axioms Paper5.KnownA.Box.grover
#print axioms Paper5.KnownA.Loop.balance
#print axioms Paper5.KnownA.Loop.valid
#print axioms Paper5.KnownA.Loop.exact_cost
#print axioms Paper5.KnownA.Loop.cost_formula
#print axioms Paper5.KnownA.Loop.certified
#print axioms Paper5.KnownA.Loop.uncontrolled
#print axioms Paper5.KnownA.known_bounds
#print axioms Paper5.KnownA.known_constant
#print axioms Paper5.KnownA.Two.phase_spec
#print axioms Paper5.KnownA.Two.cosine_sign
#print axioms Paper5.KnownA.Two.phase_limit
#print axioms Paper5.KnownA.Two.calls_limit
#print axioms Paper5.KnownA.Two.recurrence
#print axioms Paper5.KnownA.Two.moments
#print axioms Paper5.KnownA.Two.seed_unit
#print axioms Paper5.KnownA.Two.distinguish
#print axioms Paper5.KnownA.Two.instrument_total
#print axioms Paper5.KnownA.Two.labeled
#print axioms Paper5.KnownA.Two.correct
#print axioms Paper5.KnownA.Two.exact_output
#print axioms Paper5.KnownA.Two.count_fixed
#print axioms Paper5.KnownA.Two.two_labels
#print axioms Paper5.KnownA.Controls.hidden_query
#print axioms Paper5.KnownA.Box.weight
#print axioms Paper5.KnownA.known_qubits
#print axioms Paper5.KnownA.corollary_a
#print axioms Paper5.KnownA.constant_qubits
#print axioms Paper5.KnownA.Two.all_paths
#print axioms Paper5.KnownA.Two.cost_exact
#print axioms Paper5.KnownA.Two.proposition_two
#print axioms Paper5.KnownA.Controls.query_action
#print axioms Paper5.KnownA.angle_amplitude
#print axioms Paper5.KnownA.promise
