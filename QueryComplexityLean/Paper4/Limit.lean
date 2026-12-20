import Mathlib

/-! Real configurations, with a separate idle sector.  X indexes the input
basis, T indexes the nonempty sector types.  A map is given by its columns.
We use the relaxed round of Theorem A(e). -/

noncomputable section
open Matrix
open scoped RealInnerProductSpace
namespace Paper

variable {X Y T I G W : Type*} [Fintype X] [Fintype Y] [Fintype T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

abbrev Mat (X : Type*) := Matrix X X ℝ

def act (f : X → W) (B : Matrix X Y ℝ) : Y → W :=
  fun j => ∑ i, B i j • f i

omit [Fintype Y] in
theorem act_pair (f : X → W) (A B : Matrix X Y ℝ) (i j : Y) :
    ⟪act f A i, act f B j⟫ = (Aᵀ * gram ℝ f * B) i j := by
  unfold act
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_apply, transpose_apply, gram_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [Fintype Y] in
theorem gram_act (f : X → W) (B : Matrix X Y ℝ) :
    gram ℝ (act f B) = Bᵀ * gram ℝ f * B :=
  Matrix.ext (act_pair f B B)

open scoped MatrixOrder in
theorem factor {M : Mat X} (h : M.PosSemidef) (capacity : ∃ e : X → W, Orthonormal ℝ e) :
    ∃ f : X → W, gram ℝ f = M := by
  classical
  obtain ⟨e, he⟩ := capacity
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨act e A, ?_⟩
  rw [gram_act, gram_eq_one_iff_orthonormal.mpr he, mul_one]
  simpa [star_eq_conjTranspose] using hA.symm

/-- The group acts orthogonally in the input basis. -/
structure Action (G X : Type*) [Group G] [Fintype X] [DecidableEq X] where
  U : G →* Mat X
  orth : ∀ g, (U g)ᵀ * U g = 1

variable [Group G] [Fintype G] [DecidableEq X] (R : Action G X)

def Action.fixed (M : Mat X) : Prop := ∀ g, R.U g * M * (R.U g)ᵀ = M

def Action.twirl : Mat X →ₗ[ℝ] Mat X where
  toFun M := (Fintype.card G : ℝ)⁻¹ • ∑ g, R.U g * M * (R.U g)ᵀ
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' r M := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    exact smul_comm _ _ _

theorem Action.twirl_fixed (M : Mat X) : R.fixed (R.twirl M) := by
  intro g
  change R.U g * ((Fintype.card G : ℝ)⁻¹ • ∑ h, R.U h * M * (R.U h)ᵀ) * (R.U g)ᵀ = _
  rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
  change _ = (Fintype.card G : ℝ)⁻¹ • ∑ h, R.U h * M * (R.U h)ᵀ
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft g) (fun h => R.U h * M * (R.U h)ᵀ))
  have hf (x : G) : Equiv.mulLeft g x = g * x := rfl
  simp only [hf, map_mul, transpose_mul, Matrix.mul_assoc]

theorem Action.twirl_pos {M : Mat X} (h : M.PosSemidef) : (R.twirl M).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by positivity : 0 ≤ (Fintype.card G : ℝ)⁻¹)
  apply Matrix.posSemidef_sum
  intro g _
  simpa using h.mul_mul_conjTranspose_same (R.U g)

theorem Action.trace_twirl {K : Mat X} (h : R.fixed K) (M : Mat X) :
    trace (K * R.twirl M) = trace (K * M) := by
  have key (g : G) : trace (K * (R.U g * M * (R.U g)ᵀ)) = trace (K * M) := by
    have comm : K * R.U g = R.U g * K := by
      calc
        _ = (R.U g * K * (R.U g)ᵀ) * R.U g := by rw [h]
        _ = _ := by rw [Matrix.mul_assoc, R.orth, mul_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, comm, Matrix.mul_assoc (R.U g) K M, trace_mul_cycle,
      ← Matrix.mul_assoc, R.orth, one_mul]
  change trace (K * ((Fintype.card G : ℝ)⁻¹ • ∑ g, R.U g * M * (R.U g)ᵀ)) = _
  rw [mul_smul_comm, trace_smul, Matrix.mul_sum, trace_sum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  exact inv_mul_cancel_left₀ hc _

/-- The usual commutant presentation by level projectors or by matrix units. -/
structure BasisTests (K : I → Mat X) : Prop where
  inv : ∀ i, R.fixed (K i)
  span : ∀ A, R.fixed A → A ∈ Submodule.span ℝ (Set.range K)

def data (K : I → Mat X) (M : Mat X) : I → ℝ := fun i => trace (K i * M)

variable {R} {K : I → Mat X}

theorem BasisTests.read (b : BasisTests R K) (M : Mat X) :
    data K (R.twirl M) = data K M := funext fun i => R.trace_twirl (b.inv i) M

omit [Fintype G] in
theorem BasisTests.separate (b : BasisTests R K) {A B : Mat X}
    (ha : R.fixed A) (hb : R.fixed B) (h : data K A = data K B) : A = B := by
  have inv : R.fixed (A - B)ᵀ := by
    intro g
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      transpose_sub, Matrix.mul_assoc] using congrArg Matrix.transpose
        (show R.U g * (A - B) * (R.U g)ᵀ = A - B by rw [Matrix.mul_sub, Matrix.sub_mul, ha, hb])
  have van : ∀ M ∈ Submodule.span ℝ (Set.range K), trace (M * (A - B)) = 0 := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨i, rfl⟩ := hM
      rw [Matrix.mul_sub, trace_sub, sub_eq_zero]
      exact congrFun h i
    | zero => simp
    | add M N _ _ hm hn => rw [Matrix.add_mul, trace_add, hm, hn, add_zero]
    | smul a M _ hm => rw [smul_mul_assoc, trace_smul, hm, smul_zero]
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  simpa using van _ (b.span _ inv)

theorem BasisTests.determine (b : BasisTests R K) (A B : Mat X) :
    R.twirl A = R.twirl B ↔ data K A = data K B := by
  rw [← b.read A, ← b.read B]
  exact ⟨congrArg (data K), b.separate (R.twirl_fixed _) (R.twirl_fixed _)⟩

abbrev Config (T X W : Type*) := Option T → X → W

def total (F : Config T X W) : Mat X :=
  gram ℝ (F none) + ∑ t : T, gram ℝ (F (some t))

def oracle (S : T → Mat X) (F : Config T X W) : Config T X W
  | none => F none
  | some t => act (F (some t)) (S t)

/-- Equations (alloc) and (round), using linearity to sum inside the twirl.
The sector parities are symmetric, so congruence here is Σ H Σ. -/
def Round (R : Action G X) (S : T → Mat X) (Γ Δ : Mat X) : Prop :=
  ∃ H : T → Mat X, (∀ t, (H t).PosSemidef) ∧
    (Γ - R.twirl (∑ t, H t)).PosSemidef ∧
    Δ = Γ + R.twirl (∑ t, ((S t)ᵀ * H t * S t - H t))

theorem BasisTests.round (b : BasisTests R K) (S : T → Mat X)
    (capacity : ∃ e : X → W, Orthonormal ℝ e) {Γ Δ : Mat X}
    (hΓ : R.fixed Γ) (hΔ : R.fixed Δ) :
    Round R S Γ Δ ↔ ∃ F : Config T X W,
      data K (total F) = data K Γ ∧ data K (total (oracle S F)) = data K Δ := by
  have eqTw {A : Mat X} (ha : R.fixed A) (M : Mat X) :
      data K M = data K A ↔ R.twirl M = A :=
    ⟨fun h => b.separate (R.twirl_fixed _) ha ((b.read _).trans h),
      fun h => (b.read _).symm.trans (congrArg (data K) h)⟩
  have expand (F : Config T X W) :
      R.twirl (total (oracle S F)) = R.twirl (total F) +
      R.twirl (∑ t : T, ((S t)ᵀ * gram ℝ (F (some t)) * S t - gram ℝ (F (some t)))) := by
    rw [← map_add, Finset.sum_sub_distrib]
    simp only [total, oracle, gram_act]
    congr 1
    abel
  constructor
  · rintro ⟨H, pos, rem, rfl⟩
    choose f hf using fun t => factor (pos t) capacity
    obtain ⟨f₀, h₀⟩ := factor rem capacity
    let F : Config T X W := fun t => Option.elim t f₀ f
    have hF (t : T) : gram ℝ (F (some t)) = H t := hf t
    have hR : R.fixed (Γ - R.twirl (∑ t, H t)) := by
      intro g
      rw [Matrix.mul_sub, Matrix.sub_mul, hΓ, R.twirl_fixed]
    have pre : R.twirl (total F) = Γ := by
      rw [total, map_add, show gram ℝ (F none) = _ from h₀]
      rw [(eqTw hR _).mp rfl]
      simp only [hF, sub_add_cancel]
    refine ⟨F, (eqTw hΓ _).mpr pre, (eqTw hΔ _).mpr ?_⟩
    rw [expand, pre]
    simp only [hF]
  · rintro ⟨F, h, k⟩
    have pre := (eqTw hΓ _).mp h
    refine ⟨fun t => gram ℝ (F (some t)), fun t => posSemidef_gram ℝ _, ?_, ?_⟩
    · rw [← pre, total, map_add, add_sub_cancel_right]
      exact R.twirl_pos (posSemidef_gram ℝ _)
    · rw [← (eqTw hΔ _).mp k, expand, pre]


/-- Equality of the full reachable sets, with no prior realizability
hypothesis on the observed endpoint q. -/
theorem reachable {V : Config T X W → I → ℝ} (b : BasisTests R K)
    (hV : ∀ F, V F = data K (total F)) (S : T → Mat X)
    (capacity : ∃ e : X → W, Orthonormal ℝ e) {Γ : Mat X} (hΓ : R.fixed Γ) :
    {q | ∃ Δ, R.fixed Δ ∧ Δ.PosSemidef ∧ Round R S Γ Δ ∧ data K Δ = q} =
    {q | ∃ F, V F = data K Γ ∧ V (oracle S F) = q} := by
  ext q
  simp only [Set.mem_ofPred_eq,hV]
  constructor
  · rintro ⟨Δ,hd,_,hr,rfl⟩
    exact (b.round S capacity hΓ hd).mp hr
  · rintro ⟨F,h,rfl⟩
    have hpos : (total (oracle S F)).PosSemidef :=
      (posSemidef_gram ℝ _).add (posSemidef_sum _ (fun _ _ => posSemidef_gram ℝ _))
    refine ⟨R.twirl (total (oracle S F)), R.twirl_fixed _, R.twirl_pos hpos,
      (b.round S capacity hΓ (R.twirl_fixed _)).mpr ?_, b.read _⟩
    exact ⟨F,h,(b.read _).symm⟩

def masses (P : I → Mat X) (F : Config T X W) : I → ℝ :=
  fun i => ∑ t : Option T, ∑ x, ‖act (F t) (P i) x‖ ^ 2

omit [DecidableEq X] in
theorem masses_eq (P : I → Mat X) (hs : ∀ i, (P i)ᵀ = P i)
    (hp : ∀ i, P i * P i = P i) (F : Config T X W) :
    masses P F = data P (total F) := by
  funext i
  have h (t : Option T) : (∑ x, ‖act (F t) (P i) x‖ ^ 2) =
      trace (P i * gram ℝ (F t)) := by
    calc
      _ = trace (gram ℝ (act (F t) (P i))) := by
        simp [trace, gram_apply]
      _ = _ := by rw [gram_act, hs, trace_mul_cycle, hp]
  simp only [masses, h, Fintype.sum_option, data, total, Matrix.mul_add, trace_add,
    Matrix.mul_sum, trace_sum]

/-- Lemma vector, for arbitrary sector operators. The state and endpoint
are invariant matrices presented by their masses. -/
theorem vector {P : I → Mat X} (b : BasisTests R P) (hs : ∀ i, (P i)ᵀ = P i)
    (hp : ∀ i, P i * P i = P i) (S : T → Mat X)
    (capacity : ∃ e : X → W, Orthonormal ℝ e) {Γ Δ : Mat X}
    (hΓ : R.fixed Γ) (hΔ : R.fixed Δ) :
    Round R S Γ Δ ↔ ∃ F : Config T X W,
      masses P F = data P Γ ∧ masses P (oracle S F) = data P Δ := by
  simp only [masses_eq P hs hp]
  exact b.round S capacity hΓ hΔ

theorem free_vector {P : I → Mat X} (b : BasisTests R P) (hs : ∀ i, (P i)ᵀ = P i)
    (hp : ∀ i, P i * P i = P i) (F F' : Config T X W) :
    R.twirl (total F) = R.twirl (total F') ↔ masses P F = masses P F' := by
  rw [masses_eq P hs hp, masses_eq P hs hp, b.determine]

end Paper

namespace Paper

/-- Match finitely many vectors in a real inner product space. A reflection
in the difference of the next pair fixes every previously matched vector. -/
theorem matchGram {A E : Type*} [Finite A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : A → E) (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, U (x i) = y i := by
  classical
  have aux (s : Finset A) : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, U (x i) = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨U, hu⟩ := ih
      have hn : ‖U (x a)‖ = ‖y a‖ := by
        rw [U.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
      let D := (ℝ ∙ (U (x a) - y a))ᗮ
      refine ⟨U.trans D.reflection, ?_⟩
      intro i hi
      change D.reflection (U (x i)) = y i
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Submodule.reflection_sub hn
      · have hm : U (x i) ∈ D := by
          unfold D
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
            inner_sub_left, U.inner_map_map, hu i hi, h, sub_self]
        exact (Submodule.reflection_mem_subspace_eq_self hm).trans (hu i hi)
  let _ := Fintype.ofFinite A
  simpa using aux Finset.univ

variable {X T W G L : Type*} [Fintype X] [DecidableEq X] [Fintype T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Group G] [Fintype G]
  {D A : L → Type*} [∀ l, Fintype (D l)]

/-- D l indexes an orthonormal basis of the reference copy. A l indexes
exactly the orbits where l occurs. -/
abbrev Copies (X : Type*) {L : Type*} (D A : L → Type*) :=
  (l : L) → A l → Matrix X (D l) ℝ

abbrev Entry {L : Type*} (A : L → Type*) := Σ l, A l × A l

def tests (Φ : Copies X D A) : Entry A → Mat X :=
  fun ⟨l, a, b⟩ => Φ l b * (Φ l a)ᵀ

abbrev Row (T Y W : Type*) [Fintype T] [Fintype Y] :=
  PiLp 2 (fun _ : Option T × Y => W)

def row (Φ : Copies X D A) (F : Config T X W) (l : L) (a : A l) : Row T (D l) W :=
  WithLp.toLp 2 fun z => act (F z.1) (Φ l a) z.2

def gramData (Φ : Copies X D A) (F : Config T X W) : Entry A → ℝ :=
  fun ⟨l, a, b⟩ => ⟪row Φ F l a, row Φ F l b⟫

omit [DecidableEq X] in
theorem gramData_eq (Φ : Copies X D A) (F : Config T X W) :
    gramData Φ F = data (tests Φ) (total F) := by
  funext e
  rcases e with ⟨l,a,b⟩
  have pair (t : Option T) : (∑ j, ⟪act (F t) (Φ l a) j, act (F t) (Φ l b) j⟫) =
      trace (Φ l b * (Φ l a)ᵀ * gram ℝ (F t)) := by
    simp only [act_pair]
    exact trace_mul_cycle _ _ _
  change ⟪row Φ F l a, row Φ F l b⟫ = trace (Φ l b * (Φ l a)ᵀ * total F)
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change (∑ t : Option T, ∑ j, ⟪act (F t) (Φ l a) j, act (F t) (Φ l b) j⟫) = _
  simp only [pair, Fintype.sum_option, total, Matrix.mul_add, trace_add, Matrix.mul_sum, trace_sum]

variable {R : Action G X} {Φ : Copies X D A}

theorem determine_gram (b : BasisTests R (tests Φ)) (F H : Config T X W) :
    R.twirl (total F) = R.twirl (total H) ↔ gramData Φ F = gramData Φ H := by
  rw [gramData_eq, gramData_eq, b.determine]

theorem gramdata (b : BasisTests R (tests Φ)) (S : T → Mat X)
    (capacity : ∃ e : X → W, Orthonormal ℝ e) {Γ Δ : Mat X}
    (hΓ : R.fixed Γ) (hΔ : R.fixed Δ) :
    Round R S Γ Δ ↔ ∃ F : Config T X W,
      gramData Φ F = data (tests Φ) Γ ∧ gramData Φ (oracle S F) = data (tests Φ) Δ := by
  simp only [gramData_eq]
  exact b.round S capacity hΓ hΔ

omit [DecidableEq X] in
theorem free_gram [∀ l, Finite (A l)] (Φ : Copies X D A) (F H : Config T X W) :
    gramData Φ F = gramData Φ H ↔
    ∃ U : (l : L) → Row T (D l) W ≃ₗᵢ[ℝ] Row T (D l) W,
      ∀ l a, U l (row Φ F l a) = row Φ H l a := by
  constructor
  · intro h
    choose U hU using fun l => matchGram (row Φ F l) (row Φ H l) (fun a b => congrFun h ⟨l,a,b⟩)
    exact ⟨U,hU⟩
  · rintro ⟨U,h⟩
    funext e
    rcases e with ⟨l,a,b⟩
    change ⟪row Φ F l a, row Φ F l b⟫ = ⟪row Φ H l a, row Φ H l b⟫
    rw [← h l a, ← h l b, LinearIsometryEquiv.inner_map_map]

/-- J indexes the irreducibles occurring in the specified orbit, and e
enumerates the corresponding copies. Proj is its coordinate projector. -/
theorem orbit_mass {J : Type*} [Fintype J] (b : BasisTests R (tests Φ))
    (e : J → Σ l, A l) (Proj : Mat X)
    (hProj : Proj = ∑ j, Φ (e j).1 (e j).2 * (Φ (e j).1 (e j).2)ᵀ)
    (r : ℕ) (F : Config T X W) :
    (r : ℝ) * trace (Proj * R.twirl (total F)) =
      r * ∑ j, gramData Φ F ⟨(e j).1, (e j).2, (e j).2⟩ := by
  rw [hProj, Matrix.sum_mul, trace_sum, gramData_eq, ← b.read (total F)]
  rfl

end Paper
namespace Paper
namespace Polar

variable {B I : Type*} [NormedRing B] [StarRing B] [CStarRing B]
  [NormedAlgebra ℝ B] [StarModule ℝ B] [Nontrivial B]

private theorem improve (x : B) (hx : star x = x) (hr : ‖1 - x*x‖ ≤ 1/4) :
    ∃ y : B, star y = y ∧ (∀ p : B, p*x = x*p → p*y = y*p) ∧
      ‖y-x‖ ≤ ‖1-x*x‖ ∧ ‖1-y*y‖ ≤ ‖1-x*x‖/2 := by
  let r := 1 - x*x
  let y := x + (1/2 : ℝ) • (x*r)
  have hr' : ‖r‖ ≤ 1/4 := hr
  have hx2 : ‖x‖ ≤ 2 := by
    have h := norm_sub_le (1 : B) r
    rw [show (1 : B) - r = x*x by dsimp [r]; abel, norm_one,
      (show IsSelfAdjoint x from hx).norm_mul_self] at h
    nlinarith
  have rid : 1 - y*y = (3/4 : ℝ) • (r*r) + (1/4 : ℝ) • (r*r*r) := by
    dsimp only [y, r]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    module
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · have comm : r*x = x*r := by unfold r; rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc]
    have sr : star r = r := by unfold r; rw [star_sub, star_one, star_mul, hx]
    dsimp only [y]
    rw [star_add, star_smul, star_trivial (1/2 : ℝ), star_mul, hx, sr, comm]
  · intro p hp
    have hh : p * r = r * p := by
      dsimp only [r]
      rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hp, mul_assoc, hp, mul_assoc]
    dsimp only [y]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hp, mul_assoc, hh,
      mul_assoc]
  · change ‖x + (1/2 : ℝ) • (x*r) - x‖ ≤ ‖r‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith [norm_mul_le x r, mul_le_mul_of_nonneg_right hx2 (norm_nonneg r)]
  · rw [rid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    change _ ≤ ‖r‖ / 2
    have h2 : ‖r*r‖ ≤ ‖r‖ / 4 := by
      nlinarith [norm_mul_le r r, mul_le_mul_of_nonneg_left hr' (norm_nonneg r)]
    have h3 : ‖r*r*r‖ ≤ ‖r*r‖ / 4 := by
      nlinarith [norm_mul_le (r*r) r, mul_le_mul_of_nonneg_left hr' (norm_nonneg (r*r))]
    linarith [norm_nonneg r]

variable [ProperSpace B]

private theorem sign_exists (D : B) (hd : star D = D) {d : ℝ}
    (hdef : ‖1 - D*D‖ ≤ d) (hd' : d ≤ 1/4) :
    ∃ Z : B, star Z = Z ∧ Z*Z = 1 ∧
      (∀ p : B, p*D = D*p → p*Z = Z*p) ∧ ‖Z-D‖ ≤ 2*d := by
  let C : Set B := {x | star x = x ∧ (∀ p : B, p*D = D*p → p*x = x*p) ∧
    ‖x-D‖ + 2*‖1-x*x‖ ≤ 2*d}
  have cl : IsClosed C := by
    have cc : IsClosed {x : B | ∀ p : B, p*D = D*p → p*x = x*p} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    exact (isClosed_eq continuous_star continuous_id).inter
      (cc.inter (isClosed_le (show Continuous (fun x : B => ‖x-D‖ + 2*‖1-x*x‖) by fun_prop)
        (continuous_const (y := 2*d))))
  have co : IsCompact C := by
    apply (isCompact_closedBall D (2*d)).of_isClosed_subset cl
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [hx.2.2, norm_nonneg (1-x*x)]
  have init : D ∈ C := by
    refine ⟨hd, fun _ h => h, ?_⟩
    rw [sub_self, norm_zero]
    linarith
  obtain ⟨Z,hz,hm⟩ := co.exists_isMinOn ⟨D,init⟩
    (show ContinuousOn (fun x : B => ‖1-x*x‖) C from (show Continuous (fun x : B => ‖1-x*x‖) by fun_prop).continuousOn)
  have small : ‖1-Z*Z‖ ≤ 1/4 := by linarith [hz.2.2, norm_nonneg (Z-D)]
  obtain ⟨y,ys,yc,yd,yr⟩ := improve Z hz.1 small
  have hy : y ∈ C := by
    refine ⟨ys, fun p hp => yc p (hz.2.1 p hp), ?_⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub y Z D, hz.2.2]
  have hz0 : ‖1-Z*Z‖ = 0 := by
    have : ‖1-Z*Z‖ ≤ ‖1-y*y‖ := hm hy
    linarith [norm_nonneg (1-Z*Z)]
  exact ⟨Z,hz.1,(sub_eq_zero.mp (norm_eq_zero.mp hz0)).symm, hz.2.1, by linarith [hz.2.2]⟩

variable [Fintype I]

omit [CStarRing B] [NormedAlgebra ℝ B] [StarModule ℝ B] [Nontrivial B] [ProperSpace B] in
/-- Bounds from the off-diagonal blocks, without a pinching inequality. -/
private theorem diagonal (P : I → B) (S : B) (hs : star S = S) (hi : S*S = 1)
    (ps : ∀ i, star (P i) = P i) (pid : ∀ i, P i * P i = P i)
    (orth : ∀ i j, i ≠ j → P i * P j = 0) (part : ∑ i, P i = 1)
    {a : ℝ} (ha : 0 ≤ a) (off : ∀ i j, i ≠ j → ‖P i * S * P j‖ ≤ a) :
    ∃ D : B, star D = D ∧ (∀ i, P i * D = D * P i) ∧
      ‖S-D‖ ≤ (Fintype.card I : ℝ)^2*a ∧
      ‖1-D*D‖ ≤ ((Fintype.card I : ℝ)^2*a)^2 := by
  classical
  let D := ∑ i, P i * S * P i
  have left (i : I) : P i * D = P i * S * P i := by
    unfold D
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, ← mul_assoc, pid]
    · intro j _ hj
      rw [← mul_assoc, ← mul_assoc, orth i j (Ne.symm hj), zero_mul, zero_mul]
    · simp
  have right (i : I) : D * P i = P i * S * P i := by
    unfold D
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [mul_assoc, pid]
    · intro j _ hj
      rw [mul_assoc, orth j i hj, mul_zero]
    · simp
  let O := S - D
  have block (i j : I) : ‖P i * O * P j‖ ≤ a := by
    dsimp only [O]
    rw [mul_sub, left, sub_mul, mul_assoc (P i * S) (P i) (P j)]
    by_cases h : i = j
    · subst j
      rwa [pid, sub_self, norm_zero]
    · rw [orth i j h, mul_zero, sub_zero]
      exact off i j h
  have sumBound (f : I → I → B) {c : ℝ} (hc : ∀ i j, ‖f i j‖ ≤ c) :
      ‖∑ i, ∑ j, f i j‖ ≤ (Fintype.card I : ℝ)^2*c := by
    calc
      _ ≤ ∑ i, ∑ j, c := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hc i j)
      _ = _ := by simp [sq, mul_assoc]
  refine ⟨D, ?_, fun i => (left i).trans (right i).symm, ?_, ?_⟩
  · simp only [D, star_sum, star_mul, hs, ps, mul_assoc]
  · have h := sumBound (fun i j => P i * O * P j) block
    simpa only [← Finset.mul_sum, ← Finset.sum_mul, part, one_mul, mul_one] using h
  · have e (i : I) : (∑ j, (P i * O * P j) * (P j * O * P i)) = P i - P i * D * D := by
      have split (j : I) :
          P i * O * P j * (P j * O * P i) = P i * O * P j * O * P i := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (P i * O), pid]
      simp only [split, ← Finset.sum_mul, ← Finset.mul_sum, part, mul_one]
      have z : P i * O * P i = 0 := by
        dsimp only [O]
        rw [mul_sub, left, sub_mul, mul_assoc (P i * S), pid, sub_self]
      have h : P i * O * D * P i = 0 := by
        rw [mul_assoc, right, ← mul_assoc, ← mul_assoc, z, zero_mul, zero_mul]
      have h' : P i * D * S * P i = P i * D * D := by
        rw [left, mul_assoc (P i * S) (P i) D, left]
        simp only [mul_assoc]
      rw [show P i * O * O * P i = P i * O * S * P i - P i * O * D * P i by
        simp only [O, mul_sub, sub_mul], h, sub_zero]
      dsimp only [O]
      rw [mul_sub, sub_mul, sub_mul, mul_assoc (P i) S S, hi, mul_one, pid, h']
    have h := sumBound (fun i j => (P i * O * P j) * (P j * O * P i))
      (c := a*a) (fun i j => (norm_mul_le _ _).trans
        (mul_le_mul (block i j) (block j i) (norm_nonneg _) ha))
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, part, one_mul] at h
    refine h.trans ?_
    have hc : (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ)^2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card I)
    rw [show (Fintype.card I : ℝ)^2*(a*a) = ((Fintype.card I : ℝ)*a)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc ha) 2


omit [ProperSpace B] in
private theorem split (Z S D : B) (hz : star Z = Z) (hzz : Z*Z = 1)
    (hs : star S = S) (hss : S*S = 1) (hd : star D = D) (hc : D*Z = Z*D)
    {δ : ℝ} (hδ : δ ≤ 1/2) (ho : ‖S-D‖ ≤ δ) (herr : ‖Z-D‖ ≤ 2*δ^2) :
    ∃ K H : B, star K = -K ∧ Z*S = 1 + K + H ∧ ‖K‖ ≤ δ ∧ ‖H‖ ≤ 4*δ^2 := by
  let A := Z*S - 1
  let M := Z*(S-D)
  have nz : ‖Z‖ = 1 := by
    have h := (show IsSelfAdjoint Z from hz).norm_mul_self
    rw [hzz, norm_one] at h
    nlinarith [norm_nonneg Z]
  have nm : ‖M‖ ≤ δ := (norm_mul_le _ _).trans (by rw [nz, one_mul]; exact ho)
  have na : ‖A‖ ≤ 2*δ := by
    have ha : A = M + Z*(D-Z) := by
      dsimp only [A,M]
      rw [mul_sub, mul_sub, hzz]
      abel
    rw [ha]
    refine (norm_add_le _ _).trans ?_
    have h := norm_mul_le Z (D-Z)
    rw [nz, one_mul, norm_sub_rev] at h
    nlinarith [norm_nonneg (S-D)]
  have skew : M - star M = A - star A := by
    dsimp only [A,M]
    rw [mul_sub, star_sub, star_mul, star_mul, hd, hs, hz, hc, star_sub, star_one, star_mul, hs, hz]
    abel
  have symm : A + star A = -(star A * A) := by
    have uni : star (Z*S) * (Z*S) = 1 := by
      rw [star_mul, hz, hs, ← mul_assoc, mul_assoc S Z Z, hzz, mul_one, hss]
    dsimp only [A]
    rw [star_sub, star_one, sub_mul, mul_sub, uni, mul_one, one_mul]
    abel
  refine ⟨(1/2 : ℝ) • (M - star M), (1/2 : ℝ) • (A + star A), ?_, ?_, ?_, ?_⟩
  · rw [star_smul, star_trivial, star_sub, star_star, ← neg_sub, smul_neg]
  · rw [skew]
    dsimp only [A]
    module
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := norm_sub_le M (star M)
    rw [norm_star] at h
    linarith
  · rw [symm, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      norm_neg, CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg A]

/-- Lemma polar. The number of levels is card I.  Multiplication by star
is the adjoint, and self-adjoint involutions are orthogonal. -/
theorem polar (P : I → B) (S : B) (hs : star S = S) (hi : S*S = 1)
    (ps : ∀ i, star (P i) = P i) (pid : ∀ i, P i * P i = P i)
    (orth : ∀ i j, i ≠ j → P i * P j = 0) (part : ∑ i, P i = 1)
    {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε)
    (off : ∀ i j, i ≠ j → ‖P i * S * P j‖ ≤ c*ε)
    (small : (Fintype.card I : ℝ)^2*c*ε ≤ 1/2) :
    ∃ Z G E : B, star Z = Z ∧ Z*Z = 1 ∧ star Z * Z = 1 ∧
      (∀ i, P i * Z = Z * P i) ∧ Z*S = 1 + ε • G + ε^2 • E ∧
      star G = -G ∧ ‖G‖ ≤ (Fintype.card I : ℝ)^2*c ∧
      ‖E‖ ≤ 4*(Fintype.card I : ℝ)^4*c^2 := by
  let u := (Fintype.card I : ℝ)^2*c
  let δ := u*ε
  have hδ : δ ≤ 1/2 := small
  have h0 : 0 ≤ δ := by dsimp [δ,u]; positivity
  obtain ⟨D,hd,hp,ho,hr⟩ := diagonal P S hs hi ps pid orth part (mul_nonneg hc he.le) off
  rw [← mul_assoc] at ho hr
  obtain ⟨Z,hz,hzz,cz,herr⟩ :=
    sign_exists D hd (d := δ^2) hr (by nlinarith)
  obtain ⟨K,H,hk,heq,nk,nh⟩ := split Z S D hz hzz hs hi hd (cz D rfl) hδ ho herr
  refine ⟨Z, ε⁻¹ • K, (ε^2)⁻¹ • H, hz, hzz, by rw [hz, hzz],
    fun i => cz (P i) (hp i), ?_, ?_, ?_, ?_⟩
  · rw [smul_inv_smul₀ he.ne', smul_inv_smul₀ (pow_ne_zero 2 he.ne'), heq]
  · rw [star_smul, star_trivial, hk, smul_neg]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le), inv_mul_le_iff₀ he]
    rw [mul_comm]
    exact nk
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ε)),
      inv_mul_le_iff₀ (sq_pos_of_pos he)]
    refine nh.trans (le_of_eq ?_)
    dsimp only [δ,u]
    ring

open scoped Matrix.Norms.L2Operator in
/-- The specialization to the operator norm on Euclidean space. -/
theorem polar_matrix {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (P : I → Mat X) (S : Mat X) (hs : Sᵀ = S) (hi : S*S = 1)
    (ps : ∀ i, (P i)ᵀ = P i) (pid : ∀ i, P i * P i = P i)
    (orth : ∀ i j, i ≠ j → P i * P j = 0) (part : ∑ i, P i = 1)
    {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε)
    (off : ∀ i j, i ≠ j → ‖P i * S * P j‖ ≤ c*ε)
    (small : (Fintype.card I : ℝ)^2*c*ε ≤ 1/2) :
    ∃ Z G E : Mat X, Zᵀ = Z ∧ Z*Z = 1 ∧ Zᵀ * Z = 1 ∧
      (∀ i, P i * Z = Z * P i) ∧ Z*S = 1 + ε • G + ε^2 • E ∧
      Gᵀ = -G ∧ ‖G‖ ≤ (Fintype.card I : ℝ)^2*c ∧
      ‖E‖ ≤ 4*(Fintype.card I : ℝ)^4*c^2 := by
  let _ : ProperSpace (Mat X) := FiniteDimensional.proper ℝ _
  simpa [star_eq_conjTranspose] using
    polar P S (by simpa [star_eq_conjTranspose] using hs) hi
      (fun i => by simpa [star_eq_conjTranspose] using ps i) pid orth part hc he off small

end Polar
end Paper


namespace Paper.Ladder

/-- A test for occurrence on a slice, in the notation of Appendix Step 2. -/
theorem occurrence {s k N a b j : ℕ} (hN : s+2*k ≤ N) (ha : 2*a ≤ s) (hb : a+b ≤ k) :
    (a ≤ j ∧ j ≤ s-a ∧ b ≤ k-j ∧ k-j ≤ N-s-b ∧ j ≤ k) ↔
      ∃ u ≤ min (s-2*a) (k-a-b), j = a+u := by
  constructor
  · intro h
    exact ⟨j-a, by omega, by omega⟩
  · rintro ⟨u,hu,rfl⟩
    omega

def weight (n M K u : ℕ) : ℕ := n.choose u * M.choose (K-u)

theorem weight_pos {n M K u : ℕ} (hM : K ≤ M) (hu : u ≤ min n K) :
    0 < weight n M K u :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem weight_ratio {n M K u : ℕ} (hM : K ≤ M) (hu : u < min n K) :
    (weight n M K (u+1) : ℝ) / weight n M K u =
      ((n:ℝ)-u)*(K-u) / (((u:ℝ)+1)*(M-K+u+1)) := by
  have e1 : n.choose (u+1) * (u+1) = n.choose u * (n-u) :=
    Nat.choose_succ_right_eq n u
  have e2 : M.choose (K-u) * (K-u) = M.choose (K-(u+1)) * (M-(K-u)+1) := by
    have e := Nat.choose_succ_right_eq M (K-(u+1))
    rwa [show K-(u+1)+1 = K-u by omega, show M-(K-(u+1)) = M-(K-u)+1 by omega] at e
  have h1 : (n.choose (u+1) : ℝ) * (u+1) = n.choose u * ((n:ℝ)-u) := by
    rw [← Nat.cast_sub (by omega : u ≤ n)]
    exact_mod_cast e1
  have h2 : (M.choose (K-u) : ℝ) * (K-u) =
      M.choose (K-(u+1)) * ((M:ℝ)-K+u+1) := by
    rw [← Nat.cast_sub (by omega : u ≤ K),
      show (M:ℝ)-K+u+1 = ↑(M-(K-u)+1) by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : K-u ≤ M),
          Nat.cast_sub (by omega : u ≤ K)]
        ring]
    exact_mod_cast e2
  have hw : 0 < (weight n M K u : ℝ) := by exact_mod_cast weight_pos hM hu.le
  have hh : (K:ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M:ℝ)-K+u+1 := by linarith [Nat.cast_nonneg (α := ℝ) u]
  rw [div_eq_div_iff hw.ne' (by positivity)]
  simp only [weight, Nat.cast_mul]
  linear_combination (M.choose (K-(u+1)) * ((M:ℝ)-K+u+1)) * h1 -
    (n.choose u * ((n:ℝ)-u)) * h2


/-- The paper's weights give exactly the rational parameter used below. -/
theorem two_probability {n M K : ℕ} (hM : K ≤ M) (hl : min n K = 1) :
    let p := (weight n M K 1 : ℝ) / (weight n M K 0 + (weight n M K 1 : ℝ))
    p * ((M:ℝ) - K + 1 + (n:ℝ)*K) = (n:ℝ)*K := by
  have h0 : 0 < (weight n M K 0 : ℝ) := by exact_mod_cast weight_pos hM (by omega : 0 ≤ min n K)
  have h1 : 0 < (weight n M K 1 : ℝ) := by exact_mod_cast weight_pos hM hl.ge
  have h := weight_ratio hM (by omega : 0 < min n K)
  norm_num only [Nat.cast_zero, sub_zero, zero_add, add_zero, one_mul] at h
  have hmk : (K:ℝ) ≤ M := by exact_mod_cast hM
  have e := (div_eq_div_iff h0.ne' (by linarith : (M:ℝ)-K+1 ≠ 0)).mp h
  dsimp only
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linear_combination e

theorem two_parameters {N s k a b : ℕ} (hN : s+2*k ≤ N) (ha : 2*a ≤ s)
    (hb : a+b ≤ k) (hl : min (s-2*a) (k-a-b) = 1) {ε : ℝ} (he : (N:ℝ)*ε^2 = 1) :
    let n := s-2*a
    let K := k-a-b
    let M := N-s-2*b
    let d := (n:ℝ)*K
    let c := (s:ℝ)+2*b+K-1-d
    let p := (weight n M K 1 : ℝ) / (weight n M K 0 + (weight n M K 1 : ℝ))
    0 < d ∧ 0 ≤ c ∧ p*(1-c*ε^2) = d*ε^2 := by
  dsimp only
  have hn : 0 < s-2*a := by omega
  have hk : 0 < k-a-b := by omega
  refine ⟨by positivity, ?_, ?_⟩
  · rcases (show s-2*a = 1 ∨ k-a-b = 1 by omega) with h | h
    · rw [h, Nat.cast_one, one_mul]
      have : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
      linarith [Nat.cast_nonneg (α := ℝ) b]
    · rw [h, Nat.cast_one, mul_one]
      have : ((s-2*a:ℕ):ℝ) ≤ s := by exact_mod_cast (by omega : s-2*a ≤ s)
      linarith [Nat.cast_nonneg (α := ℝ) b]
  · have key := two_probability (M := N-s-2*b) (by omega) hl
    dsimp only at key
    rw [Nat.cast_sub (by omega : 2*b ≤ N-s), Nat.cast_sub (by omega : s ≤ N),
      Nat.cast_mul, Nat.cast_ofNat] at key
    linear_combination ε^2 * key - ((weight (s-2*a) (N-s-2*b) (k-a-b) 1 : ℝ) /
      (weight (s-2*a) (N-s-2*b) (k-a-b) 0 + (weight (s-2*a) (N-s-2*b) (k-a-b) 1 : ℝ))) * he

/-- Even grade differences never contribute to the skew part, in any length. -/
theorem even_skew {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ) (t : I → ℕ) (S : Mat I) (hs : Sᵀ = S) (i j : I)
    (he : t i % 2 = t j % 2) :
    let Z := diagonal (fun i => (-1 : ℝ)^(a+t i))
    (Z*S - (Z*S)ᵀ) i j = 0 := by
  have parity (n : ℕ) : (-1 : ℝ)^n = (-1 : ℝ)^(n%2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    norm_num
  have h : S j i = S i j := congrArg (fun M : Mat I => M i j) hs
  simp only [Matrix.sub_apply, transpose_apply, diagonal_mul, h, pow_add]
  rw [parity (t i), parity (t j), he, sub_self]

/-- The length-zero factor is a scalar. -/
theorem zero_grade (a : ℕ) :
    let z := (-1 : ℝ)^a
    z*z = 1 ∧ z ≠ 0 := by
  dsimp
  rw [← mul_pow]
  norm_num

def basis2 (p : ℝ) : Mat (Fin 2) :=
  !![√(1-p), √p; -√p, √(1-p)]

def parity2 (σ : ℝ) : Mat (Fin 2) := !![σ,0;0,-σ]

def J : Mat (Fin 2) := !![0,-1;1,0]

def edge (p : ℝ) := 2*√p*√(1-p)

/-- In normalized point coordinates, the first row is the constant
polynomial and the second is the increasing, mean-zero polynomial. -/
theorem hahn_two {p σ : ℝ} (hp : 0 < p) (h1 : p < 1) (hs : σ*σ = 1) :
    let Q := basis2 p
    let Z := parity2 σ
    let S := Q * Z * Qᵀ
    Q * Qᵀ = 1 ∧ Z*Z = 1 ∧ Sᵀ = S ∧
      Z*S = (1-2*p) • (1 : Mat (Fin 2)) + edge p • J ∧
      (p < 1/2 → ∀ i, 0 < Z i i * S i i) := by
  have r := Real.sq_sqrt hp.le
  have s := Real.sq_sqrt (sub_nonneg.mpr h1.le)
  have e1 := congrArg (fun z : ℝ => z * √p * √p) hs
  have e2 := congrArg (fun z : ℝ => z * √p * √(1-p)) hs
  have e3 := congrArg (fun z : ℝ => z * √(1-p) * √(1-p)) hs
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basis2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [parity2, Matrix.mul_apply, Fin.sum_univ_two, hs]
  · rw [transpose_mul, transpose_mul, transpose_transpose,
      show (parity2 σ)ᵀ = parity2 σ by
        ext i j; fin_cases i <;> fin_cases j <;> rfl, Matrix.mul_assoc]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
      simp [basis2, parity2, J, edge] <;>
      nlinarith only [r,s,e1,e2,e3]
  · intro h i
    fin_cases i <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
      simp [basis2, parity2] <;>
      nlinarith only [r,s,e1,e2,e3,h]

def cubic (d c : ℝ) := (4*c*d + 8*d^2) / √d

/-- Uniform in ε. In the two-node case d=nK and
p = d/(N-c) with c=s+2b+K-1-d. -/
theorem edge_error {d c ε p : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (he : 0 < ε)
    (hsmall : c*ε^2 ≤ 1/2) (hd' : 4*d*ε^2 < 1)
    (h : p*(1-c*ε^2) = d*ε^2) :
    0 < p ∧ p < 1/2 ∧ p ≤ 2*d*ε^2 ∧
    |edge p - 2*√d*ε| ≤ cubic d c * ε^3 := by
  have h0 : 0 < 1-c*ε^2 := by linarith
  have hp : 0 < p := pos_of_mul_pos_left (by rw [h]; positivity : 0 < p*(1-c*ε^2)) h0.le
  have hp' : p ≤ 2*d*ε^2 := by nlinarith [mul_le_mul_of_nonneg_left hsmall hp.le]
  have hp1 : p < 1/2 := by linarith
  refine ⟨hp,hp1,hp',?_⟩
  have hsq : (edge p)^2 = 4*p*(1-p) := by
    unfold edge
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (by linarith : 0 ≤ 1-p)]
    ring
  have hsq' : (2*√d*ε)^2 = 4*d*ε^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]
    ring
  have hi : p*c*ε^2 ≤ (2*d*ε^2)*c*ε^2 := by gcongr
  have lo := pow_le_pow_left₀ hp.le hp' 2
  have b : |(edge p)^2 - (2*√d*ε)^2| ≤ (8*c*d+16*d^2)*ε^4 := by
    rw [hsq, hsq', abs_le]
    constructor <;> nlinarith [sq_nonneg p, show 0 ≤ p*c*ε^2 by positivity,
      show 0 ≤ c*d*ε^4 by positivity, show 0 ≤ d^2*ε^4 by positivity]
  have ep : 0 ≤ edge p := by unfold edge; positivity
  have hd0 : 0 < √d := Real.sqrt_pos.2 hd
  apply le_of_mul_le_mul_right _ (show 0 < 2*√d*ε by positivity)
  calc
    _ ≤ |edge p - 2*√d*ε| * |edge p + 2*√d*ε| := by
      gcongr
      exact le_trans (by linarith) (le_abs_self _)
    _ = |(edge p)^2 - (2*√d*ε)^2| := by rw [← abs_mul]; congr 1; ring
    _ ≤ _ := b
    _ = cubic d c * ε^3 * (2*√d*ε) := by unfold cubic; field_simp; ring

open scoped Matrix.Norms.L2Operator

theorem ladder_two {d c ε p σ : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (he : 0 < ε)
    (hε : ε ≤ 1) (hsmall : c*ε^2 ≤ 1/2) (hd' : 4*d*ε^2 < 1)
    (h : p*(1-c*ε^2) = d*ε^2) (hs : σ*σ = 1) :
    let Q := basis2 p
    let Z := parity2 σ
    let S := Q * Z * Qᵀ
    let G := (2*√d) • J
    Q * Qᵀ = 1 ∧ Z*Z = 1 ∧ Sᵀ = S ∧ (∀ i, 0 < Z i i * S i i) ∧ Gᵀ = -G ∧
    ‖(1/2 : ℝ) • (Z*S - (Z*S)ᵀ) - ε • G‖ ≤ cubic d c * ε^3 ∧
    ∃ E : Mat (Fin 2), Z*S = 1 + ε • G + ε^2 • E ∧ ‖E‖ ≤ 4*d + cubic d c := by
  obtain ⟨hp,hp1,hp2,herr⟩ := edge_error hd hc he hsmall hd' h
  obtain ⟨hq, hz, hs', heq, hsign⟩ := hahn_two hp (by linarith) hs
  have hj : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have nj : ‖J‖ = 1 := by
    have hy : star J * J = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    have h := CStarRing.norm_star_mul_self (x := J)
    rw [hy, norm_one] at h
    nlinarith [norm_nonneg J]
  let R := (edge p - 2*√d*ε) • J
  have nr : ‖R‖ ≤ cubic d c * ε^3 := by
    unfold R
    rw [norm_smul, nj, mul_one, Real.norm_eq_abs]
    exact herr
  dsimp only
  refine ⟨hq,hz,hs',hsign hp1,?_,?_,?_⟩
  · rw [transpose_smul, hj, smul_neg]
  · rw [heq, transpose_add, transpose_smul, transpose_one, transpose_smul, hj]
    convert nr using 1
    congr 1
    unfold R
    module
  · let H := (-2*p) • (1 : Mat (Fin 2)) + R
    refine ⟨(ε^2)⁻¹ • H, ?_, ?_⟩
    · rw [heq, smul_inv_smul₀ (pow_ne_zero 2 he.ne')]
      dsimp only [H,R]
      module
    · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (ε^2)⁻¹),
        inv_mul_le_iff₀ (sq_pos_of_pos he)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith : -2*p < 0)]
      have nc : 0 ≤ cubic d c := by unfold cubic; positivity
      nlinarith [mul_le_mul_of_nonneg_left hε (show 0 ≤ cubic d c * ε^2 by positivity)]

end Paper.Ladder


namespace Paper.Velocity

/-! C l enumerates the active coordinates of level l in one copy of
the finite list of blocks. The extra coordinate is parked. Every slot
carries a vector in the space of copies, so a single finite matrix G
acts simultaneously on all copies, including orbit-dependent edges. -/

variable {L : Type*} {A C : L → Type*}

abbrev Slots (A C : L → Type*) := Σ l, Option (C l) × A l
abbrev Blocks (A : L → Type*) := (l : L) → Mat (A l)

variable [Fintype L] [∀ l, Fintype (A l)] [∀ l, Fintype (C l)]

def readout (M : Mat (Slots A C)) : Blocks A :=
  fun l => Matrix.of fun a b => ∑ t : Option (C l), M ⟨l,t,a⟩ ⟨l,t,b⟩

def flow (G M : Mat (Slots A C)) : Blocks A := readout (Gᵀ * M + M * G)

def vel (G : Mat (Slots A C)) (q : Blocks A) : Set (Blocks A) :=
  {v | ∃ M : Mat (Slots A C), M.PosSemidef ∧ readout M = q ∧ flow G M = v}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Level (C : L → Type*) (E : Type*) (l : L) := PiLp 2 (fun _ : Option (C l) => E)

def groupRows (x : Slots A C → E) (l : L) (a : A l) : Level C E l :=
  WithLp.toLp 2 fun t => x ⟨l,t,a⟩

omit [Fintype L] [∀ l, Fintype (A l)] in
theorem read_gram (x : Slots A C → E) (l : L) :
    readout (gram ℝ x) l = gram ℝ (groupRows x l) := by
  ext a b
  rw [gram_apply, PiLp.inner_apply]
  rfl

theorem flow_gram (G : Mat (Slots A C)) (x : Slots A C → E) (l : L) (a b : A l) :
    flow G (gram ℝ x) l a b =
      ⟪groupRows (act x G) l a, groupRows x l b⟫ +
      ⟪groupRows x l a, groupRows (act x G) l b⟫ := by
  simp only [flow, readout, of_apply, PiLp.inner_apply, groupRows,
    Matrix.add_apply, Finset.sum_add_distrib, mul_apply, transpose_apply, gram_apply, act,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Eliminate the possibly infinite-dimensional copy space without
taking a closure. The right hand side is the product rule for the
Gram data at x with generator G. -/
theorem model (G : Mat (Slots A C)) (q v : Blocks A)
    (cap : ∃ e : Slots A C → E, Orthonormal ℝ e) :
    v ∈ vel G q ↔ ∃ x : Slots A C → E,
      (∀ l, gram ℝ (groupRows x l) = q l) ∧
      ∀ l a b, v l a b =
        ⟪groupRows (act x G) l a, groupRows x l b⟫ +
        ⟪groupRows x l a, groupRows (act x G) l b⟫ := by
  constructor
  · rintro ⟨M,hm,rfl,rfl⟩
    obtain ⟨x,rfl⟩ := factor hm cap
    exact ⟨x,fun l => (read_gram x l).symm,flow_gram G x⟩
  · rintro ⟨x,h,k⟩
    refine ⟨gram ℝ x, posSemidef_gram ℝ _, funext fun l => (read_gram x l).trans (h l), ?_⟩
    funext l
    exact Matrix.ext fun a b => (flow_gram G x l a b).trans (k l a b).symm


/-- The observation is the derivative of each Gram entry. -/
theorem derivative (G : Mat (Slots A C)) (x : Slots A C → E)
    (l : L) (a b : A l) {f g : ℝ → Level C E l} {t : ℝ}
    (hf : f t = groupRows x l a) (hg : g t = groupRows x l b)
    (df : HasDerivAt f (groupRows (act x G) l a) t)
    (dg : HasDerivAt g (groupRows (act x G) l b) t) :
    HasDerivAt (fun s => ⟪f s, g s⟫) (flow G (gram ℝ x) l a b) t := by
  rw [flow_gram, ← hf, ← hg, add_comm]
  exact df.inner ℝ dg

/-- At a fixed representative y of q, the generator is conjugated by
one isometry per level, shared across the orbits. -/
theorem fixed_representative (G : Mat (Slots A C)) (q v : Blocks A)
    (cap : ∃ e : Slots A C → E, Orthonormal ℝ e)
    (y : (l : L) → A l → Level C E l) (hy : ∀ l, gram ℝ (y l) = q l) :
    v ∈ vel G q ↔
      ∃ (U : (l : L) → Level C E l ≃ₗᵢ[ℝ] Level C E l) (x : Slots A C → E),
        (∀ l a, U l (y l a) = groupRows x l a) ∧
        ∀ l a b, v l a b =
          ⟪(U l).symm (groupRows (act x G) l a), y l b⟫ +
          ⟪y l a, (U l).symm (groupRows (act x G) l b)⟫ := by
  rw [model G q v cap]
  constructor
  · rintro ⟨x,hx,hv⟩
    choose U hU using fun l => matchGram (y l) (groupRows x l)
      (fun a b => congrArg (fun m : Mat (A l) => m a b) ((hy l).trans (hx l).symm))
    refine ⟨U,x,hU,fun l a b => ?_⟩
    rw [hv, ← (U l).inner_map_map ((U l).symm _) (y l b),
      ← (U l).inner_map_map (y l a) ((U l).symm _), LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, hU, hU]
  · rintro ⟨U,x,hU,hv⟩
    refine ⟨x,fun l => ?_,fun l a b => ?_⟩
    · rw [← hy]
      ext a b
      rw [gram_apply, gram_apply, ← hU, ← hU, LinearIsometryEquiv.inner_map_map]
    · rw [hv, ← (U l).inner_map_map ((U l).symm _) (y l b),
        ← (U l).inner_map_map (y l a) ((U l).symm _), LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply, hU, hU]

omit [Fintype L] [∀ l, Fintype (A l)] in
theorem read_add (M N : Mat (Slots A C)) :
    readout (M+N) = readout M + readout N := by
  funext l
  ext a b
  simp only [readout, of_apply, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]

omit [Fintype L] [∀ l, Fintype (A l)] in
theorem read_smul (r : ℝ) (M : Mat (Slots A C)) :
    readout (r • M) = r • readout M := by
  funext l
  ext a b
  simp only [readout, of_apply, Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum]

theorem convex (G : Mat (Slots A C)) (q : Blocks A) : Convex ℝ (vel G q) := by
  rintro v ⟨M,hm,hq,rfl⟩ w ⟨N,hn,hq',rfl⟩ a b ha hb hab
  refine ⟨a • M + b • N, (hm.smul ha).add (hn.smul hb), ?_, ?_⟩
  · rw [read_add, read_smul, read_smul, hq, hq', ← add_smul, hab, one_smul]
  · unfold flow
    rw [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, add_add_add_comm, ← smul_add, ← smul_add,
      read_add, read_smul, read_smul]

def parked (G : Mat (Slots A C)) : Prop :=
  ∀ l a i, G ⟨l,none,a⟩ i = 0

abbrev Space (A C : L → Type*) := EuclideanSpace ℝ (Slots A C)

theorem capacity (A C : L → Type*) [∀ l, Fintype (A l)] [∀ l, Fintype (C l)] :
    ∃ e : Slots A C → Space A C, Orthonormal ℝ e := by
  classical
  exact ⟨_, (EuclideanSpace.basisFun (Slots A C) ℝ).orthonormal⟩

theorem localCap (C : L → Type*) [∀ l, Fintype (C l)] (l : L) :
    ∃ e : A l → Space A C, Orthonormal ℝ e := by
  obtain ⟨u,hu⟩ := capacity A C
  exact ⟨_, hu.comp (fun a : A l => ⟨l, none, a⟩) (by intro i j hij; simpa using hij)⟩

theorem monotone {G : Mat (Slots A C)} (hp : parked G) {q q' : Blocks A}
    (h : ∀ l, (q' l - q l).PosSemidef) : vel G q ⊆ vel G q' := by
  classical
  choose z hz using fun l => factor (h l) (localCap C l)
  let y : Slots A C → Space A C := fun i => Option.elim i.2.1 (z i.1 i.2.2) (fun _ => 0)
  have add : readout (gram ℝ y) = q' - q := by
    funext l
    ext a b
    rw [read_gram, gram_apply, Pi.sub_apply, ← hz l, gram_apply, PiLp.inner_apply,
      Fintype.sum_option]
    simp [groupRows, y]
  have zero : act y G = 0 := by
    funext j
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with ⟨l, t, a⟩
    cases t with
    | none => rw [hp, zero_smul]
    | some t => simp [y]
  have idle : flow G (gram ℝ y) = 0 := by
    funext l
    ext a b
    rw [flow_gram, zero]
    have hh (a : A l) : groupRows (0 : Slots A C → Space A C) l a = 0 := by
      ext t; simp [groupRows]
    simp [hh]
  rintro v ⟨M,hm,hq,rfl⟩
  refine ⟨M + gram ℝ y, hm.add (posSemidef_gram ℝ _), ?_, ?_⟩
  · rw [read_add, hq, add, add_sub_cancel]
  · unfold flow at idle ⊢
    rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, read_add, idle, add_zero]

/-- Finite-dimensional orthonormal frames suffice even at singular q. -/
abbrev Frames (A C : L → Type*) := (l : L) → A l → Level C (Space A C) l

def good (A C : L → Type*) [∀ l, Fintype (A l)] [∀ l, Fintype (C l)] :
    Set (Frames A C) := {u | ∀ l, Orthonormal ℝ (u l)}

theorem frames_exist (A C : L → Type*) [∀ l, Fintype (A l)] [∀ l, Fintype (C l)] :
    (good A C).Nonempty := by
  classical
  choose u hu using fun l => localCap (A := A) C l
  let f : Frames A C := fun l a => WithLp.toLp 2 fun t => Option.elim t (u l a) (fun _ => 0)
  refine ⟨f,fun l => orthonormal_iff_ite.mpr fun a b => ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp [f,orthonormal_iff_ite.mp (hu l)]

theorem frames_compact (A C : L → Type*) [∀ l, Fintype (A l)] [∀ l, Fintype (C l)] :
    IsCompact (good A C) := by
  classical
  have cl : IsClosed (good A C) := by
    simp only [good, orthonormal_iff_ite, Set.ofPred_forall]
    refine isClosed_iInter fun l => isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact isClosed_eq (show Continuous (fun u : Frames A C => ⟪u l a, u l b⟫) by fun_prop)
      continuous_const
  let _ : ProperSpace (Frames A C) := FiniteDimensional.proper ℝ _
  apply (isCompact_closedBall (0 : Frames A C) 1).of_isClosed_subset cl
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun a => ((hu l).1 a).le

open scoped MatrixOrder Matrix.Norms.L2Operator
variable [∀ l, DecidableEq (A l)]

abbrev State (A : L → Type*) [∀ l, Fintype (A l)] :=
  {q : Blocks A // ∀ l, (q l).PosSemidef}

def sample (q : State A) (u : good A C) : Slots A C → Space A C :=
  fun i => act (u.val i.1) (CFC.sqrt (q.val i.1)) i.2.2 i.2.1

theorem sample_read (q : State A) (u : good A C) :
    readout (gram ℝ (sample q u)) = q.val := by
  funext l
  rw [read_gram]
  change gram ℝ (act (u.val l) (CFC.sqrt (q.val l))) = _
  rw [gram_act, gram_eq_one_iff_orthonormal.mpr (u.property l), mul_one]
  have h : (CFC.sqrt (q.val l))ᵀ = CFC.sqrt (q.val l) := by
    simpa [star_eq_conjTranspose] using (CFC.sqrt_nonneg (q.val l)).isSelfAdjoint.star_eq
  rw [h, ← sq, CFC.sq_sqrt (q.val l) (q.property l).nonneg]

/-- The parameter space of frames does not depend on the rank of q. -/
theorem parametrization (G : Mat (Slots A C)) (q : State A) :
    vel G q.val = Set.range (fun u : good A C => flow G (gram ℝ (sample q u))) := by
  classical
  ext v
  constructor
  · rintro ⟨M,hm,hq,rfl⟩
    obtain ⟨x,rfl⟩ := factor hm (capacity A C)
    obtain ⟨u,hu⟩ := frames_exist A C
    let u₀ : good A C := ⟨u,hu⟩
    have eq (l : L) : gram ℝ (groupRows (sample q u₀) l) = gram ℝ (groupRows x l) := by
      rw [← read_gram, ← read_gram, sample_read, hq]
    choose U hU using fun l => matchGram (groupRows (sample q u₀) l) (groupRows x l)
      (fun a b => congrArg (fun m : Mat (A l) => m a b) (eq l))
    let w : good A C := ⟨fun l => U l ∘ u l, fun l => (hu l).comp_linearIsometryEquiv (U l)⟩
    have hw : sample q w = x := by
      funext i
      rcases i with ⟨l,t,a⟩
      have hh := hU l a
      change U l (act (u l) (CFC.sqrt (q.val l)) a) = groupRows x l a at hh
      simp only [act, map_sum, map_smul] at hh
      exact congrArg (fun z : Level C (Space A C) l => z t) hh
    exact ⟨w, congrArg (fun z => flow G (gram ℝ z)) hw⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,posSemidef_gram ℝ _,sample_read q u,rfl⟩

private theorem act_cont {Y V Z : Type*} [Fintype Y] [DecidableEq Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace Z]
    (m : Z → Mat Y) (u : Z → Y → V) (hm : Continuous m) (hu : Continuous u) (i : Y) :
    Continuous (fun z => act (u z) (m z) i) := by
  unfold act
  exact continuous_finsetSum _ fun j _ =>
    (hm.matrix_elem j i).smul ((continuous_apply j).comp hu)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem sample_continuous :
    Continuous (fun z : State A × good A C => sample z.1 z.2) := by
  have hs (l : L) : Continuous (fun z : State A × good A C => CFC.sqrt (z.1.val l)) :=
    CFC.continuousOn_sqrt.comp_continuous
      ((continuous_apply l).comp (continuous_subtype_val.comp continuous_fst))
      (fun z => (z.1.property l).nonneg)
  have hu (l : L) : Continuous (fun z : State A × good A C => z.2.val l) :=
    (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_pi fun i => ?_
  exact (PiLp.continuous_apply 2 _ i.2.1).comp
    (act_cont _ _ (hs i.1) (hu i.1) i.2.2)

set_option maxHeartbeats 900000 in
theorem continuous_family (G : Mat (Slots A C)) :
    Continuous (fun z : State A × good A C => flow G (gram ℝ (sample z.1 z.2))) := by
  have hg : Continuous (fun z : State A × good A C => gram ℝ (sample z.1 z.2)) := by
    apply continuous_matrix
    intro i j
    simp only [gram_apply]
    exact ((continuous_apply i).comp sample_continuous).inner (𝕜 := ℝ)
      ((continuous_apply j).comp sample_continuous)
  refine continuous_pi fun l => continuous_matrix fun a b => ?_
  unfold flow readout
  simp only [of_apply]
  exact continuous_finsetSum _ fun t _ =>
    (((continuous_const (y := Gᵀ)).mul hg).add (hg.mul (continuous_const (y := G)))).matrix_elem ⟨l,t,a⟩ ⟨l,t,b⟩

/-- Continuity in the actual Hausdorff metric follows from a jointly
continuous family with compact parameter space. -/
theorem velocity (G : Mat (Slots A C)) (hp : parked G) (q : State A) :
    (vel G q.val).Nonempty ∧ Convex ℝ (vel G q.val) ∧ IsCompact (vel G q.val) ∧
    (∀ q' : State A, (∀ l, (q'.val l - q.val l).PosSemidef) → vel G q.val ⊆ vel G q'.val) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q' : State A, dist q' q < δ →
      Metric.hausdorffDist (vel G q'.val) (vel G q.val) < ε := by
  let _ : CompactSpace (good A C) := isCompact_iff_compactSpace.mp (frames_compact A C)
  let f : C(State A × good A C, Blocks A) := ⟨_, continuous_family G⟩
  let F := f.curry
  have eq (x : State A) : vel G x.val = Set.range (F x) := parametrization G x
  refine ⟨?_, convex G _, ?_, fun _ h => monotone hp h, ?_⟩
  · obtain ⟨u,hu⟩ := frames_exist A C
    rw [eq]
    exact ⟨_, ⟨⟨u,hu⟩,rfl⟩⟩
  · rw [eq]
    exact isCompact_range (F q).continuous
  · intro ε he
    obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (F.continuous.continuousAt (x := q)) ε he
    refine ⟨δ,hd,fun q' hq' => ?_⟩
    rw [eq,eq]
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_) (h hq')
    · rintro _ ⟨u,rfl⟩
      exact ⟨F q u,⟨u,rfl⟩,ContinuousMap.dist_apply_le_dist u⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨F q' u,⟨u,rfl⟩,by rw [dist_comm]; exact ContinuousMap.dist_apply_le_dist u⟩

end Paper.Velocity


namespace Paper.Partial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three masses include parked norms. The same active Hilbert
space indexes the copies of the star at all three levels. -/
def StarVelocity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s p₀ p₁ p₂ v₀ v₁ v₂ : ℝ) : Prop :=
  ∃ x y z u v w : E, ‖x‖^2 + ‖u‖^2 = p₀ ∧ ‖y‖^2 + ‖v‖^2 = p₁ ∧
    ‖z‖^2 + ‖w‖^2 = p₂ ∧
    v₀ = 2 * ⟪x, (-2:ℝ) • z⟫ ∧ v₁ = 2 * ⟪y, (-2*s) • z⟫ ∧
    v₂ = 2 * ⟪z, (2:ℝ) • x + (2*s) • y⟫

private theorem fill (e : E) (he : ‖e‖ = 1) {p q r v : ℝ}
    (hp : 0 ≤ p) (_hq : 0 ≤ q) (hr : 0 ≤ r) (hv : |v| ≤ 4*r*√(p*q)) :
    ∃ x u : E, ‖x‖^2 + ‖u‖^2 = p ∧ v = -4*r*⟪x, √q • e⟫ := by
  rw [Real.sqrt_mul hp, ← mul_assoc, mul_right_comm (4*r)] at hv
  let c := 4*r*√q
  have h : ∃ a : ℝ, |a| ≤ √p ∧ v = -c*a := by
    by_cases hc : c = 0
    · refine ⟨0, by simp, ?_⟩
      change |v| ≤ c*√p at hv
      rw [hc,zero_mul,abs_nonpos_iff] at hv
      simp [hv]
    · have hc' : 0 < c := lt_of_le_of_ne (by unfold c; positivity) (Ne.symm hc)
      refine ⟨-v/c,?_,by field_simp⟩
      rw [abs_div, abs_neg, abs_of_pos hc', div_le_iff₀ hc', mul_comm]
      exact hv
  obtain ⟨a,ha,rfl⟩ := h
  have hrem : 0 ≤ p-a^2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, Real.sq_sqrt hp] at h2
    exact sub_nonneg.mpr h2
  refine ⟨a • e, √(p-a^2) • e, ?_, ?_⟩
  · rw [norm_smul, norm_smul, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt hrem]
    ring
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    unfold c
    ring

theorem box (e : E) (he : ‖e‖ = 1) {s p₀ p₁ p₂ v₀ v₁ v₂ : ℝ}
    (hs : 0 ≤ s) (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) :
    StarVelocity E s p₀ p₁ p₂ v₀ v₁ v₂ ↔
      |v₀| ≤ 4*√(p₀*p₂) ∧ |v₁| ≤ 4*s*√(p₁*p₂) ∧ v₂ = -v₀-v₁ := by
  have bound (x z u w : E) :
      |⟪x,z⟫| ≤ √((‖x‖^2+‖u‖^2)*(‖z‖^2+‖w‖^2)) := by
    refine (abs_real_inner_le_norm x z).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    have step (a b : E) : ‖a‖ ≤ √(‖a‖^2+‖b‖^2) := by
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖b‖])
    exact mul_le_mul (step x u) (step z w) (norm_nonneg _) (by positivity)
  constructor
  · rintro ⟨x,y,z,u,v,w,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [real_inner_smul_right, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm x z, real_inner_comm y z]
    refine ⟨?_,?_,by ring⟩
    · rw [← mul_assoc, abs_mul]
      norm_num
      linarith [bound x z u w]
    · rw [← mul_assoc, abs_mul, show (2:ℝ)*(-2*s) = -(4*s) by ring, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 4*s)]
      exact mul_le_mul_of_nonneg_left (bound y z v w) (by positivity)
  · rintro ⟨h,k,rfl⟩
    obtain ⟨x,u,hx,hv⟩ := fill e he h₀ h₂ zero_le_one (by simpa using h :
      |v₀| ≤ 4*(1:ℝ)*√(p₀*p₂))
    obtain ⟨y,v,hy,hw⟩ := fill e he h₁ h₂ hs k
    refine ⟨x,y,√p₂ • e,u,v,0,hx,hy,?_,?_,?_,?_⟩
    · rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h₂, norm_zero]
      ring
    · rw [hv, real_inner_smul_right x _ (-2 : ℝ)]
      ring
    · rw [hw, real_inner_smul_right y _ (-2*s)]
      ring
    · rw [hv,hw,inner_add_right, real_inner_smul_right _ x, real_inner_smul_right _ y,
        real_inner_comm (√p₂ • e) x, real_inner_comm (√p₂ • e) y]
      ring

/-- At a zero of a differentiable nonnegative amplitude the derivative
vanishes. Else cancel the nonzero amplitude in the mass inequality. -/
theorem amplitude {a : ℝ → ℝ} {t d p' r z : ℝ} (ha : ∀ x, 0 ≤ a x)
    (da : HasDerivAt a d t) (dp : HasDerivAt (fun x => a x * a x) p' t)
    (hr : 0 ≤ r) (_hz : 0 ≤ z) (b : |p'| ≤ 4*r*√(a t ^ 2 * z)) :
    |d| ≤ 2*r*√z := by
  rcases (ha t).eq_or_lt with h|h
  · have hm : IsLocalMin a t := (show IsMinOn a Set.univ t from fun x _ => by rw [← h]; exact ha x).isLocalMin (by simp)
    rw [← da.deriv, hm.deriv_eq_zero, abs_zero]
    positivity
  · have eq : p' = 2*a t*d := (dp.unique (da.mul da)).trans (by ring)
    rw [eq, abs_mul, abs_of_pos (by positivity : 0 < 2*a t), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq h.le] at b
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a t)
    linarith


variable {X : Type*} [Fintype X]

def sumEntries (H : Mat X) := ∑ i, ∑ j, H i j

/-- Restricting the three projectors to the named block gives
J/(nK), J/n - J/(nK), and I - J/n. H is the supported principal block. -/
def halt (K : ℝ) (H : Mat X) (p q r : ℝ) : Prop :=
  let n : ℝ := Fintype.card X
  p = sumEntries H / (n*K) ∧ q = sumEntries H / n - p ∧ r = H.trace - sumEntries H / n

theorem compressed_trace [DecidableEq X] (K : ℝ) (H : Mat X) :
    let n : ℝ := Fintype.card X
    let B : Mat X := Matrix.of fun _ _ => (1:ℝ)/n
    let D : Mat X := Matrix.of fun _ _ => (1:ℝ)/(n*K)
    halt K H (trace (D*H)) (trace ((B-D)*H)) (trace ((1-B)*H)) := by
  have ht (d : ℝ) : trace ((Matrix.of (fun _ _ => 1/d) : Mat X)*H) = sumEntries H/d := by
    simp only [trace, diag_apply, Matrix.mul_apply, of_apply, sumEntries]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, div_eq_inv_mul, mul_one]
  dsimp only [halt]
  rw [Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, one_mul, ht, ht]
  exact ⟨rfl,rfl,rfl⟩

theorem entry_bounds {H : Mat X} (h : H.PosSemidef) :
    0 ≤ sumEntries H ∧ sumEntries H ≤ (Fintype.card X : ℝ) * trace H := by
  classical
  obtain ⟨f,rfl⟩ := factor h (W := EuclideanSpace ℝ X)
    ⟨_, (EuclideanSpace.basisFun X ℝ).orthonormal⟩
  constructor
  · have he : sumEntries (gram ℝ f) = ⟪∑ i, f i, ∑ j, f j⟫ := by
      unfold sumEntries
      rw [sum_inner]
      simp only [inner_sum,gram_apply]
    rw [he, real_inner_self_eq_norm_sq]
    positivity
  · have b (i j : X) : 2*⟪f i, f j⟫ ≤ ‖f i‖^2 + ‖f j‖^2 := by
      nlinarith [real_inner_le_norm (f i) (f j),sq_nonneg (‖f i‖-‖f j‖)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => b i j
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at hsum
    simp only [sumEntries,trace,diag_apply,gram_apply,real_inner_self_eq_norm_sq]
    linarith

/-- The cone, with n at least two so that the contrast ray exists. -/
theorem halting_cone (X : Type*) [Fintype X] [Nontrivial X] {K p q r : ℝ} (hk : 0 < K) :
    (∃ H : Mat X, H.PosSemidef ∧ halt K H p q r) ↔
      0 ≤ p ∧ q = (K-1)*p ∧ 0 ≤ r := by
  classical
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by unfold n; positivity
  constructor
  · rintro ⟨H,hh,a,b,c⟩
    obtain ⟨ha,hb⟩ := entry_bounds hh
    change p = sumEntries H / (n*K) at a
    change q = sumEntries H / n - p at b
    change r = H.trace - sumEntries H / n at c
    refine ⟨by rw [a]; exact div_nonneg ha (mul_pos hn hk).le, ?_, ?_⟩
    · rw [b,a]
      field_simp
    · rw [c,sub_nonneg,div_le_iff₀ hn,mul_comm]
      exact hb
  · rintro ⟨hp,rfl,hr⟩
    obtain ⟨i,j,hij⟩ := exists_pair_ne X
    let f : X → ℝ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
    let g : X → ℝ := fun _ => 1
    have sf : (∑ k, f k) = 0 := by simp [f,Finset.sum_sub_distrib]
    have tf : (∑ k, f k * f k) = 2 := by
      have eq (k : X) : f k * f k = (if k = i then (1:ℝ) else 0) + (if k = j then 1 else 0) := by
        by_cases h : k = i
        · subst k; simp [f,hij]
        · by_cases h' : k = j <;> simp [f,h,h',Ne.symm hij]
      norm_num [eq, Finset.sum_add_distrib]
    let H := (p*K/n) • vecMulVec g g + (r/2) • vecMulVec f f
    have pos (v : X → ℝ) : (vecMulVec v v).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star v
    have sa (v : X → ℝ) : sumEntries (vecMulVec v v) = (∑ i, v i)*(∑ j, v j) := by
      simp only [sumEntries,vecMulVec_apply,← Finset.mul_sum,← Finset.sum_mul]
    have hsum : sumEntries H = p*K*n := by
      have hs (a b : ℝ) (A B : Mat X) :
          sumEntries (a • A + b • B) = a * sumEntries A + b * sumEntries B := by
        simp only [sumEntries, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
      unfold H
      rw [hs,sa,sa,sf,show (∑ i, g i) = n by simp [g,n]]
      field_simp
      ring
    have ht : trace H = p*K + r := by
      unfold H
      rw [trace_add,trace_smul,trace_smul,trace_vecMulVec,trace_vecMulVec]
      simp only [dotProduct,tf,smul_eq_mul,g,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,mul_one]
      change p*K/n*n + r/2*2 = _
      field_simp
    refine ⟨H, ((pos g).smul (by positivity : 0 ≤ p*K/n)).add
      ((pos f).smul (by positivity : 0 ≤ r/2)), ?_⟩
    change p = sumEntries H/(n*K) ∧ (K-1)*p = sumEntries H/n-p ∧ r = H.trace - sumEntries H/n
    rw [hsum,ht]
    constructor
    · field_simp
    · constructor <;> field_simp
      ring

/-- Singleton blocks do not have a level-two direction. -/
theorem singleton_block {K p q r : ℝ} {H : Mat Unit} (h : halt K H p q r) :
    r = 0 := by simpa [sumEntries,trace] using h.2.2

end Paper.Partial


namespace Paper.OneTwo
open Real Filter
open scoped Topology

/-- An orbit on two copies of each of levels 0 and 1.
The input norm is 1/√2 on each orbit. -/
structure Pair where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def pulse (θ : ℝ) (x : Pair) : Pair :=
  ⟨cos θ*x.a - sin θ*x.c, cos θ*x.b - sin θ*x.d,
    sin θ*x.a + cos θ*x.c, sin θ*x.b + cos θ*x.d⟩

def swap (x : Pair) : Pair := ⟨x.a,x.b,x.d,x.c⟩

def two (θ : ℝ) : Pair :=
  pulse θ (swap (pulse θ ⟨1/√2,0,0,0⟩))

def columns (a b c d : ℝ) : Mat (Fin 2) := !![a,c;b,d]

/-- Gram data after equal-duration pulses. In the last pulse only
the first level-1 slot on the two-mark orbit couples to level 2. -/
def output (t : ℝ) : Mat (Fin 2) × Mat (Fin 2) × ℝ :=
  let x := two (2*t)
  let y := two (2*√2*t)
  let U := columns x.a x.b y.a y.b
  let V := columns x.c x.d (cos (2*t)*y.c) y.d
  (Uᵀ * U, Vᵀ * V, (sin (2*t) * y.c)^2)

private theorem det_columns (a b c d : ℝ) :
    (columns a b c d).det = a*d - c*b := by
  rw [det_fin_two]
  rfl

private theorem full {M : Mat (Fin 2)} (h : M.det ≠ 0) : (Mᵀ*M).PosDef := by
  have hp : (Mᵀ*M).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self M
  apply hp.posDef_iff_det_ne_zero.mpr
  rw [det_mul,det_transpose]
  exact mul_ne_zero h h

/-- Analytic witness for the small-time positivity condition P'. -/
theorem pulses {t : ℝ} (ht : 0 < t) (hs : 2*√2*t < π/2) :
    (output t).1.PosDef ∧ (output t).2.1.PosDef ∧ 0 < (output t).2.2 := by
  let α := 2*t
  let β := 2*√2*t
  have ha : 0 < α := by unfold α; positivity
  have hab : α < β := by
    have h : 1 < √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
    dsimp only [α,β]
    nlinarith
  have hb := lt_trans ha hab
  change β < π/2 at hs
  have sa := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have sb := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  have ca : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have cb : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hs⟩
  have lt := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ α) hs.le hab
  have less : cos α < 1 := by nlinarith [sin_sq_add_cos_sq α]
  have d0 : (columns (two α).a (two α).b (two β).a (two β).b).det ≠ 0 := by
    have eq : (columns (two α).a (two α).b (two β).a (two β).b).det =
        (sin α ^ 2 - sin β ^ 2)*(1/√2)^2 := by
      simp only [det_columns,two,pulse,swap]
      have ca2 : cos α ^ 2 = 1 - sin α ^ 2 := by linarith [sin_sq_add_cos_sq α]
      have cb2 : cos β ^ 2 = 1 - sin β ^ 2 := by linarith [sin_sq_add_cos_sq β]
      linear_combination -(sin β)^2*(1/√2)^2 * ca2 + (sin α)^2*(1/√2)^2 * cb2
    rw [eq]
    exact mul_ne_zero (by nlinarith) (by positivity)
  have d1 : (columns (two α).c (two α).d (cos α*(two β).c) (two β).d).det ≠ 0 := by
    have eq : (columns (two α).c (two α).d (cos α*(two β).c) (two β).d).det =
        (1-cos α)*sin α*cos α*sin β*cos β*(1/√2)^2 := by
      simp only [det_columns,two,pulse,swap]
      ring
    rw [eq]
    have : 0 < 1 - cos α := by linarith
    positivity
  refine ⟨full d0,full d1,?_⟩
  change 0 < (sin α * (two β).c)^2
  simp only [two,pulse,swap,mul_zero,add_zero,sub_zero]
  positivity

theorem small_time (h : ℝ) (hh : 0 < h) :
    ∃ t : ℝ, 0 < t ∧ 3*t < h ∧ (output t).1.PosDef ∧
      (output t).2.1.PosDef ∧ 0 < (output t).2.2 := by
  obtain ⟨t,ht,hm⟩ := exists_between
    (show 0 < min (h/3) (π/2 / (2*√2)) by have := pi_pos; positivity)
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hm
  refine ⟨t,ht,by linarith,pulses ht ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < 2*√2)).mp ht₂

/-- Restriction to singletons gives the leading constant when the
two input limits (Find-Any and B3) have been established. -/
theorem lower_bound (one both : ℕ → ℝ) (J : ℝ)
    (hOne : Tendsto (fun n => one n / √(n:ℝ)) atTop (𝓝 (π/8 + 1/4)))
    (hBoth : Tendsto (fun n => both n / √(n:ℝ)) atTop (𝓝 J))
    (hRestrict : ∀ᶠ n in atTop, one n ≤ both n) :
    π/8 + 1/4 ≤ J := by
  exact le_of_tendsto_of_tendsto hOne hBoth
    (hRestrict.mono fun n h => div_le_div_of_nonneg_right h (sqrt_nonneg _))

end Paper.OneTwo

#print axioms Paper.BasisTests.round
#print axioms Paper.reachable
#print axioms Paper.masses_eq
#print axioms Paper.vector
#print axioms Paper.free_vector
#print axioms Paper.matchGram
#print axioms Paper.gramData_eq
#print axioms Paper.gramdata
#print axioms Paper.determine_gram
#print axioms Paper.free_gram
#print axioms Paper.orbit_mass

#print axioms Paper.Polar.polar
#print axioms Paper.Polar.polar_matrix

#print axioms Paper.Ladder.occurrence
#print axioms Paper.Ladder.weight_pos
#print axioms Paper.Ladder.weight_ratio
#print axioms Paper.Ladder.two_probability
#print axioms Paper.Ladder.two_parameters
#print axioms Paper.Ladder.even_skew
#print axioms Paper.Ladder.zero_grade
#print axioms Paper.Ladder.hahn_two
#print axioms Paper.Ladder.edge_error
#print axioms Paper.Ladder.ladder_two

#print axioms Paper.Velocity.model
#print axioms Paper.Velocity.derivative
#print axioms Paper.Velocity.fixed_representative
#print axioms Paper.Velocity.convex
#print axioms Paper.Velocity.monotone
#print axioms Paper.Velocity.parametrization
#print axioms Paper.Velocity.velocity

#print axioms Paper.Partial.box
#print axioms Paper.Partial.amplitude
#print axioms Paper.Partial.compressed_trace
#print axioms Paper.Partial.halting_cone
#print axioms Paper.Partial.singleton_block

#print axioms Paper.OneTwo.pulses
#print axioms Paper.OneTwo.small_time
#print axioms Paper.OneTwo.lower_bound
