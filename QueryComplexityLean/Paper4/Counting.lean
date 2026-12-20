import Mathlib

/-! The actual permutation modules of subsets, over the reals.
    We diagonalise the commutant by successive positive normalisations
    of the incidence matrix. No representation-theory hypotheses. -/
noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 800000

abbrev X (N k : ℕ) := {s : Finset (Fin N) // s.card = k}
abbrev Mat (N k m : ℕ) := Matrix (X N k) (X N m) ℝ
abbrev Sq (N k : ℕ) := Mat N k k

variable {N k m l : ℕ}

def perm (σ : Equiv.Perm (Fin N)) (k : ℕ) : Equiv.Perm (X N k) where
  toFun x := ⟨x.val.map σ.toEmbedding, by simp [x.property]⟩
  invFun x := ⟨x.val.map σ.symm.toEmbedding, by simp [x.property]⟩
  left_inv x := by apply Subtype.ext; ext i; simp
  right_inv x := by apply Subtype.ext; ext i; simp

def InvK (A : Mat N k m) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) x y, A (perm σ k x) (perm σ m y) = A x y

theorem InvK.one : InvK (1 : Sq N k) := by
  intro σ x y
  simp [Matrix.one_apply]

theorem InvK.tr {A : Mat N k m} (h : InvK A) : InvK Aᵀ :=
  fun σ x y => h σ y x

theorem InvK.mul {A : Mat N k m} {B : Mat N m l} (h : InvK A) (g : InvK B) :
    InvK (A * B) := by
  intro σ x y
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (perm σ m)]
  simp only [h σ, g σ]

theorem InvK.sub {A B : Mat N k m} (h : InvK A) (g : InvK B) : InvK (A - B) :=
  fun σ x y => by simp [h σ, g σ]

theorem InvK.smul {A : Mat N k m} (h : InvK A) (c : ℝ) : InvK (c • A) :=
  fun σ x y => by simp [h σ]

theorem InvK.sum {ι : Type} [Fintype ι] {A : ι → Mat N k m}
    (h : ∀ i, InvK (A i)) : InvK (∑ i, A i) := by
  intro σ x y
  simp only [Matrix.sum_apply, fun i => h i σ x y]

def color (x : X N k) (y : X N m) (i : Fin N) : Bool × Bool :=
  (decide (i ∈ x.val), decide (i ∈ y.val))

private lemma fiber_size (x : X N k) (y : X N m) (b : Bool × Bool) :
    Fintype.card {i // color x y i = b} =
      match b with
      | (true,true) => (x.val ∩ y.val).card
      | (true,false) => k - (x.val ∩ y.val).card
      | (false,true) => m - (x.val ∩ y.val).card
      | (false,false) => N - (k + m - (x.val ∩ y.val).card) := by
  rcases b with ⟨_ | _, _ | _⟩ <;> dsimp only
  · rw [Fintype.card_of_subtype (x.val ∪ y.val)ᶜ (by simp [color])]
    rw [Finset.card_compl, Fintype.card_fin]
    have := card_union_add_card_inter x.val y.val
    rw [x.property, y.property] at this
    omega
  · rw [Fintype.card_of_subtype (y.val \ x.val) (by simp [color, and_comm])]
    simp only [card_sdiff, y.property]
  · rw [Fintype.card_of_subtype (x.val \ y.val) (by simp [color])]
    simp only [card_sdiff, x.property, inter_comm]
  · rw [Fintype.card_of_subtype (x.val ∩ y.val) (by simp [color])]

theorem InvK.orbit {A : Mat N k m} (h : InvK A)
    (x x' : X N k) (y y' : X N m)
    (e : (x.val ∩ y.val).card = (x'.val ∩ y'.val).card) :
    A x y = A x' y' := by
  let f : ∀ b, {i // color x y i = b} ≃ {i // color x' y' i = b} :=
    fun b => Fintype.equivOfCardEq (by rw [fiber_size, fiber_size, e])
  let σ := Equiv.ofFiberEquiv f
  have hc (i : Fin N) : color x' y' (σ i) = color x y i := Equiv.ofFiberEquiv_map f i
  have hx : perm σ k x = x' := by
    apply Subtype.ext
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    change σ i ∈ x.val.map σ.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simpa [color, eq_iff_iff] using congrArg Prod.fst (hc i).symm
  have hy : perm σ m y = y' := by
    apply Subtype.ext
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    change σ i ∈ y.val.map σ.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simpa [color, eq_iff_iff] using congrArg Prod.snd (hc i).symm
  simpa only [hx, hy] using (h σ x y).symm

theorem InvK.sym {A : Sq N k} (h : InvK A) : Aᵀ = A := by
  ext x y
  exact h.orbit y x x y (by rw [inter_comm])

def up (N k : ℕ) : Mat N (k+1) k :=
  Matrix.of fun x y => if y.val ⊆ x.val then 1 else 0

theorem inv_up : InvK (up N k) := by
  intro σ x y
  simp [up, perm, Finset.map_subset_map]

/-- On an invariant column family, incidence cannot kill a nonzero vector.
At a least occupied intersection, all summands are zero or have the same sign. -/
theorem up_nonzero (hN : 2*k < N) {A : Sq N k} (h : InvK A) (ha : A ≠ 0) :
    up N k * A ≠ 0 := by
  classical
  let P : ℕ → Prop := fun r => ∃ x y, A x y ≠ 0 ∧ (x.val ∩ y.val).card = r
  have hp : ∃ r, P r := by
    by_contra! he
    apply ha
    ext x y
    exact by_contra fun hxy => he _ ⟨x, y, hxy, rfl⟩
  obtain ⟨x,y,hn,hr⟩ := Nat.find_spec hp
  have hlt : (x.val ∪ y.val).card < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    have := card_union_add_card_inter x.val y.val
    rw [x.property, y.property] at this
    omega
  obtain ⟨j,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (x.val ∪ y.val).card < (univ : Finset (Fin N)).card by simpa using hlt)
  have hjx : j ∉ x.val := fun hj' => hj.2 (mem_union_left _ hj')
  have hjy : j ∉ y.val := fun hj' => hj.2 (mem_union_right _ hj')
  let z : X N (k+1) := ⟨insert j x.val, by rw [card_insert_of_notMem hjx, x.property]⟩
  have hxz : x.val ⊆ z.val := subset_insert _ _
  have hnneg (w : X N k) : 0 ≤ up N k z w * A w y * A x y := by
    by_cases hw : w.val ⊆ z.val
    · simp only [up, of_apply, hw, ↓reduceIte, one_mul]
      by_cases hw' : A w y = 0
      · simp [hw']
      have hmin := Nat.find_min' hp (show P (w.val ∩ y.val).card from ⟨w,y,hw',rfl⟩)
      have hsub : w.val ∩ y.val ⊆ x.val ∩ y.val := by
        intro i hi
        obtain ⟨hiw,hiy⟩ := mem_inter.mp hi
        rcases mem_insert.mp (show i ∈ insert j x.val from hw hiw) with rfl | hm
        · contradiction
        exact mem_inter.mpr ⟨hm,hiy⟩
      rw [h.orbit w x y y (le_antisymm (card_le_card hsub) (hr ▸ hmin))]
      exact mul_self_nonneg _
    · simp [up, hw]
  have hpos : 0 < (up N k * A) z y * A x y := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_pos' (fun i _ => hnneg i)
    exact ⟨x, mem_univ _, by simpa [up, hxz] using mul_self_pos.mpr hn⟩
  intro hz
  simp [hz] at hpos

/-- Level projectors, indexed in the order in which levels first appear. -/
structure Frame (N k : ℕ) where
  p : Fin (k+1) → Sq N k
  inv : ∀ i, InvK (p i)
  nz : ∀ i, p i ≠ 0
  orth : ∀ i j, p i * p j = if i = j then p i else 0
  total : ∑ i, p i = 1

lemma Frame.proj_sq (F : Frame N k) (i : Fin (k+1)) : F.p i * F.p i = F.p i := by
  simp [F.orth]

def Frame.diag (F : Frame N k) (c : Fin (k+1) → ℝ) : Sq N k :=
  ∑ i, c i • F.p i

theorem Frame.inv_diag (F : Frame N k) (c : Fin (k+1) → ℝ) :
    InvK (F.diag c) := InvK.sum fun i => (F.inv i).smul _

theorem Frame.diag_proj (F : Frame N k) (c : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    F.diag c * F.p i = c i • F.p i := by
  simp [Frame.diag, Matrix.sum_mul, F.orth, apply_ite]

theorem Frame.diag_inj (F : Frame N k) : Function.Injective F.diag := by
  intro c d he
  funext i
  have h := congrArg (· * F.p i) he
  rw [F.diag_proj, F.diag_proj] at h
  exact smul_left_injective ℝ (F.nz i) h

/-- At most k+1 orbits, so the k+1 nonzero projections already span. -/
theorem Frame.expand (F : Frame N k) {A : Sq N k} (ha : InvK A) :
    ∃ c, F.diag c = A := by
  classical
  let T (i : Fin (k+1)) := {xy : X N k × X N k //
    (xy.1.val ∩ xy.2.val).card = i.val}
  let ev (B : Sq N k) (i : Fin (k+1)) :=
    if h : Nonempty (T i) then B (Classical.choice h).val.1 (Classical.choice h).val.2 else 0
  have sep {B C : Sq N k} (hb : InvK B) (hc : InvK C) (he : ev B = ev C) : B = C := by
    ext x y
    let i : Fin (k+1) := ⟨(x.val ∩ y.val).card,
      Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq x.property)⟩
    have hi : Nonempty (T i) := ⟨⟨(x,y),rfl⟩⟩
    have h := congrFun he i
    simp only [ev, hi, ↓reduceDIte] at h
    exact (hb.orbit _ x _ y (Classical.choice hi).property).symm.trans
      (h.trans (hc.orbit _ x _ y (Classical.choice hi).property))
  let e : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ) :=
    { toFun := fun c => ev (F.diag c)
      map_add' := by
        intro c d
        funext i
        simp [ev, Frame.diag, add_smul, sum_add_distrib]
        split <;> simp
      map_smul' := by
        intro t c
        funext i
        simp [ev, Frame.diag, mul_smul, ← Finset.smul_sum] }
  have inj : Function.Injective e := fun c d he =>
    F.diag_inj (sep (F.inv_diag c) (F.inv_diag d) he)
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective inj (ev A)
  exact ⟨c, sep (F.inv_diag c) ha hc⟩

theorem Frame.trace_pos (F : Frame N k) (i : Fin (k+1)) : 0 < (F.p i).trace := by
  have h : (F.p i).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, (F.inv i).sym, F.orth]
      using posSemidef_conjTranspose_mul_self (F.p i)
  exact lt_of_le_of_ne h.trace_nonneg (Ne.symm (mt h.trace_eq_zero_iff.mp (F.nz i)))

end PC
end

noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1000000
variable {N k m a b : ℕ}

theorem Frame.diag_mul (F : Frame N k) (c d : Fin (k+1) → ℝ) :
    F.diag c * F.diag d = F.diag (c*d) := by
  conv_lhs => rhs; unfold Frame.diag
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, F.diag_proj, smul_smul, mul_comm, Pi.mul_apply]

theorem Frame.diag_one (F : Frame N k) : F.diag 1 = 1 := by
  simp [Frame.diag, F.total]

theorem Frame.diag_eq (F : Frame N k) (A : Sq N k) (c : Fin (k+1) → ℝ)
    (h : ∀ i, A * F.p i = c i • F.p i) : A = F.diag c := by
  calc
    A = A * ∑ i, F.p i := by rw [F.total, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_sum, h, Frame.diag]

/-- A normalised equivariant embedding with the up operator's positive sign. -/
theorem Frame.step (F : Frame N k) (hN : 2*k < N) :
    ∃ W : Mat N (k+1) k, InvK W ∧ Wᵀ * W = 1 ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ W * F.p i = r • (up N k * F.p i) := by
  obtain ⟨c,hc⟩ := F.expand (inv_up.tr.mul inv_up)
  have hpos (i : Fin (k+1)) : 0 < c i := by
    let A := up N k * F.p i
    have ha : A ≠ 0 := up_nonzero hN (F.inv i) (F.nz i)
    have he : Aᴴ * A = c i • F.p i := by
      unfold A
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, (F.inv i).sym,
        Matrix.mul_assoc, ← Matrix.mul_assoc (up N k)ᵀ, ← hc, F.diag_proj,
        Matrix.mul_smul, F.proj_sq]
    have hp := posSemidef_conjTranspose_mul_self A
    have ht : 0 < (Aᴴ * A).trace := lt_of_le_of_ne hp.trace_nonneg
      (Ne.symm fun hh => ha (conjTranspose_mul_self_eq_zero.mp (hp.trace_eq_zero_iff.mp hh)))
    rw [he, trace_smul, smul_eq_mul] at ht
    exact pos_of_mul_pos_left ht (F.trace_pos i).le
  let d := fun i => (Real.sqrt (c i))⁻¹
  refine ⟨up N k * F.diag d, inv_up.mul (F.inv_diag d), ?_, ?_⟩
  · rw [transpose_mul, (F.inv_diag d).sym, Matrix.mul_assoc,
      ← Matrix.mul_assoc (up N k)ᵀ, ← hc, F.diag_mul, F.diag_mul]
    have he : d * (c * d) = 1 := by
      funext i
      simp only [d, Pi.mul_apply, Pi.one_apply]
      have hr := Real.sqrt_pos.mpr (hpos i)
      field_simp
      nlinarith [Real.sq_sqrt (hpos i).le]
    rw [he, F.diag_one]
  · intro i
    exact ⟨d i, inv_pos.mpr (Real.sqrt_pos.mpr (hpos i)),
      by rw [Matrix.mul_assoc, F.diag_proj, Matrix.mul_smul]⟩

theorem slice_card (N k : ℕ) : Fintype.card (X N k) = N.choose k := by
  rw [Fintype.card_of_subtype (powersetCard k (univ : Finset (Fin N)))
    (by simp [mem_powersetCard]), card_powersetCard, card_univ, Fintype.card_fin]

theorem slice_grows (hN : 2*(k+1) ≤ N) :
    Fintype.card (X N k) < Fintype.card (X N (k+1)) := by
  rw [slice_card, slice_card]
  have ht := Nat.mul_lt_mul_of_pos_left (show k+1 < N-k by omega)
    (Nat.choose_pos (show k ≤ N by omega))
  rw [← Nat.choose_succ_right_eq] at ht
  exact lt_of_mul_lt_mul_right ht (Nat.zero_le _)

/-- The next level is the orthogonal complement of all lifted levels. -/
theorem Frame.extend (F : Frame N k) (hN : 2*(k+1) ≤ N) :
    ∃ (G : Frame N (k+1)) (W : Mat N (k+1) k), InvK W ∧ Wᵀ * W = 1 ∧
      (∀ i, G.p i.castSucc = W * F.p i * Wᵀ) ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ W * F.p i = r • (up N k * F.p i) := by
  obtain ⟨W,hw,hi,hs⟩ := F.step (by omega)
  let L := fun A : Sq N k => W * A * Wᵀ
  let R := (1 : Sq N (k+1)) - W * Wᵀ
  have hmul (A B : Sq N k) : L A * L B = L (A*B) := by
    unfold L
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hi, Matrix.one_mul]
  have hrl (A : Sq N k) : R * L A = 0 := by
    unfold R L
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hi, Matrix.one_mul, sub_self]
  have hlr (A : Sq N k) : L A * R = 0 := by
    unfold R L
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hi, Matrix.one_mul, sub_self]
  have hrr : R * R = R := by
    have h := hrl 1
    simp only [L, Matrix.mul_one] at h
    change R * (1 - W * Wᵀ) = R
    rw [Matrix.mul_sub, Matrix.mul_one, h, sub_zero]
  have hr : R ≠ 0 := by
    intro h
    have e := congrArg Matrix.trace (sub_eq_zero.mp h)
    rw [trace_mul_comm, hi, trace_one, trace_one] at e
    exact (ne_of_lt (slice_grows hN)) (by exact_mod_cast e.symm)
  have hn (i : Fin (k+1)) : L (F.p i) ≠ 0 := by
    intro h
    have e := congrArg (fun A => Wᵀ * A * W) h
    simp only [L, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hi, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at e
    exact F.nz i e
  let p : Fin (k+1+1) → Sq N (k+1) := Fin.lastCases R (fun i => L (F.p i))
  have hlast : p (Fin.last (k+1)) = R := by simp [p]
  have hcast (i : Fin (k+1)) : p i.castSucc = L (F.p i) := by simp [p]
  refine ⟨⟨p, ?_, ?_, ?_, ?_⟩, W, hw, hi, hcast, hs⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [hlast]; exact InvK.one.sub (hw.mul hw.tr)
    | cast j => rw [hcast]; exact (hw.mul (F.inv j)).mul hw.tr
  · intro i
    cases i using Fin.lastCases with
    | last => rw [hlast]; exact hr
    | cast j => rw [hcast]; exact hn j
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [hlast, hrr]
    · simp [hlast, hcast, hrl]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · simp [hlast, hcast, hlr]
    · simp only [hcast, hmul, F.orth, Fin.castSucc_inj]
      split <;> simp [L]
  · rw [Fin.sum_univ_castSucc, hlast]
    simp only [hcast, L, ← Matrix.sum_mul, ← Matrix.mul_sum, F.total, Matrix.mul_one, R]
    abel

theorem frame_exists (N k : ℕ) (hN : 2*k ≤ N) : Nonempty (Frame N k) := by
  induction k with
  | zero =>
    have : Nonempty (X N 0) := ⟨⟨∅, rfl⟩⟩
    exact ⟨⟨fun _ => 1, fun _ => InvK.one, fun _ => one_ne_zero,
      fun i j => by have e : i = j := Fin.ext (by omega); simp [e], by simp⟩⟩
  | succ k ih =>
    obtain ⟨F⟩ := ih (by omega)
    obtain ⟨G,_⟩ := F.extend hN
    exact ⟨G⟩

structure Bridge (N a b : ℕ) (hab : a ≤ b) where
  small : Frame N a
  big : Frame N b
  v : Mat N b a
  inv : InvK v
  iso : vᵀ * v = 1
  level : ∀ i, big.p (Fin.castLE (Nat.succ_le_succ hab) i) = v * small.p i * vᵀ

theorem bridge_exists (hab : a ≤ b) (hN : 2*b ≤ N) : Nonempty (Bridge N a b hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨F⟩ := frame_exists N a hN
    exact ⟨⟨F,F,1,InvK.one,by simp, fun i => by simp⟩⟩
  | succ b hb ih =>
    obtain ⟨B⟩ := ih (by omega)
    obtain ⟨G,W,hw,hi,he,_⟩ := B.big.extend hN
    refine ⟨⟨B.small,G,W * B.v,hw.mul B.inv,?_,?_⟩⟩
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hi, Matrix.one_mul, B.iso]
    · intro i
      rw [show Fin.castLE (Nat.succ_le_succ (Nat.le.step hb)) i =
          (Fin.castLE (Nat.succ_le_succ hb) i).castSucc from rfl,
        he, B.level, transpose_mul]
      simp only [Matrix.mul_assoc]

end PC
end

/-! Matrix coordinates on the two-slice commutant.
    The algebra coordinates are per-copy coefficients. The Gram coordinates
    are the same coefficients times the positive dimension of the level. -/
noncomputable section
open Matrix Finset
open scoped MatrixOrder
namespace PC
set_option maxHeartbeats 1200000
variable {N a b k : ℕ} {h : a ≤ b}

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ
abbrev High (a b : ℕ) := {j : Fin (b+1) // a < j.val}
abbrev Coeff (a b : ℕ) := (Fin (a+1) → Two) × (High a b → ℝ)
abbrev Both (N a b : ℕ) := Matrix (X N a ⊕ X N b) (X N a ⊕ X N b) ℝ

def fixed (A : Both N a b) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), A.submatrix (Equiv.sumCongr (perm σ a) (perm σ b))
    (Equiv.sumCongr (perm σ a) (perm σ b)) = A

theorem fixed_blocks (A : Both N a b) :
    fixed A ↔ InvK A.toBlocks₁₁ ∧ InvK A.toBlocks₁₂ ∧ InvK A.toBlocks₂₁ ∧ InvK A.toBlocks₂₂ := by
  constructor
  · intro H
    exact ⟨fun σ x y => congrArg (fun M => M (.inl x) (.inl y)) (H σ),
      fun σ x y => congrArg (fun M => M (.inl x) (.inr y)) (H σ),
      fun σ x y => congrArg (fun M => M (.inr x) (.inl y)) (H σ),
      fun σ x y => congrArg (fun M => M (.inr x) (.inr y)) (H σ)⟩
  · rintro ⟨A₀,A₁,A₂,A₃⟩ σ
    ext (x|x) (y|y)
    · exact A₀ σ x y
    · exact A₁ σ x y
    · exact A₂ σ x y
    · exact A₃ σ x y

def emb (h : a ≤ b) (i : Fin (a+1)) := Fin.castLE (Nat.succ_le_succ h) i
def joinLev (x : Fin (a+1) → ℝ) (y : High a b → ℝ) (j : Fin (b+1)) : ℝ :=
  if hj : a < j.val then y ⟨j,hj⟩ else x ⟨j.val, by omega⟩
def low (c : Coeff a b) (i j : Fin 2) (l : Fin (a+1)) := c.1 l i j
def lastD (c : Coeff a b) := joinLev (low c 1 1) c.2

@[simp] lemma join_emb (h : a ≤ b) (x : Fin (a+1) → ℝ) (y : High a b → ℝ) (i : Fin (a+1)) :
    joinLev x y (emb h i) = x i := by
  have hi : ¬ a < i.val := by omega
  simp [joinLev, emb, hi]

lemma Frame.add (F : Frame N k) (c d : Fin (k+1) → ℝ) :
    F.diag (c+d) = F.diag c + F.diag d := by
  simp [Frame.diag, add_smul, sum_add_distrib]

lemma Frame.smul (F : Frame N k) (r : ℝ) (c : Fin (k+1) → ℝ) :
    F.diag (r • c) = r • F.diag c := by
  simp [Frame.diag, smul_sum, smul_smul]

namespace Bridge
variable (B : Bridge N a b h)
def rep (c : Coeff a b) : Both N a b :=
  fromBlocks (B.small.diag (low c 0 0)) (B.small.diag (low c 0 1) * B.vᵀ)
    (B.v * B.small.diag (low c 1 0)) (B.big.diag (lastD c))

theorem fixed_rep (c : Coeff a b) : fixed (B.rep c) := by
  rw [fixed_blocks]
  simp only [rep, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  exact ⟨B.small.inv_diag _, (B.small.inv_diag _).mul B.inv.tr,
    B.inv.mul (B.small.inv_diag _), B.big.inv_diag _⟩

theorem cross {M : Mat N b a} (hm : InvK M) :
    ∃ c, B.v * B.small.diag c = M := by
  obtain ⟨c,hc⟩ := B.small.expand (hm.tr.mul B.inv)
  have hs := (hm.mul B.inv.tr).sym
  rw [transpose_mul, transpose_transpose] at hs
  exact ⟨c, by rw [hc, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, B.iso, Matrix.mul_one]⟩

theorem range_rep (M : Both N a b) : fixed M ↔ ∃ c, B.rep c = M := by
  constructor
  · intro hm
    obtain ⟨h₀,h₁,h₂,h₃⟩ := (fixed_blocks M).mp hm
    obtain ⟨w,hw⟩ := B.small.expand h₀
    obtain ⟨x,hx⟩ := B.cross h₁.tr
    obtain ⟨y,hy⟩ := B.cross h₂
    obtain ⟨z,hz⟩ := B.big.expand h₃
    have hx' := congrArg Matrix.transpose hx
    rw [transpose_mul, (B.small.inv_diag x).sym, transpose_transpose] at hx'
    let c : Coeff a b := (fun i => !![w i,x i;y i,z (emb h i)], fun j => z j.val)
    have he : lastD c = z := by
      funext j
      unfold lastD joinLev
      split
      · rfl
      · rfl
    refine ⟨c, ?_⟩
    unfold rep
    rw [he, hz, show low c 0 0 = w from rfl, show low c 0 1 = x from rfl,
      show low c 1 0 = y from rfl, hw, hx', hy, fromBlocks_toBlocks]
  · rintro ⟨c,rfl⟩
    exact B.fixed_rep c

theorem faithful : Function.Injective B.rep := by
  intro c d he
  obtain ⟨e₀,e₁,e₂,e₃⟩ := fromBlocks_inj.mp he
  have h₁ := congrArg (· * B.v) e₁
  have h₂ := congrArg (B.vᵀ * ·) e₂
  simp only [Matrix.mul_assoc, B.iso, Matrix.mul_one] at h₁
  simp only [← Matrix.mul_assoc, B.iso, Matrix.one_mul] at h₂
  have f₀ := B.small.diag_inj e₀
  have f₁ := B.small.diag_inj h₁
  have f₂ := B.small.diag_inj h₂
  have f₃ := B.big.diag_inj e₃
  apply Prod.ext
  · funext i
    ext x y
    fin_cases x <;> fin_cases y
    · exact congrFun f₀ i
    · exact congrFun f₁ i
    · exact congrFun f₂ i
    · change low c 1 1 i = low d 1 1 i
      simpa only [lastD, join_emb] using congrFun f₃ (emb h i)
  · funext j
    simpa [lastD, joinLev, j.property] using congrFun f₃ j.val

theorem rep_add (c d : Coeff a b) : B.rep (c+d) = B.rep c + B.rep d := by
  have e : lastD (c+d) = lastD c + lastD d := by
    funext j
    simp only [lastD, joinLev, Pi.add_apply]
    split <;> rfl
  have f (i j) : low (c+d) i j = low c i j + low d i j := rfl
  simp only [rep, e, f, Frame.add, Matrix.mul_add, Matrix.add_mul, fromBlocks_add]

theorem rep_smul (r : ℝ) (c : Coeff a b) : B.rep (r • c) = r • B.rep c := by
  have e : lastD (r • c) = r • lastD c := by
    funext j
    simp only [lastD, joinLev, Pi.smul_apply]
    split <;> rfl
  have f (i j) : low (r • c) i j = r • low c i j := rfl
  simp only [rep, e, f, Frame.smul, Matrix.mul_smul, Matrix.smul_mul, fromBlocks_smul]

theorem rep_star (c : Coeff a b) : B.rep (star c) = (B.rep c)ᵀ := by
  have e : lastD (star c) = lastD c := by
    funext j
    simp [lastD, joinLev, low]
  have f (i j) : low (star c) i j = low c j i := by
    funext l
    simp [low]
  simp only [rep, e, f, fromBlocks_transpose, transpose_mul, transpose_transpose,
    fun x => (B.small.inv_diag x).sym, fun x => (B.big.inv_diag x).sym]

theorem intertwine (z : Fin (b+1) → ℝ) :
    B.big.diag z * B.v = B.v * B.small.diag (z ∘ emb h) := by
  have hf (i : Fin (a+1)) : B.v * B.small.p i = B.big.p (emb h i) * B.v := by
    rw [emb, B.level, Matrix.mul_assoc, B.iso, Matrix.mul_one]
  calc
    _ = B.big.diag z * B.v * ∑ i, B.small.p i := by rw [B.small.total, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      conv_rhs => rhs; unfold Frame.diag
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, B.big.diag_proj, Matrix.smul_mul,
        Matrix.mul_smul, hf, Function.comp_apply]

theorem lift_diag (x : Fin (a+1) → ℝ) :
    B.v * B.small.diag x * B.vᵀ = B.big.diag (joinLev x 0) := by
  apply B.big.diag_eq
  intro j
  by_cases hj : a < j.val
  · have hz (i : Fin (a+1)) : B.big.p (emb h i) * B.big.p j = 0 := by
      have hn : emb h i ≠ j := fun e => by
        have := congrArg Fin.val e
        simp only [emb, Fin.val_castLE] at this
        omega
      simp [B.big.orth, hn]
    simp only [Frame.diag, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      ← B.level, joinLev, hj, ↓reduceDIte, Pi.zero_apply, zero_smul]
    apply Finset.sum_eq_zero
    exact fun i _ => by rw [show Fin.castLE _ i = emb h i from rfl, hz, smul_zero]
  · let i : Fin (a+1) := ⟨j.val, by omega⟩
    have he : j = emb h i := rfl
    rw [he, join_emb, emb, B.level, Matrix.mul_assoc, ← Matrix.mul_assoc B.vᵀ,
      ← Matrix.mul_assoc B.vᵀ B.v, B.iso, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc B.v (B.small.diag x), B.small.diag_proj, Matrix.mul_smul, Matrix.smul_mul]

theorem rep_mul (c d : Coeff a b) : B.rep (c*d) = B.rep c * B.rep d := by
  have tr (z : Fin (b+1) → ℝ) :
      B.vᵀ * B.big.diag z = B.small.diag (z ∘ emb h) * B.vᵀ := by
    simpa only [transpose_mul, (B.small.inv_diag _).sym, (B.big.inv_diag z).sym]
      using congrArg Matrix.transpose (B.intertwine z)
  have f (i j) : low (c*d) i j = low c i 0 * low d 0 j + low c i 1 * low d 1 j := by
    funext l
    simp [low, Matrix.mul_apply, Fin.sum_univ_two]
  have g (u : Coeff a b) : lastD u ∘ emb h = low u 1 1 := by
    funext i
    simp [lastD]
  have e : lastD (c*d) = joinLev (low c 1 0 * low d 0 1) 0 + lastD c * lastD d := by
    funext j
    simp only [lastD, joinLev, f, Pi.add_apply, Pi.mul_apply]
    split <;> simp
  unfold rep
  rw [fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_,?_,?_,?_⟩
  · rw [f, Frame.add, ← Frame.diag_mul, ← Frame.diag_mul, Matrix.mul_assoc _ B.vᵀ,
      ← Matrix.mul_assoc B.vᵀ, B.iso, Matrix.one_mul]
  · rw [f, Frame.add, Matrix.add_mul, ← Frame.diag_mul, ← Frame.diag_mul,
      Matrix.mul_assoc _ B.vᵀ, tr, g]
    simp only [Matrix.mul_assoc]
  · rw [f, Frame.add, Matrix.mul_add, ← Frame.diag_mul, ← Frame.diag_mul,
      ← Matrix.mul_assoc (B.big.diag _), B.intertwine, g]
    simp only [Matrix.mul_assoc]
  · rw [e, Frame.add, ← B.lift_diag, ← Frame.diag_mul, ← Frame.diag_mul]
    simp only [Matrix.mul_assoc]

theorem rep_one : B.rep 1 = 1 := by
  have h₀ : low (1 : Coeff a b) 0 0 = 1 := rfl
  have h₁ : low (1 : Coeff a b) 0 1 = 0 := rfl
  have h₂ : low (1 : Coeff a b) 1 0 = 0 := rfl
  have h₃ : lastD (1 : Coeff a b) = 1 := by
    funext j
    unfold lastD joinLev
    split <;> rfl
  have hz : B.small.diag 0 = 0 := by simp [Frame.diag]
  simp only [rep, h₀, h₁, h₂, h₃, hz, Frame.diag_one, Matrix.zero_mul, Matrix.mul_zero,
    fromBlocks_one]

theorem rep_symm (c : Coeff a b) :
    (B.rep c).IsSymm ↔ ∀ i, (c.1 i).IsSymm := by
  change (B.rep c)ᵀ = B.rep c ↔ _
  rw [← B.rep_star, B.faithful.eq_iff]
  constructor
  · intro he i
    have e := congrArg (fun d : Coeff a b => d.1 i) he
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm] using e
  · intro he
    apply Prod.ext
    · funext i
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using (he i).eq
    · simp

theorem fixed_sqrt {M : Both N a b} (hm : fixed M) (hp : M.PosSemidef) :
    fixed (CFC.sqrt M) := by
  intro σ
  symm
  apply CFC.sqrt_unique
  · rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self M hp.nonneg, hm σ]
  · exact ((CFC.sqrt_nonneg M).posSemidef.submatrix _).nonneg

theorem rep_psd (c : Coeff a b) :
    (B.rep c).PosSemidef ↔ (∀ i, (c.1 i).PosSemidef) ∧ ∀ j, 0 ≤ c.2 j := by
  constructor
  · intro hp
    obtain ⟨d,hd⟩ := (B.range_rep _).mp (fixed_sqrt (B.fixed_rep c) hp)
    have hs : (CFC.sqrt (B.rep c))ᵀ = CFC.sqrt (B.rep c) :=
      (isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg (B.rep c)).posSemidef.isHermitian).eq
    have he : star d * d = c := by
      apply B.faithful
      rw [B.rep_mul, B.rep_star, hd, hs, CFC.sqrt_mul_sqrt_self _ hp.nonneg]
    rw [← he]
    exact ⟨fun i => posSemidef_conjTranspose_mul_self (d.1 i),
      fun j => by simpa using mul_self_nonneg (d.2 j)⟩
  · rintro ⟨hp,hq⟩
    let d : Coeff a b := (fun i => CFC.sqrt (c.1 i), fun j => Real.sqrt (c.2 j))
    have he : star d * d = c := by
      apply Prod.ext
      · funext i
        change star (CFC.sqrt (c.1 i)) * CFC.sqrt (c.1 i) = _
        rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (c.1 i))).star_eq,
          CFC.sqrt_mul_sqrt_self _ (hp i).nonneg]
      · funext j
        change star (Real.sqrt (c.2 j)) * Real.sqrt (c.2 j) = _
        rw [star_trivial, Real.mul_self_sqrt (hq j)]
    rw [← he, B.rep_mul, B.rep_star, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _

def grams (c : Coeff a b) : Coeff a b :=
  (fun i => (B.small.p i).trace • c.1 i, fun j => (B.big.p j.val).trace * c.2 j)

theorem gram_psd (c : Coeff a b) : (B.rep c).PosSemidef ↔
    (∀ i, ((B.grams c).1 i).PosSemidef) ∧ ∀ j, 0 ≤ (B.grams c).2 j := by
  rw [B.rep_psd]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨fun i => (u i).smul (B.small.trace_pos i).le,
      fun j => mul_nonneg (B.big.trace_pos j.val).le (v j)⟩
  · rintro ⟨u,v⟩
    constructor
    · intro i
      have hi := B.small.trace_pos i
      have hi' := (u i).smul (inv_pos.mpr hi).le
      simpa only [grams, inv_smul_smul₀ hi.ne'] using hi'
    · exact fun j => nonneg_of_mul_nonneg_right (v j) (B.big.trace_pos j.val)

theorem gram_traces (c : Coeff a b) :
    (∀ i, ((B.rep c).toBlocks₁₁ * B.small.p i).trace = (B.grams c).1 i 0 0) ∧
    (∀ i, ((B.rep c).toBlocks₂₂ * B.big.p (emb h i)).trace = (B.grams c).1 i 1 1) ∧
    (∀ j : High a b, ((B.rep c).toBlocks₂₂ * B.big.p j.val).trace = (B.grams c).2 j) := by
  have tr (i : Fin (a+1)) : (B.big.p (emb h i)).trace = (B.small.p i).trace := by
    rw [emb, B.level, trace_mul_cycle, B.iso, Matrix.one_mul]
  refine ⟨fun i => ?_, fun i => ?_, fun j => ?_⟩
  · simp [grams, rep, Frame.diag_proj, trace_smul, low, mul_comm]
  · simp [grams, rep, Frame.diag_proj, trace_smul, tr, lastD, low, mul_comm]
  · simp [grams, rep, Frame.diag_proj, trace_smul, lastD, joinLev, j.property, mul_comm]

end Bridge

/-- A faithful unital real algebra representation onto exactly the fixed matrices.
See also Bridge.gram_traces for the two diagonal trace identities and the scalar tail. -/
theorem pc_commutant (hab : a < b) (hN : 2*b ≤ N) :
    ∃ B : Bridge N a b hab.le, Function.Injective B.rep ∧
      (∀ M, fixed M ↔ ∃ c, B.rep c = M) ∧ B.rep 1 = 1 ∧
      (∀ c d, B.rep (c+d) = B.rep c + B.rep d) ∧
      (∀ r : ℝ, ∀ c, B.rep (r • c) = r • B.rep c) ∧
      (∀ c d, B.rep (c*d) = B.rep c * B.rep d) ∧
      (∀ c, (B.rep c).IsSymm ↔ ∀ i, (c.1 i).IsSymm) ∧
      (∀ c, (B.rep c).PosSemidef ↔
        (∀ i, ((B.grams c).1 i).PosSemidef) ∧ ∀ j, 0 ≤ (B.grams c).2 j) := by
  obtain ⟨B⟩ := bridge_exists hab.le hN
  exact ⟨B,B.faithful,B.range_rep,B.rep_one,B.rep_add,B.rep_smul,B.rep_mul,
    B.rep_symm,B.gram_psd⟩

end PC
end

noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1500000
variable {n k : ℕ}

private lemma countX (n m : ℕ) (p : Finset (Fin n) → Prop) [DecidablePred p]
    (s : Finset (Finset (Fin n))) (hs : ∀ z, z ∈ s ↔ z.card = m ∧ p z) :
    (∑ z : X n m, if p z.val then (1 : ℝ) else 0) = s.card := by
  rw [Finset.sum_boole, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun z : Finset (Fin n) =>
      z.card = m) p), Fintype.card_of_subtype s hs]

lemma commonUpper (x y : X n k) (h : (x.val ∪ y.val).card ≤ k+1) :
    ((up n k)ᵀ * up n k) x y =
      ((n - (x.val ∪ y.val).card).choose (k+1 - (x.val ∪ y.val).card) : ℝ) := by
  let s := ((univ : Finset (Fin n)).powersetCard (k+1)).filter (x.val ∪ y.val ⊆ ·)
  have e := countX n (k+1) (x.val ∪ y.val ⊆ ·) s (by simp [s])
  have hc : s.card = (n - (x.val ∪ y.val).card).choose (k+1 - (x.val ∪ y.val).card) := by
    simp only [s, card_filter_powersetCard_subset _ _ _ (subset_univ _) h, card_univ, Fintype.card_fin]
  rw [← hc, ← e, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  simp only [transpose_apply, up, of_apply, union_subset_iff]
  split_ifs <;> simp_all

lemma commonLower (x y : X n (k+1)) :
    (up n k * (up n k)ᵀ) x y = ((x.val ∩ y.val).card.choose k : ℝ) := by
  have e := countX n k (· ⊆ x.val ∩ y.val) ((x.val ∩ y.val).powersetCard k)
    (by simp [and_comm])
  rw [← card_powersetCard, ← e, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  simp only [transpose_apply, up, of_apply, subset_inter_iff]
  split_ifs <;> simp_all

/-- Boolean up/down commutator, counting both sets of common neighbours. -/
theorem boolean_comm (n k : ℕ) :
    (up n (k+1))ᵀ * up n (k+1) =
      up n k * (up n k)ᵀ + ((n:ℝ) - 2*((k:ℝ)+1)) • (1 : Sq n (k+1)) := by
  ext x y
  rw [Matrix.add_apply, commonLower, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hx := x.property
  have hy := y.property
  have hn : k+1 ≤ n := by simpa [hx] using (card_le_univ x.val)
  have hc := card_union_add_card_inter x.val y.val
  by_cases hxy : x = y
  · subst y
    rw [commonUpper x x (by simp [hx])]
    simp [hx, Nat.choose_succ_self_right, Nat.cast_sub hn]
    ring
  have ht : (x.val ∩ y.val).card ≤ k := by
    by_contra! h
    have he : x.val ∩ y.val = x.val :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have he' : x.val ∩ y.val = y.val :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hxy (Subtype.ext (he.symm.trans he'))
  simp only [hxy, ↓reduceIte, mul_zero, add_zero]
  by_cases hu : (x.val ∪ y.val).card ≤ k+1+1
  · rw [commonUpper x y hu, show (x.val ∪ y.val).card = k+1+1 by omega,
      show (x.val ∩ y.val).card = k by omega]
    simp
  · rw [Nat.choose_eq_zero_of_lt (show (x.val ∩ y.val).card < k by omega),
      Nat.cast_zero, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    have hz := z.property
    have no : ¬ (x.val ⊆ z.val ∧ y.val ⊆ z.val) :=
      fun hh => hu ((card_le_card (union_subset hh.1 hh.2)).trans_eq hz)
    simp only [transpose_apply, up, of_apply]
    split_ifs <;> simp_all

def eig (n k i : ℕ) : ℝ := ((k:ℝ)+1-i) * ((n:ℝ)-k-i)

def Spectral (F : Frame n k) : Prop :=
  (up n k)ᵀ * up n k = F.diag (fun i => eig n k i.val)

theorem positive_lift (F : Frame n k) (hf : Spectral F) (W : Mat n (k+1) k)
    (hi : Wᵀ * W = 1)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ W * F.p i = r • (up n k * F.p i)) :
    up n k = W * F.diag (fun i => Real.sqrt (eig n k i.val)) := by
  have act (i : Fin (k+1)) :
      up n k * F.p i = Real.sqrt (eig n k i.val) • (W * F.p i) := by
    obtain ⟨r,hr,he⟩ := hs i
    have he' : up n k * F.p i = r⁻¹ • (W * F.p i) := by
      rw [he, inv_smul_smul₀ hr.ne']
    have eq : eig n k i.val • F.p i = (r⁻¹*r⁻¹) • F.p i := by
      calc
        _ = (up n k * F.p i)ᵀ * (up n k * F.p i) := by
          unfold Spectral at hf
          rw [transpose_mul, (F.inv i).sym, Matrix.mul_assoc, ← Matrix.mul_assoc (up n k)ᵀ,
            hf, F.diag_proj, Matrix.mul_smul, F.proj_sq]
        _ = _ := by
          rw [he', transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            transpose_mul, (F.inv i).sym, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hi,
            Matrix.one_mul, F.proj_sq]
    rw [smul_left_injective ℝ (F.nz i) eq, Real.sqrt_mul_self (inv_pos.mpr hr).le, he']
  calc
    up n k = up n k * ∑ i, F.p i := by rw [F.total, Matrix.mul_one]
    _ = _ := by simp only [Frame.diag, Matrix.mul_sum, Matrix.mul_smul, act]

theorem spectral_exists (n k : ℕ) (hn : 2*k ≤ n) :
    ∃ F : Frame n k, Spectral F := by
  induction k with
  | zero =>
    obtain ⟨F⟩ := frame_exists n 0 hn
    refine ⟨F, ?_⟩
    have e : (fun i : Fin (0+1) => eig n 0 i.val) = (n:ℝ) • (1 : Fin (0+1) → ℝ) := by
      funext i
      have hi : i.val = 0 := by omega
      simp [eig]
    unfold Spectral
    rw [e, Frame.smul, Frame.diag_one]
    ext x y
    have hx := card_eq_zero.mp x.property
    have hy := card_eq_zero.mp y.property
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    rw [commonUpper _ _ (by simp [hx, hy])]
    simp [hxy, hy]
  | succ k ih =>
    obtain ⟨F,hf⟩ := ih (by omega)
    obtain ⟨G,W,_,hi,he,hs⟩ := F.extend hn
    have hu := positive_lift F hf W hi hs
    have ht : W * Wᵀ = 1 - G.p (Fin.last (k+1)) := by
      have hg := G.total
      rw [Fin.sum_univ_castSucc] at hg
      simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum, F.total, Matrix.mul_one] at hg
      exact eq_sub_of_add_eq hg
    have hl : up n k * (up n k)ᵀ =
        W * F.diag (fun i => eig n k i.val) * Wᵀ := by
      rw [hu, transpose_mul, (F.inv_diag _).sym, ← Matrix.mul_assoc, Matrix.mul_assoc W,
        Frame.diag_mul]
      have hsq : (fun i : Fin (k+1) => Real.sqrt (eig n k i.val)) *
          (fun i : Fin (k+1) => Real.sqrt (eig n k i.val)) = (fun i => eig n k i.val) := by
        funext i
        have h₁ : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
        have h₂ : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hn
        exact Real.mul_self_sqrt (show 0 ≤ eig n k i.val by
          unfold eig; exact mul_nonneg (by linarith) (by linarith))
      rw [hsq]
    refine ⟨G, ?_⟩
    unfold Spectral
    rw [boolean_comm, hl]
    apply G.diag_eq
    intro i
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    cases i using Fin.lastCases with
    | cast j =>
      rw [he, Matrix.mul_assoc _ Wᵀ, ← Matrix.mul_assoc Wᵀ, ← Matrix.mul_assoc Wᵀ,
        hi, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc W, F.diag_proj,
        Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
      congr 1
      simp only [eig, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    | last =>
      have hz : Wᵀ * G.p (Fin.last (k+1)) = 0 := by
        rw [show G.p (Fin.last (k+1)) = 1 - W * Wᵀ by rw [ht, sub_sub_cancel],
          Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hi, Matrix.one_mul, sub_self]
      rw [Matrix.mul_assoc, hz, Matrix.mul_zero, zero_add]
      congr 1
      simp only [eig, Fin.val_last, Nat.cast_add, Nat.cast_one]
      ring

end PC
end

/-! Slice k+1 on n+1 points, separating the distinguished address:
    the first summand consists of sets containing it, the second of sets avoiding it.
    Thus the stabilizer acts on X n k ⊕ X n (k+1) by the original slice permutations.
    Level indices are the eigenvalue indices of down-after-up. -/
noncomputable section
open Matrix
namespace PC
set_option maxHeartbeats 1800000
variable {n k : ℕ}

/-- Incidence in the marked/unmarked splitting, including the edge adjoining the address. -/
def fullUp (n k : ℕ) : Matrix (X n (k+1) ⊕ X n (k+2)) (X n k ⊕ X n (k+1)) ℝ :=
  fromBlocks (up n k) 1 0 (up n (k+1))

def oracle (n k : ℕ) : Both n k (k+1) := fromBlocks (-1) 0 0 1
def flipJ : Two := !![-1,0;0,1]
def D2 (r s : ℝ) : Two := !![r,0;0,s]
def q (r s : ℝ) : Two :=
  !![Real.sqrt r / Real.sqrt (r+s), Real.sqrt s / Real.sqrt (r+s);
    Real.sqrt s / Real.sqrt (r+s), -(Real.sqrt r / Real.sqrt (r+s))]
def reflect (u : ℝ) : Two :=
  !![1-2*u,-2*Real.sqrt (u*(1-u));-2*Real.sqrt (u*(1-u)),2*u-1]
def pairGram (r s : ℝ) : Two := !![r*s,Real.sqrt (r*s);Real.sqrt (r*s),r*s+s-r]
def pairUp (r s : ℝ) : Two :=
  !![Real.sqrt (r*s),1;0,Real.sqrt ((r+1)*(s-1))]

lemma angle_coords {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    q r s = !![Real.sqrt (r/(r+s)),Real.sqrt (1-r/(r+s));
      Real.sqrt (1-r/(r+s)),-Real.sqrt (r/(r+s))] := by
  have ht : 0 < r+s := by linarith
  rw [show 1-r/(r+s) = s/(r+s) by field_simp; ring,
    Real.sqrt_div hr, Real.sqrt_div hs.le]
  rfl

theorem angle_reflection {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    (q r s)ᵀ * q r s = 1 ∧
    (q r s)ᵀ * flipJ * q r s = reflect (r/(r+s)) := by
  have ht : 0 < r+s := by linarith
  have ha : 0 ≤ r/(r+s) := div_nonneg hr ht.le
  have hb : 0 ≤ 1-r/(r+s) := sub_nonneg.mpr ((div_le_one ht).mpr (by linarith))
  have h₁ := Real.sq_sqrt ha
  have h₂ := Real.sq_sqrt hb
  rw [angle_coords hr hs, reflect, Real.sqrt_mul ha]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [flipJ, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem angle_levels {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    pairGram r s * q r s = q r s * D2 ((r+1)*s) (r*(s-1)) := by
  have ht : 0 < r+s := by linarith
  have hp := Real.sqrt_pos.mpr ht
  have h₁ := Real.sq_sqrt hr
  have h₂ := Real.sq_sqrt hs.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q, D2, pairGram, Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_mul hr] <;>
    field_simp <;> nlinarith only [h₁, h₂,
      congrArg (fun x => x * Real.sqrt r) h₂, congrArg (fun x => x * Real.sqrt s) h₁]

/-- In marked/unmarked order the adjacent up map is triangular. Its two
    diagonal factors after changing basis are strictly positive for r>0.
    The first column works also for r=0, the one-copy boundary. -/
theorem angle_transport {r s : ℝ} (hr : 0 ≤ r) (hs : 1 < s) :
    pairUp r s * q r s =
      q (r+1) (s-1) * D2 (Real.sqrt ((r+1)*s)) (Real.sqrt (r*(s-1))) ∧
    0 < Real.sqrt ((r+1)*s) ∧ (0 < r → 0 < Real.sqrt (r*(s-1))) := by
  have hr' : 0 < r+1 := by linarith
  have hs' : 0 < s-1 := by linarith
  have hsp : 0 < s := by linarith
  have hp := Real.sqrt_pos.mpr (show 0 < r+s by linarith)
  refine ⟨?_, by positivity, fun h => Real.sqrt_pos.mpr (mul_pos h hs')⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairUp, q, D2, Matrix.mul_apply, Fin.sum_univ_two,
      show r+1+(s-1) = r+s by ring, Real.sqrt_mul hr, Real.sqrt_mul hr'.le] <;>
    field_simp <;> nlinarith [Real.sq_sqrt hr, Real.sq_sqrt hr'.le,
      Real.sq_sqrt hsp.le, Real.sq_sqrt hs'.le,
      congrArg (fun x => x * Real.sqrt s) (Real.sq_sqrt hr),
      congrArg (fun x => x * Real.sqrt s) (Real.sq_sqrt hr'.le),
      congrArg (fun x => x * Real.sqrt r) (Real.sq_sqrt hsp.le),
      congrArg (fun x => x * Real.sqrt r) (Real.sq_sqrt hs'.le)]

def aGram (n k : ℕ) : Coeff k (k+1) :=
  (fun i => pairGram ((k:ℝ)+1-i.val) ((n:ℝ)-k-i.val), fun _ => (n:ℝ)-2*k-1)

def aSign (k : ℕ) : Coeff k (k+1) := (fun _ => flipJ, fun _ => 1)

lemma sign_rep (B : Bridge n k (k+1) (Nat.le_succ _)) :
    B.rep (aSign k) = oracle n k := by
  have f : lastD (aSign k) = 1 := by
    funext j
    unfold lastD joinLev
    split <;> rfl
  have ha : B.small.diag (low (aSign k) 0 0) = -1 := by
    rw [show low (aSign k) 0 0 = ((-1 : ℝ) • (1 : Fin (k+1) → ℝ)) by funext i; simp [low, aSign, flipJ]]
    rw [Frame.smul, Frame.diag_one, neg_one_smul]
  have hz : B.small.diag 0 = 0 := by simp [Frame.diag]
  simp only [Bridge.rep, f, ha, show low (aSign k) 0 1 = 0 from rfl,
    show low (aSign k) 1 0 = 0 from rfl, hz, Matrix.mul_zero, Matrix.zero_mul,
    Frame.diag_one, oracle]

theorem branch_blocks (hn : 2*(k+1) ≤ n) :
    ∃ B : Bridge n k (k+1) (Nat.le_succ _), Spectral B.small ∧
      up n k = B.v * B.small.diag (fun i => Real.sqrt (eig n k i.val)) ∧
      B.rep (aGram n k) = (fullUp n k)ᵀ * fullUp n k ∧
      B.rep (aSign k) = oracle n k := by
  obtain ⟨F,hf⟩ := spectral_exists n k (by omega)
  obtain ⟨G,W,hw,hi,he,hs⟩ := F.extend hn
  let B : Bridge n k (k+1) (Nat.le_succ _) := ⟨F,G,W,hw,hi,fun i => he i⟩
  let d := fun i : Fin (k+1) => eig n k i.val
  let t := fun i => Real.sqrt (d i)
  have hu : up n k = B.v * B.small.diag t := positive_lift F hf W hi hs
  refine ⟨B,hf,hu,?_,sign_rep B⟩
  have hl : up n k * (up n k)ᵀ = B.big.diag (joinLev d 0) := by
    have hsq : t*t = d := by
      funext i
      have h₁ : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
      have h₂ : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hn
      exact Real.mul_self_sqrt (show 0 ≤ ((k:ℝ)+1-i.val)*((n:ℝ)-k-i.val)
        from mul_nonneg (by linarith) (by linarith))
    rw [hu, transpose_mul, (B.small.inv_diag _).sym, ← Matrix.mul_assoc, Matrix.mul_assoc B.v,
      Frame.diag_mul, hsq, B.lift_diag]
  have ht : lastD (aGram n k) = (1 : Fin (k+2) → ℝ) +
      (joinLev d 0 + ((n:ℝ)-2*((k:ℝ)+1)) • 1) := by
    funext j
    simp only [lastD, joinLev, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    split <;> simp [aGram, low, pairGram, d, eig] <;> ring
  have hh : (up n k)ᵀ * up n k = B.small.diag d := hf
  simp only [fullUp, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, transpose_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.one_mul, Matrix.mul_one,
    Bridge.rep, fromBlocks_inj]
  refine ⟨hh.symm,?_,hu.symm,?_⟩
  · change B.small.diag t * B.vᵀ = (up n k)ᵀ
    simpa only [transpose_mul, (B.small.inv_diag _).sym] using (congrArg Matrix.transpose hu).symm
  · rw [ht, Frame.add, Frame.add, Frame.smul, Frame.diag_one, boolean_comm, hl]

theorem pc_angle (hn : 2*(k+1)+2 ≤ n+1) :
    ∃ B : Bridge n k (k+1) (Nat.le_succ _),
      (∀ M, fixed M ↔ ∃ c, B.rep c = M) ∧
      B.rep (aGram n k) = (fullUp n k)ᵀ * fullUp n k ∧
      B.rep (aSign k) = oracle n k ∧
      (∀ i : Fin (k+1), let r := (k:ℝ)+1-i.val
                         let s := (n:ℝ)-k-i.val
                         let Q := q r s
                         Qᵀ * Q = 1 ∧
                         (aGram n k).1 i * Q = Q * D2 (eig (n+1) (k+1) i.val)
                           (eig (n+1) (k+1) (i.val+1)) ∧
                         Qᵀ * (aSign k).1 i * Q = reflect (r / ((n:ℝ)+1-2*i.val))) ∧
      (∀ j : High k (k+1), j.val.val = k+1 ∧
        (aGram n k).2 j = eig (n+1) (k+1) (k+1) ∧ (aSign k).2 j = 1) := by
  obtain ⟨B,_,_,hg,hs⟩ := branch_blocks (n := n) (k := k) (by omega)
  refine ⟨B,B.range_rep,hg,hs,?_,?_⟩
  · intro i
    let r := (k:ℝ)+1-i.val
    let s := (n:ℝ)-k-i.val
    have h₁ : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
    have h₂ : 2*((k:ℝ)+1)+2 ≤ n+1 := by exact_mod_cast hn
    have hr : 0 ≤ r := by unfold r; linarith
    have hs' : 0 < s := by unfold s; linarith
    obtain ⟨ho,he⟩ := angle_reflection hr hs'
    refine ⟨ho,?_,?_⟩
    · rw [show eig (n+1) (k+1) i.val = (r+1)*s by simp only [eig,r,s,Nat.cast_add,Nat.cast_one]; ring,
        show eig (n+1) (k+1) (i.val+1) = r*(s-1) by simp only [eig,r,s,Nat.cast_add,Nat.cast_one]; ring]
      exact angle_levels hr hs'
    · rw [show (n:ℝ)+1-2*i.val = r+s by unfold r s; ring]
      exact he
  · intro j
    refine ⟨by have := j.property; omega, ?_, rfl⟩
    simp [aGram,eig]
    ring

end PC
end

/-! Finite one-pair moves. Source may be either end. In source-first
    coordinates a rank-one allocation is (x,y)(x,y)ᵀ. Reversing the
    directed edge changes the sign of the off-diagonal entry. -/
noncomputable section
open Real Matrix
namespace PC.Finish
set_option maxHeartbeats 1100000
def beta (N b i : ℕ) : ℝ :=
  2 * arcsin (√(((b:ℝ)-i)/((N:ℝ)-2*i)))

def Pair (t p q p' q' : ℝ) : Prop :=
  ∃ x y : ℝ, x^2 ≤ p ∧ y^2 ≤ q ∧
    p' = p - x^2 + (cos t * x - sin t * y)^2 ∧
    q' = q - y^2 + (sin t * x + cos t * y)^2

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ
def rot (t : ℝ) : Two := !![cos t,-sin t;sin t,cos t]

theorem pair_control {t p q p' q' : ℝ} (h : Pair t p q p' q') :
    ∃ M : Two, M.PosSemidef ∧ M 0 0 ≤ p ∧ M 1 1 ≤ q ∧
      p' = p - M 0 0 + (rot t * M * (rot t)ᵀ) 0 0 ∧
      q' = q - M 1 1 + (rot t * M * (rot t)ᵀ) 1 1 := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := h
  let v : Fin 2 → ℝ := ![x,y]
  refine ⟨vecMulVec v (star v), posSemidef_vecMulVec_self_star v, ?_,?_,?_,?_⟩
  · simpa [v,vecMulVec,pow_two] using hx
  · simpa [v,vecMulVec,pow_two] using hy
  · simp [v,vecMulVec,rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [v,vecMulVec,rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    ring

theorem pair_reverse {t p q p' q' : ℝ} (h : Pair t p q p' q') :
    Pair t q p q' p' := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := h
  exact ⟨y,-x,by simpa using hy,by simpa using hx,by ring,by ring⟩

theorem beta_bounds {N b i : ℕ} (hn : 2*b+2 ≤ N) (hi : i < b) :
    0 < beta N b i ∧ beta N b i ≤ π/2 ∧ 1 ≤ beta N b i * √(N:ℝ) := by
  have hn' : 2*(b:ℝ)+2 ≤ N := by exact_mod_cast hn
  have hi' : (i:ℝ)+1 ≤ b := by exact_mod_cast hi
  have hN : 0 < (N:ℝ) := by linarith
  have hd : 0 < (N:ℝ)-2*i := by linarith
  let u := ((b:ℝ)-i)/((N:ℝ)-2*i)
  have hu : 0 < u := div_pos (by linarith) hd
  have hu' : u ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have hs : √u ≤ 1 := by nlinarith [Real.sq_sqrt hu.le]
  have ha := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg u)
  have ht : 0 < arcsin (√u) := by
    exact lt_of_le_of_ne ha (Ne.symm (mt Real.arcsin_eq_zero_iff.mp (Real.sqrt_pos.mpr hu).ne'))
  have hx : arcsin (√u) ≤ π/4 := by
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith [Real.sqrt_nonneg u], hs⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 2]
  have hlo : 1 ≤ u * N := by
    have h1 : 1 ≤ u * ((N:ℝ)-2*i) := by
      unfold u
      rw [div_mul_cancel₀ _ hd.ne']
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hu.le)
  have hl : 1 ≤ √u * √(N:ℝ) := by
    rw [← Real.sqrt_mul hu.le]
    simpa using Real.sqrt_le_sqrt hlo
  have hsa : √u ≤ arcsin (√u) := by
    simpa only [Real.sin_arcsin (by linarith [Real.sqrt_nonneg u]) hs] using
      Real.sin_le ha
  change 0 < 2 * arcsin (√u) ∧ 2 * arcsin (√u) ≤ π/2 ∧ 1 ≤ 2 * arcsin (√u) * √(N:ℝ)
  exact ⟨by linarith,by linarith,hl.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩

/-- Choose the allocated amplitudes to hit every intermediate source mass exactly. -/
lemma pair_partial {t u v w : ℝ} (ht : 0 < t) (ht' : t ≤ π/2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hwu : w ≤ u)
    (hl : cos t * u - sin t * v ≤ w) :
    Pair t (u^2) (v^2) (w^2) (u^2+v^2-w^2) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith [Real.pi_pos],ht'⟩)
  suffices ∃ x y : ℝ, x^2 ≤ u^2 ∧ y^2 ≤ v^2 ∧ w^2 = u^2-x^2+(cos t*x-sin t*y)^2 by
    obtain ⟨x,y,hx,hy,he⟩ := this
    refine ⟨x,y,hx,hy,he,?_⟩
    rw [he]
    linear_combination -(x^2+y^2) * Real.sin_sq_add_cos_sq t
  by_cases h : w ≤ cos t * u
  · let y := (cos t*u-w)/sin t
    have hy : 0 ≤ y := div_nonneg (by linarith) hs.le
    have hvy : y ≤ v := (div_le_iff₀ hs).mpr (by nlinarith)
    have he : sin t*y = cos t*u-w := mul_div_cancel₀ _ hs.ne'
    refine ⟨u,y,le_rfl,by nlinarith,?_⟩
    rw [he]
    ring
  · let x := √(u^2-w^2)/sin t
    have he : sin t*x = √(u^2-w^2) := mul_div_cancel₀ _ hs.ne'
    have hx : sin t ^ 2 * x^2 = u^2-w^2 := by
      rw [← mul_pow, he, Real.sq_sqrt (by nlinarith)]
    have hb : (cos t*u)^2 ≤ w^2 := by nlinarith [mul_nonneg hc hu]
    refine ⟨x,0,?_,by simpa using sq_nonneg v,?_⟩
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
      nlinarith [congrArg (fun r => r * u^2) (Real.sin_sq_add_cos_sq t)]
    · linear_combination hx - x^2 * Real.sin_sq_add_cos_sq t

lemma turn {t M a d : ℝ} (ht : 0 < t) (ht' : t ≤ π/2) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hda : d ≤ a) (ha : a ≤ π/2) (hdiff : a-d ≤ t) :
    Pair t ((M*sin a)^2) ((M*cos a)^2) ((M*sin d)^2) ((M*cos d)^2) := by
  have hu := sin_nonneg_of_nonneg_of_le_pi (hd.trans hda) (by linarith [pi_pos])
  have hv := cos_nonneg_of_mem_Icc (show a ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith [pi_pos],ha⟩)
  have hw := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos])
  have hlo := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ a-t by linarith)
    (hda.trans ha) (by linarith)
  have hhi := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ d) ha hda
  have he : (M*cos d)^2 = (M*sin a)^2 + (M*cos a)^2 - (M*sin d)^2 := by
    linear_combination M^2 * Real.sin_sq_add_cos_sq d - M^2 * Real.sin_sq_add_cos_sq a
  rw [he]
  apply pair_partial ht ht' (mul_nonneg hM hu) (mul_nonneg hM hv) (mul_nonneg hM hw)
    (mul_le_mul_of_nonneg_left hhi hM)
  rw [sin_sub] at hlo
  convert mul_le_mul_of_nonneg_left hlo hM using 1
  ring

/-- Reparametrise a pair by the source angle. -/
lemma polar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    let a := arctan (√(p/q))
    (√(p+q)*sin a)^2 = p ∧ (√(p+q)*cos a)^2 = q := by
  dsimp only
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sin_sq_arctan, cos_sq_arctan,
    Real.sq_sqrt (div_nonneg hp hq.le)]
  have h : 0 < p+q := by positivity
  constructor <;> field_simp <;> ring

/-- Part (i), using q>0 since the paper's ratio p/q must be defined. -/
theorem pc_finish_one {N b i : ℕ} (hn : 2*b+2 ≤ N) (hi : i < b)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : arctan (√(p/q)) ≤ beta N b i) :
    Pair (beta N b i) p q 0 (p+q) := by
  obtain ⟨ht,ht',_⟩ := beta_bounds hn hi
  have h := turn (d := 0) (a := arctan (√(p/q))) ht ht' (sqrt_nonneg (p+q)) le_rfl (arctan_nonneg.mpr (sqrt_nonneg _))
    (arctan_lt_pi_div_two _).le (by simpa using ha)
  obtain ⟨e,f⟩ := polar hp.le hq
  simpa only [e,f,sin_zero,cos_zero,mul_zero,mul_one,zero_pow (by decide : 2 ≠ 0),
    Real.sq_sqrt (by positivity : 0 ≤ p+q)] using h

end PC.Finish
end

noncomputable section
open Real
namespace PC.Finish
set_option maxHeartbeats 1600000

abbrev State := ℕ → ℝ
def atL (i : ℕ) (p : ℝ) : State := fun j => if i=j then p else 0
lemma at_zero (i : ℕ) : atL i 0 = 0 := by ext; simp [atL]
lemma at_add (i : ℕ) (p q : ℝ) : atL i (p+q) = atL i p + atL i q := by
  ext j
  simp [atL]
  split <;> simp
lemma at_nn (i : ℕ) {p : ℝ} (h : 0 ≤ p) : 0 ≤ atL i p := by
  intro j
  simp [atL]
  split <;> simp_all

variable {N b i j : ℕ} {x y z s : State} {u v : ℝ}

/-- One step uses just one physical adjacent edge. Cost is an upper bound,
    with zero steps, sequential composition and weakening of the bound. -/
inductive Run (N b : ℕ) : ℝ → State → State → Prop
  | nil (x : State) : Run N b 0 x x
  | step {i j : ℕ} (hij : j=i+1 ∨ i=j+1) (hb : max i j ≤ b)
      {p q p' q' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
      (h : Pair (beta N b (min i j)) p q p' q') {s : State} (hs : 0 ≤ s) :
      Run N b 1 (atL i p + atL j q + s) (atL i p' + atL j q' + s)
  | seq {u v : ℝ} {x y z : State} : Run N b u x y → Run N b v y z → Run N b (u+v) x z
  | weaken {u v : ℝ} {x y : State} : Run N b u x y → u ≤ v → Run N b v x y

theorem Run.frame (h : Run N b u x y) (hs : 0 ≤ s) : Run N b u (x+s) (y+s) := by
  induction h with
  | nil => exact .nil _
  | step hij hb hp hq h hr =>
    simpa only [add_assoc] using (Run.step hij hb hp hq h (add_nonneg hr hs))
  | seq _ _ f g => exact .seq f g
  | weaken _ le f => exact .weaken f le

/-- A bound for a derivation really bounds its integer number of rounds. -/
def Round (N b : ℕ) (x y : State) : Prop :=
  ∃ (i : ℕ) (p q p' q' : ℝ) (s : State), i < b ∧ 0 ≤ s ∧ 0 ≤ p ∧ 0 ≤ q ∧
    Pair (beta N b i) p q p' q' ∧ x = atL i p + atL (i+1) q + s ∧
    y = atL i p' + atL (i+1) q' + s

theorem Run.count (h : Run N b u x y) :
    ∃ m : ℕ, (m:ℝ) ≤ u ∧ (Relation.ReflTransGen
      (fun x y : ℕ × State => y.1 = x.1+1 ∧ Round N b x.2 y.2) (0,x) (m,y)) := by
  suffices ∀ l : ℕ, ∃ m : ℕ, (m:ℝ) ≤ u ∧ Relation.ReflTransGen
      (fun x y : ℕ × State => y.1 = x.1+1 ∧ Round N b x.2 y.2) (l,x) (l+m,y) by
    simpa using this 0
  induction h with
  | nil => exact fun l => ⟨0,by simp,.refl⟩
  | @step i j hij hb p q p' q' hp hq h s hs =>
    intro l
    refine ⟨1, by simp, .single ⟨rfl,?_⟩⟩
    rcases hij with rfl|rfl
    · simp at h
      exact ⟨i,p,q,p',q',s,by omega,hs,hp,hq,h,rfl,rfl⟩
    · simp at h
      exact ⟨j,q,p,q',p',s,by omega,hs,hq,hp,pair_reverse h,
        by simp [add_comm],by simp [add_comm]⟩
  | seq _ _ f g =>
    intro l
    obtain ⟨m,hm,hm'⟩ := f l
    obtain ⟨n,hn,hn'⟩ := g (l+m)
    exact ⟨m+n,by rw [Nat.cast_add]; exact add_le_add hm hn,
      by rw [← Nat.add_assoc]; exact hm'.trans hn'⟩
  | weaken _ le f =>
    intro l
    obtain ⟨m,hm,h'⟩ := f l
    exact ⟨m,hm.trans le,h'⟩

def point (i j : ℕ) (M a : ℝ) :=
  atL i ((M*sin a)^2) + atL j ((M*cos a)^2)

theorem run_turn (hn : 2*b+2 ≤ N) (hij : j=i+1 ∨ i=j+1) (hb : max i j ≤ b)
    {M a d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (hda : d ≤ a) (ha : a ≤ π/2) :
    Run N b (1+(a-d)*√(N:ℝ)) (point i j M a) (point i j M d) := by
  let t := beta N b (min i j)
  obtain ⟨ht,ht',hmin⟩ := beta_bounds hn (show min i j < b by omega)
  have aux : ∀ (m : ℕ) (e : ℝ), d ≤ e → e ≤ π/2 → e-d ≤ m*t →
      Run N b m (point i j M e) (point i j M d) := by
    intro m
    induction m with
    | zero =>
      intro e hde he h
      have : e=d := by push_cast at h; linarith
      rw [this,Nat.cast_zero]
      exact .nil _
    | succ m ih =>
      intro e hde he h
      let f := max d (e-t)
      have hf : d ≤ f := le_max_left _ _
      have hfe : f ≤ e := max_le hde (sub_le_self _ ht.le)
      have hef : e-f ≤ t := by linarith [show e-t ≤ f from le_max_right _ _]
      have hfd : f-d ≤ m*t := by
        rw [sub_le_iff_le_add]
        apply max_le
        · exact le_add_of_nonneg_left (mul_nonneg (by positivity) ht.le)
        · rw [Nat.cast_succ] at h
          linarith
      have h₁ : Run N b 1 (point i j M e) (point i j M f) := by
        simpa only [point,add_zero] using
          (Run.step hij hb (sq_nonneg _) (sq_nonneg _)
            (turn ht ht' hM (hd.trans hf) hfe he hef) (le_refl (0 : State)))
      rw [Nat.cast_succ,add_comm]
      exact h₁.seq (ih f hf (hfe.trans he) hfd)
  let m := ⌈(a-d)*√(N:ℝ)⌉₊
  have hcost : (m:ℝ) ≤ 1+(a-d)*√(N:ℝ) := by
    rw [add_comm]
    exact (Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hda) (sqrt_nonneg _))).le
  have htime : a-d ≤ m*t := calc
    a-d ≤ (a-d)*(t*√(N:ℝ)) := le_mul_of_one_le_right (sub_nonneg.mpr hda) hmin
    _ = ((a-d)*√(N:ℝ))*t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) ht.le
  exact (aux m a hda ha htime).weaken hcost

/-- The source angle bounds both a complete drain and the reverse deposit. -/
theorem pair_budget (hn : 2*b+2 ≤ N) (hij : j=i+1 ∨ i=j+1) (hb : max i j ≤ b)
    {p q w : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hw : 0 ≤ w) (h : p ≤ w^2*q) :
    Run N b (1+w*√(N:ℝ)) (atL i p + atL j q) (atL j (p+q)) ∧
    Run N b (1+w*√(N:ℝ)) (atL j (p+q)) (atL i p + atL j q) := by
  let a := arctan (√(p/q))
  let M := √(p+q)
  have ha : 0 ≤ a := arctan_nonneg.mpr (sqrt_nonneg _)
  have ha' : a ≤ π/2 := (arctan_lt_pi_div_two _).le
  have haw : a ≤ w := (arctan_le_self (sqrt_nonneg _)).trans
    ((sqrt_le_iff.mpr ⟨hw, (div_le_iff₀ hq).mpr h⟩))
  obtain ⟨e,f⟩ := polar hp hq
  have hm : M^2 = p+q := Real.sq_sqrt (by positivity)
  have hcost := mul_le_mul_of_nonneg_right haw (sqrt_nonneg (N:ℝ))
  constructor
  · have g := run_turn hn hij hb (show 0 ≤ M by unfold M; positivity) le_rfl ha ha'
    apply Run.weaken _ (show 1+(a-0)*√(N:ℝ) ≤ 1+w*√(N:ℝ) by linarith)
    simpa only [point, M, a, e, f, cos_zero, sin_zero, mul_one, mul_zero,
      zero_pow (by decide : 2 ≠ 0), at_zero, zero_add, Real.sq_sqrt (by positivity : 0 ≤ p+q)] using g
  · have hb' : max j i ≤ b := by omega
    have g := run_turn hn (Or.symm hij) hb' (show 0 ≤ M by unfold M; positivity)
      (sub_nonneg.mpr ha') (sub_le_self _ ha) le_rfl
    apply Run.weaken _ (show 1+(π/2-(π/2-a))*√(N:ℝ) ≤ 1+w*√(N:ℝ) by linarith)
    simpa only [point, M, a, sin_pi_div_two_sub, cos_pi_div_two_sub, e, f, sin_pi_div_two,
      cos_pi_div_two, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), at_zero,
      add_zero, Real.sq_sqrt (by positivity : 0 ≤ p+q), add_comm (atL j q)] using g

end PC.Finish
end

noncomputable section
open Real Finset
namespace PC.Finish
set_option maxHeartbeats 2000000

variable {N b i j : ℕ} {x y z s : State} {u v : ℝ}

/-- Borrow y*ρ²/4 from the far end, recursively drain to that loan, then
    send it back with the original mass. Other mass is never allocated. -/
theorem jump (hn : 2*b+2 ≤ N) {K ρ : ℝ} (hk : 1 ≤ K)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (i d : ℕ) (hb : i+(d+1) ≤ b)
    {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y)
    (hsmall : (4:ℝ)^(d+1)*p ≤ y*(K*ρ^(d+1))^2) :
    Run N b (2*((d:ℝ)+1)*(1+K*ρ*√(N:ℝ)))
      (atL i p + atL (i+(d+1)) y) (atL (i+(d+1)) (p+y)) := by
  have hK : 0 < K := by linarith
  have hw : 0 ≤ K*ρ := by positivity
  have htime : 0 ≤ 1+K*ρ*√(N:ℝ) := by positivity
  induction d generalizing y with
  | zero =>
    simp only [zero_add, pow_one] at hsmall
    have hq : p ≤ (K*ρ)^2*y := by nlinarith
    exact ((pair_budget hn (Or.inl rfl) (show max i (i+1) ≤ b by omega) hp hy hw hq).1).weaken
      (by push_cast; linarith)
  | succ d ih =>
    let j := i+(d+1)
    let z := y*ρ^2/4
    have hz : 0 < z := by unfold z; positivity
    have hz' : z ≤ y/4 := by
      unfold z
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hy.le (by nlinarith)) (by norm_num)
    have hy' : 0 < y-z := by linarith
    have hi : (4:ℝ)^(d+1)*p ≤ z*(K*ρ^(d+1))^2 := by
      rw [pow_succ (4:ℝ) (d+1), pow_succ ρ (d+1)] at hsmall
      unfold z
      linarith
    have hp' : p ≤ y*(K*ρ)^2/4 := by
      have h1 : (4:ℝ)^(d+1) ≥ 4 := by
        simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (show 1 ≤ d+1 by omega)
      have h2 : ρ^(d+1) ≤ 1 := pow_le_one₀ hr.le hr'
      have h3 : ρ^(d+1+1) ≤ ρ := by
        rw [pow_succ]
        exact mul_le_of_le_one_left hr.le h2
      have h4 : y*(K*ρ^(d+1+1))^2 ≤ y*(K*ρ)^2 := by gcongr
      have h5 : (4:ℝ) ≤ 4^(d+1+1) := by rw [pow_succ]; linarith
      nlinarith only [hsmall,h4,mul_le_mul_of_nonneg_right h5 hp]
    have hzz : z ≤ y*(K*ρ)^2/4 := by
      unfold z
      gcongr
      exact le_mul_of_one_le_left hr.le hk
    have hpay : p+z ≤ (K*ρ)^2*(y-z) := by
      have h := mul_le_mul_of_nonneg_left (show y/2 ≤ y-z by linarith) (sq_nonneg (K*ρ))
      nlinarith only [hp',hzz,h]
    have hend : max j (j+1) ≤ b := by unfold j; omega
    have f := (pair_budget hn (Or.inl rfl) hend hz.le hy' hw
      (show z ≤ (K*ρ)^2*(y-z) by linarith)).2
    have mid := ih (by omega) hz hi
    have g := (pair_budget hn (Or.inl rfl) hend (add_nonneg hp hz.le) hy' hw hpay).1
    rw [show z+(y-z)=y by ring] at f
    rw [show p+z+(y-z)=p+y by ring] at g
    have f' := f.frame (at_nn i hp)
    have mid' := mid.frame (at_nn (j+1) hy'.le)
    rw [add_comm _ (atL i p), add_comm _ (atL i p), ← add_assoc] at f'
    have all := (f'.seq mid').seq g
    apply all.weaken
    push_cast
    linarith

theorem empty_prefix (hn : 2*b+2 ≤ N) {K ρ : ℝ} (hk : 1 ≤ K)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (m L : ℕ) (hm : m ≤ L) (hl : L ≤ b)
    (s : State) (hs : 0 ≤ s) (hy : 0 < s L)
    (hsmall : ∀ i < m, (4:ℝ)^L * s i ≤ s L * (K * ρ^L)^2) :
    ∃ t : State, Run N b ((m:ℝ)*(2*b*(1+K*ρ*√(N:ℝ)))) s t ∧
      0 ≤ t ∧ (∀ i < m, t i = 0) ∧ s L ≤ t L ∧
      ∀ i, m ≤ i → i ≠ L → t i = s i := by
  induction m with
  | zero =>
    exact ⟨s,by simpa using (Run.nil (N:=N) (b:=b) s),hs,by simp,le_rfl,fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨t,ht,htn,hz,hL,hkeep⟩ := ih (by omega) (fun i hi => hsmall i (by omega))
    have htm := hkeep m le_rfl (by omega)
    let d := L-m-1
    have hd : m+(d+1) = L := by unfold d; omega
    have hdl : d+1 ≤ L := by omega
    have hK : 0 < K := by linarith
    have hsize : (4:ℝ)^(d+1)*t m ≤ t L * (K*ρ^(d+1))^2 := by
      calc
        _ ≤ 4^L * s m := by
          rw [htm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdl) (hs m)
        _ ≤ _ := (hsmall m (by omega)).trans (by
          have hpow := pow_le_pow_of_le_one hr.le hr' hdl
          have hnn : 0 ≤ t L := htn L
          exact mul_le_mul hL (by gcongr) (sq_nonneg _) hnn)
    have g := jump hn hk hr hr' m d (by omega) (htn m) (hy.trans_le hL) hsize
    rw [hd] at g
    let r := t - (atL m (t m) + atL L (t L))
    have hml : m ≠ L := by omega
    have hrn : 0 ≤ r := by
      intro i
      change 0 ≤ t i - (atL m (t m) i + atL L (t L) i)
      by_cases hm' : m=i
      · subst i; simp [atL, Ne.symm hml]
      by_cases hl' : L=i
      · subst i; simp [atL, hml]
      simpa [atL,hm',hl'] using htn i
    have g' := g.frame hrn
    rw [show atL m (t m) + atL L (t L) + r = t by unfold r; abel] at g'
    let T := atL L (t m + t L) + r
    have eq (i : ℕ) (h : i ≠ L) : T i = t i - atL m (t m) i := by
      simp [T,r,atL,Ne.symm h]
    refine ⟨T, (ht.seq g').weaken ?_, add_nonneg (at_nn _ (add_nonneg (htn m) (htn L))) hrn,
      ?_,?_,?_⟩
    · have h : (d:ℝ)+1 ≤ b := by exact_mod_cast (hdl.trans hl)
      have hv : 0 ≤ 1+K*ρ*√(N:ℝ) := by positivity
      rw [Nat.cast_succ, add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hv)
    · intro i hi
      rw [eq i (by omega)]
      by_cases hmi : m=i
      · subst i; simp [atL]
      simp [hz i (by omega), atL,hmi]
    · have hpos := htn m
      simp [T,r,atL,hml]
      change 0 ≤ t m at hpos
      linarith
    · intro i hi h
      rw [eq i h, hkeep i (by omega) h]
      simp [atL,show m ≠ i by omega]

/-- Part (ii). The only size condition on the input beyond nonnegativity
    and a reservoir is that the low mass is at most one. -/
theorem pc_finish (b : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N l L : ℕ), 2*b+2 ≤ N → l < L → L ≤ b →
      ∀ s : State, 0 ≤ s → c ≤ s L →
        ∀ δ : ℝ, δ = ∑ i ∈ range (l+1), s i → δ ≤ 1 →
          ∃ t : State, (∀ i ≤ l, t i = 0) ∧ 0 ≤ t ∧
            Run N b (C*(1 + δ ^ (1/(2*(L:ℝ))) * √(N:ℝ))) s t := by
  let K := 1 + (4:ℝ)^b/c
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk' : 0 < K := by linarith
  let C := 1 + (b:ℝ)*(2*b)*K
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N l L hn hl hb s hs hy δ he hu
  have hlow (i : ℕ) (hi : i < l+1) : s i ≤ δ := by
    rw [he]
    exact single_le_sum (f := s) (fun j _ => hs j) (mem_range.mpr hi)
  have hδ : 0 ≤ δ := by rw [he]; exact sum_nonneg fun i _ => hs i
  by_cases hzero : δ = 0
  · exact ⟨s,fun i hi => le_antisymm ((hlow i (by omega)).trans_eq hzero) (hs i),
      hs,(Run.nil s).weaken (by positivity)⟩
  let ρ := δ ^ (1/(2*(L:ℝ)))
  have hr : 0 < ρ := Real.rpow_pos_of_pos (lt_of_le_of_ne hδ (Ne.symm hzero)) _
  have hr' : ρ ≤ 1 := Real.rpow_le_one hδ hu (by positivity)
  have hrL : (ρ^L)^2 = δ := by
    rw [← pow_mul]
    unfold ρ
    rw [one_div, show 2*(L:ℝ) = ((L*2:ℕ):ℝ) by push_cast; ring]
    exact Real.rpow_inv_natCast_pow hδ (by omega)
  have hfac : (4:ℝ)^L ≤ s L * K^2 := by
    have he' : c*K = c+4^b := by unfold K; field_simp
    calc
      _ ≤ 4^b := pow_le_pow_right₀ (by norm_num) hb
      _ ≤ c*K := by linarith
      _ ≤ _ := mul_le_mul hy (by nlinarith) hk'.le (hc.le.trans hy)
  have hsmall (i : ℕ) (hi : i < l+1) :
      (4:ℝ)^L * s i ≤ s L * (K*ρ^L)^2 := by
    rw [mul_pow,hrL,← mul_assoc]
    exact mul_le_mul hfac (hlow i hi) (hs i) (by have := hc.trans_le hy; positivity)
  obtain ⟨t,ht,htn,hz,_⟩ := empty_prefix hn hk hr hr' (l+1) L hl hb s hs (hc.trans_le hy) hsmall
  refine ⟨t,fun i hi => hz i (by omega),htn,ht.weaken ?_⟩
  have hm : ((l+1:ℕ):ℝ) ≤ b := by exact_mod_cast (show l+1 ≤ b by omega)
  calc
    _ ≤ (b:ℝ)*(2*b*(K*(1+ρ*√(N:ℝ)))) := by
      apply mul_le_mul hm _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ ≤ _ := by change _ ≤ C * (1 + ρ * √(N:ℝ)); unfold C; nlinarith [mul_nonneg hr.le (Real.sqrt_nonneg (N:ℝ))]
end PC.Finish
end

noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder Interval
namespace PC.Dual
set_option maxHeartbeats 1600000

abbrev Sq (X : Type) := Matrix X X ℝ

section Algebra
variable {X J I L : Type} [Fintype X] [Fintype J] [Fintype I] [Fintype L]

def ip (Y G : Sq X) : ℝ := (Yᵀ*G).trace

lemma entries (Y G : Sq X) : ip Y G = ∑ x, ∑ y, Y x y * G x y := by
  simp only [ip,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rw [Finset.sum_comm]

lemma ip_add (A B C : Sq X) : ip (A+B) C = ip A C + ip B C := by
  simp only [ip,transpose_add,Matrix.add_mul,trace_add]

lemma ip_add' (A B C : Sq X) : ip A (B+C) = ip A B + ip A C := by
  simp only [ip,Matrix.mul_add,trace_add]

lemma ip_sum (A : Sq X) (B : I → Sq X) : ip A (∑ i, B i) = ∑ i, ip A (B i) := by
  simp only [ip,Matrix.mul_sum,trace_sum]

lemma sum_ip (A : I → Sq X) (B : Sq X) : ip (∑ i, A i) B = ∑ i, ip (A i) B := by
  simp only [ip,transpose_sum,Matrix.sum_mul,trace_sum]

lemma ip_nonneg {A B : Sq X} (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ ip A B := by
  classical
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [ip,(isHermitian_iff_isSymm.mp ha.isHermitian).eq,hc,star_eq_conjTranspose,
    Matrix.mul_assoc,trace_mul_comm]
  exact (hb.mul_mul_conjTranspose_same C).trace_nonneg

/-- U i l places the level-l labels of control i into the global list of
    (level,slice) labels. Summing over l retains only the diagonal level blocks.
    The theorem works with arbitrary placements, including unused zero columns. -/
structure Model (X J I L : Type) where
  U : I → L → Matrix X J ℝ
  Ω : I → Sq J

namespace Model
variable (D : Model X J I L)
def cut (i : I) (M : Sq J) : Sq X := ∑ l, D.U i l * M * (D.U i l)ᵀ
def lift (i : I) (Y : Sq X) : Sq J := ∑ l, (D.U i l)ᵀ * Y * D.U i l
def pulse (i : I) (M : Sq J) := D.Ω i * M + M * (D.Ω i)ᵀ
def test (i : I) (Y A : Sq X) :=
  D.lift i A + ((D.Ω i)ᵀ * D.lift i Y + D.lift i Y * D.Ω i)

omit [Fintype I] in
lemma adjoint (i : I) (Y : Sq X) (M : Sq J) :
    ip Y (D.cut i M) = ip (D.lift i Y) M := by
  rw [cut,lift,ip_sum,sum_ip]
  apply Finset.sum_congr rfl
  intro l _
  rw [ip,ip,transpose_mul,transpose_mul,transpose_transpose,
    ← Matrix.mul_assoc Yᵀ,trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [Fintype X] [Fintype I] [Fintype L] in
lemma pulse_adjoint (i : I) (Y M : Sq J) :
    ip Y (D.pulse i M) = ip ((D.Ω i)ᵀ * Y + Y * D.Ω i) M := by
  rw [pulse,ip_add',ip_add,ip,ip,ip,ip,transpose_mul,transpose_transpose,transpose_mul,
    ← Matrix.mul_assoc Yᵀ M,trace_mul_comm (Yᵀ * M)]
  simp only [Matrix.mul_assoc]

def Legal (G V : Sq X) : Prop :=
  ∃ M : I → Sq J, (∀ i, (M i).PosSemidef) ∧
    (G - ∑ i, D.cut i (M i)).PosSemidef ∧ V = ∑ i, D.cut i (D.pulse i (M i))

def Certificate (Y A : Sq X) : Prop := A.PosSemidef ∧ ∀ i, (D.test i Y A).PosSemidef

/-- The slack and the pair controls give the two positive terms separately. -/
theorem instantaneous {G V Y A : Sq X} (leg : D.Legal G V) (cert : D.Certificate Y A) :
    0 ≤ ip A G + ip Y V := by
  obtain ⟨M,hm,hs,rfl⟩ := leg
  have he : ip A G = ip A (G - ∑ i, D.cut i (M i)) + ip A (∑ i, D.cut i (M i)) := by
    rw [← ip_add', sub_add_cancel]
  rw [he,add_assoc,ip_sum,ip_sum,← Finset.sum_add_distrib]
  apply add_nonneg (ip_nonneg cert.1 hs)
  apply Finset.sum_nonneg
  intro i _
  rw [D.adjoint,D.adjoint,D.pulse_adjoint,← ip_add]
  exact ip_nonneg (cert.2 i) (hm i)
end Model
end Algebra

section Analysis
variable {a b : ℝ} {f x g : ℝ → ℝ}

def rate (f x g : ℝ → ℝ) (w t : ℝ) :=
  (deriv f t+w)*(x t-g t)+f t*deriv x t

/-- g is the cumulative removed mass. Its increments may be atomic or singular.
    An initial removal is allowed. No derivative of g is taken. -/
lemma scalar_bound (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hx : AbsolutelyContinuousOnInterval x a b) (hg : MonotoneOn g (Icc a b))
    (hga : 0 ≤ g a) (hfg : g b = 0 ∨ ∀ t ∈ Icc a b, f t ≤ 0) (w : ℝ) :
    IntervalIntegrable (rate f x g w) volume a b ∧
    IntervalIntegrable (fun t => w*(x t-g t)) volume a b ∧
    (∫ t in a..b, rate f x g w t) ≤ f b*(x b-g b) - f a*x a +
      ∫ t in a..b, w*(x t-g t) := by
  have hgm : MonotoneOn g (uIcc a b) := by rwa [uIcc_of_le hab]
  have hgI : IntervalIntegrable g volume a b := hgm.intervalIntegrable
  have hI : IntervalIntegrable (fun t => g t*deriv f t) volume a b := by
    apply intervalIntegrable_iff.mpr
    apply hf.intervalIntegrable_deriv.def'.integrable.bdd_mul
      (c := g b) hgI.def'.integrable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_uIoc (a := a) (b := b))] with t ht
    have h : t ∈ Icc a b := by
      rw [← uIcc_of_le hab]
      exact uIoc_subset_uIcc ht
    have hn := hga.trans (hg (left_mem_Icc.mpr hab) h h.1)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hg h (right_mem_Icc.mpr hab) h.2
  have hp := (hf.intervalIntegrable_deriv.mul_continuousOn hx.continuousOn).add
    (hx.intervalIntegrable_deriv.continuousOn_mul hf.continuousOn)
  have hw := ((hx.continuousOn.intervalIntegrable (μ := volume)).sub hgI).const_mul w
  have e : rate f x g w = fun t => (deriv f t*x t + f t*deriv x t) -
      g t*deriv f t + w*(x t-g t) := by funext t; unfold rate; ring
  rw [e]
  refine ⟨(hp.sub hI).add hw, hw, ?_⟩
  obtain ⟨c,hc,hm⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    hab hga hg hf.intervalIntegrable_deriv
  have hfc : AbsolutelyContinuousOnInterval f c b := hf.mono (by
    rw [uIcc_of_le hc.2,uIcc_of_le hab]
    exact Icc_subset_Icc hc.1 le_rfl)
  rw [intervalIntegral.integral_add (hp.sub hI) hw, intervalIntegral.integral_sub hp hI,
    hf.integral_deriv_mul_eq_sub hx,hm,hfc.integral_deriv_eq_sub]
  have hn : 0 ≤ g b := hga.trans (hg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  rcases hfg with hz|h
  · rw [hz]; linarith
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hn (h c hc)]

end Analysis
end PC.Dual
end

noncomputable section
open Matrix MeasureTheory Set
open scoped Interval
namespace PC.Dual
set_option maxHeartbeats 1900000

variable {X J I L : Type} [Fintype X] [Fintype J] [Fintype I] [Fintype L]
variable {a b : ℝ}

def AC (F : ℝ → Sq X) (a b : ℝ) :=
  ∀ i j, AbsolutelyContinuousOnInterval (fun t => F t i j) a b
def vel (F : ℝ → Sq X) (t : ℝ) : Sq X :=
  Matrix.of fun i j => deriv (fun r => F r i j) t

/-- Time integral of the entrywise product with a constant price matrix. -/
def cost (W : Sq X) (G : ℝ → Sq X) (a b : ℝ) :=
  ∑ i, ∑ j, W i j * ∫ t in a..b, G t i j

def lossOK (Y H : ℝ → Sq X) (a b : ℝ) : Prop :=
  ∀ i j, MonotoneOn (fun t => H t i j) (Icc a b) ∧
    0 ≤ H a i j ∧ (H b i j = 0 ∨ ∀ t ∈ Icc a b, Y t i j ≤ 0)

lemma sum_est {ι : Type} [Fintype ι] (R : ι → ℝ → ℝ) (p : ι → ℝ)
    (h : ∀ i, IntervalIntegrable (R i) volume a b ∧ (∫ t in a..b, R i t) ≤ p i) :
    IntervalIntegrable (fun t => ∑ i, R i t) volume a b ∧
      (∫ t in a..b, ∑ i, R i t) ≤ ∑ i, p i := by
  constructor
  · simpa only [← Finset.sum_apply] using
      IntervalIntegrable.sum (Finset.univ : Finset ι) (f := R) (fun i _ => (h i).1)
  · rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).1)]
    exact Finset.sum_le_sum fun i _ => (h i).2

lemma aggregate (hab : a ≤ b) {Y F H : ℝ → Sq X} (hy : AC Y a b) (hf : AC F a b)
    (hh : lossOK Y H a b) (W : Sq X) :
    (∫ t in a..b, ip (vel Y t+W) (F t-H t) + ip (Y t) (vel F t)) ≤
      ip (Y b) (F b-H b) - ip (Y a) (F a) + cost W (fun t => F t-H t) a b := by
  let R (i j : X) := rate (fun t => Y t i j) (fun t => F t i j) (fun t => H t i j) (W i j)
  let p (i j : X) := Y b i j*(F b i j-H b i j) - Y a i j*F a i j +
    W i j * ∫ t in a..b, (F t i j-H t i j)
  have e (i j : X) : IntervalIntegrable (R i j) volume a b ∧
      (∫ t in a..b, R i j t) ≤ p i j := by
    obtain ⟨hm,hn,hd⟩ := hh i j
    obtain ⟨h₁,_,h₂⟩ := scalar_bound hab (hy i j) (hf i j) hm hn hd (W i j)
    rw [intervalIntegral.integral_const_mul] at h₂
    exact ⟨h₁,h₂⟩
  have s := (sum_est (fun i t => ∑ j, R i j t) (fun i => ∑ j, p i j)
    (fun i => sum_est (R i) (p i) (e i))).2
  simpa only [R,rate,p,entries,vel,cost,Matrix.of_apply, Matrix.sub_apply,Matrix.add_apply,
    Finset.sum_add_distrib,Finset.sum_sub_distrib] using s

namespace Model
variable (D : Model X J I L)
def Flow (F H : ℝ → Sq X) (a b : ℝ) :=
  ∀ᵐ t ∂volume, t ∈ Icc a b → D.Legal (F t-H t) (vel F t)
def Feasible (Y : ℝ → Sq X) (W : Sq X) (a b : ℝ) :=
  ∀ᵐ t ∂volume, t ∈ Icc a b → D.Certificate (Y t) (vel Y t+W)

/-- Integration on any closed subinterval. G=F-H, with F absolutely
    continuous and H the cumulative halts. -/
theorem integrated {Y F H : ℝ → Sq X} {W : Sq X} (hab : a ≤ b)
    (hy : AC Y a b) (hf : AC F a b) (hh : lossOK Y H a b)
    (flow : D.Flow F H a b) (cert : D.Feasible Y W a b) :
    ip (Y a) (F a) ≤ ip (Y b) (F b-H b) + cost W (fun t => F t-H t) a b := by
  have hn : 0 ≤ ∫ t in a..b, ip (vel Y t+W) (F t-H t) + ip (Y t) (vel F t) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    unfold Flow at flow
    unfold Feasible at cert
    filter_upwards [ae_restrict_of_ae flow, ae_restrict_of_ae cert,
      ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t h₁ h₂ ht
    exact D.instantaneous (h₁ ht) (h₂ ht)
  linarith only [hn, aggregate hab hy hf hh W]

/-- Worst-case trajectories have no removals. The endpoint criterion
    is diagonal form since the state already has no cross-level entries. -/
theorem pc_dual {Y G : ℝ → Sq X} (hab : a ≤ b)
    (hy : AC Y a b) (hg : AC G a b) (flow : D.Flow G 0 a b)
    (cert : D.Feasible Y 0 a b) (psd : (G b).PosSemidef) :
    MonotoneOn (fun t => ip (Y t) (G t)) (Icc a b) ∧
    ((∀ i, Y b i i ≤ 0) → 0 < ip (Y a) (G a) →
      ¬ (∀ i j, i ≠ j → G b i j = 0)) := by
  have hm : MonotoneOn (fun t => ip (Y t) (G t)) (Icc a b) := by
    intro s hs t ht hst
    have sub := Icc_subset_Icc hs.1 ht.2
    have hu : uIcc s t ⊆ uIcc a b := by rw [uIcc_of_le hab,uIcc_of_le hst]; exact sub
    have hl : lossOK Y 0 s t := fun _ _ => ⟨monotoneOn_const,le_rfl,Or.inl rfl⟩
    have h₁ : D.Flow G 0 s t := by
      unfold Flow at flow ⊢
      filter_upwards [flow] with r h
      exact fun hr => h (sub hr)
    have h₂ : D.Feasible Y 0 s t := by
      unfold Feasible at cert ⊢
      filter_upwards [cert] with r h
      exact fun hr => h (sub hr)
    simpa [cost] using D.integrated hst (fun i j => (hy i j).mono hu)
      (fun i j => (hg i j).mono hu) hl h₁ h₂
  refine ⟨hm,?_⟩
  intro hd hpos hz
  have hn : ip (Y b) (G b) ≤ 0 := by
    rw [entries]
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    by_cases e : i=j
    · subst j
      exact mul_nonpos_of_nonpos_of_nonneg (hd i) psd.diag_nonneg
    · rw [hz i j e,mul_zero]
  exact (not_lt_of_ge hn) (hpos.trans_le (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab))

variable [DecidableEq X]
def price (s : X → Bool) (x y : ℝ) : Sq X := Matrix.diagonal (fun i => if s i then y else x)
def expenses (s : X → Bool) (G : ℝ → Sq X) (a b : ℝ) (r : Bool) :=
  ∑ i, if s i = r then ∫ t in a..b, G t i i else 0

lemma cost_price (s : X → Bool) (G : ℝ → Sq X) (a b x y : ℝ) :
    cost (price s x y) G a b = x*expenses s G a b false + y*expenses s G a b true := by
  rw [cost,expenses,expenses,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · cases h : s i <;> simp [price,h]
  · intro j _ hji
    simp [price, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · simp

/-- The Las Vegas lower bound. Time starts immediately before possible
    removals at a. H is the cumulative diagonal mass, with no continuity assumed. -/
theorem pc_lvdual {Y F H : ℝ → Sq X} (hab : a ≤ b)
    (s : X → Bool) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hy : AC Y a b) (hf : AC F a b) (flow : D.Flow F H a b)
    (cert : D.Feasible Y (price s r (1-r)) a b)
    (hdiag : ∀ t ∈ Icc a b, ∀ i, Y t i i ≤ 0)
    (halt : ∀ i, MonotoneOn (fun t => H t i i) (Icc a b) ∧ 0 ≤ H a i i)
    (hoff : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → H t i j = 0)
    (ht : (-(Y b)).PosSemidef) (hp : (F b-H b).PosSemidef) :
    let G := fun t => F t-H t
    ip (Y a) (F a) ≤ r*expenses s G a b false + (1-r)*expenses s G a b true ∧
    r*expenses s G a b false + (1-r)*expenses s G a b true ≤
      max (expenses s G a b false) (expenses s G a b true) := by
  have hh : lossOK Y H a b := by
    intro i j
    by_cases he : i=j
    · subst j
      exact ⟨(halt i).1,(halt i).2,Or.inr fun t h => hdiag t h i⟩
    · refine ⟨?_,(hoff a (left_mem_Icc.mpr hab) i j he).ge,
        Or.inl (hoff b (right_mem_Icc.mpr hab) i j he)⟩
      intro u hu v hv _
      exact le_of_eq ((hoff u hu i j he).trans (hoff v hv i j he).symm)
  have h := D.integrated hab hy hf hh flow cert
  rw [cost_price] at h
  have ht' : ip (Y b) (F b-H b) ≤ 0 := by
    simpa only [ip,transpose_neg,Matrix.neg_mul,trace_neg,neg_nonneg] using ip_nonneg ht hp
  refine ⟨by linarith only [h,ht'],?_⟩
  generalize expenses s (fun t => F t-H t) a b false = x
  generalize expenses s (fun t => F t-H t) a b true = y
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left x y) hr.1,
    mul_le_mul_of_nonneg_left (le_max_right x y) (sub_nonneg.mpr hr.2)]

end Model
end PC.Dual
end
noncomputable section
open Matrix
namespace PC
set_option maxHeartbeats 1400000
variable {n k i : ℕ}

/-- Raw incidence identity between consecutive multiplicity spaces. The
    normalisation factors are the positive square roots of up/down eigenvalues. -/
def raiseVec (n k i : ℕ) (x : X n k → ℝ) :=
  (Real.sqrt (eig n k i))⁻¹ • (up n k *ᵥ x)

def place (n k i : ℕ) (x : X n k → ℝ) (c : Fin 2 → ℝ) :=
  Sum.elim (c 0 • x) (c 1 • raiseVec n k i x)

lemma raise_eq {x : X n k → ℝ} (h : 0 < eig n k i) :
    up n k *ᵥ x = Real.sqrt (eig n k i) • raiseVec n k i x := by
  unfold raiseVec
  rw [smul_inv_smul₀ (Real.sqrt_pos.mpr h).ne']

theorem raise_unit {x : X n k → ℝ} (h : 0 < eig n k i)
    (hx : ((up n k)ᵀ * up n k) *ᵥ x = eig n k i • x) :
    raiseVec n k i x ⬝ᵥ raiseVec n k i x = x ⬝ᵥ x ∧
    ((up n (k+1))ᵀ * up n (k+1)) *ᵥ raiseVec n k i x =
      eig n (k+1) i • raiseVec n k i x := by
  have hsq := Real.sq_sqrt h.le
  have ht := Real.sqrt_pos.mpr h
  constructor
  · have he := dotProduct_transpose_mulVec (up n k) x (up n k *ᵥ x)
    rw [mulVec_mulVec,hx,dotProduct_smul,raise_eq (i:=i) h,smul_dotProduct,dotProduct_smul] at he
    simp only [smul_eq_mul] at he
    apply mul_left_cancel₀ h.ne'
    rw [← mul_assoc] at he
    rw [← pow_two, hsq] at he
    exact he.symm
  · rw [boolean_comm,raiseVec, Matrix.mulVec_smul, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (up n k)ᵀ,
      hx, Matrix.mulVec_smul, ← add_smul]
    rw [show eig n k i + ((n:ℝ)-2*((k:ℝ)+1)) = eig n (k+1) i by
      simp only [eig,Nat.cast_add,Nat.cast_one]; ring]
    exact smul_comm _ _ _

theorem fullUp_place (hi : i ≤ k) (hn : 2*(k+1)+2 ≤ n+1)
    (x : X n k → ℝ) (c : Fin 2 → ℝ) :
    fullUp n k *ᵥ place n k i x c =
      place n (k+1) i (raiseVec n k i x)
        (pairUp ((k:ℝ)+1-i) ((n:ℝ)-k-i) *ᵥ c) := by
  have hr : 0 < (k:ℝ)+1-i := sub_pos.mpr (by exact_mod_cast (Nat.lt_succ_of_le hi))
  have hs : 1 < (n:ℝ)-k-i := by
    have h : (k:ℝ)+i+1 < n := by exact_mod_cast (show k+i+1 < n by omega)
    linarith
  have he : 0 < eig n k i := mul_pos hr (by linarith)
  have heq : eig n (k+1) i = ((k:ℝ)+1-i+1)*((n:ℝ)-k-i-1) := by
    simp only [eig,Nat.cast_add,Nat.cast_one]; ring
  have he' : 0 < eig n (k+1) i := by rw [heq]; exact mul_pos (by linarith) (by linarith)
  let y := raiseVec n k i x
  let c' := pairUp ((k:ℝ)+1-i) ((n:ℝ)-k-i) *ᵥ c
  have e₀ : c' 0 = c 0 * Real.sqrt (eig n k i) + c 1 := by
    simp [c', pairUp, eig,mul_comm]
  have e₁ : c' 1 = c 1 * Real.sqrt (eig n (k+1) i) := by
    simp [c',pairUp,heq,mul_comm]
  rw [fullUp,fromBlocks_mulVec]
  change Sum.elim (up n k *ᵥ (c 0 • x) + (1 : Sq n (k+1)) *ᵥ (c 1 • y))
    ((0 : Mat n (k+2) k) *ᵥ (c 0 • x) + up n (k+1) *ᵥ (c 1 • y)) =
    Sum.elim (c' 0 • y) (c' 1 • raiseVec n (k+1) i y)
  rw [Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    raise_eq he, raise_eq he', smul_smul, smul_smul, e₀,e₁,add_smul]

/-- On an actual subset vector the same column is taken to the next
    degree with a positive multiplier. This applies to both columns. -/
theorem positive_transport (hi : i ≤ k) (hn : 2*(k+1)+2 ≤ n+1)
    (x : X n k → ℝ) (j : Fin 2) :
    ∃ z : ℝ, 0 < z ∧
    fullUp n k *ᵥ place n k i x (fun l => q ((k:ℝ)+1-i) ((n:ℝ)-k-i) l j) =
      z • place n (k+1) i (raiseVec n k i x)
        (fun l => q (((k+1:ℕ):ℝ)+1-i) ((n:ℝ)-((k+1:ℕ):ℝ)-i) l j) := by
  let r := (k:ℝ)+1-i
  let s := (n:ℝ)-k-i
  have hr : 0 < r := sub_pos.mpr (by exact_mod_cast (Nat.lt_succ_of_le hi))
  have hs : 1 < s := by
    have h : (k:ℝ)+i+1 < n := by exact_mod_cast (show k+i+1 < n by omega)
    unfold s
    linarith
  obtain ⟨ht,h₀,h₁⟩ := angle_transport hr.le hs
  let z := if j=0 then Real.sqrt ((r+1)*s) else Real.sqrt (r*(s-1))
  have hc : pairUp r s *ᵥ (fun l => q r s l j) =
      z • (fun l => q (r+1) (s-1) l j) := by
    funext l
    change (pairUp r s * q r s) l j = z * q (r+1) (s-1) l j
    rw [ht]
    fin_cases j <;> simp [z,D2,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  refine ⟨z,by unfold z; split <;> first | exact h₀ | exact h₁ hr,?_⟩
  rw [fullUp_place hi hn, hc, show (((k+1:ℕ):ℝ)+1-i) = r+1 by unfold r; push_cast; ring,
    show ((n:ℝ)-((k+1:ℕ):ℝ)-i) = s-1 by unfold s; push_cast; ring]
  funext l
  cases l <;> simp [place,mul_assoc]

/-- Boundary i=k: the only copy is unmarked. At degree zero this is
    the one-dimensional space of functions on the empty subset. -/
theorem boundary_transport (hn : 2*k < n) (x : X n k → ℝ) :
    let s := (n:ℝ)-k-k
    let Q := q 1 s
    Sum.elim x (up n k *ᵥ x) = Real.sqrt (1+s) •
      place n k k x (fun l => Q l 0) ∧ 0 < Real.sqrt (1+s) := by
  let s := (n:ℝ)-k-k
  have hs : 0 < s := by
    have h : 2*(k:ℝ) < n := by exact_mod_cast hn
    unfold s; linarith
  have he : eig n k k = s := by unfold eig s; ring
  have ht : 0 < Real.sqrt (1+s) := by positivity
  refine ⟨?_,ht⟩
  funext l
  change Sum.elim x (up n k *ᵥ x) l = Real.sqrt (1+s) * place n k k x (fun a => q 1 s a 0) l
  cases l <;> simp [q, place, raiseVec, he] <;> field_simp

theorem pc_angle_zero (n : ℕ) :
    Fintype.card (X n 0) = 1 ∧ (1 : Sq n 0) = Matrix.diagonal (fun _ => (1 : ℝ)) := by
  rw [slice_card]; simp [Matrix.diagonal_one]
end PC
end
noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1200000
variable {a b : ℕ}

lemma empty_column {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hp : M.PosSemidef) (j : X) (h : M j j = 0) (i : X) : M i j = 0 := by
  let e : X → ℝ := Pi.single j 1
  have he : star e ⬝ᵥ M *ᵥ e = 0 := by
    simp [e, Matrix.mulVec_single, h]
  have hc := hp.dotProduct_mulVec_zero_iff.mp he
  simpa [e, Matrix.mulVec_single] using congrFun hc i

/-- Part (a) in the finite program. The normalized input Gram has an
    identically zero rectangular cross block, not merely a vanishing sum. -/
theorem pc_transfer_a {N : ℕ} {hab : a ≤ b} (B : Bridge N a b hab) (d : Coeff a b)
    (hp : (B.rep d).PosSemidef) (h : ∀ i, (B.grams d).1 i 1 1 = 0) :
    (∀ i, (B.grams d).1 i 0 1 = 0) ∧ (B.rep d).toBlocks₁₂ = 0 := by
  have hg := (B.gram_psd d).mp hp
  have hz := fun i => empty_column (hg.1 i) 1 (h i) 0
  refine ⟨hz,?_⟩
  have he : low d 0 1 = 0 := by
    funext i
    have e := hz i
    simp only [Bridge.grams,Matrix.smul_apply,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (B.small.trace_pos i).ne'
  simp [Bridge.rep,he,Frame.diag]

/-- Orthogonality gives an explicit two-outcome test on the original
    real state vectors, via the orthogonal projection onto the small span. -/
theorem zero_error_measurement {E A B : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Finite A] (u : A → E) (v : B → E)
    (h : ∀ i j, inner ℝ (u i) (v j) = 0) :
    ∃ P : E →L[ℝ] E, (∀ i, P (u i) = u i) ∧ (∀ j, P (v j) = 0) ∧
      ∀ x, ‖P x‖^2 + ‖x-P x‖^2 = ‖x‖^2 := by
  let S := Submodule.span ℝ (Set.range u)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  refine ⟨S.starProjection,?_,?_,?_⟩
  · intro i
    exact S.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_range_self _))
  · intro j
    apply S.starProjection_apply_eq_zero_iff.mpr
    intro z hz
    change z ∈ Submodule.span ℝ (Set.range u) at hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i j
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy,add_zero]
    | smul r x _ hx => rw [inner_smul_left,hx,mul_zero]
  · intro x
    simpa only [Submodule.starProjection_orthogonal_val] using (S.norm_sq_eq_add_norm_sq_starProjection x).symm

end PC
end

noncomputable section
open Matrix Finset PC.Finish
namespace PC.Transfer
set_option maxHeartbeats 1800000

abbrev Bit := Fin 2
abbrev Four := Matrix (Bit × Bit) (Bit × Bit) ℝ
abbrev Blocks := ℕ → PC.Two
variable {N a b i : ℕ}

def coef (G : PC.Two) : Bit → ℝ := ![G 0 1 / G 1 1, 1]
def ray (G : PC.Two) : PC.Two := vecMulVec (coef G) (star (coef G))

lemma residual {G : PC.Two} (hg : G.PosSemidef) {d : ℝ} (hd : d ≤ G 1 1) :
    (G - d • ray G).PosSemidef := by
  have hr : (ray G).PosSemidef := posSemidef_vecMulVec_self_star _
  have hsub : (G-G 1 1 • ray G).PosSemidef := by
    by_cases hz : G 1 1 = 0
    · simpa [hz] using hg
    let R : PC.Two := !![1,-G 0 1/G 1 1;0,0]
    have hsym := (isHermitian_iff_isSymm.mp hg.isHermitian).apply 0 1
    have he : G-G 1 1 • ray G = R * G * Rᴴ := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [ray, coef, R, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, hsym,
          Matrix.vecMul, dotProduct] <;> field_simp <;> ring
    rw [he]
    exact hg.mul_mul_conjTranspose_same _
  have h := hsub.add (hr.smul (sub_nonneg.mpr hd))
  rwa [sub_smul,sub_add_sub_cancel] at h

def block (M : Four) (j : Bit) : PC.Two := M.submatrix (fun s => (s,j)) (fun s => (s,j))
def bpart (M : Four) : PC.Two := M.submatrix (fun j => (1,j)) (fun j => (1,j))

def edgeCoef (G : Blocks) (i : ℕ) (u : Bit × Bit) := coef (G (i+u.2.val)) u.1
def extendM (G : Blocks) (i : ℕ) (M : PC.Two) : Four :=
  let D := Matrix.diagonal (edgeCoef G i)
  D * M.submatrix Prod.snd Prod.snd * Dᴴ

lemma extendM_psd (G : Blocks) (i : ℕ) {M : PC.Two} (h : M.PosSemidef) :
    (extendM G i M).PosSemidef :=
  (h.submatrix Prod.snd).mul_mul_conjTranspose_same _

lemma extendM_apply (G : Blocks) (i : ℕ) (M : PC.Two) (u v : Bit × Bit) :
    extendM G i M u v = edgeCoef G i u * M u.2 v.2 * edgeCoef G i v := by
  simp [extendM, diagonal_mul, mul_diagonal]

lemma extendM_block (G : Blocks) (i : ℕ) (M : PC.Two) (j : Bit) :
    block (extendM G i M) j = M j j • ray (G (i+j.val)) := by
  ext u v
  simp [block,extendM_apply,edgeCoef,ray,vecMulVec]
  ring

lemma bpart_extend (G : Blocks) (i : ℕ) (M : PC.Two) :
    bpart (extendM G i M) = M := by
  ext u v
  simp [bpart,extendM_apply,edgeCoef,coef]

/-- Labels are (slice,endpoint); an unavailable small-slice pair is idle. -/
def R (N a b i : ℕ) : Four := Matrix.of fun u v =>
  if u.1 = v.1 then
    (if u.1 = 1 then rot (beta N b i)
      else if i < a then rot (beta N a i) else 1) u.2 v.2
  else 0

def evolve (N a b i : ℕ) (M : Four) : Four := R N a b i * M * (R N a b i)ᴴ
def singleEvolve (N b i : ℕ) (M : PC.Two) : PC.Two :=
  rot (beta N b i) * M * (rot (beta N b i))ᵀ

lemma bpart_evolve (M : Four) :
    bpart (evolve N a b i M) = singleEvolve N b i (bpart M) := by
  ext u v
  simp [bpart,evolve,singleEvolve,R, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

def alloc (b : ℕ) (M : ℕ → Four) (l : ℕ) : PC.Two :=
  ∑ i ∈ range b, ∑ j : Bit, if i+j.val=l then block (M i) j else 0

def loadB (b : ℕ) (M : ℕ → PC.Two) (l : ℕ) : ℝ :=
  ∑ i ∈ range b, ∑ j : Bit, if i+j.val=l then M i j j else 0

lemma alloc_b (M : ℕ → Four) (l : ℕ) :
    alloc b M l 1 1 = loadB b (fun i => bpart (M i)) l := by
  simp only [alloc,loadB, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> rfl

lemma alloc_extend (G : Blocks) (M : ℕ → PC.Two) (l : ℕ) :
    alloc b (fun i => extendM G i (M i)) l = loadB b M l • ray (G l) := by
  simp only [alloc,loadB,Finset.sum_smul,extendM_block]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · next h => rw [h]
  · rw [zero_smul]

lemma alloc_psd {M : ℕ → Four} (hm : ∀ i < b, (M i).PosSemidef) (l : ℕ) :
    (alloc b M l).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i hi
  apply Matrix.posSemidef_sum
  intro j _
  split
  · exact (hm i (mem_range.mp hi)).submatrix _
  · exact Matrix.PosSemidef.zero

/-- The control constraints of the single-slice and two-slice finite programs. -/
def Step (N b : ℕ) (p q : State) : Prop :=
  ∃ M : ℕ → PC.Two, (∀ i < b, (M i).PosSemidef) ∧
    (∀ l, loadB b M l ≤ p l) ∧
    ∀ l, q l = p l - loadB b M l + loadB b (fun i => singleEvolve N b i (M i)) l

def Joint (N a b : ℕ) (G H : Blocks) : Prop :=
  ∃ M : ℕ → Four, (∀ i < b, (M i).PosSemidef) ∧
    (∀ l, (G l - alloc b M l).PosSemidef) ∧
    ∀ l, H l = G l - alloc b M l + alloc b (fun i => evolve N a b i (M i)) l

def mass (G : Blocks) : State := fun l => G l 1 1

/-- Extend a legal b control using conditional small-slice amplitudes,
    leaving the positive residual idle. No invertibility is required. -/
theorem lift_step {G : Blocks} {q : State} (a : ℕ) (hg : ∀ l, (G l).PosSemidef)
    (h : Step N b (mass G) q) :
    ∃ H, Joint N a b G H ∧ (∀ l, (H l).PosSemidef) ∧ mass H = q := by
  obtain ⟨M,hm,hd,hq⟩ := h
  let A := fun i => extendM G i (M i)
  let Z := fun i => evolve N a b i (A i)
  let H := fun l => G l - alloc b A l + alloc b Z l
  have ha (i) (hi : i < b) : (A i).PosSemidef := extendM_psd G i (hm i hi)
  have hs (l) : (G l - alloc b A l).PosSemidef := by
    unfold A
    rw [alloc_extend]
    exact residual (hg l) (hd l)
  have hz (i) (hi : i < b) : (Z i).PosSemidef := (ha i hi).mul_mul_conjTranspose_same _
  refine ⟨H,⟨A,ha,hs,fun _ => rfl⟩,fun l => (hs l).add (alloc_psd hz l),?_⟩
  funext l
  rw [hq]
  simp only [mass,H,Matrix.add_apply,Matrix.sub_apply,alloc_b,Z,bpart_evolve,A,bpart_extend]

lemma one_load {M : ℕ → PC.Two} (hi : i < b) (hz : ∀ j, j ≠ i → M j = 0) (l : ℕ) :
    loadB b M l = atL i (M i 0 0) l + atL (i+1) (M i 1 1) l := by
  unfold loadB
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [Fin.sum_univ_two, atL]
  · intro j _ hj
    simp [hz j hj]

theorem step_of_round {p q : State} (h : Round N b p q) : Step N b p q := by
  obtain ⟨i,x,y,x',y',s,hi,hs,_,_,ht,rfl,rfl⟩ := h
  obtain ⟨M,hm,hx,hy,hx',hy'⟩ := pair_control ht
  let A : ℕ → PC.Two := fun j => if j=i then M else 0
  have hz (j) (hj : j ≠ i) : A j = 0 := by simp [A,hj]
  have hz' (j) (hj : j ≠ i) : singleEvolve N b j (A j) = 0 := by
    simp [hz j hj,singleEvolve]
  refine ⟨A,fun j _ => by unfold A; split; exact hm; exact Matrix.PosSemidef.zero,?_,?_⟩
  · intro l
    rw [one_load hi hz]
    have hsl : 0 ≤ s l := hs l
    simp only [A,Pi.add_apply,atL,↓reduceIte]
    split_ifs <;> linarith
  · intro l
    rw [one_load hi hz,one_load hi hz']
    simp only [A,Pi.add_apply,atL,↓reduceIte,singleEvolve,hx',hy']
    split_ifs <;> ring

def init : Blocks := fun l => if l=0 then !![1,1;1,1] else 0
lemma init_psd (l : ℕ) : (init l).PosSemidef := by
  unfold init
  split
  · let u : Bit → ℝ := fun _ => 1
    rw [show (!![1,1;1,1] : PC.Two) = vecMulVec u (star u) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec,u]]
    exact posSemidef_vecMulVec_self_star u
  · exact Matrix.PosSemidef.zero

/-- Reachability with the integer depth recorded at each endpoint. -/
inductive Path {X : Type} (R : X → X → Prop) (p : X) : ℕ → X → Prop
  | start : Path R p 0 p
  | next {m : ℕ} {q z : X} : Path R p m q → R q z → Path R p (m+1) z

def Decides (N a b m : ℕ) : Prop :=
  ∃ G, Path (Joint N a b) init m G ∧ ∀ l ≤ a, G l 0 1 = 0

lemma lift_path {m : ℕ} {p : State} (a : ℕ) (h : Path (Step N b) (mass init) m p) :
    ∃ G, Path (Joint N a b) init m G ∧ (∀ l, (G l).PosSemidef) ∧ mass G = p := by
  induction h with
  | start => exact ⟨init,.start,init_psd,rfl⟩
  | next _ h ih =>
    obtain ⟨G,pg,hg,rfl⟩ := ih
    obtain ⟨H,jh,hh,he⟩ := lift_step a hg h
    exact ⟨H,pg.next jh,hh,he⟩

theorem transfer_a {m : ℕ} {p : State} (h : Path (Step N b) (mass init) m p)
    (he : ∀ l ≤ a, p l = 0) : Decides N a b m := by
  obtain ⟨G,pg,hg,rfl⟩ := lift_path a h
  exact ⟨G,pg,fun i hi => empty_column (hg i) 1 (he i hi) 0⟩

lemma append_run {m : ℕ} {x y : State} {u : ℝ}
    (h : Run N b u x y) (p : Path (Step N b) (mass init) m x) :
    ∃ t : ℕ, (t:ℝ) ≤ u ∧ Path (Step N b) (mass init) (m+t) y := by
  induction h generalizing m with
  | nil => exact ⟨0,by simp,p⟩
  | @step i j hij hb u v u' v' hp hq h s hs =>
    refine ⟨1,by norm_num,p.next (step_of_round ?_)⟩
    rcases hij with rfl|rfl
    · simp at h
      exact ⟨i,u,v,u',v',s,by omega,hs,hp,hq,h,rfl,rfl⟩
    · simp at h
      exact ⟨j,v,u,v',u',s,by omega,hs,hq,hp,pair_reverse h,
          by simp [add_comm], by simp [add_comm]⟩
  | seq _ _ f g =>
    obtain ⟨i,hi,p₁⟩ := f p
    obtain ⟨j,hj,p₂⟩ := g p₁
    exact ⟨i+j,by rw [Nat.cast_add]; exact add_le_add hi hj,by rw [← Nat.add_assoc]; exact p₂⟩
  | weaken _ h f =>
    obtain ⟨i,hi,p'⟩ := f p
    exact ⟨i,hi.trans h,p'⟩
end PC.Transfer
end

noncomputable section
open PC.Finish Real Finset Filter
open scoped Topology
namespace PC.Transfer
set_option maxHeartbeats 1500000

/-- A reachable approximate endpoint. D is uniform in N. -/
def Near (N a b L : ℕ) (T c D : ℝ) :=
  ∃ (m : ℕ) (p : State), Path (Step N b) (mass init) m p ∧
    (m:ℝ) ≤ T*√(N:ℝ) ∧ 0 ≤ p ∧ c ≤ p L ∧
    ∑ i ∈ range (a+1), p i ≤ D/(N:ℝ)

def depth (N a b : ℕ) : ℕ := sInf {m | Decides N a b m}

theorem transfer_rate {a b L : ℕ} (ha : a < L) (hb : L ≤ b)
    {T c D : ℝ} (hc : 0 < c) (hd : 0 ≤ D)
    (h : ∀ᶠ N in atTop, Near N a b L T c D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, Decides N a b n ∧
      (n:ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ))) := by
  obtain ⟨C,hC,finish⟩ := pc_finish b c hc
  let r := 1/(2*(L:ℝ))
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  refine ⟨C*(1+D^r),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2*b+2),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop D)] with N hn hN hD
  obtain ⟨m,p,pm,hm,hp,hc',hl⟩ := hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos : 0 < (N:ℝ) := by linarith
  let δ := ∑ i ∈ range (a+1), p i
  have hδ : 0 ≤ δ := sum_nonneg fun i _ => hp i
  have hδ' : δ ≤ 1 := hl.trans ((div_le_one hpos).mpr hD)
  obtain ⟨p',he,_,pr⟩ := finish N a L hN ha hb p hp hc' δ rfl hδ'
  obtain ⟨t,ht,pt⟩ := append_run pr pm
  refine ⟨m+t,transfer_a pt he,?_⟩
  rw [Nat.cast_add]
  apply add_le_add hm
  apply ht.trans
  change C*(1+δ^r*√(N:ℝ)) ≤ C*(1+D^r)*(N:ℝ)^((1:ℝ)/2-r)
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [add_mul, one_mul]
  apply add_le_add (Real.one_le_rpow h1 (sub_nonneg.mpr hr'))
  calc
    _ ≤ (D/N)^r*√(N:ℝ) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ hl hr.le)
      (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.div_rpow hd hpos.le, Real.sqrt_eq_rpow, Real.rpow_sub hpos]
      ring

theorem transfer_limit {a b L : ℕ} (ha : a < L) (hb : L ≤ b)
    {T c D : ℝ} (hc : 0 < c) (hd : 0 ≤ D)
    (h : ∀ᶠ N in atTop, Near N a b L T c D) :
    limsup (fun N : ℕ => (depth N a b : ℝ)/√(N:ℝ)) atTop ≤ T := by
  obtain ⟨K,_,hk⟩ := transfer_rate ha hb hc hd h
  let r := 1/(2*(L:ℝ))
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hr : 0 < r := by unfold r; positivity
  have hlim : Tendsto (fun N : ℕ => T+K*(N:ℝ)^(-r)) atTop (𝓝 T) := by
    have ht := (tendsto_rpow_neg_atTop hr).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa using (tendsto_const_nhds (x := T)).add (ht.const_mul K)
  have hle : ∀ᶠ N : ℕ in atTop, (depth N a b : ℝ)/√(N:ℝ) ≤ T+K*(N:ℝ)^(-r) := by
    filter_upwards [hk,eventually_ge_atTop 1] with N hN h1
    obtain ⟨m,hm,he⟩ := hN
    have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hd' : depth N a b ≤ m := Nat.sInf_le (show m ∈ {j | Decides N a b j} from hm)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    refine (Nat.cast_le.mpr hd').trans (he.trans (le_of_eq ?_))
    rw [Real.sqrt_eq_rpow, Real.rpow_sub hpos, Real.rpow_neg hpos.le]
    unfold r
    ring
  exact (limsup_le_limsup hle (isCoboundedUnder_le_of_le _ (x:=0) (by intro n; positivity))
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-- Global error accounting: a uniform one-step defect and a
    nonexpansive update suffice; preservation of individual norms alone is weaker. -/
theorem accumulate {E : Type} [PseudoMetricSpace E] (x y : ℕ → E) (F : ℕ → E → E)
    (m : ℕ) (d : ℝ) (h0 : x 0 = y 0) (hx : ∀ i < m, x (i+1) = F i (x i))
    (hy : ∀ i < m, dist (F i (y i)) (y (i+1)) ≤ d)
    (hc : ∀ i < m, ∀ u v, dist (F i u) (F i v) ≤ dist u v) :
    dist (x m) (y m) ≤ (m:ℝ)*d := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have prev := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
      (fun i hi => hc i (by omega))
    rw [hx m (Nat.lt_succ_self m),Nat.cast_succ,add_mul,one_mul]
    exact (dist_triangle _ (F m (y m)) _).trans
      (add_le_add ((hc m (Nat.lt_succ_self m) _ _).trans prev) (hy m (Nat.lt_succ_self m)))

end PC.Transfer
end

#print axioms PC.InvK.orbit
#print axioms PC.up_nonzero
#print axioms PC.Frame.expand
#print axioms PC.Frame.step
#print axioms PC.Frame.extend
#print axioms PC.bridge_exists
#print axioms PC.Bridge.rep_psd
#print axioms PC.Bridge.gram_traces
#print axioms PC.pc_commutant
#print axioms PC.boolean_comm
#print axioms PC.positive_lift
#print axioms PC.spectral_exists
#print axioms PC.angle_coords
#print axioms PC.angle_reflection
#print axioms PC.angle_levels
#print axioms PC.angle_transport
#print axioms PC.branch_blocks
#print axioms PC.pc_angle
#print axioms PC.Finish.pair_control
#print axioms PC.Finish.pair_reverse
#print axioms PC.Finish.beta_bounds
#print axioms PC.Finish.turn
#print axioms PC.Finish.pc_finish_one
#print axioms PC.Finish.Run.count
#print axioms PC.Finish.run_turn
#print axioms PC.Finish.pair_budget
#print axioms PC.Finish.jump
#print axioms PC.Finish.empty_prefix
#print axioms PC.Finish.pc_finish
#print axioms PC.Dual.Model.instantaneous
#print axioms PC.Dual.scalar_bound
#print axioms PC.Dual.Model.integrated
#print axioms PC.Dual.Model.pc_dual
#print axioms PC.Dual.Model.pc_lvdual
#print axioms PC.raise_unit
#print axioms PC.fullUp_place
#print axioms PC.positive_transport
#print axioms PC.boundary_transport
#print axioms PC.pc_angle_zero
#print axioms PC.pc_transfer_a
#print axioms PC.zero_error_measurement
#print axioms PC.Transfer.lift_step
#print axioms PC.Transfer.lift_path
#print axioms PC.Transfer.transfer_a
#print axioms PC.Transfer.append_run
#print axioms PC.Transfer.transfer_rate
#print axioms PC.Transfer.transfer_limit
#print axioms PC.Transfer.accumulate
#print axioms PC.InvK.one
#print axioms PC.InvK.tr
#print axioms PC.InvK.mul
#print axioms PC.InvK.sub
#print axioms PC.InvK.smul
#print axioms PC.InvK.sum
#print axioms PC.InvK.sym
#print axioms PC.inv_up
#print axioms PC.Frame.inv_diag
#print axioms PC.Frame.diag_proj
#print axioms PC.Frame.diag_inj
#print axioms PC.Frame.trace_pos
#print axioms PC.Frame.diag_mul
#print axioms PC.Frame.diag_one
#print axioms PC.Frame.diag_eq
#print axioms PC.slice_card
#print axioms PC.slice_grows
#print axioms PC.frame_exists
#print axioms PC.fixed_blocks
#print axioms PC.Bridge.fixed_rep
#print axioms PC.Bridge.cross
#print axioms PC.Bridge.range_rep
#print axioms PC.Bridge.faithful
#print axioms PC.Bridge.rep_add
#print axioms PC.Bridge.rep_smul
#print axioms PC.Bridge.rep_star
#print axioms PC.Bridge.intertwine
#print axioms PC.Bridge.lift_diag
#print axioms PC.Bridge.rep_mul
#print axioms PC.Bridge.rep_one
#print axioms PC.Bridge.rep_symm
#print axioms PC.Bridge.fixed_sqrt
#print axioms PC.Bridge.gram_psd
#print axioms PC.Finish.Run.frame
#print axioms PC.Transfer.step_of_round
