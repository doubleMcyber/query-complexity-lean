import QueryComplexityLean.Paper4.Branching

/-!
# Paper 4, the symmetric part of a query state on two slices

Inputs of the promise problem are the `a`-subsets and the `b`-subsets of `Fin N`. A Gram
matrix on these inputs is averaged over the symmetric group (`Tw`); the average lies in the
commutant and so has coordinates `Bridge.rep c`. This file identifies these coordinates for
the Gram matrices of explicit vector families (`Copy`): a copy of type `i` has two unit
vectors on each slice, at the levels `i` and `i+1`, related by the bridge isometry. The
coordinates are read off with test matrices and traces.
-/

noncomputable section
open Matrix Finset
namespace PC.Realize
set_option maxHeartbeats 1600000

open PC.Transfer (Bit Four block)

variable {N a b k : ℕ}

/-! ## Permutations acting on both slices -/

lemma perm_mul (σ τ : Equiv.Perm (Fin N)) (k : ℕ) (x : X N k) :
    perm (σ * τ) k x = perm σ k (perm τ k x) := by
  apply Subtype.ext
  change x.val.map (σ*τ).toEmbedding = (x.val.map τ.toEmbedding).map σ.toEmbedding
  rw [Finset.map_map]
  rfl

def es (a b : ℕ) (σ : Equiv.Perm (Fin N)) : X N a ⊕ X N b ≃ X N a ⊕ X N b :=
  Equiv.sumCongr (perm σ a) (perm σ b)

lemma es_mul (σ τ : Equiv.Perm (Fin N)) (z : X N a ⊕ X N b) :
    es a b (σ * τ) z = es a b σ (es a b τ z) := by
  cases z <;> simp [es, perm_mul]

def act (σ : Equiv.Perm (Fin N)) (Y : Both N a b) : Both N a b :=
  Y.submatrix (es a b σ) (es a b σ)

def cardP (N : ℕ) : ℝ := (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

lemma cardP_ne (N : ℕ) : cardP N ≠ 0 := by
  unfold cardP
  exact_mod_cast Fintype.card_ne_zero

/-- Average over the symmetric group. -/
def Tw (Y : Both N a b) : Both N a b := (cardP N)⁻¹ • ∑ σ, act σ Y

lemma Tw_apply (Y : Both N a b) (z z' : X N a ⊕ X N b) :
    Tw Y z z' = (cardP N)⁻¹ * ∑ σ, Y (es a b σ z) (es a b σ z') := by
  simp [Tw, act, Matrix.sum_apply]

theorem fixed_Tw (Y : Both N a b) : fixed (Tw Y) := by
  intro τ
  ext z z'
  change Tw Y (es a b τ z) (es a b τ z') = Tw Y z z'
  rw [Tw_apply, Tw_apply]
  congr 1
  have h := Equiv.sum_comp (Equiv.mulRight τ) (fun ρ => Y (es a b ρ z) (es a b ρ z'))
  simp only [Equiv.coe_mulRight, es_mul] at h
  exact h

lemma fixed_apply {T : Both N a b} (hT : fixed T) (σ : Equiv.Perm (Fin N))
    (z z' : X N a ⊕ X N b) : T (es a b σ z) (es a b σ z') = T z z' :=
  congrArg (fun M => M z z') (hT σ)

theorem trace_act {T : Both N a b} (hT : fixed T) (σ : Equiv.Perm (Fin N))
    (Y : Both N a b) : trace (act σ Y * T) = trace (Y * T) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, act, Matrix.submatrix_apply]
  calc ∑ z, ∑ z', Y (es a b σ z) (es a b σ z') * T z' z
      = ∑ z, ∑ z', Y (es a b σ z) (es a b σ z') * T (es a b σ z') (es a b σ z) := by
        simp only [fixed_apply hT]
    _ = ∑ z, ∑ z', Y z z' * T z' z :=
      Fintype.sum_equiv (es a b σ) _ _ (fun z => Fintype.sum_equiv (es a b σ) _ _ (fun _ => rfl))

theorem trace_Tw {T : Both N a b} (hT : fixed T) (Y : Both N a b) :
    trace (Tw Y * T) = trace (Y * T) := by
  rw [Tw, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
  simp only [trace_act hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, show (cardP N)⁻¹ * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = 1 from
    inv_mul_cancel₀ (cardP_ne N), one_mul]

lemma act_psd {Y : Both N a b} (hY : Y.PosSemidef) (σ : Equiv.Perm (Fin N)) :
    (act σ Y).PosSemidef := hY.submatrix _

/-- The part of the average over permutations sending `j` to `j0`. -/
def TwAt (j0 j : Fin N) (Y : Both N a b) : Both N a b :=
  (cardP N)⁻¹ • ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin N) => σ.symm j0 = j), act σ Y

theorem sum_TwAt (j0 : Fin N) (Y : Both N a b) : ∑ j, TwAt j0 j Y = Tw Y := by
  simp only [TwAt, ← Finset.smul_sum, Tw]
  congr 1
  exact Finset.sum_fiberwise univ (fun σ : Equiv.Perm (Fin N) => σ.symm j0) (fun σ => act σ Y)

theorem TwAt_psd (j0 j : Fin N) {Y : Both N a b} (hY : Y.PosSemidef) :
    (TwAt j0 j Y).PosSemidef := by
  unfold TwAt
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr ?_)
  · apply Matrix.posSemidef_sum
    intro σ _
    exact act_psd hY σ
  · unfold cardP; positivity

/-- The address sets of the inputs. -/
def sets (N a b : ℕ) : X N a ⊕ X N b → Finset (Fin N) := Sum.elim (fun x => x.val) (fun y => y.val)

/-- The sign pattern of address `j` on the inputs (the phase oracle). -/
def sgn (a b : ℕ) (j : Fin N) : Both N a b :=
  diagonal (fun z => if j ∈ sets N a b z then -1 else 1)

lemma mem_es (σ : Equiv.Perm (Fin N)) (j : Fin N) (z : X N a ⊕ X N b) :
    (σ j ∈ sets N a b (es a b σ z)) ↔ j ∈ sets N a b z := by
  cases z <;> simp [sets, es, perm, Finset.mem_map_equiv]

lemma sgn_act (σ : Equiv.Perm (Fin N)) (j : Fin N) (Y : Both N a b) :
    sgn a b j * act σ Y * sgn a b j = act σ (sgn a b (σ j) * Y * sgn a b (σ j)) := by
  ext z z'
  simp only [sgn, diagonal_mul, mul_diagonal, act, submatrix_apply, mem_es]

theorem TwAt_sgn (j0 j : Fin N) (Y : Both N a b) :
    sgn a b j * TwAt j0 j Y * sgn a b j = TwAt j0 j (sgn a b j0 * Y * sgn a b j0) := by
  simp only [TwAt, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  have h : σ j = j0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [← hσ, Equiv.apply_symm_apply]
  rw [sgn_act, h]

/-! ## Frames -/

lemma frame_sym (F : Frame N k) (l : Fin (k+1)) : (F.p l)ᵀ = F.p l := (F.inv l).sym

lemma frame_pick (F : Frame N k) {m : Fin (k+1)} {x : X N k → ℝ} (hx : F.p m *ᵥ x = x)
    (l : Fin (k+1)) : F.p l *ᵥ x = if m = l then x else 0 := by
  by_cases h : m = l
  · subst h; simp [hx]
  · rw [if_neg h]
    calc F.p l *ᵥ x = F.p l *ᵥ (F.p m *ᵥ x) := by rw [hx]
      _ = 0 := by rw [mulVec_mulVec, F.orth, if_neg (Ne.symm h), zero_mulVec]

lemma frame_zero (F : Frame N k) {x : X N k → ℝ} (h : ∀ l, F.p l *ᵥ x = 0) : x = 0 := by
  have e : (∑ l, F.p l) *ᵥ x = x := by rw [F.total, one_mulVec]
  funext z
  rw [← e]
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  have := congrFun (h l) z
  simpa only [mulVec, dotProduct, Pi.zero_apply] using this

lemma frame_orth (F : Frame N k) {l l' : Fin (k+1)} (hl : l ≠ l') {x y : X N k → ℝ}
    (hx : F.p l *ᵥ x = x) (hy : F.p l' *ᵥ y = y) : y ⬝ᵥ x = 0 := by
  have h0 : F.p l *ᵥ y = 0 := by
    rw [← hy, mulVec_mulVec, F.orth, if_neg hl, zero_mulVec]
  rw [← hx, dotProduct_mulVec, ← mulVec_transpose, frame_sym, h0, zero_dotProduct]

lemma up_ones (n k : ℕ) : up n k *ᵥ (fun _ => (1:ℝ)) = fun _ => ((k:ℝ)+1) := by
  funext x
  have h := commonLower x x
  rw [Finset.inter_self, x.property, Nat.choose_succ_self_right] at h
  have e : (up n k *ᵥ fun _ => (1:ℝ)) x = (up n k * (up n k)ᵀ) x x := by
    simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, up, of_apply]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp
  rw [e, h]
  push_cast
  ring

lemma upT_ones (n k : ℕ) (hk : k ≤ n) :
    (up n k)ᵀ *ᵥ (fun _ => (1:ℝ)) = fun _ => ((n:ℝ)-k) := by
  funext y
  have h := commonUpper y y (by rw [Finset.union_self, y.property]; omega)
  rw [Finset.union_self, y.property, show k+1-k = 1 by omega, Nat.choose_one_right,
    Nat.cast_sub hk] at h
  have e : ((up n k)ᵀ *ᵥ fun _ => (1:ℝ)) y = ((up n k)ᵀ * up n k) y y := by
    simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, up, of_apply]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [e, h]

lemma ones_level {n k : ℕ} (hk : k ≤ n) : OnLevel n k 0 (fun _ => (1:ℝ)) := by
  unfold OnLevel
  rw [← mulVec_mulVec, up_ones,
    show (fun _ : X n (k+1) => ((k:ℝ)+1)) = ((k:ℝ)+1) • (fun _ => (1:ℝ)) by
      funext z; simp,
    mulVec_smul, upT_ones n k hk]
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, eig, Nat.cast_zero, sub_zero, mul_one]

lemma card_pos' {n k : ℕ} (hk : k ≤ n) : (0:ℝ) < Fintype.card (X n k) := by
  rw [slice_card]
  exact_mod_cast Nat.choose_pos hk

/-- The lowest level projector is the normalized all ones matrix. -/
theorem level_zero {n k : ℕ} {F : Frame n k} (hf : Spectral F) (hn : 2*k ≤ n)
    (z y : X n k) : F.p 0 z y = (Fintype.card (X n k) : ℝ)⁻¹ := by
  have h1 : F.p 0 *ᵥ (fun _ => (1:ℝ)) = fun _ => 1 :=
    (hf.level_iff hn 0 _).mpr (by rw [Fin.val_zero]; exact ones_level (by omega))
  have hcol : ∀ y, ∃ c : ℝ, ∀ z, F.p 0 z y = c := by
    intro y
    have hy : F.p 0 *ᵥ (F.p 0 *ᵥ Pi.single y 1) = F.p 0 *ᵥ Pi.single y 1 := by
      rw [mulVec_mulVec, F.proj_sq]
    have hs := F.orbit_spans 0 h1 (fun h => one_ne_zero (congrFun h y)) hy
    rw [show orbitVec (fun _ : X n k => (1:ℝ)) = fun _ => fun _ => 1 from rfl, Set.range_const,
      Submodule.mem_span_singleton] at hs
    obtain ⟨c, hc⟩ := hs
    refine ⟨c, fun z => ?_⟩
    have := congrFun hc z
    have e : (F.p 0 *ᵥ Pi.single y 1) z = F.p 0 z y := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [e] at this
    rw [← this]
    simp
  choose c hc using hcol
  have hsym : ∀ z y, F.p 0 z y = F.p 0 y z := fun z y => by
    rw [← transpose_apply (F.p 0) y z, frame_sym]
  have hcc : ∀ y z, c y = c z := fun y z => by
    rw [← hc y z, hsym, hc z y]
  have hrow := congrFun h1 z
  simp only [mulVec, dotProduct, mul_one] at hrow
  rw [Finset.sum_congr rfl (fun x _ => (hc x z).trans (hcc x y)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hrow
  rw [hc y z]
  exact eq_inv_of_mul_eq_one_right hrow

theorem trace_zero_level {n k : ℕ} {F : Frame n k} (hf : Spectral F) (hn : 2*k ≤ n) :
    (F.p 0).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, level_zero hf hn, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (card_pos' (by omega)).ne'

/-- Each level contains a unit vector. -/
theorem unit_level {n k i : ℕ} (hn : 2*k ≤ n) (hi : i ≤ k) :
    ∃ x : X n k → ℝ, OnLevel n k i x ∧ x ⬝ᵥ x = 1 := by
  obtain ⟨F, hf⟩ := spectral_exists n k hn
  let l : Fin (k+1) := ⟨i, by omega⟩
  have hex : ∃ y, F.p l *ᵥ Pi.single y 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply F.nz l
    ext z y
    have := congrFun (h y) z
    simpa [Matrix.mulVec_single] using this
  obtain ⟨y, hy⟩ := hex
  obtain ⟨w, hw⟩ : ∃ w, w = F.p l *ᵥ Pi.single y 1 := ⟨_, rfl⟩
  rw [← hw] at hy
  have hpw : F.p l *ᵥ w = w := by rw [hw, mulVec_mulVec, F.proj_sq]
  have hlev : OnLevel n k i w := (hf.level_iff hn l w).mp hpw
  have hne : w ⬝ᵥ w ≠ 0 := fun h => hy (dotProduct_self_eq_zero.mp h)
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun z _ => mul_self_nonneg (w z)
  refine ⟨(√(w ⬝ᵥ w))⁻¹ • w, ?_, ?_⟩
  · unfold OnLevel at hlev ⊢
    rw [mulVec_smul, hlev, smul_comm]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hnn, inv_mul_cancel₀ hne]

/-! ## Copies -/

/-- The sign matrix of address `j` on one slice. -/
def sgnK (j : Fin N) (k : ℕ) : Sq N k := diagonal (fun x => if j ∈ x.val then (-1:ℝ) else 1)

/-- The rotation of the small slice for a copy of type `i`. -/
def rotA (N a i : ℕ) : PC.Two := if i < a then PC.Finish.rot (PC.Finish.beta N a i) else 1

/-- Unit vectors at the levels `i` and `i+1` of each slice, matched by the bridge, with the
action of the address sign given by the rotations of the finite program. -/
structure Copy {h : a ≤ b} (B : Bridge N a b h) (j0 : Fin N) (i : ℕ) where
  ta : Bit → X N a → ℝ
  tb : Bit → X N b → ℝ
  lt : i < b
  pa : ∀ (l : Fin (a+1)) (e : Bit), B.small.p l *ᵥ ta e = if i + e.val = l.val then ta e else 0
  pb : ∀ (l : Fin (b+1)) (e : Bit), B.big.p l *ᵥ tb e = if i + e.val = l.val then tb e else 0
  na : ∀ e : Bit, i + e.val ≤ a → ta e ⬝ᵥ ta e = 1
  nb : ∀ e : Bit, tb e ⬝ᵥ tb e = 1
  va : ∀ e : Bit, i + e.val ≤ a → B.v *ᵥ ta e = tb e
  sa : ∀ d : Bit, sgnK j0 a *ᵥ ta d =
    ∑ e : Bit, ((if e = 0 then 1 else -1) * rotA N a i e d) • ta e
  sb : ∀ d : Bit, sgnK j0 b *ᵥ tb d =
    ∑ e : Bit, ((if e = 0 then 1 else -1) * PC.Finish.rot (PC.Finish.beta N b i) e d) • tb e

/-! ## Block allocation, test matrices and coordinates -/

/-- The 2×2 block of a copy's Gram matrix allocated to level `l`. -/
def placeI (i : ℕ) (X : Four) (l : ℕ) : PC.Two :=
  Matrix.of fun s s' => ∑ e : Bit, if i + e.val = l then X (s,e) (s',e) else 0

lemma placeI_eq (i : ℕ) (X : Four) (l : ℕ) :
    (∑ j : Bit, if i + j.val = l then block X j else 0) = placeI i X l := by
  ext s s'
  simp only [Matrix.sum_apply, placeI, of_apply]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp [block]

lemma pair_sum (i : ℕ) (X : Four) (s s' : Bit) (lev : ℕ) :
    ∑ u : Bit × Bit, ∑ u' : Bit × Bit,
      X u u' * (if u.1 = s ∧ u'.1 = s' ∧ u.2 = u'.2 ∧ i + u.2.val = lev then 1 else 0) =
    placeI i X lev s s' := by
  have inner : ∀ u : Bit × Bit, ∑ u' : Bit × Bit,
      X u u' * (if u.1 = s ∧ u'.1 = s' ∧ u.2 = u'.2 ∧ i + u.2.val = lev then 1 else 0) =
      if u.1 = s ∧ i + u.2.val = lev then X u (s', u.2) else 0 := by
    intro u
    rw [Finset.sum_eq_single (s', u.2)]
    · by_cases h1 : u.1 = s <;> by_cases h2 : i + u.2.val = lev <;> simp [h1, h2]
    · intro u' _ hu'
      have hn : ¬ (u'.1 = s' ∧ u.2 = u'.2) := fun hh => hu' (Prod.ext hh.1 hh.2.symm)
      rw [if_neg (fun hc => hn ⟨hc.2.1, hc.2.2.1⟩), mul_zero]
    · simp
  simp only [inner, placeI, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h2 : i + e.val = lev <;> simp [h2]
  · intro s1 _ hs1
    apply Finset.sum_eq_zero
    intro e _
    simp [hs1]
  · simp

lemma coef_of {x τ y : ℝ} (hτ : 0 < τ) (h : x * τ = y) : x = τ⁻¹ * y := by
  rw [← h, mul_comm x, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]

lemma invK_zero {k m : ℕ} : InvK (0 : Mat N k m) := fun _ _ _ => rfl

lemma trace_fb {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℝ) (B' : Matrix m n ℝ)
    (C' : Matrix n m ℝ) (D : Matrix n n ℝ) : (fromBlocks A B' C' D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

section Tests
variable {h : a ≤ b} (B : Bridge N a b h)

def t00 (l : Fin (a+1)) : Both N a b := fromBlocks (B.small.p l) 0 0 0
def t01 (l : Fin (a+1)) : Both N a b := fromBlocks 0 0 (B.v * B.small.p l) 0
def t10 (l : Fin (a+1)) : Both N a b := fromBlocks 0 (B.small.p l * B.vᵀ) 0 0
def t11 (l : Fin (b+1)) : Both N a b := fromBlocks 0 0 0 (B.big.p l)

lemma fixed_t00 (l : Fin (a+1)) : fixed (t00 B l) := by
  rw [fixed_blocks]
  simp only [t00, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  exact ⟨B.small.inv l, invK_zero, invK_zero, invK_zero⟩

lemma fixed_t01 (l : Fin (a+1)) : fixed (t01 B l) := by
  rw [fixed_blocks]
  simp only [t01, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  exact ⟨invK_zero, invK_zero, B.inv.mul (B.small.inv l), invK_zero⟩

lemma fixed_t10 (l : Fin (a+1)) : fixed (t10 B l) := by
  rw [fixed_blocks]
  simp only [t10, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  exact ⟨invK_zero, (B.small.inv l).mul B.inv.tr, invK_zero, invK_zero⟩

lemma fixed_t11 (l : Fin (b+1)) : fixed (t11 B l) := by
  rw [fixed_blocks]
  simp only [t11, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  exact ⟨invK_zero, invK_zero, invK_zero, B.big.inv l⟩

lemma tr00 (c : Coeff a b) (l : Fin (a+1)) :
    trace (B.rep c * t00 B l) = c.1 l 0 0 * trace (B.small.p l) := by
  simp only [Bridge.rep, t00, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    trace_fb, trace_zero, B.small.diag_proj, trace_smul, smul_eq_mul, low]

lemma tr01 (c : Coeff a b) (l : Fin (a+1)) :
    trace (B.rep c * t01 B l) = c.1 l 0 1 * trace (B.small.p l) := by
  have hv : ∀ M : Sq N a, M * B.vᵀ * (B.v * B.small.p l) = M * B.small.p l := fun M => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.vᵀ, B.iso, Matrix.one_mul]
  simp only [Bridge.rep, t01, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    trace_fb, trace_zero, hv, B.small.diag_proj, trace_smul, smul_eq_mul, low]

lemma tr10 (c : Coeff a b) (l : Fin (a+1)) :
    trace (B.rep c * t10 B l) = c.1 l 1 0 * trace (B.small.p l) := by
  have hv : ∀ M : Sq N a, trace (B.v * M * (B.small.p l * B.vᵀ)) = trace (M * B.small.p l) :=
    fun M => by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        B.iso, Matrix.one_mul]
  simp only [Bridge.rep, t10, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    trace_fb, trace_zero, hv, B.small.diag_proj, trace_smul, smul_eq_mul, low]

lemma tr11 (c : Coeff a b) (l : Fin (b+1)) :
    trace (B.rep c * t11 B l) = lastD c l * trace (B.big.p l) := by
  simp only [Bridge.rep, t11, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    trace_fb, trace_zero, B.big.diag_proj, trace_smul, smul_eq_mul]

lemma tr_emb (l : Fin (a+1)) : trace (B.big.p (emb h l)) = trace (B.small.p l) := by
  rw [emb, B.level, trace_mul_cycle, B.iso, Matrix.one_mul]

/-- Coordinates of a block history: each level block divided by the level dimension. -/
def Phi (G : ℕ → PC.Two) : Coeff a b :=
  (fun l => (trace (B.small.p l))⁻¹ • G l.val, fun j => (trace (B.big.p j.val))⁻¹ * G j.val.val 1 1)

end Tests

/-- The address sign composed with the rotations, on the copy coordinates. -/
def Kmat (N a b i : ℕ) : Four :=
  Matrix.of fun u v => (if u.2 = 0 then 1 else -1) * PC.Transfer.R N a b i u v

lemma K_conj (i : ℕ) (X : Four) (u v : Bit × Bit) :
    (Kmat N a b i * X * (Kmat N a b i)ᵀ) u v =
      (if u.2 = 0 then 1 else -1) * (PC.Transfer.evolve N a b i X) u v *
        (if v.2 = 0 then 1 else -1) := by
  let D : Four := diagonal (fun u => if u.2 = 0 then 1 else -1)
  have hK : Kmat N a b i = D * PC.Transfer.R N a b i := by
    ext u v
    simp [Kmat, D, diagonal_mul]
  have e : Kmat N a b i * X * (Kmat N a b i)ᵀ = D * PC.Transfer.evolve N a b i X * D := by
    rw [hK, transpose_mul, show Dᵀ = D from diagonal_transpose _, PC.Transfer.evolve,
      conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.mul_assoc]
  rw [e, mul_diagonal, diagonal_mul]

lemma placeI_K (i : ℕ) (X : Four) :
    placeI i (Kmat N a b i * X * (Kmat N a b i)ᵀ) = placeI i (PC.Transfer.evolve N a b i X) := by
  funext l
  ext s s'
  simp only [placeI, of_apply, K_conj]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e = 0 <;> simp [he]

namespace Copy
variable {h : a ≤ b} {B : Bridge N a b h} {j0 : Fin N} {i : ℕ} (C : Copy B j0 i)

lemma ta_zero (e : Bit) (he : a < i + e.val) : C.ta e = 0 :=
  frame_zero B.small fun l => by
    rw [C.pa, if_neg]
    have := l.isLt
    omega

lemma ob (e e' : Bit) : C.tb e' ⬝ᵥ C.tb e = if e = e' then 1 else 0 := by
  by_cases he : e = e'
  · subst he; rw [if_pos rfl, C.nb]
  · rw [if_neg he]
    have hl := C.lt
    have h1 := e.isLt
    have h2 := e'.isLt
    refine frame_orth B.big (l := ⟨i + e.val, by omega⟩) (l' := ⟨i + e'.val, by omega⟩) ?_
      ?_ ?_
    · intro hh
      apply he
      apply Fin.ext
      have := congrArg Fin.val hh
      simp only at this
      omega
    · rw [C.pb, if_pos rfl]
    · rw [C.pb, if_pos rfl]

lemma oa (e e' : Bit) (hle : i + e.val ≤ a) :
    C.ta e' ⬝ᵥ C.ta e = if e = e' then 1 else 0 := by
  by_cases he : e = e'
  · subst he; rw [if_pos rfl, C.na e hle]
  · rw [if_neg he]
    by_cases hle' : i + e'.val ≤ a
    · refine frame_orth B.small (l := ⟨i + e.val, by omega⟩) (l' := ⟨i + e'.val, by omega⟩) ?_
        ?_ ?_
      · intro hh
        apply he
        apply Fin.ext
        have := congrArg Fin.val hh
        simp only at this
        omega
      · rw [C.pa, if_pos rfl]
      · rw [C.pa, if_pos rfl]
    · rw [C.ta_zero e' (by omega), zero_dotProduct]

lemma dot_a (l : Fin (a+1)) (e e' : Bit) :
    C.ta e' ⬝ᵥ (B.small.p l *ᵥ C.ta e) = if i + e.val = l.val ∧ e = e' then 1 else 0 := by
  rw [C.pa l e]
  by_cases hl : i + e.val = l.val
  · have := l.isLt
    rw [if_pos hl, C.oa e e' (by omega)]
    by_cases he : e = e'
    · subst he; simp [hl]
    · simp [he]
  · rw [if_neg hl, dotProduct_zero]
    simp [hl]

lemma dot_b (l : Fin (b+1)) (e e' : Bit) :
    C.tb e' ⬝ᵥ (B.big.p l *ᵥ C.tb e) = if i + e.val = l.val ∧ e = e' then 1 else 0 := by
  rw [C.pb l e]
  by_cases hl : i + e.val = l.val
  · rw [if_pos hl, C.ob e e']
    by_cases he : e = e'
    · subst he; simp [hl]
    · simp [he]
  · rw [if_neg hl, dotProduct_zero]
    simp [hl]

lemma dot_va (l : Fin (a+1)) (e e' : Bit) :
    C.tb e' ⬝ᵥ ((B.v * B.small.p l) *ᵥ C.ta e) =
      if i + e.val = l.val ∧ e = e' then 1 else 0 := by
  rw [← mulVec_mulVec, C.pa l e]
  by_cases hl : i + e.val = l.val
  · have := l.isLt
    rw [if_pos hl, C.va e (by omega), C.ob e e']
    by_cases he : e = e'
    · subst he; simp [hl]
    · simp [he]
  · rw [if_neg hl, mulVec_zero, dotProduct_zero]
    simp [hl]

lemma dot_av (l : Fin (a+1)) (e e' : Bit) :
    C.ta e' ⬝ᵥ ((B.small.p l * B.vᵀ) *ᵥ C.tb e) =
      if i + e.val = l.val ∧ e = e' then 1 else 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose, frame_sym,
    dotProduct_comm, C.dot_va l e' e]
  by_cases he : e = e'
  · subst he; rfl
  · simp [he, Ne.symm he]

/-! The Gram matrix of a copy. -/

def wv (u : Bit × Bit) : X N a ⊕ X N b → ℝ :=
  if u.1 = 0 then Sum.elim (C.ta u.2) 0 else Sum.elim 0 (C.tb u.2)

def W : Matrix (X N a ⊕ X N b) (Bit × Bit) ℝ := Matrix.of fun z u => C.wv u z

lemma WTW (T : Both N a b) (u u' : Bit × Bit) :
    ((C.W)ᵀ * T * C.W) u' u = C.wv u' ⬝ᵥ (T *ᵥ C.wv u) := by
  simp only [Matrix.mul_apply, transpose_apply, W, of_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma trace_W (X : Four) (T : Both N a b) :
    trace (C.W * X * (C.W)ᵀ * T) = ∑ u, ∑ u', X u u' * (C.wv u' ⬝ᵥ (T *ᵥ C.wv u)) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro u _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u' _
  rw [C.WTW]

lemma wv_block (P : Sq N a) (Q : Mat N a b) (R : Mat N b a) (S : Sq N b) (s e s' e' : Bit) :
    C.wv (s',e') ⬝ᵥ (fromBlocks P Q R S *ᵥ C.wv (s,e)) =
      if s = 0 then (if s' = 0 then C.ta e' ⬝ᵥ (P *ᵥ C.ta e) else C.tb e' ⬝ᵥ (R *ᵥ C.ta e))
      else (if s' = 0 then C.ta e' ⬝ᵥ (Q *ᵥ C.tb e) else C.tb e' ⬝ᵥ (S *ᵥ C.tb e)) := by
  simp only [wv]
  split_ifs <;> simp [fromBlocks_mulVec, dotProduct_block]

lemma pair00 (l : Fin (a+1)) (u u' : Bit × Bit) :
    C.wv u' ⬝ᵥ (t00 B l *ᵥ C.wv u) =
      if u.1 = 0 ∧ u'.1 = 0 ∧ u.2 = u'.2 ∧ i + u.2.val = l.val then 1 else 0 := by
  obtain ⟨s, e⟩ := u
  obtain ⟨s', e'⟩ := u'
  rw [t00, wv_block]
  simp only [zero_mulVec, dotProduct_zero, C.dot_a]
  by_cases hs : s = 0 <;> by_cases hs' : s' = 0 <;> by_cases he : e = e' <;>
    by_cases hl : i + e.val = l.val <;> simp [hs, hs', he, hl]

lemma pair01 (l : Fin (a+1)) (u u' : Bit × Bit) :
    C.wv u' ⬝ᵥ (t01 B l *ᵥ C.wv u) =
      if u.1 = 0 ∧ u'.1 = 1 ∧ u.2 = u'.2 ∧ i + u.2.val = l.val then 1 else 0 := by
  obtain ⟨s, e⟩ := u
  obtain ⟨s', e'⟩ := u'
  rw [t01, wv_block]
  simp only [zero_mulVec, dotProduct_zero, C.dot_va]
  fin_cases s <;> fin_cases s' <;> by_cases he : e = e' <;>
    by_cases hl : i + e.val = l.val <;> simp_all

lemma pair10 (l : Fin (a+1)) (u u' : Bit × Bit) :
    C.wv u' ⬝ᵥ (t10 B l *ᵥ C.wv u) =
      if u.1 = 1 ∧ u'.1 = 0 ∧ u.2 = u'.2 ∧ i + u.2.val = l.val then 1 else 0 := by
  obtain ⟨s, e⟩ := u
  obtain ⟨s', e'⟩ := u'
  rw [t10, wv_block]
  simp only [zero_mulVec, dotProduct_zero, C.dot_av]
  fin_cases s <;> fin_cases s' <;> by_cases he : e = e' <;>
    by_cases hl : i + e.val = l.val <;> simp_all

lemma pair11 (l : Fin (b+1)) (u u' : Bit × Bit) :
    C.wv u' ⬝ᵥ (t11 B l *ᵥ C.wv u) =
      if u.1 = 1 ∧ u'.1 = 1 ∧ u.2 = u'.2 ∧ i + u.2.val = l.val then 1 else 0 := by
  obtain ⟨s, e⟩ := u
  obtain ⟨s', e'⟩ := u'
  rw [t11, wv_block]
  simp only [zero_mulVec, dotProduct_zero, C.dot_b]
  fin_cases s <;> fin_cases s' <;> by_cases he : e = e' <;>
    by_cases hl : i + e.val = l.val <;> simp_all

lemma trW00 (X : Four) (l : Fin (a+1)) :
    trace (C.W * X * (C.W)ᵀ * t00 B l) = placeI i X l.val 0 0 := by
  rw [C.trace_W]; simp only [C.pair00]; exact pair_sum i X 0 0 l.val

lemma trW01 (X : Four) (l : Fin (a+1)) :
    trace (C.W * X * (C.W)ᵀ * t01 B l) = placeI i X l.val 0 1 := by
  rw [C.trace_W]; simp only [C.pair01]; exact pair_sum i X 0 1 l.val

lemma trW10 (X : Four) (l : Fin (a+1)) :
    trace (C.W * X * (C.W)ᵀ * t10 B l) = placeI i X l.val 1 0 := by
  rw [C.trace_W]; simp only [C.pair10]; exact pair_sum i X 1 0 l.val

lemma trW11 (X : Four) (l : Fin (b+1)) :
    trace (C.W * X * (C.W)ᵀ * t11 B l) = placeI i X l.val 1 1 := by
  rw [C.trace_W]; simp only [C.pair11]; exact pair_sum i X 1 1 l.val

/-- The symmetric part of the Gram matrix of a copy: the coordinates are the block
allocation of the copy's 4×4 Gram matrix, divided by the level dimensions. -/
theorem Tw_copy (X : Four) : Tw (C.W * X * (C.W)ᵀ) = B.rep (Phi B (placeI i X)) := by
  obtain ⟨c, hc⟩ := (B.range_rep _).mp (fixed_Tw (C.W * X * (C.W)ᵀ))
  have key : ∀ T, fixed T → trace (B.rep c * T) = trace (C.W * X * (C.W)ᵀ * T) :=
    fun T hT => by rw [hc, trace_Tw hT]
  rw [← hc]
  congr 1
  refine Prod.ext ?_ ?_
  · funext l
    have e00 : c.1 l 0 0 = (trace (B.small.p l))⁻¹ * placeI i X l.val 0 0 :=
      coef_of (B.small.trace_pos l) (by rw [← tr00, key _ (fixed_t00 B l), C.trW00])
    have e01 : c.1 l 0 1 = (trace (B.small.p l))⁻¹ * placeI i X l.val 0 1 :=
      coef_of (B.small.trace_pos l) (by rw [← tr01, key _ (fixed_t01 B l), C.trW01])
    have e10 : c.1 l 1 0 = (trace (B.small.p l))⁻¹ * placeI i X l.val 1 0 :=
      coef_of (B.small.trace_pos l) (by rw [← tr10, key _ (fixed_t10 B l), C.trW10])
    have e11 : c.1 l 1 1 = (trace (B.small.p l))⁻¹ * placeI i X l.val 1 1 := by
      refine coef_of (B.small.trace_pos l) ?_
      have h1 := tr11 B c (emb h l)
      rw [key _ (fixed_t11 B (emb h l)), C.trW11, show lastD c (emb h l) = c.1 l 1 1 from
        join_emb h _ _ l, tr_emb] at h1
      exact h1.symm
    ext s s'
    fin_cases s <;> fin_cases s' <;> simp [Phi, e00, e01, e10, e11]
  · funext j
    refine coef_of (B.big.trace_pos j.val) ?_
    have h1 := tr11 B c j.val
    rw [key _ (fixed_t11 B j.val), C.trW11,
      show lastD c j.val = c.2 j by simp [lastD, joinLev, j.property]] at h1
    exact h1.symm

/-! The address sign on a copy acts by the rotations of the finite program. -/

lemma sgn_W : sgn a b j0 * C.W = C.W * Kmat N a b i := by
  have hA : ∀ (x : X N a) (d : Bit), (if j0 ∈ x.val then (-1:ℝ) else 1) * C.ta d x =
      ∑ e : Bit, ((if e = 0 then 1 else -1) * rotA N a i e d) * C.ta e x := by
    intro x d
    have := congrFun (C.sa d) x
    simpa only [sgnK, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hB : ∀ (y : X N b) (d : Bit), (if j0 ∈ y.val then (-1:ℝ) else 1) * C.tb d y =
      ∑ e : Bit, ((if e = 0 then 1 else -1) *
        PC.Finish.rot (PC.Finish.beta N b i) e d) * C.tb e y := by
    intro y d
    have := congrFun (C.sb d) y
    simpa only [sgnK, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  ext z u
  obtain ⟨s, d⟩ := u
  rw [sgn, diagonal_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · rcases z with x | y
    · have := hA x d
      by_cases hj : j0 ∈ x.val <;>
        simp [hj, sets, W, wv, Kmat, PC.Transfer.R, rotA, Fin.sum_univ_two] at this ⊢ <;>
        linarith
    · simp [sets, W, wv, Kmat, PC.Transfer.R, Fin.sum_univ_two]
  · rcases z with x | y
    · simp [sets, W, wv, Kmat, PC.Transfer.R, Fin.sum_univ_two]
    · have := hB y d
      by_cases hj : j0 ∈ y.val <;>
        simp [hj, sets, W, wv, Kmat, PC.Transfer.R, Fin.sum_univ_two] at this ⊢ <;>
        linarith

theorem Tw_sgn_copy (X : Four) :
    Tw (sgn a b j0 * (C.W * X * (C.W)ᵀ) * sgn a b j0) =
      B.rep (Phi B (placeI i (PC.Transfer.evolve N a b i X))) := by
  have hs : (sgn a b j0)ᵀ = sgn a b j0 := diagonal_transpose _
  have e : sgn a b j0 * (C.W * X * (C.W)ᵀ) * sgn a b j0 =
      C.W * (Kmat N a b i * X * (Kmat N a b i)ᵀ) * (C.W)ᵀ := by
    calc _ = (sgn a b j0 * C.W) * X * (sgn a b j0 * C.W)ᵀ := by
          rw [transpose_mul, hs]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.sgn_W, transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e, C.Tw_copy, placeI_K]

end Copy

end PC.Realize
end
