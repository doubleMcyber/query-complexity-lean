import QueryComplexityLean.Paper4.PCModel
import QueryComplexityLean.Paper4.PCCopy
import QueryComplexityLean.Paper4.TransferRealize

/-!
# Paper 4, the realization half of `prop:pc-program`(a) and `prop:pc-transfer`

A history of block matrices of the finite two-slice program is mapped, through the
coordinates of the commutant of the canonical bridge, to a Gram matrix on the inputs
(`Γ`). The start of the program goes to the all-ones Gram matrix of a common start state,
and each `Joint` step goes to a query step `G₀ + ∑ⱼ Hⱼ ↦ G₀ + ∑ⱼ Pⱼ Hⱼ Pⱼ` of the
set-membership oracle, with `Hⱼ` the parts, sending `j` to a fixed address, of the
symmetrized Gram matrices of the explicit copies. A deciding path therefore gives a
reachable Gram history that vanishes between the two classes, and `setExact_of_gram`
turns it into a zero-error bit-query algorithm (`pc_realize`). Combined with
`pc_transfer_realize` this gives both conclusions of `prop:pc-transfer` for the least
number of queries of a zero-error bit-query algorithm (`pc_transfer_model`).
-/

noncomputable section
open Matrix Finset
namespace PC.Realize
set_option maxHeartbeats 1600000

open PC.Transfer (Bit Four block Blocks alloc evolve Joint init Path Decides)
open PC.Model (gramReach ones phaseSet SetExact setExact_of_gram)

variable {N a b : ℕ} {h : a ≤ b} (B : Bridge N a b h)

/-! ## The coordinate map -/

def PhiL : Blocks →ₗ[ℝ] Coeff a b where
  toFun := Phi B
  map_add' G G' := by
    refine Prod.ext ?_ ?_
    · funext l
      simp only [Phi, Prod.fst_add, Pi.add_apply, smul_add]
    · funext l
      simp only [Phi, Prod.snd_add, Pi.add_apply, Matrix.add_apply, mul_add]
  map_smul' r G := by
    refine Prod.ext ?_ ?_
    · funext l
      simp only [Phi, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
      exact smul_comm _ _ _
    · funext l
      simp only [Phi, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring

def repL : Coeff a b →ₗ[ℝ] Both N a b where
  toFun := B.rep
  map_add' := B.rep_add
  map_smul' := B.rep_smul

/-- The normalization on the two slices. -/
def dv : X N a ⊕ X N b → ℝ :=
  Sum.elim (fun _ => √(Fintype.card (X N a) : ℝ))
    (fun y => √(Fintype.card (X N a) : ℝ) / (B.v *ᵥ (fun _ => (1:ℝ))) y)

def Dg : Both N a b := diagonal (dv B)

lemma Dg_ct : (Dg B)ᴴ = Dg B := by
  rw [conjTranspose_eq_transpose_of_trivial, Dg, diagonal_transpose]

/-- The input Gram matrix of a block history. -/
def Γ (G : Blocks) : Both N a b := Dg B * B.rep (Phi B G) * Dg B

lemma Γ_apply (G : Blocks) (z z' : X N a ⊕ X N b) :
    Γ B G z z' = dv B z * B.rep (Phi B G) z z' * dv B z' := by
  simp only [Γ, Dg, diagonal_mul, mul_diagonal]

lemma Γ_add (G G' : Blocks) : Γ B (G + G') = Γ B G + Γ B G' := by
  have e : Phi B (G + G') = Phi B G + Phi B G' := (PhiL B).map_add G G'
  rw [Γ, Γ, Γ, e, B.rep_add, Matrix.mul_add, Matrix.add_mul]

lemma Γ_sum {ι : Type} (s : Finset ι) (G : ι → Blocks) :
    Γ B (∑ i ∈ s, G i) = ∑ i ∈ s, Γ B (G i) := by
  have h1 : Phi B (∑ i ∈ s, G i) = ∑ i ∈ s, Phi B (G i) := map_sum (PhiL B) G s
  have h2 : B.rep (∑ i ∈ s, Phi B (G i)) = ∑ i ∈ s, B.rep (Phi B (G i)) :=
    map_sum (repL B) _ s
  rw [Γ, h1, h2, Matrix.mul_sum, Matrix.sum_mul]
  rfl

lemma congr_psd {Y : Both N a b} (hY : Y.PosSemidef) : (Dg B * Y * Dg B).PosSemidef := by
  have := hY.mul_mul_conjTranspose_same (Dg B)
  rwa [Dg_ct] at this

lemma Γ_psd {G : Blocks} (hG : ∀ l, (G l).PosSemidef) : (Γ B G).PosSemidef := by
  apply congr_psd
  refine (B.rep_psd _).mpr ⟨fun l => ?_, fun j => ?_⟩
  · exact (hG l.val).smul (inv_nonneg.mpr (B.small.trace_pos l).le)
  · exact mul_nonneg (inv_nonneg.mpr (B.big.trace_pos j.val).le) (hG j.val.val).diag_nonneg

lemma alloc_fin (M : ℕ → Four) :
    alloc b M = ∑ i : Fin b, placeI i.val (M i.val) := by
  funext l
  simp only [alloc, Finset.sum_apply]
  rw [Finset.sum_range]
  simp only [placeI_eq]

/-! ## The start -/

lemma diag_single {n k : ℕ} (F : Frame n k) (c : Fin (k+1) → ℝ)
    (hc : ∀ l, c l = if l.val = 0 then 1 else 0) : F.diag c = F.p 0 := by
  rw [Frame.diag, Finset.sum_eq_single 0]
  · rw [hc]; simp
  · intro l _ hl
    have hl0 : l.val ≠ 0 := fun h' => hl (Fin.ext (by simp [h']))
    rw [hc, if_neg hl0, zero_smul]
  · simp

theorem Γ_init (hf : Spectral B.small) (hg : Spectral B.big) (hN : 2*b ≤ N) :
    Γ B init = ones := by
  set ca : ℝ := (Fintype.card (X N a) : ℝ) with hca
  set w : X N b → ℝ := B.v *ᵥ (fun _ => (1:ℝ)) with hw
  have hca0 : 0 < ca := card_pos' (by omega)
  have hcb0 : 0 < (Fintype.card (X N b) : ℝ) := card_pos' (by omega)
  have τ0 : trace (B.small.p 0) = 1 := trace_zero_level hf (by omega)
  have p0a : ∀ x x', B.small.p 0 x x' = ca⁻¹ := level_zero hf (by omega)
  have p0b : ∀ y y', B.big.p 0 y y' = (Fintype.card (X N b) : ℝ)⁻¹ := level_zero hg hN
  have h0 : Fin.castLE (Nat.succ_le_succ h) (0 : Fin (a+1)) = 0 := Fin.ext (by simp)
  have hlev : B.big.p 0 = B.v * B.small.p 0 * B.vᵀ := by
    rw [← B.level 0, h0]
  have e5 : ∀ y y', B.big.p 0 y y' = ca⁻¹ * (w y * w y') := by
    intro y y'
    have hp0 : B.small.p 0 = ca⁻¹ • Matrix.of (fun (_ _ : X N a) => (1:ℝ)) := by
      ext x x'
      rw [p0a]
      simp
    rw [hlev, hp0, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_apply, of_apply, transpose_apply, mul_one, hw, mulVec, dotProduct]
    rw [Finset.mul_sum]
  have hww : ∀ y y', w y * w y' = ca / (Fintype.card (X N b) : ℝ) := by
    intro y y'
    have := (e5 y y').symm.trans (p0b y y')
    field_simp at this ⊢
    linarith
  have hw0 : ∀ y, w y ≠ 0 := by
    intro y hy
    have := hww y y
    rw [hy, zero_mul] at this
    exact (div_pos hca0 hcb0).ne' this.symm
  have hweq : ∀ y y', w y' = w y := by
    intro y y'
    have h1 := (hww y y').trans (hww y y).symm
    exact mul_left_cancel₀ (hw0 y) h1
  -- the coordinates of the start
  have hc1 : ∀ (l : Fin (a+1)) (s s' : Bit), (Phi B init).1 l s s' =
      if l.val = 0 then 1 else 0 := by
    intro l s s'
    by_cases hl : l.val = 0
    · have hl' : l = 0 := Fin.ext hl
      subst hl'
      fin_cases s <;> fin_cases s' <;> simp [Phi, PC.Transfer.init, τ0]
    · have hl' : l ≠ 0 := fun h' => hl (by simp [h'])
      simp [Phi, PC.Transfer.init, hl']
  have hc2 : ∀ j : High a b, (Phi B init).2 j = 0 := by
    intro j
    have hj0 : j.val ≠ 0 := fun h' => by
      have hp := j.property
      rw [h'] at hp
      simp at hp
    simp [Phi, PC.Transfer.init, hj0]
  have hlow : ∀ s s', B.small.diag (low (Phi B init) s s') = B.small.p 0 :=
    fun s s' => diag_single _ _ (fun l => hc1 l s s')
  have hlast : B.big.diag (lastD (Phi B init)) = B.big.p 0 := by
    apply diag_single
    intro j
    by_cases hj : a < j.val
    · have hj1 : j.val ≠ 0 := by omega
      simp only [lastD, joinLev, dif_pos hj, hc2, if_neg hj1]
    · simp only [lastD, joinLev, dif_neg hj]
      exact hc1 _ 1 1
  have hrep : B.rep (Phi B init) =
      fromBlocks (B.small.p 0) (B.small.p 0 * B.vᵀ) (B.v * B.small.p 0) (B.big.p 0) := by
    rw [Bridge.rep, hlow, hlow, hlow, hlast]
  have hsq : √ca * √ca = ca := Real.mul_self_sqrt hca0.le
  have hca' : ca ≠ 0 := hca0.ne'
  funext z z'
  rw [Γ_apply, hrep]
  rcases z with x | y <;> rcases z' with x' | y'
  · simp only [dv, Sum.elim_inl, fromBlocks_apply₁₁, p0a, PC.Model.ones, of_apply, ← hca]
    rw [show √ca * ca⁻¹ * √ca = (√ca * √ca) * ca⁻¹ by ring, hsq, mul_inv_cancel₀ hca']
  · have : (B.small.p 0 * B.vᵀ) x y' = ca⁻¹ * w y' := by
      simp only [Matrix.mul_apply, transpose_apply, p0a, hw, mulVec, dotProduct, mul_one]
      rw [Finset.mul_sum]
    simp only [dv, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₂, this, PC.Model.ones,
      of_apply, ← hca, ← hw]
    rw [show √ca * (ca⁻¹ * w y') * (√ca / w y') = (√ca * √ca) * ca⁻¹ * (w y' / w y') by ring,
      hsq, mul_inv_cancel₀ hca', div_self (hw0 y'), one_mul]
  · have : (B.v * B.small.p 0) y x' = w y * ca⁻¹ := by
      simp only [Matrix.mul_apply, p0a, hw, mulVec, dotProduct, mul_one]
      rw [Finset.sum_mul]
    simp only [dv, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₂₁, this, PC.Model.ones,
      of_apply, ← hca, ← hw]
    rw [show √ca / w y * (w y * ca⁻¹) * √ca = (√ca * √ca) * ca⁻¹ * (w y / w y) by ring,
      hsq, mul_inv_cancel₀ hca', div_self (hw0 y), one_mul]
  · simp only [dv, Sum.elim_inr, fromBlocks_apply₂₂, e5, PC.Model.ones, of_apply, ← hca, ← hw]
    rw [hweq y y']
    rw [show √ca / w y * (ca⁻¹ * (w y * w y)) * (√ca / w y) =
        (√ca * √ca) * ca⁻¹ * (w y / w y) * (w y / w y) by ring,
      hsq, mul_inv_cancel₀ hca', div_self (hw0 y), one_mul, one_mul]

/-! ## One step -/

variable {j0 : Fin N}

lemma sgn_conj (j : Fin N) (T : Both N a b) :
    sgn a b j * (Dg B * T * Dg B) * sgn a b j = Dg B * (sgn a b j * T * sgn a b j) * Dg B := by
  ext z z'
  simp only [sgn, Dg, diagonal_mul, mul_diagonal]
  ring

lemma joint_psd {G H : Blocks} (hJ : Joint N a b G H) : ∀ l, (H l).PosSemidef := by
  obtain ⟨M, hM, hres, hH⟩ := hJ
  intro l
  rw [hH l]
  exact (hres l).add (PC.Transfer.alloc_psd
    (fun i hi => (hM i hi).mul_mul_conjTranspose_same _) l)

theorem step_reach (cp : ∀ i : Fin b, Copy B j0 i.val) {G H : Blocks}
    (hJ : Joint N a b G H) {t : ℕ} (ht : Γ B G ∈ gramReach (sets N a b) t) :
    Γ B H ∈ gramReach (sets N a b) (t+1) := by
  obtain ⟨M, hM, hres, hH⟩ := hJ
  obtain ⟨Y, hYd⟩ : ∃ Y : Fin b → Both N a b,
      ∀ i, Y i = (cp i).W * M i.val * ((cp i).W)ᵀ := ⟨_, fun _ => rfl⟩
  have hY : ∀ i, (Y i).PosSemidef := fun i => by
    rw [hYd]
    have := (hM i.val i.isLt).mul_mul_conjTranspose_same (cp i).W
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hsum : ∑ j : Fin N, ∑ i, Dg B * TwAt j0 j (Y i) * Dg B = Γ B (alloc b M) := by
    rw [alloc_fin, Γ_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_TwAt, hYd, (cp i).Tw_copy]
    rfl
  have hps : ∀ j, phaseSet (sets N a b) j = sgn a b j := fun _ => rfl
  have hsgn : ∑ j : Fin N, phaseSet (sets N a b) j * (∑ i, Dg B * TwAt j0 j (Y i) * Dg B) *
      phaseSet (sets N a b) j = Γ B (alloc b (fun i => evolve N a b i (M i))) := by
    rw [alloc_fin, Γ_sum]
    simp only [hps, Finset.mul_sum, Finset.sum_mul, sgn_conj, TwAt_sgn]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_TwAt, hYd, (cp i).Tw_sgn_copy]
    rfl
  have hHe : H = (fun l => G l - alloc b M l) + alloc b (fun i => evolve N a b i (M i)) := by
    funext l
    rw [hH l]
    rfl
  have e : (fun l => G l - alloc b M l) + alloc b M = G := by
    funext l
    simp
  simp only [gramReach, Set.mem_setOf_eq]
  refine ⟨Γ B (fun l => G l - alloc b M l), fun j => ∑ i, Dg B * TwAt j0 j (Y i) * Dg B,
    Γ_psd B hres, fun j => ?_, ?_, ?_⟩
  · apply Matrix.posSemidef_sum
    intro i _
    exact congr_psd B (TwAt_psd j0 j (hY i))
  · beta_reduce
    rw [hsum, ← Γ_add, e]
    exact ht
  · beta_reduce
    rw [hsgn, hHe, Γ_add]

theorem reach (cp : ∀ i : Fin b, Copy B j0 i.val) (hinit : Γ B init = ones) {m : ℕ}
    {G : Blocks} (hp : Path (Joint N a b) init m G) :
    Γ B G ∈ gramReach (sets N a b) m := by
  induction hp with
  | start => rw [hinit]; exact Set.mem_singleton _
  | next _ hj ih => exact step_reach B cp hj ih

lemma path_psd {m : ℕ} {G : Blocks} (hp : Path (Joint N a b) init m G) :
    ∀ l, (G l).PosSemidef := by
  induction hp with
  | start => exact PC.Transfer.init_psd
  | next _ hj _ => exact joint_psd hj

/-! ## Realization -/

/-- The realization half of `prop:pc-program`(a): a deciding path of the finite program
with `m` steps gives a zero-error bit-query algorithm with `m` queries for the promise
problem "is the marked set of size `a` or of size `b`". -/
theorem pc_realize {N a b m : ℕ} (hab : a < b) (hN : 2*b+2 ≤ N) (hd : Decides N a b m) :
    SetExact (sets N a b) Sum.isRight m := by
  obtain ⟨B, hf, hg, hl⟩ := canonical_bridge (n := N) hab.le (by omega : 2*b ≤ N)
  let j0 : Fin N := ⟨0, by omega⟩
  have cp : ∀ i : Fin b, Copy B j0 i.val :=
    fun i => (copy_exists B hf hg hl hab hN j0 i.val i.isLt).some
  obtain ⟨G, hp, hz⟩ := hd
  have hr := reach B cp (Γ_init B hf hg (by omega)) hp
  have hG := path_psd hp
  have hla : ∀ l : Fin (a+1), l.val ≤ a := fun l => Nat.lt_succ_iff.mp l.isLt
  have h01 : ∀ l : Fin (a+1), (Phi B G).1 l 0 1 = 0 := by
    intro l
    show (trace (B.small.p l))⁻¹ * G l.val 0 1 = 0
    rw [hz l.val (hla l), mul_zero]
  have h10 : ∀ l : Fin (a+1), (Phi B G).1 l 1 0 = 0 := by
    intro l
    have hs := (isHermitian_iff_isSymm.mp (hG l.val).isHermitian).apply 0 1
    show (trace (B.small.p l))⁻¹ * G l.val 1 0 = 0
    rw [hs, hz l.val (hla l), mul_zero]
  have d01 : B.small.diag (low (Phi B G) 0 1) = 0 := by
    have : low (Phi B G) 0 1 = 0 := funext fun l => h01 l
    rw [this]; simp [Frame.diag]
  have d10 : B.small.diag (low (Phi B G) 1 0) = 0 := by
    have : low (Phi B G) 1 0 = 0 := funext fun l => h10 l
    rw [this]; simp [Frame.diag]
  refine setExact_of_gram j0 (sets N a b) Sum.isRight hr ?_
  rintro (x | y) (x' | y') hc
  · exact (hc rfl).elim
  · rw [Γ_apply, Bridge.rep, fromBlocks_apply₁₂, d01, Matrix.zero_mul]; simp
  · rw [Γ_apply, Bridge.rep, fromBlocks_apply₂₁, d10, Matrix.mul_zero]; simp
  · exact (hc rfl).elim

end PC.Realize

namespace PC.Transfer.Sim

/-- Proposition `prop:pc-transfer`(b) for zero-error bit-query algorithms: the least number
of queries `T* N` of a zero-error bit-query algorithm (the model of `PartialSearch.Quantum`,
with the set-membership oracle) deciding whether the marked set has size `a` or `b`
satisfies `T* N ≤ T √N + K N^(1/2 - 1/(2L))` eventually, and `limsup T* N / √N ≤ T`. -/
theorem pc_transfer_model {a b L : ℕ} {T : ℝ} (ha : a < L) (hb : L ≤ b) (hT : 0 ≤ T)
    (S : MassSchedule b T) (hz : ∀ l ≤ a, S.p l T = 0) (hm : 1/((b:ℝ)-a) ≤ S.p L T) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ((sInf {m | PC.Model.SetExact (PC.Realize.sets N a b) Sum.isRight m} : ℕ) : ℝ) ≤
        T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ)))) ∧
    Filter.limsup (fun N : ℕ =>
      ((sInf {m | PC.Model.SetExact (PC.Realize.sets N a b) Sum.isRight m} : ℕ) : ℝ)/√(N:ℝ))
      Filter.atTop ≤ T :=
  pc_transfer_realize ha hb hT S hz hm
    (fun N m => PC.Model.SetExact (PC.Realize.sets N a b) Sum.isRight m)
    (fun _ _ hN hd => PC.Realize.pc_realize (by omega) hN hd)

/-- The algorithms behind `pc_transfer_model` exist: for all large `N` some zero-error
bit-query algorithm with at most `T √N + K N^(1/2 - 1/(2L))` queries decides `a` against `b`.
(This rules out the reading of `pc_transfer_model` in which `sInf ∅ = 0`.) -/
theorem pc_transfer_exists {a b L : ℕ} {T : ℝ} (ha : a < L) (hb : L ≤ b) (hT : 0 ≤ T)
    (S : MassSchedule b T) (hz : ∀ l ≤ a, S.p l T = 0) (hm : 1/((b:ℝ)-a) ≤ S.p L T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ m : ℕ,
      PC.Model.SetExact (PC.Realize.sets N a b) Sum.isRight m ∧
      (m : ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ))) := by
  obtain ⟨⟨K, hK, h⟩, _⟩ := pc_transfer_mass ha hb hT S hz hm
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop (2*b+2)] with N hn hN
  obtain ⟨m, hdec, hcost⟩ := hn
  exact ⟨m, PC.Realize.pc_realize (by omega) hN hdec, hcost⟩

end PC.Transfer.Sim
end
