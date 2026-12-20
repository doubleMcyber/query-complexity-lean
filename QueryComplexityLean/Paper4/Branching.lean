import QueryComplexityLean.Paper4.Counting

/-! Relating the marked-first basis to the original permutation modules.
    No choice of a preferred address is needed. -/
noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1600000
variable {n k : ℕ} (j : Fin (n+1))

lemma away (s : Finset (Fin n)) : j ∉ s.map j.succAboveEmb := by
  intro h
  obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
  exact j.succAbove_ne i e

def joinAt (k : ℕ) : X n k ⊕ X n (k+1) → X (n+1) (k+1)
  | .inl x => ⟨insert j (x.val.map j.succAboveEmb),by
      rw [card_insert_of_notMem (away j _),card_map,x.property]⟩
  | .inr x => ⟨x.val.map j.succAboveEmb,by rw [card_map,x.property]⟩

lemma join_marked (x : X n k) : j ∈ (joinAt j k (.inl x)).val := mem_insert_self _ _
lemma join_unmarked (x : X n (k+1)) : j ∉ (joinAt j k (.inr x)).val := away j _

theorem join_bijective : Function.Bijective (joinAt j k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_sum,slice_card,slice_card,slice_card,Nat.choose_succ_succ]⟩
  rintro (x|x) (y|y) h
  · have e := congrArg (fun z => z.val.erase j) h
    simp only [joinAt,erase_insert (away j _)] at e
    exact congrArg Sum.inl (Subtype.ext ((Finset.map_injective _) e))
  · exact (join_unmarked j y (h ▸ join_marked j x)).elim
  · exact (join_unmarked j x (h.symm ▸ join_marked j y)).elim
  · exact congrArg Sum.inr (Subtype.ext ((Finset.map_injective _) (congrArg Subtype.val h)))

def splitAt (k : ℕ) := Equiv.ofBijective (joinAt j k) (join_bijective j)

theorem up_split (k : ℕ) :
    (up (n+1) (k+1)).submatrix (splitAt j (k+1)) (splitAt j k) = fullUp n k := by
  ext x y
  change up (n+1) (k+1) (joinAt j (k+1) x) (joinAt j k y) = _
  rcases x with x|x <;> rcases y with y|y
  · simp only [up,Matrix.of_apply,joinAt,insert_subset_insert_iff (away j _),map_subset_map,
      fullUp,fromBlocks_apply₁₁]
  · have h : y.val ⊆ x.val ↔ x = y := by
      constructor
      · exact fun e => Subtype.ext (eq_of_subset_of_card_le e (by rw [x.property,y.property])).symm
      · rintro rfl; exact Subset.rfl
    simp only [up,Matrix.of_apply,joinAt,subset_insert_iff_of_notMem (away j _),map_subset_map,
      fullUp,fromBlocks_apply₁₂,h,Matrix.one_apply]
  · simp [up,joinAt,insert_subset_iff,fullUp]
  · simp [up,joinAt,map_subset_map,fullUp]

def addressSign (k : ℕ) : Sq (n+1) k :=
  Matrix.diagonal (fun x => if j ∈ x.val then (-1:ℝ) else 1)

theorem oracle_split (k : ℕ) :
    (addressSign j (k+1)).submatrix (splitAt j k) (splitAt j k) = oracle n k := by
  ext x y
  simp only [Matrix.submatrix_apply,addressSign,Matrix.diagonal_apply,Equiv.apply_eq_iff_eq]
  change (if x=y then (if j ∈ (joinAt j k x).val then (-1:ℝ) else 1) else 0) = _
  rcases x with x|x <;> rcases y with y|y <;>
    simp [join_marked,join_unmarked,oracle, Matrix.one_apply]
  split <;> simp

lemma lift_perm (σ : Equiv.Perm (Fin n)) :
    ∃ τ : Equiv.Perm (Fin (n+1)), τ j = j ∧ ∀ i, τ (j.succAbove i) = j.succAbove (σ i) := by
  refine ⟨(finSuccEquiv' j).trans (σ.optionCongr.trans (finSuccEquiv' j).symm),?_,?_⟩
  · simp
  · intro i; simp

lemma restrict_perm (τ : Equiv.Perm (Fin (n+1))) (hj : τ j = j) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, τ (j.succAbove i) = j.succAbove (σ i) := by
  let f (i : Fin n) := (finSuccAboveEquiv j).symm
    ⟨τ (j.succAbove i), fun h => j.succAbove_ne i (τ.injective (h.trans hj.symm))⟩
  have he (i : Fin n) : τ (j.succAbove i) = j.succAbove (f i) :=
    (congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply
      ⟨τ (j.succAbove i), fun h => j.succAbove_ne i (τ.injective (h.trans hj.symm))⟩)).symm
  have hi : Function.Injective f := by
    intro i l h
    apply Fin.succAbove_right_injective (p:=j)
    apply τ.injective
    rw [he,he,h]
  exact ⟨Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hi,rfl⟩),he⟩


theorem join_equivariant (τ : Equiv.Perm (Fin (n+1))) (σ : Equiv.Perm (Fin n))
    (hj : τ j = j) (he : ∀ i, τ (j.succAbove i) = j.succAbove (σ i)) (x : X n k ⊕ X n (k+1)) :
    perm τ (k+1) (joinAt j k x) =
      joinAt j k ((Equiv.sumCongr (perm σ k) (perm σ (k+1))) x) := by
  have h : j.succAboveEmb.trans τ.toEmbedding = σ.toEmbedding.trans j.succAboveEmb := by
    ext i; exact congrArg Fin.val (he i)
  apply Subtype.ext
  cases x <;> simp [joinAt,perm,map_insert,hj,Finset.map_map,h]

/-- fixed on the split coordinates means invariance under precisely all
    permutations fixing j, not just an abstract copy of a subgroup. -/
theorem stabilizer (M : Sq (n+1) (k+1)) :
    (∀ τ : Equiv.Perm (Fin (n+1)), τ j = j →
      ∀ x y, M (perm τ (k+1) x) (perm τ (k+1) y) = M x y) ↔
    fixed (M.submatrix (splitAt j k) (splitAt j k)) := by
  constructor
  · intro h σ
    obtain ⟨τ,hj,he⟩ := lift_perm j σ
    ext x y
    simp only [Matrix.submatrix_apply,splitAt,Equiv.ofBijective_apply,
      ← join_equivariant j τ σ hj he,h τ hj]
  · intro h τ hj x y
    obtain ⟨σ,he⟩ := restrict_perm j τ hj
    obtain ⟨x,rfl⟩ := (join_bijective j (k:=k)).2 x
    obtain ⟨y,rfl⟩ := (join_bijective j (k:=k)).2 y
    rw [join_equivariant j τ σ hj he,join_equivariant j τ σ hj he]
    exact congrArg (fun A => A x y) (h σ)

theorem incidence_gram_split (k : ℕ) :
    ((up (n+1) (k+1))ᵀ * up (n+1) (k+1)).submatrix (splitAt j k) (splitAt j k) =
    (fullUp n k)ᵀ * fullUp n k := by
  rw [← up_split j k]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact ((splitAt j (k+1)).sum_comp
    (fun z => up (n+1) (k+1) z (splitAt j k x)*up (n+1) (k+1) z (splitAt j k y))).symm

end PC
end

noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1900000
variable {n k : ℕ}

def orbitVec (x : X n k → ℝ) (σ : Equiv.Perm (Fin n)) := fun z => x (perm σ k z)

lemma InvK.commutes {A : Sq n k} (h : InvK A) (x : X n k → ℝ) (σ : Equiv.Perm (Fin n)) :
    A *ᵥ orbitVec x σ = orbitVec (A *ᵥ x) σ := by
  funext z
  simp only [orbitVec,Matrix.mulVec,dotProduct]
  conv_rhs => rw [← Equiv.sum_comp (perm σ k)]
  simp only [h σ]

/-- Concrete irreducibility. Every nonzero vector in a level generates
    that level under permutations of the ground set. -/
theorem Frame.orbit_spans (F : Frame n k) (i : Fin (k+1)) {x y : X n k → ℝ}
    (hx : F.p i *ᵥ x = x) (hn : x ≠ 0) (hy : F.p i *ᵥ y = y) :
    y ∈ Submodule.span ℝ (Set.range (orbitVec x)) := by
  classical
  let v := orbitVec x
  let A : Sq n k := ∑ σ, vecMulVec (v σ) (v σ)
  have pv (σ) : F.p i *ᵥ v σ = v σ := by rw [show v σ = orbitVec x σ from rfl,
    (F.inv i).commutes,hx]
  have inv : InvK A := by
    intro τ u w
    have he (σ : Equiv.Perm (Fin n)) (z : X n k) :
        v σ (perm τ k z) = v (σ*τ) z := by
      unfold v orbitVec
      congr 1
      apply Subtype.ext
      change (z.val.map τ.toEmbedding).map σ.toEmbedding = z.val.map (σ*τ).toEmbedding
      rw [Finset.map_map]; rfl
    simp only [A,Matrix.sum_apply,vecMulVec_apply,he]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => v σ u * v σ w)
  have proj : F.p i * A = A := by
    simp only [A,Matrix.mul_sum,Matrix.mul_vecMulVec,pv]
  have proj' : A * F.p i = A := by
    simpa only [Matrix.transpose_mul,inv.sym,(F.inv i).sym] using congrArg Matrix.transpose proj
  obtain ⟨d,hd⟩ := F.expand inv
  have ha : A = d i • F.p i := by
    calc
      _ = A * F.p i := proj'.symm
      _ = _ := by rw [← hd,F.diag_proj]
  have hne : d i ≠ 0 := by
    intro hz
    obtain ⟨z,hz'⟩ := Function.ne_iff.mp hn
    have hv : v 1 z = x z := by
      unfold v orbitVec
      congr 1
      apply Subtype.ext
      ext u
      simp [perm,show (1 : Equiv.Perm (Fin n)).symm = 1 from rfl]
    have hp : 0 < A z z := by
      simp only [A,Matrix.sum_apply,vecMulVec_apply]
      exact sum_pos' (fun σ _ => mul_self_nonneg _) ⟨1,mem_univ _,by
        rw [hv]; exact mul_self_pos.mpr hz'⟩
    simp [ha,hz] at hp
  let S := Submodule.span ℝ (Set.range (orbitVec x))
  have hmem : A *ᵥ y ∈ S := by
    rw [show A = ∑ σ, vecMulVec (v σ) (v σ) from rfl,Matrix.sum_mulVec]
    apply S.sum_mem
    intro σ _
    have he : vecMulVec (v σ) (v σ) *ᵥ y = (v σ ⬝ᵥ y) • v σ := by
      ext z
      simp only [Matrix.mulVec,vecMulVec_apply,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _; ring
    rw [he]
    exact S.smul_mem _ (Submodule.subset_span ⟨σ,rfl⟩)
  rw [ha,Matrix.smul_mulVec,hy] at hmem
  simpa only [inv_smul_smul₀ hne] using S.smul_mem (d i)⁻¹ hmem

/-- The eigenvalues separate the level labels in the lower half. -/
theorem eig_separates (hn : 2*k ≤ n) : Function.Injective
    (fun i : Fin (k+1) => eig n k i.val) := by
  have hs : StrictAnti (fun i : Fin (k+1) => eig n k i.val) := by
    intro i j h
    have h₁ : (i.val:ℝ) < j.val := by exact_mod_cast h
    have h₂ : (j.val:ℝ) ≤ k := by exact_mod_cast (show j.val ≤ k by omega)
    have h₃ : 2*(k:ℝ) ≤ n := by exact_mod_cast hn
    change eig n k j.val < eig n k i.val
    unfold eig
    nlinarith [mul_pos (sub_pos.mpr h₁)
      (show 0 < (n:ℝ)+1-i.val-j.val by linarith)]
  exact hs.injective

/-- Equivalence between the projector and incidence definitions of a level. -/
theorem Spectral.level_iff {F : Frame n k} (hf : Spectral F) (hn : 2*k ≤ n)
    (i : Fin (k+1)) (x : X n k → ℝ) :
    F.p i *ᵥ x = x ↔ ((up n k)ᵀ * up n k) *ᵥ x = eig n k i.val • x := by
  let A := (up n k)ᵀ * up n k
  have e (j : Fin (k+1)) : A * F.p j = eig n k j.val • F.p j := by
    unfold A; rw [hf,F.diag_proj]
  have h (j : Fin (k+1)) : F.p j * A = eig n k j.val • F.p j := by
    have hA : InvK A := inv_up.tr.mul (inv_up (N:=n) (k:=k))
    simpa only [transpose_mul,transpose_smul,(F.inv j).sym,hA.sym] using
      congrArg Matrix.transpose (e j)
  change _ ↔ A *ᵥ x = _
  constructor
  · intro hx
    have z := congrArg (fun y => A *ᵥ y) hx
    rw [mulVec_mulVec,e,Matrix.smul_mulVec,hx] at z
    exact z.symm
  · intro hx
    have other (j) (hj : j ≠ i) : F.p j *ᵥ x = 0 := by
      have z := congrArg (fun y => F.p j *ᵥ y) hx
      rw [mulVec_mulVec,h,Matrix.smul_mulVec,Matrix.mulVec_smul] at z
      have zh := (sub_smul (eig n k j.val) (eig n k i.val) (F.p j *ᵥ x)).trans (sub_eq_zero.mpr z)
      exact (smul_eq_zero.mp zh).resolve_left (sub_ne_zero.mpr ((eig_separates hn).ne hj))
    have z := congrArg (fun M => M *ᵥ x) F.total
    rw [Matrix.sum_mulVec,Matrix.one_mulVec,Finset.sum_eq_single i (fun j _ hj => other j hj)
      (by simp)] at z
    exact z

theorem top_primitive (n k : ℕ) (x : X n (k+1) → ℝ) :
    ((up n (k+1))ᵀ * up n (k+1)) *ᵥ x = eig n (k+1) (k+1) • x ↔
    (up n k)ᵀ *ᵥ x = 0 := by
  rw [boolean_comm,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    show eig n (k+1) (k+1) = (n:ℝ)-2*((k:ℝ)+1) by unfold eig; push_cast; ring,
    add_eq_right]
  constructor
  · intro h
    have e := dotProduct_transpose_mulVec (up n k)ᵀ x ((up n k)ᵀ *ᵥ x)
    rw [transpose_transpose,mulVec_mulVec,h,dotProduct_zero] at e
    exact dotProduct_self_eq_zero.mp e.symm
  · intro h
    rw [← mulVec_mulVec,h,Matrix.mulVec_zero]
end PC
end

noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1800000
variable {n k a b : ℕ}

lemma spectral_next {F : Frame n k} (hf : Spectral F) (hn : 2*(k+1) ≤ n)
    {G : Frame n (k+1)} {W : Mat n (k+1) k}
    (hw : InvK W) (hi : Wᵀ * W = 1)
    (he : ∀ i, G.p i.castSucc = W * F.p i * Wᵀ)
    (hs : ∀ i, ∃ r : ℝ, 0 < r ∧ W * F.p i = r • (up n k * F.p i)) : Spectral G := by
  let B : Bridge n k (k+1) (Nat.le_succ _) := ⟨F,G,W,hw,hi,he⟩
  let d := fun i : Fin (k+1) => eig n k i.val
  let t := fun i => Real.sqrt (d i)
  have hu : up n k = B.v * B.small.diag t := positive_lift F hf W hi hs
  have hl : up n k * (up n k)ᵀ = G.diag (joinLev d 0) := by
    have hsq : t*t = d := by
      funext i
      have h₁ : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
      have h₂ : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hn
      exact Real.mul_self_sqrt (show 0 ≤ ((k:ℝ)+1-i.val)*((n:ℝ)-k-i.val)
        from mul_nonneg (by linarith) (by linarith))
    rw [hu,transpose_mul,(B.small.inv_diag _).sym,← Matrix.mul_assoc,Matrix.mul_assoc B.v,
      Frame.diag_mul,hsq,B.lift_diag]
  have e : (fun i : Fin (k+2) => eig n (k+1) i.val) =
      joinLev d 0 + ((n:ℝ)-2*((k:ℝ)+1)) • 1 := by
    funext i
    simp only [joinLev,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    split
    · next h =>
      have hi' : i.val = k+1 := by omega
      simp only [Pi.zero_apply,hi',eig,Nat.cast_add,Nat.cast_one]
      ring
    · simp only [d,eig,Nat.cast_add,Nat.cast_one]; ring
  unfold Spectral
  rw [e,Frame.add,Frame.smul,Frame.diag_one,boolean_comm,hl]

/-- Repeated, positive-normalized incidence, on actual subset vectors. -/
inductive Lifts (n a i : ℕ) (x : X n a → ℝ) : ∀ b, (X n b → ℝ) → Prop
  | base : Lifts n a i x a x
  | next {k : ℕ} {y : X n k → ℝ} : Lifts n a i x k y →
      Lifts n a i x (k+1) (raiseVec n k i y)

/-- There is a single equivariant isometry between the slices matching
    every level, with no independent sign choices in different degrees. -/
theorem canonical_bridge (hab : a ≤ b) (hn : 2*b ≤ n) :
    ∃ B : Bridge n a b hab, Spectral B.small ∧ Spectral B.big ∧
      ∀ (i : Fin (a+1)) (x : X n a → ℝ) (y : X n b → ℝ),
        B.small.p i *ᵥ x = x → Lifts n a i.val x b y → B.v *ᵥ x = y := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨F,hf⟩ := spectral_exists n a hn
    refine ⟨⟨F,F,1,InvK.one,by simp,fun i => by simp⟩,hf,hf,?_⟩
    intro i x y _ l
    have e : ∀ {k} {z : X n k → ℝ}, Lifts n a i.val x k z → a ≤ k := by
      intro k z h
      induction h with
      | base => exact le_rfl
      | next _ ih => omega
    cases l with
    | base => exact Matrix.one_mulVec _
    | next h => have := e h; omega
  | succ b hb ih =>
    obtain ⟨B,hf,hg,hb'⟩ := ih (by omega)
    obtain ⟨G,W,hw,hi,he,hs⟩ := B.big.extend hn
    let C : Bridge n a (b+1) (by omega) := {
      small := B.small
      big := G
      v := W * B.v
      inv := hw.mul B.inv
      iso := by
        rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᵀ,hi,Matrix.one_mul,B.iso]
      level := by
        intro i
        rw [show Fin.castLE (Nat.succ_le_succ (show a ≤ b+1 by omega)) i =
          (Fin.castLE (Nat.succ_le_succ hb) i).castSucc from rfl,
          he,B.level,transpose_mul]
        simp only [Matrix.mul_assoc] }
    refine ⟨C,hf,spectral_next hg hn hw hi he hs,?_⟩
    intro i x y hx l
    cases l with
    | base => omega
    | @next k z l =>
      have hx' : B.small.p i *ᵥ x = x := hx
      have hz : B.v *ᵥ x = z := hb' i x z hx' l
      let j := emb hb i
      have hy : B.big.p j *ᵥ z = z := by
        rw [← hz,show B.big.p j = B.v * B.small.p i * B.vᵀ from B.level i]
        rw [← mulVec_mulVec,mulVec_mulVec _ B.vᵀ,B.iso,Matrix.one_mulVec,
          ← mulVec_mulVec,hx']
      have hu := positive_lift B.big hg W hi hs
      have hp : 0 < eig n b i.val := by
        have h₁ : (i.val:ℝ) ≤ b := by exact_mod_cast (show i.val ≤ b by omega)
        have h₂ : 2*((b:ℝ)+1) ≤ n := by exact_mod_cast hn
        unfold eig
        exact mul_pos (by linarith) (by linarith)
      have ha := congrArg (fun M => M *ᵥ z) (B.big.diag_proj
        (fun d => Real.sqrt (eig n b d.val)) j)
      rw [← mulVec_mulVec,hy,Matrix.smul_mulVec,hy] at ha
      change (W * B.v) *ᵥ x = _
      rw [← mulVec_mulVec,hz,raiseVec,hu,← mulVec_mulVec,ha,Matrix.mulVec_smul]
      exact (inv_smul_smul₀ (Real.sqrt_pos.mpr hp).ne' (W *ᵥ z)).symm
end PC
end

noncomputable section
open Matrix
namespace PC
set_option maxHeartbeats 1900000
variable {n k i : ℕ}

def OnLevel (n k i : ℕ) (x : X n k → ℝ) : Prop :=
  ((up n k)ᵀ * up n k) *ᵥ x = eig n k i • x

lemma degree_pos (hi : i ≤ k) (hn : 2*k < n) : 0 < eig n k i := by
  have h₁ : (i:ℝ) ≤ k := by exact_mod_cast hi
  have h₂ : 2*(k:ℝ) < n := by exact_mod_cast hn
  unfold eig
  exact mul_pos (by linarith) (by linarith)

lemma lower_raise {x : X n k → ℝ} (he : 0 < eig n k i) (hx : OnLevel n k i x) :
    (up n k)ᵀ *ᵥ raiseVec n k i x = Real.sqrt (eig n k i) • x := by
  rw [raiseVec,Matrix.mulVec_smul,mulVec_mulVec,hx,smul_smul,
    show (Real.sqrt (eig n k i))⁻¹ * eig n k i = Real.sqrt (eig n k i) by
      apply mul_left_cancel₀ (Real.sqrt_pos.mpr he).ne'
      rw [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr he).ne',one_mul,Real.mul_self_sqrt he.le]]

lemma place_action {x : X n k → ℝ} (he : 0 < eig n k i) (hx : OnLevel n k i x)
    (c : Fin 2 → ℝ) :
    ((fullUp n k)ᵀ * fullUp n k) *ᵥ place n k i x c =
    place n k i x (pairGram ((k:ℝ)+1-i) ((n:ℝ)-k-i) *ᵥ c) := by
  let y := raiseVec n k i x
  have hu : up n k *ᵥ x = Real.sqrt (eig n k i) • y := raise_eq he
  have hd : (up n k)ᵀ *ᵥ y = Real.sqrt (eig n k i) • x := lower_raise he hx
  have hy : ((up n (k+1))ᵀ * up n (k+1)) *ᵥ y = eig n (k+1) i • y :=
    (raise_unit he hx).2
  simp only [fullUp,fromBlocks_transpose,fromBlocks_multiply,transpose_zero,transpose_one,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,fromBlocks_mulVec]
  change Sum.elim
      (((up n k)ᵀ*up n k) *ᵥ (c 0 • x) + (up n k)ᵀ *ᵥ (c 1 • y))
      (up n k *ᵥ (c 0 • x) + ((1 : Sq n (k+1)) + (up n (k+1))ᵀ * up n (k+1)) *ᵥ (c 1 • y)) = _
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
    Matrix.add_mulVec,Matrix.one_mulVec,hx,hu,hd,hy]
  funext z
  cases z <;> simp [place,y,pairGram,eig,Matrix.vecHead,Matrix.vecTail] <;> ring

def col (k i : ℕ) (x : X n k → ℝ) (d : Fin 2) :=
  place n k i x (fun l => q ((k:ℝ)+1-i) ((n:ℝ)-k-i) l d)

def original (j : Fin (n+1)) (k : ℕ) (v : X n k ⊕ X n (k+1) → ℝ) :=
  v ∘ (splitAt j k).symm

def branch (j : Fin (n+1)) (k i : ℕ) (x : X n k → ℝ) (d : Fin 2) :=
  original j k (col k i x d)

lemma place_scale (z : ℝ) (x : X n k → ℝ) (c : Fin 2 → ℝ) :
    place n k i x (z • c) = z • place n k i x c := by
  funext l
  cases l <;> simp [place,mul_assoc]

lemma col_eigen (hi : i ≤ k) (hn : 2*(k+1) ≤ n)
    {x : X n k → ℝ} (hx : OnLevel n k i x) (d : Fin 2) :
    ((fullUp n k)ᵀ * fullUp n k) *ᵥ col k i x d =
      eig (n+1) (k+1) (i+d.val) • col k i x d := by
  let r := (k:ℝ)+1-i
  let s := (n:ℝ)-k-i
  have hp := degree_pos hi (show 2*k < n by omega)
  have h₁ : (i:ℝ) ≤ k := by exact_mod_cast hi
  have h₂ : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := by unfold r; linarith
  have hs : 0 < s := by unfold s; linarith
  have h : pairGram r s *ᵥ (fun l => q r s l d) =
      eig (n+1) (k+1) (i+d.val) • (fun l => q r s l d) := by
    funext z
    change (pairGram r s * q r s) z d = eig (n+1) (k+1) (i+d.val) * q r s z d
    rw [angle_levels hr.le hs]
    fin_cases d <;> simp [Matrix.mul_apply,D2,Fin.sum_univ_two,eig,r,s] <;> ring
  unfold col
  rw [place_action hp hx,h,place_scale]

theorem branch_eigen (j : Fin (n+1)) (hi : i ≤ k) (hn : 2*(k+1) ≤ n)
    {x : X n k → ℝ} (hx : OnLevel n k i x) (d : Fin 2) :
    OnLevel (n+1) (k+1) (i+d.val) (branch j k i x d) := by
  have he := col_eigen hi hn hx d
  rw [← incidence_gram_split j k,Matrix.submatrix_mulVec_equiv] at he
  unfold OnLevel branch original
  funext z
  simpa only [Function.comp_apply,Pi.smul_apply,Equiv.apply_symm_apply] using
    congrFun he ((splitAt j k).symm z)

theorem branch_inner (j : Fin (n+1)) (hi : i ≤ k) (hn : 2*(k+1) ≤ n)
    {x : X n k → ℝ} (hx : OnLevel n k i x) (d e : Fin 2) :
    branch j k i x d ⬝ᵥ branch j k i x e = if d=e then x ⬝ᵥ x else 0 := by
  let r := (k:ℝ)+1-i
  let s := (n:ℝ)-k-i
  have h₁ : (i:ℝ) ≤ k := by exact_mod_cast hi
  have h₂ : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := by unfold r; linarith
  have hs : 0 < s := by unfold s; linarith
  have he := (raise_unit (degree_pos hi (show 2*k < n by omega)) hx).1
  have h := congrArg (fun A => A d e) (angle_reflection hr.le hs).1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply,Matrix.one_apply] at h
  rw [branch,branch,original,original,comp_equiv_dotProduct_comp_equiv,Matrix.dotProduct_block]
  change (q r s 0 d • x) ⬝ᵥ (q r s 0 e • x) +
    (q r s 1 d • raiseVec n k i x) ⬝ᵥ (q r s 1 e • raiseVec n k i x) = _
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,he]
  rw [← mul_assoc,← mul_assoc,← add_mul,mul_comm (q r s 0 e),mul_comm (q r s 1 e),h]
  split <;> simp
end PC
end

noncomputable section
open Matrix
namespace PC
set_option maxHeartbeats 1600000
variable {n k a b i : ℕ}

lemma normalized_step {x : X n k → ℝ} {y : X n (k+1) → ℝ}
    (hx : OnLevel n k i x) (h₁ : x ⬝ᵥ x = 1) (h₂ : y ⬝ᵥ y = 1)
    {z : ℝ} (hz : 0 < z) (h : up n k *ᵥ x = z • y) : raiseVec n k i x = y := by
  have e := dotProduct_transpose_mulVec (up n k) x (up n k *ᵥ x)
  rw [mulVec_mulVec,hx,dotProduct_smul,h,smul_dotProduct,dotProduct_smul,h₁,h₂] at e
  simp only [smul_eq_mul,mul_one] at e
  rw [raiseVec,h,show eig n k i = z*z from e,Real.sqrt_mul_self hz.le,
    inv_smul_smul₀ hz.ne']

lemma up_original (j : Fin (n+1)) (v : X n k ⊕ X n (k+1) → ℝ) :
    up (n+1) (k+1) *ᵥ original j k v = original j (k+1) (fullUp n k *ᵥ v) := by
  unfold original
  rw [← up_split j k,Matrix.submatrix_mulVec_equiv]
  funext z
  simp

lemma original_smul (j : Fin (n+1)) (v : X n k ⊕ X n (k+1) → ℝ) (r : ℝ) :
    original j k (r • v) = r • original j k v := rfl

theorem branch_raise (j : Fin (n+1)) (hi : i ≤ k) (hn : 2*(k+2) ≤ n)
    {x : X n k → ℝ} (hx : OnLevel n k i x) (hu : x ⬝ᵥ x = 1) (d : Fin 2) :
    raiseVec (n+1) (k+1) (i+d.val) (branch j k i x d) =
      branch j (k+1) i (raiseVec n k i x) d := by
  have h := degree_pos hi (show 2*k < n by omega)
  obtain ⟨hy,he⟩ := raise_unit h hx
  obtain ⟨z,hz,hz'⟩ := positive_transport hi (by omega : 2*(k+1)+2 ≤ n+1) x d
  have hk : 2*(k+1) ≤ n := by omega
  refine normalized_step (branch_eigen j hi hk hx d) ?_ ?_ hz ?_
  · rw [branch_inner j hi hk hx,ite_eq_left rfl,hu]
  · rw [branch_inner j (Nat.le.step hi) hn he,ite_eq_left rfl,hy,hu]
  · unfold branch col
    rw [up_original,hz',original_smul]

/-- Simultaneous transport of both columns. The same x and y are used for
    u and w. Their relative signs are fixed at all degrees. -/
theorem branch_lifts (j : Fin (n+1)) (hi : i ≤ a) (hab : a ≤ b)
    (hn : 2*(b+1) ≤ n) {x : X n a → ℝ} (hx : OnLevel n a i x) (hu : x ⬝ᵥ x = 1) :
    ∃ y : X n b → ℝ, OnLevel n b i y ∧ y ⬝ᵥ y = 1 ∧ Lifts n a i x b y ∧
      ∀ d : Fin 2, Lifts (n+1) (a+1) (i+d.val) (branch j a i x d)
        (b+1) (branch j b i y d) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨x,hx,hu,.base,fun _ => .base⟩
  | succ b hb ih =>
    obtain ⟨y,hy,hy',hl,h⟩ := ih (by omega)
    obtain ⟨hz,hz'⟩ := raise_unit (degree_pos (hi.trans hb) (by omega : 2*b < n)) hy
    refine ⟨raiseVec n b i y,hz',hz.trans hy',hl.next,fun d => ?_⟩
    rw [← branch_raise j (hi.trans hb) hn hy hy' d]
    exact (h d).next

/-- One commutant bridge takes each actual, unit multiplicity vector in
    the smaller slice to the corresponding unit vector in the larger. -/
theorem pc_angle_sign (j : Fin (n+1)) (hab : a ≤ b) (hn : 2*(b+1)+2 ≤ n+1) :
    ∃ B : Bridge (n+1) (a+1) (b+1) (Nat.succ_le_succ hab),
      Spectral B.small ∧ Spectral B.big ∧
      ∀ i ≤ a, ∀ x : X n a → ℝ, OnLevel n a i x → x ⬝ᵥ x = 1 →
        ∃ y : X n b → ℝ, OnLevel n b i y ∧ y ⬝ᵥ y = 1 ∧ Lifts n a i x b y ∧
          ∀ d : Fin 2, B.v *ᵥ branch j a i x d = branch j b i y d := by
  obtain ⟨B,hf,hg,h⟩ := canonical_bridge (Nat.succ_le_succ hab) (by omega : 2*(b+1) ≤ n+1)
  refine ⟨B,hf,hg,?_⟩
  intro i hi x hx hu
  obtain ⟨y,hy,hy',hl,ht⟩ := branch_lifts j hi hab (by omega) hx hu
  refine ⟨y,hy,hy',hl,fun d => ?_⟩
  let l : Fin (a+2) := ⟨i+d.val,by omega⟩
  exact h l _ _ ((hf.level_iff (by omega) l _).mpr (branch_eigen j hi (by omega) hx d)) (ht d)
end PC
end

noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1600000
variable {n a b : ℕ}

def sole (j : Fin (n+1)) : ∀ a : ℕ, (X n a → ℝ) → X (n+1) a → ℝ
  | 0, x => fun _ => x ⟨∅,rfl⟩
  | k+1, x => original j k (Sum.elim 0 x)

lemma empty_sum {n : ℕ} (x : X n 0 → ℝ) : ∑ z, x z = x ⟨∅,rfl⟩ := by
  rw [sum_eq_single (⟨∅,rfl⟩ : X n 0)]
  · intro z _ hz
    exact (hz (Subtype.ext (card_eq_zero.mp z.property))).elim
  · simp

lemma up_empty (x : X n 0 → ℝ) (z : X n 1) : (up n 0 *ᵥ x) z = x ⟨∅,rfl⟩ := by
  simp only [Matrix.mulVec,dotProduct,empty_sum,up,Matrix.of_apply,empty_subset,
    ↓reduceIte,one_mul]

theorem sole_inner (j : Fin (n+1)) (x : X n a → ℝ) :
    sole j a x ⬝ᵥ sole j a x = x ⬝ᵥ x := by
  cases a with
  | zero => simp only [dotProduct,empty_sum,sole]
  | succ k =>
    rw [sole,original,comp_equiv_dotProduct_comp_equiv,Matrix.dotProduct_block]
    change (0 : X n k → ℝ) ⬝ᵥ 0 + x ⬝ᵥ x = _
    simp

lemma sole_step (j : Fin (n+1)) (x : X n a → ℝ) :
    up (n+1) a *ᵥ sole j a x = original j a (Sum.elim x (up n a *ᵥ x)) := by
  cases a with
  | zero =>
    funext z
    rw [up_empty]
    unfold original
    rw [Function.comp_apply]
    cases (splitAt j 0).symm z with
    | inl v => have hv : v = ⟨∅,rfl⟩ := Subtype.ext (card_eq_zero.mp v.property)
               rw [hv]; rfl
    | inr v => exact (up_empty x v).symm
  | succ k =>
    rw [sole,up_original,fullUp,fromBlocks_mulVec]
    change original j (k+1) (Sum.elim
      (up n k *ᵥ 0 + (1 : Sq n (k+1)) *ᵥ x)
      ((0 : Mat n (k+2) k) *ᵥ 0 + up n (k+1) *ᵥ x)) = _
    simp

theorem sole_level (j : Fin (n+1)) {x : X n a → ℝ} (hx : OnLevel n a a x) :
    OnLevel (n+1) a a (sole j a x) := by
  cases a with
  | zero =>
    obtain ⟨F,hf⟩ := spectral_exists (n+1) 0 (by omega)
    apply (hf.level_iff (by omega) 0 _).mp
    have h : F.p 0 = 1 := by simpa using F.total
    rw [h,Matrix.one_mulVec]
  | succ k =>
    have hp := (top_primitive n k x).mp hx
    apply (top_primitive (n+1) k (sole j (k+1) x)).mpr
    cases k with
    | zero =>
      funext z
      have hz : z.val = ∅ := card_eq_zero.mp z.property
      have hv := congrFun hp (⟨∅,rfl⟩ : X n 0)
      simp [Matrix.mulVec,dotProduct,up] at hv
      simp only [Matrix.mulVec,dotProduct,transpose_apply,up,Matrix.of_apply,hz,empty_subset,
        ↓reduceIte,one_mul,Pi.zero_apply]
      rw [← Equiv.sum_comp (splitAt j 0),Fintype.sum_sum_type]
      simp [sole,original,hv]
    | succ k =>
      have ht : (fullUp n k)ᵀ *ᵥ (Sum.elim (0 : X n (k+1) → ℝ) x) = 0 := by
        rw [fullUp,fromBlocks_transpose,fromBlocks_mulVec]
        change Sum.elim
          ((up n k)ᵀ *ᵥ 0 + (0 : Mat n (k+2) k)ᵀ *ᵥ x)
          ((1 : Sq n (k+1))ᵀ *ᵥ 0 + (up n (k+1))ᵀ *ᵥ x) = _
        funext z
        cases z <;> simp [hp]
      rw [← up_split j k] at ht
      change ((up (n+1) (k+1))ᵀ).submatrix (splitAt j k) (splitAt j (k+1)) *ᵥ
        (Sum.elim (0 : X n (k+1) → ℝ) x) = 0 at ht
      rw [Matrix.submatrix_mulVec_equiv] at ht
      funext z
      simpa only [sole,original,Function.comp_apply,Pi.zero_apply,Equiv.apply_symm_apply] using
        congrFun ht ((splitAt j k).symm z)

theorem sole_raise (j : Fin (n+1)) (hn : 2*(a+1) ≤ n)
    {x : X n a → ℝ} (hx : OnLevel n a a x) (hu : x ⬝ᵥ x = 1) :
    raiseVec (n+1) a a (sole j a x) = branch j a a x 0 := by
  obtain ⟨h,hp⟩ := boundary_transport (by omega : 2*a < n) x
  refine normalized_step (sole_level j hx) ((sole_inner j x).trans hu) ?_ hp ?_
  · rw [branch_inner j le_rfl hn hx,ite_eq_left rfl,hu]
  · rw [sole_step,h,original_smul]
    unfold branch col
    rw [show (a:ℝ)+1-a=1 by ring]

theorem pc_angle_top (j : Fin (n+1)) (hab : a ≤ b) (hn : 2*(b+1)+2 ≤ n+1) :
    ∃ B : Bridge (n+1) a (b+1) (by omega), Spectral B.small ∧ Spectral B.big ∧
      ∀ x : X n a → ℝ, OnLevel n a a x → x ⬝ᵥ x = 1 →
      ∃ y : X n b → ℝ, OnLevel n b a y ∧ y ⬝ᵥ y = 1 ∧ Lifts n a a x b y ∧
        B.v *ᵥ sole j a x = branch j b a y 0 := by
  obtain ⟨B,hf,hg,h⟩ := canonical_bridge (show a ≤ b+1 by omega) (by omega : 2*(b+1) ≤ n+1)
  refine ⟨B,hf,hg,?_⟩
  intro x hx hu
  obtain ⟨y,hy,hy',hl,ht⟩ := branch_lifts j le_rfl hab (by omega) hx hu
  refine ⟨y,hy,hy',hl,h (Fin.last a) _ _ ((hf.level_iff (by omega) _ _).mpr (sole_level j hx)) ?_⟩
  have h₁ : Lifts (n+1) a a (sole j a x) (a+1) (branch j a a x 0) := by
    rw [← sole_raise j (by omega) hx hu]
    exact .next .base
  have h₂ : Lifts (n+1) (a+1) a (branch j a a x 0) (b+1) (branch j b a y 0) := ht 0
  have comp : ∀ {k} {z : X (n+1) k → ℝ}, Lifts (n+1) (a+1) a (branch j a a x 0) k z →
      Lifts (n+1) a a (sole j a x) k z := by
    intro k z hz
    induction hz with
    | base => exact h₁
    | next _ ih => exact ih.next
  exact comp h₂
end PC
end

noncomputable section
open Matrix Finset
namespace PC
set_option maxHeartbeats 1400000
variable {n i : ℕ}

/-- Two-row shape (n-i,i). The i columns of height two have disjoint
    letters. A tabloid is determined by its second row. Its coefficient
    in the column antisymmetrizer is the following product of differences. -/
abbrev Columns (n i : ℕ) := Fin i × Bool ↪ Fin n

def alt (C : Columns n i) (s : X n i) (l : Fin i) : ℝ :=
  (if C (l,true) ∈ s.val then 1 else 0) - (if C (l,false) ∈ s.val then 1 else 0)
def polytabloid (C : Columns n i) (s : X n i) := ∏ l, alt C s l

lemma poly_nonzero (C : Columns n i) : polytabloid C ≠ 0 := by
  let f : Fin i ↪ Fin n := ⟨fun l => C (l,true), fun _ _ h => congrArg Prod.fst (C.injective h)⟩
  let s : X n i := ⟨univ.map f, by simp⟩
  have h (l : Fin i) : alt C s l = 1 := by
    have hl : C (l,true) ∈ s.val := mem_map.mpr ⟨l,mem_univ _,rfl⟩
    have hl' : C (l,false) ∉ s.val := by
      intro h
      obtain ⟨m,_,e⟩ := mem_map.mp h
      have e' : (m,true) = (l,false) := C.injective e
      simp at e'
    simp [alt,hl,hl']
  intro hz
  have e := congrFun hz s
  simp [polytabloid,h] at e

lemma column_swap (C : Columns n i) (d : Fin i) (z : X n i) :
    polytabloid C (perm (Equiv.swap (C (d,true)) (C (d,false))) i z) =
      -polytabloid C z := by
  let τ := Equiv.swap (C (d,true)) (C (d,false))
  let w := perm τ i z
  have mem (u : Fin n) : u ∈ w.val ↔ τ u ∈ z.val := by
    change u ∈ z.val.map τ.toEmbedding ↔ _
    simp [τ]
  have a : alt C w d = -alt C z d := by
    simp only [alt,mem,τ,Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring
  have b (l : Fin i) (h : l ∈ univ.erase d) : alt C w l = alt C z l := by
    have hd := (mem_erase.mp h).1
    have e (s : Bool) : τ (C (l,s)) = C (l,s) := by
      apply Equiv.swap_apply_of_ne_of_ne <;>
        exact fun h' => hd (congrArg Prod.fst (C.injective h'))
    simp only [alt,mem,e]
  change (∏ l, alt C w l) = -(∏ l, alt C z l)
  rw [← mul_prod_erase univ (alt C w) (mem_univ d),
      ← mul_prod_erase univ (alt C z) (mem_univ d),a,neg_mul,Finset.prod_congr rfl b]

lemma missed (C : Columns n (i+1)) (s : X n i) :
    ∃ d, ∀ t, C (d,t) ∉ s.val := by
  by_contra! h
  choose g hg using h
  let f : Fin (i+1) → s.val := fun d => ⟨C (d,g d),hg d⟩
  have hf : Function.Injective f := by
    intro d e he
    exact congrArg Prod.fst (C.injective (congrArg Subtype.val he))
  have hc := Fintype.card_le_of_injective f hf
  simp [s.property] at hc

lemma poly_primitive (C : Columns n (i+1)) :
    (up n i)ᵀ *ᵥ polytabloid C = 0 := by
  classical
  funext s
  obtain ⟨d,h⟩ := missed C s
  let τ := Equiv.swap (C (d,true)) (C (d,false))
  have hs : perm τ i s = s := by
    apply Subtype.ext
    ext u
    change u ∈ s.val.map τ.toEmbedding ↔ u ∈ s.val
    have e (x : Fin n) (h' : x ∈ s.val) : τ x = x :=
      Equiv.swap_apply_of_ne_of_ne (fun he => h true (he ▸ h')) (fun he => h false (he ▸ h'))
    rw [mem_map]
    exact ⟨fun ⟨x,hx,he⟩ => (show x=u from (e x hx).symm.trans he) ▸ hx,
      fun hu => ⟨u,hu,e u hu⟩⟩
  let f := fun z => up n i z s * polytabloid C z
  have he (z) : f (perm τ (i+1) z) = -f z := by
    have h' := inv_up (N:=n) (k:=i) τ z s
    rw [hs] at h'
    unfold f
    rw [h',show polytabloid C (perm τ (i+1) z) = -polytabloid C z from column_swap C d z,mul_neg]
  have e := Equiv.sum_comp (perm τ (i+1)) f
  simp only [he,sum_neg_distrib] at e
  change ∑ z, f z = 0
  linarith

/-- The span of the permuted two-row polytabloid (the real Specht
    module) is exactly the primitive space used for the type i. -/
theorem specht_primitive (hn : 2*i ≤ n) :
    Nonempty (Columns n i) ∧ ∀ C : Columns n i, ∀ x : X n i → ℝ,
      x ∈ Submodule.span ℝ (Set.range (orbitVec (polytabloid C))) ↔ OnLevel n i i x := by
  refine ⟨Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hn),?_⟩
  intro C x
  obtain ⟨F,hf⟩ := spectral_exists n i hn
  have ep : OnLevel n i i (polytabloid C) := by
    cases i with
    | zero =>
      have h : F.p 0 = 1 := by simpa using F.total
      apply (hf.level_iff hn 0 _).mp
      rw [h,Matrix.one_mulVec]
    | succ k => exact (top_primitive n k _).mpr (poly_primitive C)
  have he (y) : F.p (Fin.last i) *ᵥ y = y ↔ OnLevel n i i y := hf.level_iff hn (Fin.last i) y
  have hp := (he _).mpr ep
  rw [← he]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨σ,rfl⟩ := hy
      rw [(F.inv (Fin.last i)).commutes,hp]
    | zero => rw [Matrix.mulVec_zero]
    | add y z _ _ hy hz => rw [Matrix.mulVec_add,hy,hz]
    | smul r y _ hy => rw [Matrix.mulVec_smul,hy]
  · exact fun hx => F.orbit_spans _ hp (poly_nonzero C) hx
end PC
end

noncomputable section
open Matrix
namespace PC
variable {n i k : ℕ}

/-- Identification of every lifted constituent with the corresponding
    real two-row Specht representation. -/
theorem specht_copy (hi : i ≤ k) (hn : 2*k ≤ n) (C : Columns n i) :
    ∃ V : Mat n k i, InvK V ∧ Vᵀ * V = 1 ∧
      ∀ y : X n k → ℝ, OnLevel n k i y ↔
        ∃ x ∈ Submodule.span ℝ (Set.range (orbitVec (polytabloid C))), V *ᵥ x = y := by
  obtain ⟨B,hf,hg,_⟩ := canonical_bridge hi hn
  let j := Fin.last i
  let l := emb hi j
  have hv : B.big.p l = B.v * B.small.p j * B.vᵀ := B.level j
  have hs (x) : x ∈ Submodule.span ℝ (Set.range (orbitVec (polytabloid C))) ↔
      B.small.p j *ᵥ x = x :=
    ((specht_primitive (by omega : 2*i ≤ n)).2 C x).trans (hf.level_iff (by omega) j x).symm
  refine ⟨B.v,B.inv,B.iso,fun y => ?_⟩
  have ht : B.big.p l *ᵥ y = y ↔ OnLevel n k i y := hg.level_iff hn l y
  rw [← ht,hv,← mulVec_mulVec,← mulVec_mulVec]
  constructor
  · intro h
    exact ⟨B.small.p j *ᵥ B.vᵀ *ᵥ y,(hs _).mpr (by rw [mulVec_mulVec,B.small.proj_sq]),h⟩
  · rintro ⟨x,hx,rfl⟩
    rw [mulVec_mulVec _ B.vᵀ,B.iso,Matrix.one_mulVec,(hs x).mp hx]
end PC
end

#print axioms PC.join_bijective
#print axioms PC.up_split
#print axioms PC.oracle_split
#print axioms PC.join_equivariant
#print axioms PC.stabilizer
#print axioms PC.incidence_gram_split
#print axioms PC.Frame.orbit_spans
#print axioms PC.eig_separates
#print axioms PC.Spectral.level_iff
#print axioms PC.top_primitive
#print axioms PC.spectral_next
#print axioms PC.canonical_bridge
#print axioms PC.place_action
#print axioms PC.col_eigen
#print axioms PC.branch_eigen
#print axioms PC.branch_inner
#print axioms PC.normalized_step
#print axioms PC.branch_raise
#print axioms PC.branch_lifts
#print axioms PC.pc_angle_sign
#print axioms PC.sole_inner
#print axioms PC.sole_level
#print axioms PC.sole_raise
#print axioms PC.pc_angle_top
#print axioms PC.poly_nonzero
#print axioms PC.poly_primitive
#print axioms PC.specht_primitive
#print axioms PC.specht_copy
