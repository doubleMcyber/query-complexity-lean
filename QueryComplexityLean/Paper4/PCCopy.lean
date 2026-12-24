import QueryComplexityLean.Paper4.PCTwirl

/-!
# Paper 4, explicit copies of the two-level program

For every type `i < b` this file constructs a `Copy`: unit vectors at the levels `i` and
`i+1` of both slices, matched by the canonical bridge, on which the address sign acts by the
rotations of the finite program. The vectors are the branching vectors of `Branching.lean`
(`branch`, `sole`), and the action of the address sign is computed from the reflection
identity `angle_reflection`.
-/

noncomputable section
open Matrix Finset
namespace PC.Realize
set_option maxHeartbeats 1600000

open PC.Transfer (Bit)

variable {n k i : ℕ}

lemma original_mulVec (j : Fin (n+1)) (v : X n k ⊕ X n (k+1) → ℝ) :
    addressSign j (k+1) *ᵥ original j k v = original j k (oracle n k *ᵥ v) := by
  unfold original
  rw [← oracle_split j k, Matrix.submatrix_mulVec_equiv]
  funext z
  simp

lemma original_sum (j : Fin (n+1)) (c : Fin 2 → ℝ) (v : Fin 2 → X n k ⊕ X n (k+1) → ℝ) :
    original j k (∑ e, c e • v e) = ∑ e, c e • original j k (v e) := by
  funext z
  simp [original, Finset.sum_apply]

lemma flip_vec (c : Fin 2 → ℝ) : flipJ *ᵥ c = ![-c 0, c 1] := by
  funext l
  fin_cases l <;> simp [flipJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma oracle_place (x : X n k → ℝ) (c : Fin 2 → ℝ) :
    oracle n k *ᵥ place n k i x c = place n k i x (flipJ *ᵥ c) := by
  rw [flip_vec]
  funext z
  rcases z with z | z <;> simp [oracle, place, fromBlocks_mulVec, Matrix.neg_mulVec]

lemma place_comb (x : X n k → ℝ) (c : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    place n k i x (fun l => ∑ e, c l e * w e) = ∑ e, w e • place n k i x (fun l => c l e) := by
  funext z
  rcases z with z | z <;> simp [place, Fin.sum_univ_two] <;> ring

lemma flip_q {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    flipJ * q r s = q r s * reflect (r/(r+s)) := by
  obtain ⟨h1, h2⟩ := angle_reflection hr hs
  have h3 : q r s * (q r s)ᵀ = 1 := by
    first | exact mul_eq_one_comm.mp h1 | exact (Matrix.mul_eq_one_comm_of_card_eq rfl).mp h1
  calc flipJ * q r s = (q r s * (q r s)ᵀ) * (flipJ * q r s) := by rw [h3, Matrix.one_mul]
    _ = q r s * ((q r s)ᵀ * flipJ * q r s) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2]

lemma reflect_eq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (e d : Fin 2) :
    reflect u e d =
      (if e = 0 then 1 else -1) * PC.Finish.rot (2 * Real.arcsin (√u)) e d := by
  have hw1 : √u ≤ 1 := by
    rw [show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt h1
  have hw0 : 0 ≤ √u := Real.sqrt_nonneg u
  have hs : Real.sin (Real.arcsin √u) = √u := Real.sin_arcsin (by linarith) hw1
  have hc : Real.cos (Real.arcsin √u) = √(1-u) := by rw [Real.cos_arcsin, Real.sq_sqrt h0]
  have hc2 : Real.cos (2 * Real.arcsin √u) = 1 - 2*u := by
    rw [Real.cos_two_mul, hc, Real.sq_sqrt (by linarith)]; ring
  have hs2 : Real.sin (2 * Real.arcsin √u) = 2 * √(u*(1-u)) := by
    rw [Real.sin_two_mul, hs, hc, Real.sqrt_mul h0]; ring
  fin_cases e <;> fin_cases d <;> simp [reflect, PC.Finish.rot, hc2, hs2] <;> ring

lemma col_sign {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hrs : r = (k:ℝ)+1-i)
    (hss : s = (n:ℝ)-k-i) (x : X n k → ℝ) (d : Fin 2) :
    oracle n k *ᵥ col k i x d = ∑ e, reflect (r/(r+s)) e d • col k i x e := by
  subst hrs hss
  unfold col
  rw [oracle_place]
  have e1 : flipJ *ᵥ (fun l => q ((k:ℝ)+1-i) ((n:ℝ)-k-i) l d) =
      fun l => ∑ e, q ((k:ℝ)+1-i) ((n:ℝ)-k-i) l e *
        reflect (((k:ℝ)+1-i)/(((k:ℝ)+1-i)+((n:ℝ)-k-i))) e d := by
    funext l
    have := congrFun (congrFun (flip_q hr hs) l) d
    rw [Matrix.mul_apply] at this
    exact this
  rw [e1]
  exact place_comb x (fun l e => q ((k:ℝ)+1-i) ((n:ℝ)-k-i) l e)
    (fun e => reflect (((k:ℝ)+1-i)/(((k:ℝ)+1-i)+((n:ℝ)-k-i))) e d)

/-- The address sign on a branching vector, in terms of the rotation of the finite program. -/
theorem branch_sign (j : Fin (n+1)) (hi : i ≤ k) (hn : 2*(k+1) ≤ n) (x : X n k → ℝ)
    (d : Fin 2) :
    addressSign j (k+1) *ᵥ branch j k i x d =
      ∑ e : Fin 2, ((if e = 0 then 1 else -1) *
        PC.Finish.rot (PC.Finish.beta (n+1) (k+1) i) e d) • branch j k i x e := by
  have h₁ : (i:ℝ) ≤ k := by exact_mod_cast hi
  have h₂ : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ (k:ℝ)+1-i := by linarith
  have hs : 0 < (n:ℝ)-k-i := by linarith
  have hu0 : 0 ≤ ((k:ℝ)+1-i)/(((k:ℝ)+1-i)+((n:ℝ)-k-i)) := div_nonneg hr (by linarith)
  have hu1 : ((k:ℝ)+1-i)/(((k:ℝ)+1-i)+((n:ℝ)-k-i)) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hb : PC.Finish.beta (n+1) (k+1) i =
      2 * Real.arcsin (√(((k:ℝ)+1-i)/(((k:ℝ)+1-i)+((n:ℝ)-k-i)))) := by
    have e : (((k+1:ℕ):ℝ) - i)/(((n+1:ℕ):ℝ) - 2*i) =
        ((k:ℝ)+1-i)/(((k:ℝ)+1-i)+((n:ℝ)-k-i)) := by
      push_cast
      congr 1
      ring
    rw [PC.Finish.beta, e]
  unfold branch
  rw [original_mulVec, col_sign hr hs rfl rfl, original_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [reflect_eq hu0 hu1, hb]

/-- The address sign fixes the vectors supported away from the address. -/
lemma sole_sign (j : Fin (n+1)) (a : ℕ) (x : X n a → ℝ) :
    sgnK j a *ᵥ sole j a x = sole j a x := by
  cases a with
  | zero =>
    funext z
    have hz : z.val = ∅ := card_eq_zero.mp z.property
    simp [sgnK, mulVec_diagonal, hz, sole]
  | succ k =>
    change addressSign j (k+1) *ᵥ original j k (Sum.elim 0 x) = original j k (Sum.elim 0 x)
    rw [original_mulVec]
    congr 1
    funext z
    rcases z with z | z <;> simp [oracle, fromBlocks_mulVec]

/-- Branching vectors are eigenvectors of the frame projections. -/
lemma branch_frame (j : Fin (n+1)) {F : Frame (n+1) (k+1)} (hf : Spectral F) (hi : i ≤ k)
    (hn : 2*(k+1) ≤ n) {x : X n k → ℝ} (hx : OnLevel n k i x) (e : Bit) (l : Fin (k+2)) :
    F.p l *ᵥ branch j k i x e = if i + e.val = l.val then branch j k i x e else 0 := by
  let m : Fin (k+2) := ⟨i + e.val, by have := e.isLt; omega⟩
  have hm : F.p m *ᵥ branch j k i x e = branch j k i x e :=
    (hf.level_iff (by omega) m _).mpr (branch_eigen j hi hn hx e)
  rw [frame_pick F hm l]
  by_cases h : i + e.val = l.val
  · rw [if_pos (Fin.ext h), if_pos h]
  · rw [if_neg (fun h' => h (congrArg Fin.val h')), if_neg h]

lemma branch_unit (j : Fin (n+1)) (hi : i ≤ k) (hn : 2*(k+1) ≤ n) {x : X n k → ℝ}
    (hx : OnLevel n k i x) (hu : x ⬝ᵥ x = 1) (e : Bit) :
    branch j k i x e ⬝ᵥ branch j k i x e = 1 := by
  rw [branch_inner j hi hn hx, if_pos rfl, hu]

lemma sole_frame (j : Fin (n+1)) {a : ℕ} {F : Frame (n+1) a} (hf : Spectral F)
    (hn : 2*a ≤ n) {x : X n a → ℝ} (hx : OnLevel n a a x) (l : Fin (a+1)) :
    F.p l *ᵥ sole j a x = if a = l.val then sole j a x else 0 := by
  have hm : F.p (Fin.last a) *ᵥ sole j a x = sole j a x :=
    (hf.level_iff (by omega) (Fin.last a) _).mpr (sole_level j hx)
  rw [frame_pick F hm l]
  by_cases h : a = l.val
  · rw [if_pos (Fin.ext h), if_pos h]
  · rw [if_neg (fun h' => h (congrArg Fin.val h')), if_neg h]

/-- Every type `i < b` has a copy. -/
theorem copy_exists {N a b : ℕ} {h : a ≤ b} (B : Bridge N a b h) (hf : Spectral B.small)
    (hg : Spectral B.big)
    (hl : ∀ (l : Fin (a+1)) (x : X N a → ℝ) (y : X N b → ℝ),
      B.small.p l *ᵥ x = x → Lifts N a l.val x b y → B.v *ᵥ x = y)
    (hab : a < b) (hN : 2*b+2 ≤ N) (j0 : Fin N) (i : ℕ) (hi : i < b) :
    Nonempty (Copy B j0 i) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  have hn : 2*(b'+1) ≤ n := by omega
  -- the large slice, shared by the three cases
  have big : ∀ y : X n b' → ℝ, OnLevel n b' i y → y ⬝ᵥ y = 1 →
      (∀ (l : Fin (b'+2)) (e : Bit), B.big.p l *ᵥ branch j0 b' i y e =
        if i + e.val = l.val then branch j0 b' i y e else 0) ∧
      (∀ e : Bit, branch j0 b' i y e ⬝ᵥ branch j0 b' i y e = 1) ∧
      (∀ d : Bit, sgnK j0 (b'+1) *ᵥ branch j0 b' i y d =
        ∑ e : Bit, ((if e = 0 then 1 else -1) *
          PC.Finish.rot (PC.Finish.beta (n+1) (b'+1) i) e d) • branch j0 b' i y e) :=
    fun y hy hu => ⟨fun l e => branch_frame j0 hg (by omega) hn hy e l,
      branch_unit j0 (by omega) hn hy hu, fun d => branch_sign j0 (by omega) hn y d⟩
  rcases lt_trichotomy i a with hia | rfl | hia
  · -- both slices carry the two levels
    obtain ⟨a', rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
    obtain ⟨x, hx, hu⟩ := unit_level (n := n) (k := a') (i := i) (by omega) (by omega)
    obtain ⟨y, hy, hy', -, ht⟩ :=
      branch_lifts j0 (show i ≤ a' by omega) (show a' ≤ b' by omega) hn hx hu
    obtain ⟨hpb, hnb, hsb⟩ := big y hy hy'
    refine ⟨{
      ta := branch j0 a' i x, tb := branch j0 b' i y, lt := hi,
      pa := fun l e => branch_frame j0 hf (by omega) (by omega) hx e l,
      pb := hpb, na := fun e _ => branch_unit j0 (by omega) (by omega) hx hu e, nb := hnb,
      va := fun e he => ?_, sa := fun d => ?_, sb := hsb }⟩
    · let l : Fin (a'+2) := ⟨i + e.val, by omega⟩
      exact hl l _ _ ((hf.level_iff (by omega) l _).mpr
        (branch_eigen j0 (by omega) (by omega) hx e)) (ht e)
    · rw [rotA, if_pos hia]
      exact branch_sign j0 (by omega) (by omega) x d
  · -- type `a`: the small slice carries only its top level
    obtain ⟨x, hx, hu⟩ := unit_level (n := n) (k := i) (i := i) (by omega) le_rfl
    obtain ⟨y, hy, hy', -, ht⟩ := branch_lifts j0 le_rfl (show i ≤ b' by omega) hn hx hu
    obtain ⟨hpb, hnb, hsb⟩ := big y hy hy'
    have hva : B.v *ᵥ sole j0 i x = branch j0 b' i y 0 := by
      refine hl (Fin.last i) _ _ ((hf.level_iff (by omega) _ _).mpr (sole_level j0 hx)) ?_
      have h₁ : Lifts (n+1) i i (sole j0 i x) (i+1) (branch j0 i i x 0) := by
        rw [← sole_raise j0 (by omega) hx hu]
        exact .next .base
      have comp : ∀ {k} {z : X (n+1) k → ℝ}, Lifts (n+1) (i+1) i (branch j0 i i x 0) k z →
          Lifts (n+1) i i (sole j0 i x) k z := by
        intro k z hz
        induction hz with
        | base => exact h₁
        | next _ ih => exact ih.next
      exact comp (ht 0)
    refine ⟨{
      ta := ![sole j0 i x, 0], tb := branch j0 b' i y, lt := hi,
      pa := fun l e => ?_, pb := hpb, na := fun e he => ?_, nb := hnb,
      va := fun e he => ?_, sa := fun d => ?_, sb := hsb }⟩
    · have hl' := l.isLt
      fin_cases e
      · simpa using sole_frame j0 hf (by omega) hx l
      · show B.small.p l *ᵥ (0 : X (n+1) i → ℝ) = if i + 1 = l.val then 0 else 0
        rw [mulVec_zero, ite_self]
    · have he0 : e = 0 := by fin_cases e <;> simp_all
      subst he0
      simpa using (sole_inner j0 x).trans hu
    · have he0 : e = 0 := by fin_cases e <;> simp_all
      subst he0
      simpa using hva
    · have hr : rotA (n+1) i i = 1 := by rw [rotA, if_neg (lt_irrefl i)]
      rw [hr]
      have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
      rcases hd with rfl | rfl <;> simp [Fin.sum_univ_two, sole_sign, Matrix.one_apply]
  · -- types above `a`: only the large slice
    obtain ⟨y, hy, hy'⟩ := unit_level (n := n) (k := b') (i := i) (by omega) (by omega)
    obtain ⟨hpb, hnb, hsb⟩ := big y hy hy'
    refine ⟨{
      ta := fun _ => 0, tb := branch j0 b' i y, lt := hi,
      pa := fun l e => ?_, pb := hpb, na := fun e he => by omega, nb := hnb,
      va := fun e he => by omega, sa := fun d => by simp, sb := hsb }⟩
    rw [mulVec_zero, if_neg (by have := l.isLt; omega)]

end PC.Realize
end
