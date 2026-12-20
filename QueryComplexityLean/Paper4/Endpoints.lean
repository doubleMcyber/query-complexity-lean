import QueryComplexityLean.Paper4.Counting

/-! Integer-length paths and the empty labels of the finite program. -/
noncomputable section
open Matrix Finset Real PC.Finish
namespace PC.Transfer
set_option maxHeartbeats 1600000
variable {N a b m : ℕ}

/-- The q in the arctangent test may be only part of the next mass. -/
theorem pc_finish_available (hn : 2*b+2 ≤ N) {i : ℕ} (hi : i < b)
    {p : State} (hp : 0 ≤ p) (hs : 0 < p i)
    {q : ℝ} (hq : 0 < q) (he : q ≤ p (i+1)) (ha : arctan (√(p i/q)) ≤ beta N b i) :
    ∃ t : State, Step N b p t ∧ t i = 0 ∧ t (i+1) = p i + p (i+1) ∧
      ∀ j, j ≠ i → j ≠ i+1 → t j = p j := by
  let s := fun j => if j = i then 0 else if j = i+1 then p j-q else p j
  have h : 0 ≤ s := by
    intro j
    change 0 ≤ s j
    unfold s
    split
    · exact le_rfl
    split
    · next e => rw [e]; exact sub_nonneg.mpr he
    · exact hp j
  let t := atL i 0 + atL (i+1) (p i+q) + s
  refine ⟨t,step_of_round ⟨i,p i,q,0,p i+q,s,hi,h,hs.le,hq.le,
    pc_finish_one hn hi hs hq ha,?_,rfl⟩,?_,?_,?_⟩
  · funext j
    by_cases e : j = i
    · simp [e,atL,s]
    by_cases d : j = i+1
    · simp [d,atL,s]
    simp [atL,s,e,d,Ne.symm e,Ne.symm d]
  · simp [t,atL,s]
  · simp [t,atL,s]
  · intro j e d
    simp [t,atL,s,e,d,Ne.symm e,Ne.symm d]

theorem counted {x y : State} {u : ℝ} (h : Run N b u x y) :
    ∃ n : ℕ, (n:ℝ) ≤ u ∧ Path (Step N b) x n y := by
  obtain ⟨n,hn,p⟩ := h.count
  have g {z : ℕ × State} (q : Relation.ReflTransGen
      (fun x y : ℕ × State => y.1=x.1+1 ∧ Round N b x.2 y.2) (0,x) z) :
      Path (Step N b) x z.1 z.2 := by
    induction q with
    | refl => exact .start
    | tail _ e ih => rw [e.1]; exact ih.next (step_of_round e.2)
  exact ⟨n,hn,g p⟩

theorem pc_finish_paths (b : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N l L : ℕ), 2*b+2 ≤ N → l < L → L ≤ b →
      ∀ s : State, 0 ≤ s → c ≤ s L →
        ∀ δ : ℝ, δ = ∑ i ∈ range (l+1), s i → δ ≤ 1 →
          ∃ (n : ℕ) (t : State), Path (Step N b) s n t ∧ (∀ i ≤ l, t i = 0) ∧ 0 ≤ t ∧
            (n:ℝ) ≤ C*(1 + δ^(1/(2*(L:ℝ))) * √(N:ℝ)) ∧
            (L ≤ 2 → (n:ℝ) ≤ C*(1 + δ^((1:ℝ)/4) * √(N:ℝ))) := by
  obtain ⟨C,hC,h⟩ := pc_finish b c hc
  refine ⟨C,hC,?_⟩
  intro N l L hn hl hb s hs hc' δ he hu
  obtain ⟨t,hz,ht,hr⟩ := h N l L hn hl hb s hs hc' δ he hu
  obtain ⟨n,hcost,hpath⟩ := counted hr
  refine ⟨n,t,hpath,hz,ht,hcost,fun hL => hcost.trans ?_⟩
  have hδ : 0 ≤ δ := by rw [he]; exact sum_nonneg fun i _ => hs i
  have hpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hle : (L:ℝ) ≤ 2 := by exact_mod_cast hL
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases hδ.eq_or_lt with hzero|hδ
  · rw [← hzero,Real.zero_rpow (by positivity : (1:ℝ)/(2*L) ≠ 0),
      Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)]
  exact Real.rpow_le_rpow_of_exponent_ge hδ hu
    ((div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith))

/-- Nothing lives on padded levels, even on intermediate steps. -/
def Supported (a b : ℕ) (G : Blocks) : Prop :=
  (∀ l, (G l).PosSemidef) ∧ (∀ l, a < l → G l 0 0 = 0) ∧ (∀ l, b < l → G l = 0)

def PaddedStep (N a b : ℕ) (G H : Blocks) : Prop :=
  Supported a b G ∧ Supported a b H ∧
  ∃ M : ℕ → Four, (∀ i < b, (M i).PosSemidef) ∧
    (∀ i < b, ∀ j : Bit, a < i+j.val → ∀ u, M i u (0,j) = 0 ∧ M i (0,j) u = 0) ∧
    (∀ l, (G l - alloc b M l).PosSemidef) ∧
    ∀ l, H l = G l - alloc b M l + alloc b (fun i => evolve N a b i (M i)) l

lemma above_alloc {l : ℕ} (hl : b < l) (M : ℕ → Four) : alloc b M l = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j _
  have h := mem_range.mp hi
  rw [ite_eq_right (by omega : i+j.val ≠ l)]

lemma idle (M : Four) {i : ℕ} (h : a ≤ i) (j : Bit) :
    evolve N a b i M (0,j) (0,j) = M (0,j) (0,j) := by
  fin_cases j <;>
    simp [evolve,R,not_lt.mpr h,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma high_alloc {l : ℕ} (hl : a < l) (M : ℕ → Four) :
    alloc b (fun i => evolve N a b i (M i)) l 0 0 = alloc b M l 0 0 := by
  simp only [alloc,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact idle _ (by omega) j
  · rfl

lemma alloc_ge {M : ℕ → Four} (hm : ∀ i < b, (M i).PosSemidef)
    {i : ℕ} (hi : i < b) (j : Bit) : M i (0,j) (0,j) ≤ alloc b M (i+j.val) 0 0 := by
  let f (k : ℕ) (d : Bit) := (if k+d.val = i+j.val then block (M k) d else 0 : PC.Two) 0 0
  have hn (k) (hk : k < b) (d) : 0 ≤ f k d := by
    unfold f
    split
    · exact (hm k hk).diag_nonneg (i:=(0,d))
    · exact le_rfl
  have h₁ := single_le_sum (f := f i) (fun d _ => hn i hi d) (mem_univ j)
  have h₂ := single_le_sum (f := fun k => ∑ d, f k d)
    (fun k hk => sum_nonneg fun d _ => hn k (mem_range.mp hk) d) (mem_range.mpr hi)
  simp only [alloc,Matrix.sum_apply]
  exact (show M i (0,j) (0,j) = f i j by simp [f,block]).le.trans (h₁.trans h₂)


lemma padded {G H : Blocks} (hg : Supported a b G) (h : Joint N a b G H) :
    PaddedStep N a b G H := by
  obtain ⟨M,hm,hs,eq⟩ := h
  refine ⟨hg,⟨?_,?_,?_⟩,M,hm,?_,hs,eq⟩
  · intro l
    rw [eq]
    exact (hs l).add (alloc_psd
      (fun i hi => (hm i hi).mul_mul_conjTranspose_same (R N a b i)) l)
  · intro l hl
    rw [eq,Matrix.add_apply,Matrix.sub_apply,high_alloc hl,hg.2.1 l hl]
    ring
  · intro l hl
    rw [eq,above_alloc hl,above_alloc hl,hg.2.2 l hl,sub_zero,add_zero]
  · intro i hi j hj u
    have he : M i (0,j) (0,j) = 0 := by
      have h : 0 ≤ (G (i+j.val) - alloc b M (i+j.val)) 0 0 := (hs _).diag_nonneg
      rw [Matrix.sub_apply,hg.2.1 _ hj] at h
      exact le_antisymm ((alloc_ge hm hi j).trans (by linarith)) (hm i hi).diag_nonneg
    have hz := empty_column (hm i hi) (0,j) he u
    have sym := (isHermitian_iff_isSymm.mp (hm i hi).isHermitian).apply u (0,j)
    exact ⟨hz,sym.trans hz⟩

theorem supported_path {G : Blocks} (h : Path (Joint N a b) init m G) :
    Path (PaddedStep N a b) init m G ∧ Supported a b G := by
  induction h with
  | start =>
    refine ⟨.start,init_psd,?_,?_⟩ <;> intro l hl <;>
      simp [init,show l ≠ 0 by omega]
  | next _ step ih =>
    have hp := padded ih.2 step
    exact ⟨ih.1.next hp,hp.2.1⟩

theorem decides_iff (N a b m : ℕ) : Decides N a b m ↔
    ∃ G, Path (PaddedStep N a b) init m G ∧ ∀ l, G l 0 1 = 0 := by
  constructor
  · rintro ⟨G,p,hz⟩
    obtain ⟨pp,hg⟩ := supported_path p
    refine ⟨G,pp,fun l => ?_⟩
    rcases le_or_gt l a with h|h
    · exact hz l h
    · have e := empty_column (hg.1 l) 0 (hg.2.1 l h) 1
      exact ((isHermitian_iff_isSymm.mp (hg.1 l).isHermitian).apply 1 0).trans e
  · rintro ⟨G,p,hz⟩
    refine ⟨G,?_,fun l _ => hz l⟩
    clear hz
    induction p with
    | start => exact .start
    | next _ h ih =>
      obtain ⟨_,_,M,hm,_,hs,he⟩ := h
      exact ih.next ⟨M,hm,hs,he⟩

end PC.Transfer
end

#print axioms PC.Transfer.pc_finish_available
#print axioms PC.Transfer.counted
#print axioms PC.Transfer.pc_finish_paths
#print axioms PC.Transfer.padded
#print axioms PC.Transfer.supported_path
#print axioms PC.Transfer.decides_iff
