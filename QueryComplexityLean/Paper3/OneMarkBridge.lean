import QueryComplexityLean.Paper3.Checks
import QueryComplexityLean.Paper3.PartialSearch

/-!
# Paper 3, the angle bound for bit-query algorithms

`OneMark.onemark_a` and `OneMark.onemark_b` are stated for the real sector Gram
model on `Fin N`. This module derives them for the operational bit-query model of
`PartialSearch.Quantum`: complex workspaces, countable instruments (`Channel`) and
the address/bit oracle `bitCall`. Items are `Fin k × Fin n`, so `N = k*n`; an
arbitrary family of output sets `L y` of size at most `r` covers every partition
into blocks, of equal size or not, and one-mark relations with overlapping lists.

* `onemark_a_bit` (and `onemark_a_atmost` for at most `T` queries): a run of exactly `T` bit queries (`bitRun`) followed by a final
  instrument with outcome register `γ` has average success `success L w` with both
  conclusions of `onemark_a`. Probabilities are `N` times squared norms, so
  `success` is the success probability averaged over a uniform input.
* `onemark_b_mean`: a zero-error run that splits off a halted register after each
  query, every halted outcome `y` lying in `L y`, has uniform-mean expected query
  count `∑' t, ∑ x, ‖u t x‖^2` at least `(π/4+1/2-r/N)/β` when `2r ≤ N`.
* `onemark_b_bit`: the same bound for the worst-input cost `c` of `RelLasVegas`.
* `onemark_b_blocks`, `onemark_b_opt`: the equal-block case for `BitLasVegas`
  and the bound on `bitExpectedOpt`.

The translation is the one of G1 and G2 in the paper: the real part of the input
Gram matrix, the sector split of `realSplit` after the encoding `bitToSector`,
and the outcome split of the final instrument.
-/

section
open Matrix WithLp Readout Real
open PartialSearch.Quantum (realGram realPSD realSplit freeReal splitGram BitLasVegas
  bitExpectedOpt BitLive Bits Bank bitCall unpack bitToSector bitRun measure Channel splitState)
open scoped InnerProductSpace
noncomputable section
namespace OneMark.Bridge

variable {k n : ℕ}

/-- Address relabelling of the items. -/
def idx (k n : ℕ) : PartialSearch.Item k n ≃ Fin (k*n) := finProdFinEquiv

/-- A Gram matrix on items, relabelled to `Fin (k*n)`. -/
def re (G : Matrix (PartialSearch.Item k n) (PartialSearch.Item k n) ℝ) : Mat (Fin (k*n)) :=
  G.submatrix (idx k n).symm (idx k n).symm

lemma re_psd {G : Matrix (PartialSearch.Item k n) (PartialSearch.Item k n) ℝ}
    (h : G.PosSemidef) : (re G).PosSemidef :=
  h.submatrix _

lemma re_add (A B : Matrix (PartialSearch.Item k n) (PartialSearch.Item k n) ℝ) :
    re (A + B) = re A + re B := by
  ext i j
  simp [re]

lemma re_sum {ι : Type} [Fintype ι]
    (H : ι → Matrix (PartialSearch.Item k n) (PartialSearch.Item k n) ℝ) :
    re (∑ b, H b) = ∑ b, re (H b) := by
  ext i j
  simp [re, Matrix.sum_apply]

lemma re_mul (A B : Matrix (PartialSearch.Item k n) (PartialSearch.Item k n) ℝ) :
    re (A * B) = re A * re B := by
  unfold re
  rw [submatrix_mul_equiv]

lemma re_phase (b : PartialSearch.Item k n) :
    re (PartialSearch.phase b) = sector (some (idx k n b)) := by
  ext i j
  simp only [re, PartialSearch.phase, submatrix_apply, diagonal_apply, sector, select,
    Option.toFinset_some, Finset.mem_singleton, Matrix.sub_apply, one_apply, Matrix.smul_apply,
    smul_eq_mul,
    Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq, Equiv.apply_symm_apply]
  split_ifs <;> norm_num

lemma sector_none {N : ℕ} : sector (none : Option (Fin N)) = 1 := by
  simp [sector, select]

lemma trace_re (G : Matrix (PartialSearch.Item k n) (PartialSearch.Item k n) ℝ) :
    trace (re G) = trace G := by
  simp only [re, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (idx k n).symm.sum_comp (fun x => G x x)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma diag_norm {X B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] (v : X → B)
    (i : X) : realGram v i i = ‖v i‖ ^ 2 := by
  change (⟪v i, v i⟫_ℂ).re = _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (v i)

lemma trace_gram {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (u : PartialSearch.Item k n → B) : trace (re (realGram u)) = ∑ x, ‖u x‖ ^ 2 := by
  rw [trace_re]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun x _ => diag_norm u x

/-- The outcome split of a final instrument (G1). -/
lemma gram_out {γ X B : Type} [Fintype γ] [Fintype X] [DecidableEq X]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {u : X → B} {w : X → Bank γ E} (hw : Channel u w) :
    realGram u = ∑ y, realGram (fun x => w x y) := by
  rw [freeReal hw.restrict]
  ext i j
  simp only [realGram, of_apply, PiLp.inner_apply, Complex.re_sum, Matrix.sum_apply]

/-- The initial Gram matrix is `J/N`. -/
lemma init_gram {u : BitLive k n E} (hu : u ∈ bitRun k n E 0) :
    re (realGram u) = constant (k*n) := by
  rw [PartialSearch.Quantum.bitRun] at hu
  ext i j
  have h : realGram u ((idx k n).symm i) ((idx k n).symm j) =
      realGram u ((idx k n).symm i) ((idx k n).symm i) := by
    simp only [realGram, of_apply, hu.1 ((idx k n).symm j) ((idx k n).symm i)]
  simp only [re, submatrix_apply, constant, of_apply]
  rw [h, diag_norm, hu.2]
  push_cast
  ring

/-- One bit query between instruments is one step of the sector Gram model (G2). -/
theorem step_query {u w : BitLive k n E} (hw : Channel u w) :
    Nonempty (Query (re (realGram u)) (re (realGram (bitCall w)))) := by
  obtain ⟨h1, h2⟩ := bitToSector w
  obtain ⟨hpre, hpost⟩ := realSplit (fun x => unpack (w x))
  beta_reduce at hpre hpost
  have hu : realGram u = realGram w := freeReal hw.restrict
  have hv : realGram w = realGram (fun x => unpack (w x)) := freeReal h1
  have hc : realGram (PartialSearch.Quantum.oracle (fun x => unpack (w x))) =
      realGram (bitCall w) := freeReal h2
  refine ⟨{ G := fun b => Option.elim b (re (realGram fun x => unpack (w x) none))
              (fun i => re (realGram fun x => unpack (w x) (some ((idx k n).symm i))))
            psd := ?_, pre := ?_, post := ?_ }⟩
  · intro b
    cases b with
    | none => exact re_psd (realPSD _)
    | some i => exact re_psd (realPSD _)
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [hu, hv, hpre, re_add, re_sum]
    congr 1
    exact (idx k n).symm.sum_comp
      (fun b => re (realGram fun x => unpack (w x) (some b)))
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, sector_none, one_mul, mul_one]
    rw [← hc, hpost, re_add, re_sum]
    congr 1
    refine (Fintype.sum_equiv (idx k n) _ _ fun b => ?_).symm
    simp only [re_mul, re_phase, Equiv.symm_apply_apply]

/-- A run of `t` bit queries is a history of `t` steps of the sector Gram model. -/
theorem run_chain {t : ℕ} {u : BitLive k n E} (hu : u ∈ bitRun k n E t) :
    ∃ X : ℕ → Mat (Fin (k*n)), X 0 = constant (k*n) ∧
      (∀ s < t, Nonempty (Query (X s) (X (s+1)))) ∧ X t = re (realGram u) := by
  induction t generalizing u with
  | zero => exact ⟨fun _ => re (realGram u), init_gram hu, fun s hs => absurd hs (by omega), rfl⟩
  | succ t ih =>
    rw [PartialSearch.Quantum.bitRun] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := hu
    obtain ⟨X, h0, hq, hT⟩ := ih hv
    let X' : ℕ → Mat (Fin (k*n)) := fun s => if s ≤ t then X s else re (realGram (bitCall w))
    have hlow (s : ℕ) (hs : s ≤ t) : X' s = X s := if_pos hs
    have htop : X' (t+1) = re (realGram (bitCall w)) := if_neg (by omega)
    refine ⟨X', by rw [hlow 0 (Nat.zero_le _), h0], fun s hs => ?_, htop⟩
    by_cases hst : s < t
    · rw [hlow s hst.le, hlow (s+1) hst]
      exact hq s hst
    · have hst' : s = t := by omega
      subst hst'
      rw [hlow s le_rfl, htop, hT]
      exact step_query hw

/-- Success probability averaged over a uniform input, for output sets `L y`.
Probabilities are `N` times squared norms. -/
def success {γ : Type} [Fintype γ] (L : γ → Finset (PartialSearch.Item k n))
    (w : PartialSearch.Item k n → Bank γ E) : ℝ :=
  ∑ x, ∑ y, if x ∈ L y then ‖w x y‖ ^ 2 else 0

/-- The output sets relabelled to `Fin (k*n)`. -/
def relabel {γ : Type} (L : γ → Finset (PartialSearch.Item k n)) (y : γ) : Finset (Fin (k*n)) :=
  (L y).map (idx k n).toEmbedding

lemma relabel_card {γ : Type} {r : ℕ} {L : γ → Finset (PartialSearch.Item k n)}
    (hr : ∀ y, (L y).card ≤ r) (y : γ) : (relabel L y).card ≤ r := by
  rw [relabel, Finset.card_map]
  exact hr y

lemma trace_select {N : ℕ} (S : Finset (Fin N)) (M : Mat (Fin N)) :
    trace (select S * M) = ∑ i, if i ∈ S then M i i else 0 := by
  simp [select, Matrix.trace, diagonal_mul, ite_mul]

lemma score_eq {γ : Type} [Fintype γ] (L : γ → Finset (PartialSearch.Item k n))
    (w : PartialSearch.Item k n → Bank γ E) :
    score (select ∘ relabel L) (fun y => re (realGram fun x => w x y)) = success L w := by
  unfold score success
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Function.comp_apply, trace_select]
  refine Fintype.sum_equiv (idx k n).symm _ _ fun i => ?_
  simp only [relabel, Finset.mem_map_equiv, re, submatrix_apply, diag_norm]

/-- Corollary `cor:onemark`(a) for bit-query algorithms with `T` queries and a final
instrument with outcomes `γ`. -/
theorem onemark_a_bit {γ : Type} [Fintype γ] {T r : ℕ} (hN : 2 ≤ k*n)
    {u : BitLive k n E} (hu : u ∈ bitRun k n E T)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {w : PartialSearch.Item k n → Bank γ F} (hw : Channel u w)
    (L : γ → Finset (PartialSearch.Item k n)) (hr : ∀ y, (L y).card ≤ r) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 → 1 - ε ≤ success L w →
      (phi (k*n) r - arcsin (√ε)) / beta (k*n) ≤ T) ∧
    ((T:ℝ) * beta (k*n) ≤ phi (k*n) r → success L w ≤ cos (phi (k*n) r - T * beta (k*n)) ^ 2) := by
  obtain ⟨X, h0, hq, hT⟩ := run_chain hu
  have hout : ∑ y, re (realGram fun x => w x y) = X T := by
    rw [hT, gram_out hw, re_sum]
  have h := onemark_a (G := fun y => re (realGram fun x => w x y)) hN X h0 (fun t ht => (hq t ht).some) (relabel L) (relabel_card hr)
    (fun y => re_psd (realPSD _)) hout
  rw [score_eq] at h
  exact h

/-- Corollary `cor:onemark`(a) for runs of at most `T` bit queries. -/
theorem onemark_a_atmost {γ : Type} [Fintype γ] {T T' r : ℕ} (hN : 2 ≤ k*n) (hT : T' ≤ T)
    {u : BitLive k n E} (hu : u ∈ bitRun k n E T')
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {w : PartialSearch.Item k n → Bank γ F} (hw : Channel u w)
    (L : γ → Finset (PartialSearch.Item k n)) (hr : ∀ y, (L y).card ≤ r) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 → 1 - ε ≤ success L w →
      (phi (k*n) r - arcsin (√ε)) / beta (k*n) ≤ T) ∧
    ((T:ℝ) * beta (k*n) ≤ phi (k*n) r → success L w ≤ cos (phi (k*n) r - T * beta (k*n)) ^ 2) := by
  obtain ⟨h1, h2⟩ := onemark_a_bit hN hu hw L hr
  have hT' : (T':ℝ) ≤ T := by exact_mod_cast hT
  have hb : 0 ≤ beta (k*n) := by
    unfold beta
    have := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg (1/((k*n:ℕ):ℝ)))
    linarith
  have hphi : phi (k*n) r ≤ π/2 := by
    unfold phi
    exact Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)
  refine ⟨fun ε h0 h1' hs => (h1 ε h0 h1' hs).trans hT', fun hle => ?_⟩
  have hx : (T':ℝ) * beta (k*n) ≤ T * beta (k*n) := mul_le_mul_of_nonneg_right hT' hb
  refine (h2 (hx.trans hle)).trans ?_
  have hTb : 0 ≤ (T':ℝ) * beta (k*n) := mul_nonneg (Nat.cast_nonneg _) hb
  have hc0 : 0 ≤ cos (phi (k*n) r - T' * beta (k*n)) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hc : cos (phi (k*n) r - T' * beta (k*n)) ≤ cos (phi (k*n) r - T * beta (k*n)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  exact pow_le_pow_left₀ hc0 hc 2

/-- A zero-error halted register: an instrument whose outcome `y` lies in `L y`. -/
def answers {γ : Type} [Fintype γ] (L : γ → Finset (PartialSearch.Item k n))
    (h : PartialSearch.Item k n → E) : Prop :=
  ∃ w : PartialSearch.Item k n → Bank γ E, Channel h w ∧ ∀ x y, x ∉ L y → w x y = 0

/-- Bit-query Las Vegas runs for a relation with output sets `L y`. As in `BitLasVegas`,
`u t` is the live register before query `t+1` and `c` bounds the expected query
count on every input. -/
structure RelLasVegas {γ : Type} [Fintype γ] (L : γ → Finset (PartialSearch.Item k n))
    (u : ℕ → BitLive k n E) (c : ℝ) : Prop where
  init : u 0 ∈ bitRun k n E 0
  next : ∀ t, ∃ w h : BitLive k n E, Channel (u t) w ∧
    Channel (bitCall w) (splitState (u (t+1)) h) ∧ answers L h
  expected : ∀ x, ∃ a : ℝ, HasSum (fun t => ‖u t x‖ ^ 2) a ∧ a ≤ c / ((n:ℝ)*k)

/-- The halt split of one round is a `Stop` step of the sector Gram model. -/
def stopOf {γ : Type} [Fintype γ] {L : γ → Finset (PartialSearch.Item k n)}
    {w v h : BitLive k n E}
    {z : PartialSearch.Item k n → Bank γ (Bits (PartialSearch.Item k n) E)}
    (hs : Channel (bitCall w) (splitState v h)) (hz : Channel h z)
    (h0 : ∀ x y, x ∉ L y → z x y = 0) :
    Stop (re (realGram (bitCall w))) (re (realGram v)) (relabel L) where
  G y := re (realGram fun x => z x y)
  psd y := re_psd (realPSD _)
  support y := by
    have hv (i j : Fin (k*n)) (hij : i ∉ relabel L y ∨ j ∉ relabel L y) :
        re (realGram fun x => z x y) i j = 0 := by
      simp only [relabel, Finset.mem_map_equiv] at hij
      simp only [re, submatrix_apply, realGram, of_apply]
      rcases hij with hi | hj
      · rw [h0 _ _ hi, inner_zero_left, Complex.zero_re]
      · rw [h0 _ _ hj, inner_zero_right, Complex.zero_re]
    ext i j
    simp only [select, diagonal_mul, mul_diagonal]
    by_cases hi : i ∈ relabel L y <;> by_cases hj : j ∈ relabel L y <;>
      simp [hi, hj, hv i j]
  split := by
    rw [freeReal hs.restrict, splitGram, gram_out hz, re_add, re_sum]
  survive := re_psd (realPSD _)

/-- Corollary `cor:onemark`(b) for the uniform-mean expected number of bit queries. -/
theorem onemark_b_mean {γ : Type} [Fintype γ] {r : ℕ} (hN : 2 ≤ k*n) (hrN : 2*r ≤ k*n)
    (L : γ → Finset (PartialSearch.Item k n)) (hr : ∀ y, (L y).card ≤ r)
    {u : ℕ → BitLive k n E} (h0 : u 0 ∈ bitRun k n E 0)
    (hnext : ∀ t, ∃ w h : BitLive k n E, Channel (u t) w ∧
      Channel (bitCall w) (splitState (u (t+1)) h) ∧ answers L h)
    (hsum : Summable (fun t => ∑ x, ‖u t x‖ ^ 2)) :
    (π/4 + 1/2 - (r:ℝ)/((k*n:ℕ):ℝ)) / beta (k*n) ≤ ∑' t, ∑ x, ‖u t x‖ ^ 2 := by
  choose w h hw hs ha using hnext
  unfold answers at ha
  choose z hz hz0 using ha
  have htr (t : ℕ) : trace (re (realGram (u t))) = ∑ x, ‖u t x‖ ^ 2 := trace_gram (u t)
  have key := onemark_b hN hrN (relabel L) (relabel_card hr)
    (fun t => re (realGram (u t))) (fun t => re (realGram (bitCall (w t)))) (init_gram h0)
    (fun t => (step_query (hw t)).some) (fun t => stopOf (L := L) (w := w t) (v := u (t+1)) (h := h t) (z := z t)
      (hs t) (hz t) (hz0 t))
    (by simpa only [htr] using hsum)
  simpa only [htr] using key

/-- Corollary `cor:onemark`(b) for the worst-input expected cost of `RelLasVegas`. -/
theorem onemark_b_bit {γ : Type} [Fintype γ] {r : ℕ} (hN : 2 ≤ k*n) (hrN : 2*r ≤ k*n)
    (L : γ → Finset (PartialSearch.Item k n)) (hr : ∀ y, (L y).card ≤ r)
    {u : ℕ → BitLive k n E} {c : ℝ} (hu : RelLasVegas L u c) :
    (π/4 + 1/2 - (r:ℝ)/((k*n:ℕ):ℝ)) / beta (k*n) ≤ c := by
  have hk : (k:ℝ) ≠ 0 := by
    have : k ≠ 0 := fun h => by simp [h] at hN
    exact_mod_cast this
  have hn : (n:ℝ) ≠ 0 := by
    have : n ≠ 0 := fun h => by simp [h] at hN
    exact_mod_cast this
  choose a ha hle using hu.expected
  have hs : HasSum (fun t => ∑ x, ‖u t x‖ ^ 2) (∑ x, a x) :=
    hasSum_sum fun x _ => ha x
  have hb := onemark_b_mean hN hrN L hr hu.init hu.next hs.summable
  rw [hs.tsum_eq] at hb
  calc _ ≤ ∑ x, a x := hb
    _ ≤ ∑ _x : PartialSearch.Item k n, c / ((n:ℝ)*k) := Finset.sum_le_sum fun x _ => hle x
    _ = c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      push_cast
      field_simp

/-- The blocks of equal size `n`. -/
def blocks (k n : ℕ) (y : Fin k) : Finset (PartialSearch.Item k n) :=
  Finset.univ.filter fun x => x.1 = y

lemma blocks_card (y : Fin k) : (blocks k n y).card = n := by
  have : blocks k n y = ({y} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext ⟨a, b⟩
    simp only [blocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [this, Finset.card_product]
  simp

lemma measure_answers {h : PartialSearch.Item k n → E} (hm : measure h) :
    answers (blocks k n) h := by
  obtain ⟨w, hw, h0⟩ := hm
  unfold answers
  exact ⟨w, hw, fun x y hx => h0 x y fun hy => hx (by simp [blocks, hy])⟩

/-- Corollary `cor:onemark`(b) for equal blocks and `BitLasVegas`. -/
theorem onemark_b_blocks (hk : 2 ≤ k) (hn : 1 ≤ n) {u : ℕ → BitLive k n E} {c : ℝ}
    (hu : BitLasVegas u c) :
    (π/4 + 1/2 - 1/(k:ℝ)) / beta (k*n) ≤ c := by
  have hN : 2 ≤ k*n := le_trans hk (Nat.le_mul_of_pos_right k hn)
  have hrN : 2*n ≤ k*n := Nat.mul_le_mul_right n hk
  have hv : RelLasVegas (blocks k n) u c :=
    ⟨hu.init, fun t => by
      obtain ⟨w, h, h1, h2, h3⟩ := hu.next t
      exact ⟨w, h, h1, h2, measure_answers h3⟩, hu.expected⟩
  have h := onemark_b_bit hN hrN (blocks k n) (fun y => (blocks_card y).le) hv
  rwa [(equal_parameters (k := k) hn).1] at h

/-- The same bound on the optimal worst-input expected bit-query cost. -/
theorem onemark_b_opt (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (((π/4 + 1/2 - 1/(k:ℝ)) / beta (k*n) : ℝ) : EReal) ≤ bitExpectedOpt k n := by
  apply le_sInf
  rintro z ⟨c, E, _, _, _, _, u, hu, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (onemark_b_blocks hk hn hu)

end OneMark.Bridge
end
end
