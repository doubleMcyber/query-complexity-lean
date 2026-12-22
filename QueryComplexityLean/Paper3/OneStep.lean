import QueryComplexityLean.Paper3.Checks

/-!
# Paper 3, the single-query reduction `OneStep`

`Paper3.LV.OneStep k n e r` is the hypothesis of `budget_iff`, `lvprogram_full` and
`lvktwo_full`. This module proves it at the canonical parameters

  e = 1/√N,  r = (e, √(k-1) e, z),  z² = 1 - k/N,  N = k n,

for every k ≥ 2 and n ≥ 2, and derives the unconditional versions of the three
theorems.

The proof uses, for each address x, the three vectors Q_i e_x, where Q_0 = P0,
Q_1 = PW - P0 and Q_2 = 1 - PW are the level projectors. Their lengths are r_i,
and the oracle reflection at x acts on their span as the reduced reflection
1 - 2 r rᵀ and as the identity on its orthogonal complement.
* Projection: compressing each query component to this frame gives a 3 × 3 PSD
  matrix; the sum over addresses is the reduced round.
* Realization: spreading a reduced round over all addresses with weight 1/N
  gives an invariant oracle split between the canonical invariant Gram matrices.
-/

section
open Matrix Readout
open scoped Matrix
noncomputable section
namespace Paper3.FrameAlg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Three orthogonal projectors summing to the identity, with constant diagonals r_i². -/
structure Frame (Q : Fin 3 → Mat ι) (r : Fin 3 → ℝ) : Prop where
  proj : ∀ i, Proj (Q i)
  orth : ∀ i j, i ≠ j → Q i * Q j = 0
  sum : ∑ i, Q i = 1
  pos : ∀ i, 0 < r i
  diag : ∀ i x, Q i x x = r i ^ 2

/-- Columns Q_j e_x / r_j: an orthonormal frame adapted to address x. -/
def frame (Q : Fin 3 → Mat ι) (r : Fin 3 → ℝ) (x : ι) : Matrix ι (Fin 3) ℝ :=
  Matrix.of fun y j => Q j y x / r j

def unitE (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun j => if j = i then 1 else 0

variable {Q : Fin 3 → Mat ι} {r : Fin 3 → ℝ}

lemma diagE (i : Fin 3) (X : Matrix (Fin 3) (Fin 3) ℝ) : trace (unitE i * X) = X i i := by
  simp [unitE, trace, diagonal_mul]

lemma unitE_sq (i : Fin 3) : unitE i * unitE i = unitE i := by
  rw [unitE, diagonal_mul_diagonal]
  congr 1
  ext j
  split_ifs <;> simp

lemma unitE_transpose (i : Fin 3) : (unitE i)ᵀ = unitE i := by
  simp [unitE, diagonal_transpose]

lemma Frame.tsym (hF : Frame Q r) (i : Fin 3) : (Q i)ᵀ = Q i := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact (hF.proj i).sym

lemma Frame.symm (hF : Frame Q r) (i : Fin 3) (x y : ι) : Q i x y = Q i y x := by
  have h := congrFun (congrFun (hF.tsym i) y) x
  rw [transpose_apply] at h
  exact h

lemma Frame.mul (hF : Frame Q r) (i j : Fin 3) : Q i * Q j = if i = j then Q i else 0 := by
  split_ifs with h
  · subst h; exact (hF.proj i).sq
  · exact hF.orth i j h

lemma Frame.entry (hF : Frame Q r) (i j : Fin 3) (y z : ι) :
    ∑ x, Q i y x * Q j z x = if i = j then Q i y z else 0 := by
  have h := congrFun (congrFun (hF.mul i j) y) z
  rw [Matrix.mul_apply] at h
  rw [show ∑ x, Q i y x * Q j z x = ∑ x, Q i y x * Q j x z from
    Finset.sum_congr rfl fun x _ => by rw [hF.symm j z x], h]
  split_ifs <;> simp

lemma Frame.gram (hF : Frame Q r) (x : ι) : (frame Q r x)ᵀ * frame Q r x = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, frame, of_apply]
  have e : ∑ y, Q i y x / r i * (Q j y x / r j) = (∑ y, Q i x y * Q j y x) / (r i * r j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hF.symm i y x]; ring
  have h := congrFun (congrFun (hF.mul i j) x) x
  rw [Matrix.mul_apply] at h
  rw [e, h]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, one_apply_eq, hF.diag]
    rw [sq, div_self (mul_pos (hF.pos i) (hF.pos i)).ne']
  · simp only [hij, ite_false, one_apply_ne hij, Matrix.zero_apply, zero_div]

lemma Frame.col (hF : Frame Q r) (x y : ι) :
    ∑ i, frame Q r x y i * r i = if y = x then 1 else 0 := by
  calc ∑ i, frame Q r x y i * r i = ∑ i, Q i y x := Finset.sum_congr rfl fun i _ => by
          simp only [frame, of_apply]; field_simp [(hF.pos i).ne']
    _ = _ := by rw [← Matrix.sum_apply, hF.sum, one_apply]

/-- The oracle reflection at x, written in the frame. -/
lemma Frame.refl (hF : Frame Q r) (x : ι) :
    diagonal (fun y => if x = y then (-1:ℝ) else 1) =
      1 - (2:ℝ) • (frame Q r x * vecMulVec r r * (frame Q r x)ᵀ) := by
  ext y z
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply,
    transpose_apply, diagonal_apply, one_apply, smul_eq_mul]
  have e : ∀ j, ∑ i, frame Q r x y i * (r i * r j) = (∑ i, frame Q r x y i * r i) * r j :=
    fun j => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [show ∑ j, (∑ i, frame Q r x y i * r i) * r j * frame Q r x z j =
      (∑ i, frame Q r x y i * r i) * ∑ j, frame Q r x z j * r j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  rw [hF.col x y, hF.col x z]
  by_cases h1 : y = x <;> by_cases h2 : z = x
  · norm_num [h1, h2]
  · norm_num [h1, h2, Ne.symm h2]
  · norm_num [h1, h2, Ne.symm h1]
  · norm_num [h1, h2, Ne.symm h1]

lemma Frame.left (hF : Frame Q r) (x : ι) (i : Fin 3) :
    Q i * frame Q r x = frame Q r x * unitE i := by
  ext y j
  have h1 : (Q i * frame Q r x) y j = (Q i * Q j) y x / r j := by
    simp only [Matrix.mul_apply, frame, of_apply]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [h1, hF.mul, unitE, mul_diagonal]
  simp only [frame, of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma Frame.right (hF : Frame Q r) (x : ι) (i : Fin 3) :
    (frame Q r x)ᵀ * Q i = unitE i * (frame Q r x)ᵀ := by
  have h := congrArg Matrix.transpose (hF.left x i)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, hF.tsym i, unitE_transpose] at h

lemma sandwich {m : Type} [Fintype m] [DecidableEq m] (A M : Matrix m m ℝ) :
    (1 - (2:ℝ) • A) * M * (1 - (2:ℝ) • A) =
      M - (2:ℝ) • (A * M) - (2:ℝ) • (M * A) + (4:ℝ) • (A * M * A) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_sub]
  module

section Core
variable {W : Matrix ι (Fin 3) ℝ} {Qi : Mat ι} {Ei : Matrix (Fin 3) (Fin 3) ℝ}

/-- The level change of one query component equals the reduced change of its compression. -/
lemma trace_core (hW : Wᵀ * W = 1) (hl : Qi * W = W * Ei) (hr : Wᵀ * Qi = Ei * Wᵀ)
    (ρ : Matrix (Fin 3) (Fin 3) ℝ) (M : Mat ι) :
    trace (Qi * ((1 - (2:ℝ) • (W * ρ * Wᵀ)) * M * (1 - (2:ℝ) • (W * ρ * Wᵀ)))) - trace (Qi * M) =
      trace (Ei * ((1 - (2:ℝ) • ρ) * (Wᵀ * M * W) * (1 - (2:ℝ) • ρ))) -
        trace (Ei * (Wᵀ * M * W)) := by
  have hl' (B : Matrix (Fin 3) ι ℝ) : trace (Qi * (W * B)) = trace (Ei * (B * W)) := by
    rw [← Matrix.mul_assoc Qi W B, hl, Matrix.mul_assoc W Ei B, trace_mul_comm W,
      Matrix.mul_assoc]
  have hr' (B : Matrix ι (Fin 3) ℝ) : trace (Qi * (B * Wᵀ)) = trace (Ei * (Wᵀ * B)) := by
    rw [← Matrix.mul_assoc Qi B Wᵀ, trace_mul_comm (Qi * B) Wᵀ, ← Matrix.mul_assoc Wᵀ Qi B, hr,
      Matrix.mul_assoc]
  have e1 : trace (Qi * (W * ρ * Wᵀ * M)) = trace (Ei * (ρ * (Wᵀ * M * W))) := by
    rw [show W * ρ * Wᵀ * M = W * (ρ * Wᵀ * M) by simp only [Matrix.mul_assoc], hl']
    simp only [Matrix.mul_assoc]
  have e2 : trace (Qi * (M * (W * ρ * Wᵀ))) = trace (Ei * (Wᵀ * M * W * ρ)) := by
    rw [show M * (W * ρ * Wᵀ) = (M * W * ρ) * Wᵀ by simp only [Matrix.mul_assoc], hr']
    simp only [Matrix.mul_assoc]
  have e3 : trace (Qi * (W * ρ * Wᵀ * M * (W * ρ * Wᵀ))) =
      trace (Ei * (ρ * (Wᵀ * M * W) * ρ)) := by
    rw [show W * ρ * Wᵀ * M * (W * ρ * Wᵀ) = W * (ρ * Wᵀ * M * W * ρ * Wᵀ) by
      simp only [Matrix.mul_assoc], hl']
    rw [show ρ * Wᵀ * M * W * ρ * Wᵀ * W = ρ * Wᵀ * M * W * ρ * (Wᵀ * W) by
      simp only [Matrix.mul_assoc], hW, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [sandwich, sandwich]
  simp only [mul_add, mul_sub, mul_smul_comm, trace_add, trace_sub, trace_smul, smul_eq_mul]
  rw [e1, e2, e3]
  ring

omit [DecidableEq ι] in
/-- The compression of a PSD matrix to a frame vector never exceeds the level mass. -/
lemma cap_core (i : Fin 3) (hQ : Proj Qi) (hW : Wᵀ * W = 1) (hl : Qi * W = W * unitE i)
    (hr : Wᵀ * Qi = unitE i * Wᵀ) {M : Mat ι} (hM : M.PosSemidef) :
    (Wᵀ * M * W) i i ≤ trace (Qi * M) := by
  have hP : Proj (W * unitE i * Wᵀ) := by
    constructor
    · rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        transpose_transpose, unitE_transpose, Matrix.mul_assoc]
    · rw [show W * unitE i * Wᵀ * (W * unitE i * Wᵀ) = W * unitE i * (Wᵀ * W) * unitE i * Wᵀ by
        simp only [Matrix.mul_assoc], hW, Matrix.mul_one, Matrix.mul_assoc W (unitE i) (unitE i),
        unitE_sq]
  have h1 : Qi * (W * unitE i * Wᵀ) = W * unitE i * Wᵀ := by
    rw [← Matrix.mul_assoc Qi (W * unitE i) Wᵀ, ← Matrix.mul_assoc Qi W (unitE i), hl,
      Matrix.mul_assoc W (unitE i) (unitE i), unitE_sq]
  have h2 : W * unitE i * Wᵀ * Qi = W * unitE i * Wᵀ := by
    rw [Matrix.mul_assoc (W * unitE i) Wᵀ Qi, hr, ← Matrix.mul_assoc (W * unitE i) (unitE i) Wᵀ,
      Matrix.mul_assoc W (unitE i) (unitE i), unitE_sq]
  have hd := (hQ.diff hP h1 h2).nonneg hM
  have ht : trace (W * unitE i * Wᵀ * M) = trace (unitE i * (Wᵀ * M * W)) := by
    rw [Matrix.mul_assoc (W * unitE i) Wᵀ M, Matrix.mul_assoc W (unitE i) (Wᵀ * M),
      trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  rw [diagE] at ht
  rw [sub_mul, trace_sub, ht] at hd
  linarith

/-- Reflection in the frame: D W = W R and Wᵀ D = R Wᵀ. -/
lemma reflect_left (hW : Wᵀ * W = 1) (ρ : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 - (2:ℝ) • (W * ρ * Wᵀ)) * W = W * (1 - (2:ℝ) • ρ) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc (W * ρ) Wᵀ W, hW,
    Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

lemma reflect_right (hW : Wᵀ * W = 1) (ρ : Matrix (Fin 3) (Fin 3) ℝ) :
    Wᵀ * (1 - (2:ℝ) • (W * ρ * Wᵀ)) = (1 - (2:ℝ) • ρ) * Wᵀ := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc Wᵀ (W * ρ) Wᵀ,
    ← Matrix.mul_assoc Wᵀ W ρ, hW, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]

end Core

lemma Frame.step (hF : Frame Q r) (x : ι) (M : Mat ι) (i : Fin 3) :
    trace (Q i * (diagonal (fun y => if x = y then (-1:ℝ) else 1) * M *
        diagonal (fun y => if x = y then (-1:ℝ) else 1))) - trace (Q i * M) =
      (((1 - (2:ℝ) • vecMulVec r r : Matrix (Fin 3) (Fin 3) ℝ)) *
        ((frame Q r x)ᵀ * M * frame Q r x) *
        (1 - (2:ℝ) • vecMulVec r r : Matrix (Fin 3) (Fin 3) ℝ)) i i -
        ((frame Q r x)ᵀ * M * frame Q r x) i i := by
  rw [hF.refl x, trace_core (hF.gram x) (hF.left x i) (hF.right x i), diagE, diagE]

lemma Frame.cap (hF : Frame Q r) (x : ι) {M : Mat ι} (hM : M.PosSemidef) (i : Fin 3) :
    ((frame Q r x)ᵀ * M * frame Q r x) i i ≤ trace (Q i * M) :=
  cap_core i (hF.proj i) (hF.gram x) (hF.left x i) (hF.right x i) hM

omit [DecidableEq ι] in
lemma Frame.compress_psd (x : ι) {M : Mat ι} (hM : M.PosSemidef) :
    ((frame Q r x)ᵀ * M * frame Q r x).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same (frame Q r x)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [DecidableEq ι] in
lemma Frame.spread_psd (x : ι) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.PosSemidef) :
    (frame Q r x * H * (frame Q r x)ᵀ).PosSemidef := by
  have h := hH.mul_mul_conjTranspose_same (frame Q r x)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Spreading a reduced matrix over all addresses gives an invariant matrix. -/
lemma Frame.total (hF : Frame Q r) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ x, frame Q r x * H * (frame Q r x)ᵀ = ∑ i, (H i i / r i ^ 2) • Q i := by
  ext y z
  simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply, frame, of_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  calc ∑ x, ∑ j, ∑ l, Q l y x / r l * H l j * (Q j z x / r j)
      = ∑ j, ∑ x, ∑ l, Q l y x / r l * H l j * (Q j z x / r j) := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ x, Q l y x / r l * H l j * (Q j z x / r j) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ x, Q l y x / r l * H l j * (Q j z x / r j) := Finset.sum_comm
    _ = ∑ l, ∑ j, H l j / (r l * r j) * ∑ x, Q l y x * Q j z x := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp
    _ = ∑ l, H l l / r l ^ 2 * Q l y z := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [hF.entry, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [sq]

end Paper3.FrameAlg
end
end

section
open Matrix Readout Paper3.FrameAlg
open scoped Matrix
noncomputable section
namespace Paper3.LV

variable {k n : ℕ} {e z : ℝ}

/-- The three level projectors. -/
def levelProj (k n : ℕ) : Fin 3 → Full k n := ![P0 k n, PW k n - P0 k n, 1 - PW k n]

/-- The canonical reduced direction r = (e, √(k-1) e, z). -/
def canon (k : ℕ) (e z : ℝ) : Mass := ![e, √((k:ℝ)-1) * e, z]

local notation "𝒲" => frame (levelProj k n) (canon k e z)
local notation "𝓡" => (1 - (2:ℝ) • vecMulVec (canon k e z) (canon k e z) : Mat3)

lemma level_eq (X : Full k n) (i : Fin 3) : level X i = trace (levelProj k n i * X) := by
  fin_cases i <;> rfl

lemma levelProj_frame (hk : 2 ≤ k) (hn : 2 ≤ n) (he : 0 < e)
    (he2 : e ^ 2 * ((k:ℝ) * n) = 1) (hz : 0 < z) (hz2 : z ^ 2 = 1 - k * e ^ 2) :
    Frame (levelProj k n) (canon k e z) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : 0 < (k:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hP := proj0 hk hn
  have hW := projW (k := k) hn
  have hwp := WP (k := k) hn
  have hpw := PW_eq hk hn
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_, fun i x => ?_⟩
  · fin_cases i
    · exact hP
    · exact hW.diff hP hwp hpw
    · exact hW.compl
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [levelProj, mul_sub, sub_mul, hP.sq, hW.sq, hwp, hpw]
  · simp [levelProj, Fin.sum_univ_three]
  · fin_cases i
    · exact he
    · exact mul_pos (Real.sqrt_pos.mpr (by linarith)) he
    · exact hz
  · have e2 : e ^ 2 = 1 / ((k:ℝ) * n) := by field_simp; linarith
    fin_cases i
    · simp [levelProj, canon, P0, e2]
    · simp only [levelProj, canon]
      simp [P0, PW, mul_pow, Real.sq_sqrt (by linarith : (0:ℝ) ≤ k - 1), e2]
      field_simp
    · simp only [levelProj, canon]
      simp [PW, hz2, e2]
      field_simp

lemma reflect_eq (r : Mass) : reflect r = 1 - (2:ℝ) • vecMulVec r r := by
  ext i j
  rw [reflect_entry]
  simp [one_apply, vecMulVec_apply]
  ring

lemma Dfull_none : Dfull (k := k) (n := n) none = 1 := by
  simp [Dfull]

lemma Dfull_some (x : Item k n) :
    Dfull (some x) = diagonal (fun y => if x = y then (-1:ℝ) else 1) := by
  simp [Dfull]

lemma inv_frame (hk : 2 ≤ k) (hn : 2 ≤ n)
    (he2 : e ^ 2 * ((k:ℝ) * n) = 1) (hz2 : z ^ 2 = 1 - k * e ^ 2) (p : Mass) :
    invGram k n p = ∑ i, (p i / ((k:ℝ) * n * canon k e z i ^ 2)) • levelProj k n i := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have c0 : (k:ℝ) * n * e ^ 2 = 1 := by linarith
  have c1 : (k:ℝ) * n * (√((k:ℝ)-1) * e) ^ 2 = (k:ℝ) - 1 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linear_combination ((k:ℝ) - 1) * he2
  have c2 : (k:ℝ) * n * z ^ 2 = (k:ℝ) * n - k := by
    rw [hz2]; linear_combination (-(k:ℝ)) * he2
  rw [Fin.sum_univ_three]
  simp only [invGram, Readout.gram, levelProj, canon, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, c0, c1, c2, div_one]

theorem project_of (hk : 2 ≤ k) (hn : 2 ≤ n) (he : 0 < e)
    (he2 : e ^ 2 * ((k:ℝ) * n) = 1) (hz : 0 < z) (hz2 : z ^ 2 = 1 - k * e ^ 2) :
    ∀ X Y : Full k n, oracle X Y →
      ∃ H, Round (√((k:ℝ)-1)) e (canon k e z) (level X) (level Y) H := by
  have hF := levelProj_frame hk hn he he2 hz hz2
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rintro X Y ⟨G, hG, rfl, rfl⟩
  refine ⟨∑ x, (𝒲 x)ᵀ * G (some x) * 𝒲 x, Real.sqrt_pos.mpr (by linarith), he.le, rfl, rfl, hz,
    posSemidef_sum _ fun x _ => Frame.compress_psd x (hG (some x)), fun i => ?_, fun i => ?_⟩
  · rw [level_eq, Finset.mul_sum, trace_sum, Fintype.sum_option, Matrix.sum_apply]
    have h0 := (hF.proj i).nonneg (hG none)
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hF.cap x (hG (some x)) i
    linarith
  · have hY : level (∑ b, Dfull b * G b * Dfull b) i = trace (levelProj k n i * G none) +
        ∑ x, trace (levelProj k n i * (Dfull (some x) * G (some x) * Dfull (some x))) := by
      rw [level_eq, Finset.mul_sum, trace_sum, Fintype.sum_option, Dfull_none, one_mul, mul_one]
    have hX : level (∑ b, G b) i = trace (levelProj k n i * G none) +
        ∑ x, trace (levelProj k n i * G (some x)) := by
      rw [level_eq, Finset.mul_sum, trace_sum, Fintype.sum_option]
    have hH : (𝓡 * (∑ x, (𝒲 x)ᵀ * G (some x) * 𝒲 x) * 𝓡) i i - (∑ x, (𝒲 x)ᵀ * G (some x) * 𝒲 x) i i =
        ∑ x, ((𝓡 * ((𝒲 x)ᵀ * G (some x) * 𝒲 x) * 𝓡) i i - ((𝒲 x)ᵀ * G (some x) * 𝒲 x) i i) := by
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_sub_distrib]
    have hs : ∀ x, trace (levelProj k n i * (Dfull (some x) * G (some x) * Dfull (some x))) =
        trace (levelProj k n i * G (some x)) + ((𝓡 * ((𝒲 x)ᵀ * G (some x) * 𝒲 x) * 𝓡) i i -
          ((𝒲 x)ᵀ * G (some x) * 𝒲 x) i i) := fun x => by
      rw [Dfull_some]; linarith [hF.step x (G (some x)) i]
    rw [hY, hX, reflect_eq, add_sub_assoc, hH, Finset.sum_congr rfl fun x _ => hs x,
      Finset.sum_add_distrib]
    ring

theorem realize_of (hk : 2 ≤ k) (hn : 2 ≤ n) (he : 0 < e)
    (he2 : e ^ 2 * ((k:ℝ) * n) = 1) (hz : 0 < z) (hz2 : z ^ 2 = 1 - k * e ^ 2) :
    ∀ p q H, Round (√((k:ℝ)-1)) e (canon k e z) p q H →
      oracle (invGram k n p) (invGram k n q) := by
  have hF := levelProj_frame hk hn he he2 hz hz2
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (k:ℝ) * n := by positivity
  intro p q H h
  -- Spreading a reduced matrix gives the invariant Gram matrix of its diagonal.
  have spread : ∀ K : Mat3, ∑ x, (1 / ((k:ℝ) * n)) • (𝒲 x * K * (𝒲 x)ᵀ) =
      invGram k n (fun i => K i i) := by
    intro K
    rw [← Finset.smul_sum, hF.total, inv_frame hk hn he2 hz2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    ring
  let G : Option (Item k n) → Full k n := fun b => match b with
    | none => invGram k n (p - fun i => H i i)
    | some x => (1 / ((k:ℝ) * n)) • (𝒲 x * H * (𝒲 x)ᵀ)
  refine ⟨G, fun b => ?_, ?_, ?_⟩
  · cases b with
    | none => exact (inv_pos hk hn _).mpr fun i => sub_nonneg.mpr (h.cap i)
    | some x => exact (Frame.spread_psd x h.psd).smul (by positivity)
  · rw [Fintype.sum_option]
    simp only [G]
    rw [spread, ← inv_add, sub_add_cancel]
  · rw [Fintype.sum_option]
    simp only [G, Dfull_none, one_mul, mul_one]
    have hx : ∀ x, Dfull (some x) * ((1 / ((k:ℝ) * n)) • (𝒲 x * H * (𝒲 x)ᵀ)) * Dfull (some x) =
        (1 / ((k:ℝ) * n)) • (𝒲 x * (𝓡 * H * 𝓡) * (𝒲 x)ᵀ) := fun x => by
      rw [Dfull_some, hF.refl x, mul_smul_comm, smul_mul_assoc]
      congr 1
      rw [show (1 - (2:ℝ) • (𝒲 x * vecMulVec (canon k e z) (canon k e z) * (𝒲 x)ᵀ)) *
          (𝒲 x * H * (𝒲 x)ᵀ) *
          (1 - (2:ℝ) • (𝒲 x * vecMulVec (canon k e z) (canon k e z) * (𝒲 x)ᵀ)) =
          ((1 - (2:ℝ) • (𝒲 x * vecMulVec (canon k e z) (canon k e z) * (𝒲 x)ᵀ)) * 𝒲 x) * H *
          ((𝒲 x)ᵀ * (1 - (2:ℝ) • (𝒲 x * vecMulVec (canon k e z) (canon k e z) * (𝒲 x)ᵀ)))
          by simp only [Matrix.mul_assoc],
        reflect_left (hF.gram x), reflect_right (hF.gram x)]
      simp only [Matrix.mul_assoc]
    simp only [hx]
    rw [spread, ← inv_add]
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, h.step i, reflect_eq]
    ring

/-- `OneStep` at the canonical parameters, from the two reduced identities. -/
theorem oneStep_of (hk : 2 ≤ k) (hn : 2 ≤ n) (he : 0 < e)
    (he2 : e ^ 2 * ((k:ℝ) * n) = 1) (hz : 0 < z) (hz2 : z ^ 2 = 1 - k * e ^ 2) :
    OneStep k n e (canon k e z) :=
  ⟨project_of hk hn he he2 hz hz2, realize_of hk hn he he2 hz hz2⟩

/-- `OneStep` for every k, n ≥ 2 at e = 1/√N and r = `Finite.dir k N`, N = k n. -/
theorem oneStep_canonical (hk : 2 ≤ k) (hn : 2 ≤ n) :
    OneStep k n (1/√((k:ℝ)*n)) (Paper3.Finite.dir k ((k:ℝ)*n)) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (k:ℝ) * n := by positivity
  have hNk : 0 < (k:ℝ) * n - k := by nlinarith
  have h := oneStep_of (e := 1/√((k:ℝ)*n)) (z := √((k:ℝ)*n-k)/√((k:ℝ)*n)) hk hn
    (by positivity) (by rw [div_pow, Real.sq_sqrt hN.le]; field_simp)
    (div_pos (Real.sqrt_pos.mpr hNk) (Real.sqrt_pos.mpr hN))
    (by rw [div_pow, div_pow, Real.sq_sqrt hN.le, Real.sq_sqrt hNk.le]; field_simp)
  exact h

/-- `OneStep` at the parameters of `lvktwo_full`. -/
theorem oneStep_two {n : ℕ} (hn : 2 ≤ n) :
    OneStep 2 n (1/√(2*(n:ℝ))) (dir (1/√(2*(n:ℝ))) (√(1-2/(2*(n:ℝ))))) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < 2 * (n:ℝ) := by positivity
  have hz : 0 < 1 - 2 / (2 * (n:ℝ)) := by
    rw [sub_pos, div_lt_one hN]; linarith
  have h := oneStep_of (k := 2) (e := 1/√(2*(n:ℝ))) (z := √(1-2/(2*(n:ℝ)))) le_rfl hn
    (by positivity) (by rw [div_pow, Real.sq_sqrt (by positivity)]; push_cast; field_simp)
    (Real.sqrt_pos.mpr hz)
    (by rw [Real.sq_sqrt hz.le, div_pow, Real.sq_sqrt (by positivity)]; push_cast; field_simp)
  have hc : canon 2 (1/√(2*(n:ℝ))) (√(1-2/(2*(n:ℝ)))) = dir (1/√(2*(n:ℝ))) (√(1-2/(2*(n:ℝ)))) := by
    ext i; fin_cases i <;> norm_num [canon, dir]
  rw [hc] at h
  exact h

/-- `budget_iff` without the `OneStep` premise, at the canonical parameters. -/
theorem budget_iff_canonical {a : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    a ∈ budgets k n ↔ ∃ c ∈ costs (√((k:ℝ)-1)) (1/√((k:ℝ)*n)) (Paper3.Finite.dir k ((k:ℝ)*n)),
      c ≤ a :=
  budget_iff hk hn (oneStep_canonical hk hn)

/-- `lvprogram_full` without the `OneStep` premise, at the canonical parameters. -/
theorem lvprogram_full_canonical (hk : 2 ≤ k) (hn : 2 ≤ n) :
    sInf (budgets k n) =
      sInf (costs (√((k:ℝ)-1)) (1/√((k:ℝ)*n)) (Paper3.Finite.dir k ((k:ℝ)*n))) :=
  lvprogram_full hk hn (oneStep_canonical hk hn)

open Real in
/-- `lvktwo_full` without the `OneStep` premise. -/
theorem lvktwo_full_unconditional {n : ℕ} (hn : 2 ≤ n) :
    let N := 2*(n:ℝ)
    let β := arcsin (√(2/N))
    let t := ⌊π/(4*β)⌋₊
    IsLeast (budgets 2 n) ((t:ℝ)+cos (2*β*t)/sin (2*β)) :=
  lvktwo_full hn (oneStep_two hn)

end Paper3.LV
end
end
