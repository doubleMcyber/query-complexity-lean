import Mathlib

/-! # Paper 3: quantum partial search with equal blocks

The main statements are Paper.propReduction, tripleRestriction together
with levelParameters and levelBasis, expansion, velocitySet, Paper.thmKTwo
and Paper.propLVDual. The final declarations use the bit oracle, complex
workspaces and countable instruments. The intermediate program uses real
positive semidefinite matrices.

The proof first works in the three level coordinates, then relates them
to the unsymmetrized input Gram program. Two solves the two-block program.
Quantum implements the state operations and Paper restores the original
trace constraints and theorem statements. All indices start at zero.
-/
noncomputable section
namespace PartialSearch

open Matrix Real Filter Topology
open scoped BigOperators

abbrev I := Fin 3
abbrev V := I → ℝ
abbrev M := Matrix I I ℝ
def start : V := ![1, 0, 0]
def outer (x : V) : M := vecMulVec x x
def reflM (x : V) : M := 1 - (2 : ℝ) • outer x
def change (C H : M) : M := C * H * Cᵀ
def delta (D H : M) : V := diag (D * H * D) - diag H
def step (D : M) (p : V) (H : M) : V := p + delta D H
def allowed (p : V) (H : M) : Prop := H.PosSemidef ∧ diag H ≤ p

lemma symmEntry {H : M} (h : H.PosSemidef) (i j : I) : H j i = H i j := by
  simpa using h.isHermitian.apply i j

lemma pairBound {H : M} (h : H.PosSemidef) (i j : I) :
    H i j ^ 2 ≤ H i i * H j j := by
  have hd := (h.submatrix (![i,j] : Fin 2 → I)).det_nonneg
  rw [det_fin_two] at hd
  change 0 ≤ H i i * H j j - H i j * H j i at hd
  rw [symmEntry h i j] at hd
  exact (sq _).le.trans (sub_nonneg.mp hd)

lemma entryBound {p : V} {H : M} (h : allowed p H) (i j : I) :
    |H i j| ≤ √(p i * p j) := by
  exact Real.abs_le_sqrt ((pairBound h.1 i j).trans
    (mul_le_mul (h.2 i) (h.2 j) h.1.diag_nonneg (h.1.diag_nonneg.trans (h.2 i))))

lemma outerPSD (x : V) : (outer x).PosSemidef := by
  simpa [outer] using posSemidef_vecMulVec_self_star x

lemma psdChange {H : M} (h : H.PosSemidef) (C : M) : (change C H).PosSemidef := by
  simpa only [change, conjTranspose_eq_transpose_of_trivial] using
    h.mul_mul_conjTranspose_same C

open scoped MatrixOrder in
lemma tracePSD {X : Type} [Fintype X] {A B : Matrix X X ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
  exact (hb.mul_mul_conjTranspose_same L).trace_nonneg

lemma reflSym (x : V) : (reflM x)ᵀ = reflM x := by
  ext i j
  simp [reflM, outer, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

lemma reflSq {x : V} (h : x ⬝ᵥ x = 1) : reflM x * reflM x = 1 := by
  have hi : outer x * outer x = outer x := by
    simp [outer, vecMulVec_mul_vecMulVec, h]
  simp only [reflM, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hi, two_smul]
  abel

structure Mirror (D : M) : Prop where
  symm : Dᵀ = D
  sq : D * D = 1

lemma reflMirror {x : V} (h : x ⬝ᵥ x = 1) : Mirror (reflM x) :=
  ⟨reflSym x, reflSq h⟩

lemma deltaSum {D : M} (h : Mirror D) (H : M) : ∑ i, delta D H i = 0 := by
  simp only [delta, Pi.sub_apply, Finset.sum_sub_distrib]
  change (D * H * D).trace - H.trace = 0
  rw [trace_mul_cycle, h.sq, one_mul, sub_self]

/-! The address triple, in two successive plane rotations.
a,b are the coordinates of the marked block's normalized indicator.
c,d are the coordinates of the constant unit vector in the two blocks of the triple. -/
def basis (a b c d : ℝ) : M :=
  !![a*c, b*c, d; a*d, b*d, -c; b, -a, 0]

def Q (a b c d : ℝ) : I → M :=
  let G := outer ![a*c, b*c, d]
  let B := outer ![a,b,0] + outer ![0,0,1]
  ![G, B - G, 1 - B]

lemma basisOrth {a b c d : ℝ} (hab : a^2 + b^2 = 1) (hcd : c^2 + d^2 = 1) :
    basis a b c d * (basis a b c d)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination c^2 * hab + hcd
          | linear_combination d^2 * hab + hcd
          | linear_combination c*d * hab | linear_combination hab

lemma Qouter {a b c d : ℝ} (hab : a^2 + b^2 = 1) (hcd : c^2 + d^2 = 1) (i : I) :
    Q a b c d i = outer (basis a b c d i) := by
  fin_cases i
  · rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, basis, outer, vecMulVec_apply] <;>
      first | ring1 | linear_combination -a^2 * hcd | linear_combination -b^2 * hcd
            | linear_combination -a*b * hcd | linear_combination -hcd
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, basis, outer, vecMulVec_apply] <;>
      first | ring1 | linear_combination -hab

lemma rowDot {C : M} (hc : C * Cᵀ = 1) (i j : I) :
    C i ⬝ᵥ C j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct]
    using congrArg (fun X : M => X i j) hc

lemma unitRank {v : V} (hv : v ⬝ᵥ v = 1) : (outer v).rank = 1 := by
  refine le_antisymm (rank_vecMulVec_le _ _) ?_
  let R := replicateRow Unit v
  have he : R * outer v * Rᵀ = 1 := by
    ext i j
    have hv' : v 0 * v 0 + (v 1 * v 1 + (v 2 * v 2 + 0)) = 1 := by
      simpa [dotProduct, Fin.sum_univ_succ] using hv
    simp [R, outer, vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 1) * hv'
  have h := (rank_mul_le_left (R * outer v) Rᵀ).trans (rank_mul_le_right R (outer v))
  rw [he, rank_one, Fintype.card_unit] at h
  exact h

lemma coneBijection {C : M} (hc : C * Cᵀ = 1) :
    Set.BijOn (change C) {H : M | H.PosSemidef} {H : M | H.PosSemidef} := by
  have ht : Cᵀ * C = 1 := mul_eq_one_comm.mp hc
  have hinv (H : M) : change Cᵀ (change C H) = H := by
    simp only [change, transpose_transpose, ← Matrix.mul_assoc, ht, one_mul]
    rw [Matrix.mul_assoc, ht, mul_one]
  refine ⟨fun _ h => psdChange h C, fun A _ B _ h => ?_, fun H h => ?_⟩
  · rw [← hinv A, ← hinv B, h]
  · refine ⟨change Cᵀ H, psdChange h _, ?_⟩
    simp only [change, transpose_transpose, ← Matrix.mul_assoc, hc, one_mul]
    rw [Matrix.mul_assoc, hc, mul_one]

lemma changeRefl {C : M} (hc : C * Cᵀ = 1) :
    change C (reflM start) = reflM (fun i => C i 0) := by
  have h : C *ᵥ start = fun i => C i 0 := by
    ext i
    simp [start, mulVec, dotProduct, Fin.sum_univ_succ]
  rw [change, reflM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hc,
    Matrix.mul_smul, Matrix.smul_mul, outer, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, h]
  rfl

lemma traceRow (C H : M) (i : I) :
    (outer (C i) * H).trace = change C H i i := by
  simp only [outer, vecMulVec_mul, trace_vecMulVec, change, Matrix.mul_apply,
    transpose_apply, dotProduct, vecMul, mul_comm]

lemma changeDelta {C : M} (hc : C * Cᵀ = 1) (D H : M) (i : I) :
    ((D * outer (C i) * D - outer (C i)) * H).trace =
      delta (change C D) (change C H) i := by
  have ht : Cᵀ * C = 1 := mul_eq_one_comm.mp hc
  have pair (A B : M) : change C A * change C B = change C (A * B) := by
    unfold change
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Cᵀ C, ht, mul_one]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, trace_sub, Matrix.mul_assoc D (outer _) D,
    Matrix.mul_assoc D, trace_mul_comm D, Matrix.mul_assoc, Matrix.mul_assoc (outer _), ← Matrix.mul_assoc D,
    traceRow, traceRow]
  simp only [delta, Pi.sub_apply, diag_apply, pair]

theorem levelBasis {a b c d : ℝ} (hab : a^2 + b^2 = 1) (hcd : c^2 + d^2 = 1) :
    let C := basis a b c d
    let P := Q a b c d
    let D := reflM start
    C * Cᵀ = 1 ∧ Cᵀ * C = 1 ∧
    (∀ i, P i = outer (C i) ∧ (P i).rank = 1 ∧ (P i)ᵀ = P i) ∧
    (∀ i j, P i * P j = if i = j then P i else 0) ∧
    (∑ i, P i) = 1 ∧ change C D = reflM (fun i => C i 0) ∧
    Set.BijOn (change C) {H : M | H.PosSemidef} {H : M | H.PosSemidef} ∧
    ∀ H i, (P i * H).trace = change C H i i ∧
      ((D * P i * D - P i) * H).trace = delta (change C D) (change C H) i := by
  have hc := basisOrth hab hcd
  refine ⟨hc, mul_eq_one_comm.mp hc, fun i => ?_, fun i j => ?_, ?_,
    changeRefl hc, coneBijection hc, fun H i => ?_⟩
  · rw [Qouter hab hcd]
    refine ⟨rfl, unitRank (by simpa using rowDot hc i i), ?_⟩
    ext j k
    simp [outer, vecMulVec_apply, mul_comm]
  · simp only [Qouter hab hcd, outer, vecMulVec_mul_vecMulVec, rowDot hc]
    split <;> simp_all
  · simp [Q, Fin.sum_univ_succ]
  · rw [Qouter hab hcd]
    exact ⟨traceRow _ _ _, changeDelta hc _ _ _⟩

def eps (N : ℝ) := 1 / √N
def speed (K : ℝ) := √(K - 1)
def query (K N : ℝ) : V := ![eps N, speed K * eps N, √(1 - K * eps N ^ 2)]

lemma epsSq {N : ℝ} (hN : 0 < N) : eps N ^ 2 = 1 / N := by
  rw [eps, div_pow, one_pow, Real.sq_sqrt hN.le]

lemma unitPair {n : ℝ} (hn : 2 ≤ n) :
    eps n ^ 2 + (√(1 - 1/n)) ^ 2 = 1 := by
  have hp : 0 < n := by linarith
  rw [epsSq hp, Real.sq_sqrt (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)))]
  ring

theorem levelParameters {n K : ℝ} (hn : 2 ≤ n) (hk : 2 ≤ K) :
    let a := eps n
    let b := √(1 - 1/n)
    let c := eps K
    let d := speed K * c
    a^2 + b^2 = 1 ∧ c^2 + d^2 = 1 ∧
    (fun i => basis a b c d i 0) = query K (n*K) ∧
    (∀ i, 0 ≤ query K (n*K) i) ∧
    query K (n*K) ⬝ᵥ query K (n*K) = 1 := by
  have hp : 0 < n := by linarith
  have hq : 0 < K := by linarith
  have hs : speed K ^ 2 = K - 1 := Real.sq_sqrt (by linarith)
  have hc : eps K ^ 2 + (speed K * eps K)^2 = 1 := by
    rw [mul_pow, hs, epsSq hq]
    field_simp
    ring
  have he : eps n * eps K = eps (n*K) := by
    simp [eps, Real.sqrt_mul hp.le, mul_comm]
  have hr : (fun i => basis (eps n) (√(1 - 1/n)) (eps K) (speed K * eps K) i 0) =
      query K (n*K) := by
    ext i
    fin_cases i <;> simp [basis, query, epsSq (mul_pos hp hq)]
    · exact he
    · rw [← he]; ring
    · congr 2
      field_simp
  refine ⟨unitPair hn, hc, hr, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [query, eps, speed]
    positivity
  · rw [← hr]
    have ht := mul_eq_one_comm.mp (basisOrth (unitPair hn) hc)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true,
      dotProduct] using congrArg (fun X : M => X 0 0) ht

end PartialSearch

namespace PartialSearch
open Matrix Real Filter Topology

def velocity (s x y : ℝ) : V := ![-4*x, -4*s*y, 4*x+4*s*y]
def drift (s : ℝ) (H : M) := velocity s (H 0 2) (H 1 2)

lemma traceQuad {H : M} (h : H.PosSemidef) {r : V} (hr : r ⬝ᵥ r = 1) :
    |r ⬝ᵥ (H *ᵥ r)| ≤ H.trace := by
  have ht : (outer r)ᵀ = outer r := by ext; simp [outer, vecMulVec_apply, mul_comm]
  have hi : outer r * outer r = outer r := by
    simp [outer, vecMulVec_mul_vecMulVec, hr]
  have hp : (1 - outer r).PosSemidef := by
    have hh := posSemidef_conjTranspose_mul_self (1 - outer r)
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, ht,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self,
      sub_zero] at hh
  have hu := tracePSD h hp
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, outer, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm] at hu
  have hlo : 0 ≤ r ⬝ᵥ (H *ᵥ r) := by simpa using h.dotProduct_mulVec_nonneg r
  rw [abs_of_nonneg hlo]
  exact sub_nonneg.mp hu

lemma deltaExpr {H : M} (h : H.PosSemidef) (r : V) (i : I) :
    delta (reflM r) H i = -4 * r i * (H *ᵥ r) i + 4 * (r i)^2 * (r ⬝ᵥ (H *ᵥ r)) := by
  have ht : Hᵀ = H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have hz : r ᵥ* H = H *ᵥ r := by rw [← mulVec_transpose, ht]
  simp only [delta, reflM, outer, Pi.sub_apply, diag_apply, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul, mul_vecMulVec, hz, vecMulVec_mulVec, sub_mulVec, smul_mulVec, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct_comm (H *ᵥ r) r, op_smul_eq_mul]
  ring

lemma rowError {e s t k A B C W : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (ht : |1-t| ≤ e) (ha : |A| ≤ 1) (hb : |B| ≤ 1) (hc : |C| ≤ 1) (hw : |W| ≤ 1) :
    |(-4 * (k*e) * (A*e + (B*(s*e) + (C*t + 0))) +
      4 * (k*e)^2 * W) - e * (-4*k*C)| ≤ 4*k*e^2*(2+s+k) := by
  have hl : |-(e*A) - s*e*B + (1-t)*C + k*e*W| ≤ e + s*e + e + k*e := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((show |-(e*A) - s*e*B| ≤ |-(e*A)| + |s*e*B| by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (-(e*A)) (-(s*e*B))).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_neg, abs_mul, abs_of_nonneg he]
      exact mul_le_of_le_one_right he ha
    · rw [abs_mul, abs_of_nonneg (mul_nonneg hs he)]
      exact mul_le_of_le_one_right (mul_nonneg hs he) hb
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans ht
    · rw [abs_mul, abs_of_nonneg (mul_nonneg hk he)]
      exact mul_le_of_le_one_right (mul_nonneg hk he) hw
  calc
    _ = |(4*k*e) * (-(e*A) - s*e*B + (1-t)*C + k*e*W)| := by congr 1; ring
    _ ≤ (4*k*e) * (e+s*e+e+k*e) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4*k*e by positivity)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

lemma probEntry {p : V} {H : M} (ha : allowed p H) (hp : ∑ i, p i = 1) (i j : I) :
    |H i j| ≤ 1 := by
  have hn (i : I) : 0 ≤ p i := ha.1.diag_nonneg.trans (ha.2 i)
  have hu (i : I) : p i ≤ 1 := by
    rw [← hp]
    exact Finset.single_le_sum (f := p) (fun k _ => hn k) (Finset.mem_univ i)
  refine (entryBound ha i j).trans ((Real.sqrt_le_left zero_le_one).mpr ?_)
  rw [one_pow]
  exact (mul_le_of_le_one_left (hn j) (hu i)).trans (hu j)

lemma lastCoord {K N : ℝ} (hk : 2 ≤ K) (hn : K^2 ≤ N) :
    |1 - √(1 - K * eps N ^ 2)| ≤ eps N := by
  have hK : 0 < K := by linarith
  have hN : 0 < N := by nlinarith
  have he : 0 < eps N := by unfold eps; positivity
  have hke : K * eps N ≤ 1 := by
    rw [eps, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    exact Real.le_sqrt_of_sq_le hn
  have hle : K * eps N ^ 2 ≤ eps N := by nlinarith [mul_le_mul_of_nonneg_right hke he.le]
  have hn' : 0 ≤ 1 - K * eps N ^ 2 := by nlinarith
  have hu : √(1 - K * eps N ^ 2) ≤ 1 :=
    (Real.sqrt_le_left zero_le_one).mpr (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  nlinarith [Real.sq_sqrt hn', Real.sqrt_nonneg (1-K*eps N^2)]

theorem expansion {K N : ℝ} (hk : 2 ≤ K) (hn : K^2 ≤ N)
    {p : V} {H : M} (ha : allowed p H) (hp : ∑ i, p i = 1) :
    ∃ err : V, delta (reflM (query K N)) H = eps N • drift (speed K) H + err ∧
      ‖err‖ ≤ 12 * (1 + speed K)^2 * eps N ^ 2 := by
  let r := query K N
  let s := speed K
  let e := eps N
  have hN : 0 < N := by nlinarith
  have he : 0 ≤ e := by unfold e eps; positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht := lastCoord hk hn
  have hr : r ⬝ᵥ r = 1 := by
    have hk' : 0 < K := by linarith
    have hnk : 2 ≤ N/K := (le_div_iff₀ hk').mpr (by nlinarith)
    simpa [div_mul_cancel₀ _ hk'.ne', r] using (levelParameters hnk hk).2.2.2.2
  have hw : |r ⬝ᵥ (H *ᵥ r)| ≤ 1 := by
    refine (traceQuad ha.1 hr).trans ?_
    rw [← hp]
    exact Finset.sum_le_sum (fun i _ => ha.2 i)
  let err := delta (reflM r) H - e • drift s H
  refine ⟨err, by unfold err r e s; abel, ?_⟩
  have row (i : I) (k : ℝ) (hk0 : 0 ≤ k) (hi : r i = k*e)
      (hv : drift s H i = -4*k*H i 2) : |err i| ≤ 4*k*e^2*(2+s+k) := by
    unfold err
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, deltaExpr ha.1, hi, hv]
    have hm : (H *ᵥ r) i = H i 0*e + (H i 1*(s*e) + (H i 2*r 2 + 0)) := by
      simp [mulVec, dotProduct, Fin.sum_univ_succ, r, query, e, s]
    rw [hm]
    exact rowError he hs hk0 ht (probEntry ha hp i 0) (probEntry ha hp i 1)
      (probEntry ha hp i 2) hw
  have h0 := row 0 1 zero_le_one (by simp [r, query, e]) (by simp [drift, velocity])
  have h1 := row 1 s hs rfl rfl
  have h2 : err 2 = -(err 0 + err 1) := by
    have hsum := deltaSum (reflMirror hr) H
    simp [Fin.sum_univ_succ] at hsum
    change delta (reflM r) H 2 - e*(4*H 0 2 + 4*s*H 1 2) =
      -(delta (reflM r) H 0 - e*(-4*H 0 2) + (delta (reflM r) H 1 - e*(-4*s*H 1 2)))
    linarith only [hsum]
  have hall : |err 0| + |err 1| ≤ 12*(1+s)^2*e^2 := by
    refine (add_le_add h0 h1).trans ?_
    nlinarith only [mul_nonneg hs (sq_nonneg e), sq_nonneg (s*e)]
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hall
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hall
  · change |err 2| ≤ _
    rw [h2, abs_neg]
    exact (abs_add_le _ _).trans hall

/-! The image of the full PSD constraint. A single rank-one matrix suffices
because the diagonal is bounded above and need not saturate its bound. -/
def U (s : ℝ) (p : V) : Set V := {v | ∃ H, allowed p H ∧ drift s H = v}
def width (p : V) (i : I) := √(p i * p 2)
def box (s : ℝ) (p : V) : Set V :=
  {v | ∃ x y : ℝ, |x| ≤ width p 0 ∧ |y| ≤ width p 1 ∧ velocity s x y = v}

lemma realizeCoord {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : |x| ≤ √(a*b)) :
    ∃ t : ℝ, t*t ≤ a ∧ t*√b = x := by
  rcases hb.eq_or_lt with h | h
  · subst b
    simp at hx
    exact ⟨0, by simpa using ha, by simp [hx]⟩
  have hp := Real.sqrt_pos.mpr h
  refine ⟨x / √b, ?_, div_mul_cancel₀ _ hp.ne'⟩
  rw [← sq, div_pow, Real.sq_sqrt hb, div_le_iff₀ h]
  have he := (Real.le_sqrt (abs_nonneg x) (mul_nonneg ha hb)).mp hx
  rwa [sq_abs] at he

theorem velocityBox (s : ℝ) {p : V} (hp : 0 ≤ p) : U s p = box s p := by
  ext v
  constructor
  · rintro ⟨H, h, rfl⟩
    exact ⟨H 0 2, H 1 2, entryBound h 0 2, entryBound h 1 2, rfl⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    obtain ⟨u,hu,hux⟩ := realizeCoord (hp 0) (hp 2) hx
    obtain ⟨v,hv,hvy⟩ := realizeCoord (hp 1) (hp 2) hy
    refine ⟨outer ![u,v,√(p 2)], ⟨outerPSD _, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact hu
      · exact hv
      · exact (Real.mul_self_sqrt (hp 2)).le
    · simp [drift, outer, vecMulVec_apply, hux, hvy]

def boxMap (s : ℝ) : (ℝ × ℝ) →ₗ[ℝ] V where
  toFun z := velocity s z.1 z.2
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [velocity] <;> ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [velocity] <;> ring

lemma boxProperties (s : ℝ) (p : V) : IsCompact (box s p) ∧ Convex ℝ (box s p) := by
  let J (i : I) := Set.Icc (-width p i) (width p i)
  have h : box s p = (boxMap s) '' ((J 0) ×ˢ (J 1)) := by
    ext v
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      exact ⟨(x,y), ⟨abs_le.mp hx, abs_le.mp hy⟩, rfl⟩
    · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
      exact ⟨x, y, abs_le.mpr hx, abs_le.mpr hy, rfl⟩
  rw [h]
  exact ⟨(isCompact_Icc.prod isCompact_Icc).image (boxMap s).continuous_of_finiteDimensional,
    ((convex_Icc _ _).prod (convex_Icc _ _)).linear_image _⟩

lemma matchCoord {a b x : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ a) :
    ∃ y, |y| ≤ b ∧ |x-y| ≤ |a-b| := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have h₁ := le_abs_self (a-b)
  by_cases h : x ≤ b
  · by_cases h' : -b ≤ x
    · exact ⟨x, abs_le.mpr ⟨h',h⟩, by simp⟩
    · exact ⟨-b, by simp [abs_of_nonneg hb], abs_le.mpr (by constructor <;> linarith [abs_nonneg (a-b)])⟩
  · exact ⟨b, (abs_of_nonneg hb).le, abs_le.mpr (by constructor <;> linarith [abs_nonneg (a-b)])⟩

def modulus (s : ℝ) (p q : V) :=
  4 * |width p 0 - width q 0| + 4 * |s| * |width p 1 - width q 1|

lemma boxNear (s : ℝ) (p q : V) (z : V) (hz : z ∈ box s p) :
    ∃ w ∈ box s q, dist z w ≤ modulus s p q := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hz
  obtain ⟨u,hu,hxu⟩ := matchCoord (show 0 ≤ width q 0 from Real.sqrt_nonneg _) hx
  obtain ⟨v,hv,hyv⟩ := matchCoord (show 0 ≤ width q 1 from Real.sqrt_nonneg _) hy
  have h₀ : |4*(x-u)| ≤ 4 * |width p 0 - width q 0| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    gcongr
  have h₁ : |4*s*(y-v)| ≤ 4 * |s| * |width p 1 - width q 1| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    gcongr
  have h₂ := add_le_add h₀ h₁
  refine ⟨velocity s u v, ⟨u,v,hu,hv,rfl⟩, dist_pi_le_iff'.mpr ?_⟩
  intro i
  rw [Real.dist_eq]
  fin_cases i <;> simp [velocity]
  · rw [show -(4*x) + 4*u = -(4*(x-u)) by ring, abs_neg]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans h₂
  · rw [show -(4*s*y) + 4*s*v = -(4*s*(y-v)) by ring, abs_neg]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans h₂
  · rw [show 4*x + 4*s*y - (4*u + 4*s*v) = 4*(x-u) + 4*s*(y-v) by ring]
    exact (abs_add_le _ _).trans h₂

lemma boxDist (s : ℝ) (p q : V) :
    Metric.hausdorffDist (box s p) (box s q) ≤ modulus s p q := by
  apply Metric.hausdorffDist_le_of_mem_dist (by unfold modulus; positivity) (boxNear s p q)
  rw [show modulus s p q = modulus s q p by
    unfold modulus
    rw [abs_sub_comm (width p 0), abs_sub_comm (width p 1)]]
  exact boxNear s q p

theorem velocitySet (s : ℝ) {p : V} (hp : 0 ≤ p) :
    U s p = box s p ∧ IsCompact (U s p) ∧ Convex ℝ (U s p) ∧
    Tendsto (fun q => Metric.hausdorffDist (U s q) (U s p))
      (𝓝[Set.Ici (0 : V)] p) (𝓝 0) := by
  rw [velocityBox s hp]
  refine ⟨rfl, (boxProperties s p).1, (boxProperties s p).2, ?_⟩
  have hc : Continuous (fun q => modulus s q p) := by unfold modulus width; fun_prop
  refine squeeze_zero' (Eventually.of_forall fun _ => Metric.hausdorffDist_nonneg)
    (g := fun q => modulus s q p) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    rw [velocityBox s (show 0 ≤ q from hq)]
    exact boxDist _ _ _
  · have hz : modulus s p p = 0 := by simp [modulus]
    exact hz ▸ (hc.tendsto p).mono_left nhdsWithin_le_nhds

end PartialSearch

namespace PartialSearch
open Matrix Real Filter Topology

/-! The program as a reachable set. There is no compactness or
attainment assumption in the definition of F. -/
def reach (D : M) : ℕ → Set V
  | 0 => {start}
  | t+1 => {q | ∃ p ∈ reach D t, ∃ H, allowed p H ∧ step D p H = q}

def weight (K : ℝ) : V := ![-(K-1),1,0]
def score (K : ℝ) (p : V) := weight K ⬝ᵥ p
def F (D : M) (K : ℝ) (t : ℕ) := sSup (score K '' reach D t)

lemma score_eq (K : ℝ) (p : V) : score K p = p 1 - (K-1)*p 0 := by
  simp [weight, score, dotProduct, Fin.sum_univ_succ]
  ring

lemma startNonneg : 0 ≤ start := by
  intro i
  fin_cases i <;> simp [start]

lemma reachableMass {D : M} (hD : Mirror D) {t : ℕ} {p : V} (hp : p ∈ reach D t) :
    0 ≤ p ∧ ∑ i, p i = 1 := by
  induction t generalizing p with
  | zero =>
    rw [reach, Set.mem_singleton_iff] at hp
    subst p
    exact ⟨startNonneg, by simp [start, Fin.sum_univ_succ]⟩
  | succ t ih =>
    rw [reach] at hp
    obtain ⟨q,hq,H,ha,rfl⟩ := hp
    have hd : (D * H * D).PosSemidef := by simpa [change, hD.symm] using psdChange ha.1 D
    constructor
    · intro i
      have hb : H i i ≤ q i := ha.2 i
      change 0 ≤ q i + ((D * H * D) i i - H i i)
      linarith [hd.diag_nonneg (i := i)]
    · simp only [step, Pi.add_apply, Finset.sum_add_distrib, deltaSum hD, (ih hq).2, add_zero]

lemma idle {D : M} {t : ℕ} {p : V} (hp : p ∈ reach D t) (h : 0 ≤ p) :
    p ∈ reach D (t+1) := by
  rw [reach]
  exact ⟨p, hp, 0, ⟨PosSemidef.zero, by simpa using h⟩, by simp [step, delta]⟩

lemma idleReach (D : M) (t : ℕ) : start ∈ reach D t := by
  induction t with
  | zero => simp [reach]
  | succ _ ih => exact idle ih startNonneg

lemma reachCompact {D : M} (hD : Mirror D) (t : ℕ) : IsCompact (reach D t) := by
  induction t with
  | zero => rw [reach]; exact isCompact_singleton
  | succ t ih =>
    let J := Matrix.of '' Set.Icc (-1 : I → V) 1
    have hj : IsCompact J := isCompact_Icc.image (continuous_matrix fun i j =>
      (continuous_apply j).comp (continuous_apply i))
    let L := {z : V × M | allowed z.1 z.2}
    have hl : IsClosed L := by
      exact (Matrix.posSemidef_is_closed.preimage continuous_snd).inter
        (isClosed_le continuous_snd.matrix_diag continuous_fst)
    let f : V × M → V := fun z => step D z.1 z.2
    have hf : Continuous f := by unfold f step delta; fun_prop
    have he : reach D (t+1) = f '' (((reach D t) ×ˢ J) ∩ L) := by
      rw [reach]
      ext q
      constructor
      · rintro ⟨p,hp,H,ha,rfl⟩
        refine ⟨(p,H), ⟨⟨hp, ?_⟩,ha⟩, rfl⟩
        have hb (i j : I) := abs_le.mp (probEntry ha (reachableMass hD hp).2 i j)
        exact ⟨fun i j => H i j, ⟨fun i j => (hb i j).1, fun i j => (hb i j).2⟩, rfl⟩
      · rintro ⟨⟨p,H⟩, ⟨⟨hp,_⟩,ha⟩,rfl⟩
        exact ⟨p,hp,H,ha,rfl⟩
    rw [he]
    exact ((ih.prod hj).inter_right hl).image hf

lemma maximum {D : M} (hD : Mirror D) (K : ℝ) (t : ℕ) :
    IsGreatest (score K '' reach D t) (F D K t) := by
  have hc : Continuous (score K) := by rw [funext (score_eq K)]; fun_prop
  have hs := (reachCompact hD t).image hc
  exact ⟨hs.sSup_mem ⟨_, start, idleReach D t, rfl⟩, fun _ hx => le_csSup hs.bddAbove hx⟩

theorem monotoneF {D : M} (hD : Mirror D) (K : ℝ) (t : ℕ) :
    F D K t ≤ F D K (t+1) := by
  obtain ⟨p,hp,he⟩ := (maximum hD K t).1
  exact (maximum hD K (t+1)).2 ⟨p,idle hp (reachableMass hD hp).1,he⟩

lemma reachMix {D : M} {t : ℕ} {p : V} (hp : p ∈ reach D t)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a • p + (1-a) • start ∈ reach D t := by
  induction t generalizing p with
  | zero =>
    rw [reach, Set.mem_singleton_iff] at hp ⊢
    rw [hp, ← add_smul, show a + (1-a) = 1 by ring, one_smul]
  | succ t ih =>
    rw [reach] at hp ⊢
    obtain ⟨q,hq,H,hH,rfl⟩ := hp
    refine ⟨_,ih hq,a • H,⟨hH.1.smul ha, ?_⟩,?_⟩
    · intro i
      change a * H i i ≤ a * q i + (1-a) * start i
      exact (mul_le_mul_of_nonneg_left (hH.2 i) ha).trans
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha') (startNonneg i)))
    · ext i
      simp only [step, delta, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, diag_apply,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      ring

theorem scoreZero {D : M} (hD : Mirror D) {K : ℝ} (hk : 2 ≤ K) (t : ℕ) :
    0 ≤ F D K t ↔ ∃ p ∈ reach D t, p 1 = (K-1)*p 0 := by
  constructor
  · intro hf
    obtain ⟨p,hp,he⟩ := (maximum hD K t).1
    rw [score_eq] at he
    let a := (K-1)/(F D K t + (K-1))
    have hd : 0 < F D K t + (K-1) := by linarith
    have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
    have ha' : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    refine ⟨_,reachMix hp ha ha',?_⟩
    have hm : a * (F D K t + (K-1)) = K-1 := div_mul_cancel₀ _ hd.ne'
    simp [start]
    nlinarith only [hm, congrArg (a * ·) he]
  · rintro ⟨p,hp,he⟩
    have h : score K p = 0 := by rw [score_eq, he, sub_self]
    exact (maximum hD K t).2 ⟨p,hp,h⟩

/-! The same trace identity handles both duals. In round zero only
the two endpoints of the allowed interval need to be tested. -/
def slack (D : M) (c v : V) : M := diagonal c + D * diagonal v * D
def test (D : M) (t : ℕ) (c v : V) : Prop :=
  if t = 0 then 0 ≤ c 0 + v 0 ∧ 0 ≤ slack D c v 0 0
  else 0 ≤ c + v ∧ (slack D c v).PosSemidef

lemma traceDiag (c : V) (H : M) : (diagonal c * H).trace = c ⬝ᵥ diag H := by
  simp [Matrix.trace, diagonal_mul, dotProduct]

lemma accounting (D H : M) (c v p : V) :
    c ⬝ᵥ p + v ⬝ᵥ step D p H =
      (c+v) ⬝ᵥ (p-diag H) + (slack D c v * H).trace := by
  have h : (D * diagonal v * D * H).trace = v ⬝ᵥ diag (D * H * D) := by
    rw [Matrix.mul_assoc D (diagonal v), Matrix.mul_assoc D, trace_mul_comm D,
      Matrix.mul_assoc, Matrix.mul_assoc (diagonal v), ← Matrix.mul_assoc D, traceDiag]
  rw [slack, Matrix.add_mul, trace_add, traceDiag, h]
  simp only [step, delta, dotProduct_add, dotProduct_sub, add_dotProduct]
  ring

lemma startOnly {H : M} (h : allowed start H) :
    H = H 0 0 • outer start ∧ 0 ≤ H 0 0 ∧ H 0 0 ≤ 1 := by
  refine ⟨?_, h.1.diag_nonneg, h.2 0⟩
  ext i j
  have hb := entryBound h i j
  fin_cases i <;> fin_cases j <;>
    simp [start, outer] at hb ⊢ <;> assumption

lemma dotStart (v : V) : v ⬝ᵥ start = v 0 := by
  simp [dotProduct, start, Fin.sum_univ_succ]

lemma dualStep {D H : M} {t : ℕ} {p c v : V} (ha : allowed p H)
    (hp : t = 0 → p = start) (hz : test D t c v) :
    0 ≤ c ⬝ᵥ p + v ⬝ᵥ step D p H := by
  rw [accounting]
  unfold test at hz
  split at hz
  · rename_i ht
    have heq := hp ht
    subst p
    obtain ⟨he,h₀,h₁⟩ := startOnly ha
    have hdiag : diag H = H 0 0 • start := by
      exact (congrArg Matrix.diag he).trans (by
        ext i
        fin_cases i <;> simp [outer, start])
    have htr : (slack D c v * H).trace = H 0 0 * slack D c v 0 0 := by
      conv_lhs => rw [he]
      rw [Matrix.mul_smul, trace_smul, outer, mul_vecMulVec, trace_vecMulVec, dotStart]
      simp [mulVec, dotProduct, start, Fin.sum_univ_succ]
    rw [hdiag, htr, dotProduct_sub, dotProduct_smul, dotStart, Pi.add_apply, smul_eq_mul]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) hz.1, mul_nonneg h₀ hz.2]
  · refine add_nonneg ?_ (tracePSD hz.2 ha.1)
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hz.1 i) (sub_nonneg.mpr (ha.2 i)))

theorem weakDual {D : M} (hD : Mirror D) (K : ℝ) (T : ℕ) (y : ℕ → V)
    (hT : y T = weight K)
    (hz : ∀ t < T, test D t (y t) (-(y (t+1)))) : F D K T ≤ y 0 0 := by
  have h (t : ℕ) (ht : t ≤ T) (p : V) (hp : p ∈ reach D t) : y t ⬝ᵥ p ≤ y 0 0 := by
    induction t generalizing p with
    | zero =>
      rw [reach, Set.mem_singleton_iff] at hp
      rw [hp, dotStart]
    | succ t ih =>
      rw [reach] at hp
      obtain ⟨q,hq,H,ha,rfl⟩ := hp
      have he : t = 0 → q = start := by
        rintro rfl
        simpa [reach] using hq
      have hs := dualStep ha he (hz t ht)
      rw [neg_dotProduct] at hs
      exact (by linarith : y (t+1) ⬝ᵥ step D q H ≤ y t ⬝ᵥ q).trans (ih (by omega) q hq)
  obtain ⟨p,hp,he⟩ := (maximum hD K T).1
  rw [← he, score, ← hT]
  exact h T le_rfl p hp

end PartialSearch

namespace PartialSearch
open Matrix Real Filter Topology

def haltCone (K : ℝ) (g : V) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ g = ![a,(K-1)*a,b]

def alive (p : V) := ∑ i, p i

structure LVRun (D : M) (K : ℝ) (p : ℕ → V) : Prop where
  init : p 0 = start
  round : ∀ t, ∃ H g, allowed (p t) H ∧ haltCone K g ∧ g ≤ step D (p t) H ∧
    p (t+1) = step D (p t) H - g
  finite : Summable (fun t => alive (p t))

def costs (D : M) (K : ℝ) : Set ℝ :=
  {c | ∃ p, LVRun D K p ∧ c = ∑' t, alive (p t)}

structure LVCertificate (D : M) (K : ℝ) (y : ℕ → V) : Prop where
  bounded : ∃ B : ℝ, ∀ t ≥ 1, ∀ i, |y t i| ≤ B
  rounds : ∀ t, test D t (1 - y t) (y (t+1))
  halt : ∀ t ≥ 1, y t 0 + (K-1) * y t 1 ≤ 0 ∧ y t 2 ≤ 0

lemma lvPotential {D : M} {K : ℝ} {p y : ℕ → V} (hp : LVRun D K p)
    (hy : LVCertificate D K y) (t : ℕ) :
    y t ⬝ᵥ p t ≤ alive (p t) + y (t+1) ⬝ᵥ p (t+1) := by
  obtain ⟨H,g,ha,hg,_,he⟩ := hp.round t
  have hh : y (t+1) ⬝ᵥ g ≤ 0 := by
    obtain ⟨a,b,ha',hb',rfl⟩ := hg
    obtain ⟨h₀,h₁⟩ := hy.halt (t+1) (by omega)
    simp [dotProduct, Fin.sum_univ_succ]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h₀ ha', mul_nonpos_of_nonpos_of_nonneg h₁ hb']
  have hd := dualStep (t := t) ha (fun ht => by rw [ht, hp.init]) (hy.rounds t)
  have hm : (1 : V) ⬝ᵥ p t = alive (p t) := by simp [dotProduct, alive]
  rw [sub_dotProduct, hm] at hd
  rw [he, dotProduct_sub]
  linarith only [hd,hh]

lemma lvBound {D : M} {K : ℝ} {p y : ℕ → V} (hp : LVRun D K p)
    (hy : LVCertificate D K y) :
    y 0 0 ≤ ∑' t, alive (p t) := by
  have hf (T : ℕ) : y 0 0 ≤ (∑ t ∈ Finset.range T, alive (p t)) + y T ⬝ᵥ p T := by
    induction T with
    | zero => simp [hp.init, dotStart]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, lvPotential hp hy T]
  obtain ⟨B,hB⟩ := hy.bounded
  have hlim : Tendsto (fun t => y t ⬝ᵥ p t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _))
      (g := fun t => B * alive (p t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      obtain ⟨H,_,ha,_⟩ := hp.round t
      unfold dotProduct alive
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      have hi : 0 ≤ p t i := ha.1.diag_nonneg.trans (ha.2 i)
      rw [abs_mul, abs_of_nonneg hi]
      exact mul_le_mul_of_nonneg_right (hB t ht i) hi
    · simpa using hp.finite.tendsto_atTop_zero.const_mul B
  have hcost := hp.finite.hasSum.tendsto_sum_nat.add hlim
  rw [add_zero] at hcost
  exact ge_of_tendsto' hcost hf

/-- Weak duality using the identification of E* in Proposition lvprogram. -/
theorem lvDual {D : M} {K E : ℝ} {y : ℕ → V} (hE : IsGLB (costs D K) E)
    (hy : LVCertificate D K y) : y 0 0 ≤ E := by
  apply hE.2
  rintro _ ⟨p,hp,rfl⟩
  exact lvBound hp hy

end PartialSearch

namespace PartialSearch
open Matrix Real

/-! Compression without a representation-theoretic irreducibility assumption.
Each column of T_b is the normalized projection of e_b onto one level.
The part of a level orthogonal to that column is unchanged by the query. -/
abbrev Gram (X : Type) := Matrix X X ℝ

variable {X : Type} [Fintype X] [DecidableEq X]

def phase (b : X) : Gram X := diagonal (fun x => if x = b then -1 else 1)

omit [Fintype X] in
lemma phaseT (b : X) : (phase b)ᵀ = phase b := by simp [phase]

structure Levels (X : Type) [Fintype X] [DecidableEq X] where
  P : I → Gram X
  r : V
  pos : ∀ i, 0 < r i
  unit : r ⬝ᵥ r = 1
  sym : ∀ i, (P i)ᵀ = P i
  orth : ∀ i j, P i * P j = if i = j then P i else 0
  total : ∑ i, P i = 1
  constant : ∀ i x, P i x x = (r i)^2

omit [DecidableEq X] in
lemma projectorPSD {P : Gram X} (ht : Pᵀ = P) (hi : P * P = P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [conjTranspose_eq_transpose_of_trivial, ht, hi] at h

namespace Levels
variable (L : Levels X)
def D := reflM L.r
def mass (G : Gram X) : V := fun i => (L.P i * G).trace
def col (b : X) (i : I) : X → ℝ := fun x => L.P i x b / L.r i
def T (b : X) : Matrix X I ℝ := Matrix.of fun x i => L.col b i x
def leftover (b : X) (i : I) := L.P i - vecMulVec (L.col b i) (L.col b i)
def comp (b : X) (G : Gram X) : M := (L.T b)ᵀ * G * L.T b

lemma mirror : Mirror L.D := reflMirror L.unit

lemma idem (i : I) : L.P i * L.P i = L.P i := by simpa using L.orth i i

lemma psd (i : I) : (L.P i).PosSemidef := projectorPSD (L.sym i) (L.idem i)

lemma symEntry (i : I) (x y : X) : L.P i y x = L.P i x y :=
  congrArg (fun A : Gram X => A x y) (L.sym i)

lemma col_self (b : X) (i : I) : L.col b i b = L.r i := by
  rw [col, L.constant, sq, mul_div_cancel_right₀ _ (L.pos i).ne']

lemma col_fixed (b : X) (i : I) : L.P i *ᵥ L.col b i = L.col b i := by
  ext x
  simp only [mulVec, dotProduct, col, ← mul_div_assoc, ← Finset.sum_div,
    ← Matrix.mul_apply, L.idem]

lemma col_unit (b : X) (i : I) : L.col b i ⬝ᵥ L.col b i = 1 := by
  have hs : ∑ x, L.P i x b * L.P i x b = (L.r i)^2 := by
    have he := congrArg (fun A : Gram X => A b b) (L.idem i)
    simp only [Matrix.mul_apply, L.constant] at he
    simpa only [L.symEntry i b] using he
  simp only [dotProduct, col, div_mul_div_comm, ← Finset.sum_div, hs, sq]
  exact div_self (mul_ne_zero (L.pos i).ne' (L.pos i).ne')

lemma leftoverPSD (b : X) (i : I) : (L.leftover b i).PosSemidef := by
  apply projectorPSD
  · ext x y
    simp only [leftover, transpose_apply, Matrix.sub_apply, vecMulVec_apply, L.symEntry i x y,
      mul_comm]
  · have h : L.col b i ᵥ* L.P i = L.col b i := by
      rw [← mulVec_transpose, L.sym, L.col_fixed]
    unfold leftover
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, L.idem,
      vecMulVec_mul_vecMulVec, L.col_unit, one_smul, mul_vecMulVec, L.col_fixed,
      vecMulVec_mul, h, sub_self, sub_zero]

lemma leftoverPhase (b : X) (i : I) :
    phase b * L.leftover b i * phase b = L.leftover b i := by
  have h (x : X) : L.leftover b i x b = 0 := by
    simp only [leftover, Matrix.sub_apply, vecMulVec_apply, L.col_self]
    rw [col, div_mul_cancel₀ _ (L.pos i).ne', sub_self]
  have h' (x : X) : L.leftover b i b x = 0 := by
    have hs := (L.leftoverPSD b i).isHermitian.apply x b
    simpa [h] using hs
  ext x y
  rw [phase, mul_diagonal, diagonal_mul]
  by_cases hx : x = b
  · subst x; simp [h']
  by_cases hy : y = b
  · subst y; simp [h]
  simp [hx, hy]

lemma Tr (b : X) (x : X) : (L.T b *ᵥ L.r) x = if x = b then 1 else 0 := by
  have h (i : I) : L.T b x i * L.r i = L.P i x b :=
    div_mul_cancel₀ _ (L.pos i).ne'
  simp only [mulVec, dotProduct, h, ← Matrix.sum_apply, L.total, Matrix.one_apply]

lemma intertwine (b : X) : phase b * L.T b = L.T b * L.D := by
  ext x i
  rw [phase, diagonal_mul, D, reflM, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    outer, mul_vecMulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, L.Tr]
  by_cases h : x = b
  · subst x
    change (if b = b then (-1:ℝ) else 1) * L.col b i b =
      L.col b i b - 2 * ((if b = b then 1 else 0) * L.r i)
    simp [L.col_self]
    ring
  · simp [h]

lemma intertwineT (b : X) : (L.T b)ᵀ * phase b = L.D * (L.T b)ᵀ := by
  simpa only [transpose_mul, phaseT, L.mirror.symm] using
    congrArg Matrix.transpose (L.intertwine b)

lemma queryComp (b : X) (G : Gram X) :
    L.comp b (phase b * G * phase b) = L.D * L.comp b G * L.D := by
  unfold comp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, L.intertwineT]
  simp only [Matrix.mul_assoc, L.intertwine]

lemma compPSD (b : X) {G : Gram X} (hg : G.PosSemidef) :
    (L.comp b G).PosSemidef := by
  simpa only [comp, conjTranspose_eq_transpose_of_trivial] using
    hg.conjTranspose_mul_mul_same (L.T b)

lemma compMass (b : X) (G : Gram X) (i : I) :
    L.mass G i = L.comp b G i i + (L.leftover b i * G).trace := by
  have ht : (vecMulVec (L.col b i) (L.col b i) * G).trace = L.comp b G i i := by
    simp only [vecMulVec_mul, trace_vecMulVec, dotProduct, vecMul, comp, Matrix.mul_apply,
      transpose_apply, T, of_apply, mul_comm]
  rw [leftover, Matrix.sub_mul, trace_sub, ht, mass]
  ring

lemma comp_le (b : X) {G : Gram X} (hg : G.PosSemidef) (i : I) :
    L.comp b G i i ≤ L.mass G i := by
  rw [L.compMass b G i]
  exact le_add_of_nonneg_right (tracePSD (L.leftoverPSD b i) hg)

lemma compDelta (b : X) (G : Gram X) (i : I) :
    L.mass (phase b * G * phase b) i = L.mass G i + delta L.D (L.comp b G) i := by
  have ht : (L.leftover b i * (phase b * G * phase b)).trace =
      (L.leftover b i * G).trace := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, L.leftoverPhase]
  rw [L.compMass b _ i, L.compMass b G i, ht, L.queryComp]
  simp only [delta, Pi.sub_apply, diag_apply]
  ring

lemma massAdd (G H : Gram X) : L.mass (G + H) = L.mass G + L.mass H := by
  ext i
  simp [mass, Matrix.mul_add]

lemma massSum (H : X → Gram X) : L.mass (∑ b, H b) = ∑ b, L.mass (H b) := by
  ext i
  simp only [mass, Matrix.mul_sum, trace_sum, Finset.sum_apply]

lemma compress (E : Gram X) (H : X → Gram X) (he : E.PosSemidef)
    (hh : ∀ b, (H b).PosSemidef) :
    let A := ∑ b, L.comp b (H b)
    allowed (L.mass (E + ∑ b, H b)) A ∧
    step L.D (L.mass (E + ∑ b, H b)) A =
      L.mass (E + ∑ b, phase b * H b * phase b) := by
  dsimp only
  rw [L.massAdd, L.massSum, L.massAdd, L.massSum]
  refine ⟨⟨posSemidef_sum _ (fun b _ => L.compPSD b (hh b)), ?_⟩, ?_⟩
  · intro i
    rw [diag_apply, Matrix.sum_apply, Pi.add_apply, Finset.sum_apply]
    exact (Finset.sum_le_sum (fun b _ => L.comp_le b (hh b) i)).trans
      (le_add_of_nonneg_left (tracePSD (L.psd i) he))
  · ext i
    simp only [step, Pi.add_apply, Finset.sum_apply, L.compDelta, delta, Pi.sub_apply,
      diag_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
end Levels
end PartialSearch
namespace PartialSearch
open Matrix Real

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Unsymmetrized Gram program, including the idle sector. -/
def full (G₀ : Gram X) : ℕ → Set (Gram X)
  | 0 => {G₀}
  | t+1 => {G | ∃ (E : Gram X) (H : X → Gram X),
      E.PosSemidef ∧ (∀ b, (H b).PosSemidef) ∧
      (E + ∑ b, H b) ∈ full G₀ t ∧ G = E + ∑ b, phase b * H b * phase b}

namespace Levels
variable (L : Levels X)

def inflate (p : V) : Gram X :=
  ∑ i, (p i / ((Fintype.card X : ℝ) * L.r i ^ 2)) • L.P i

def sector (H : M) (b : X) : Gram X :=
  (Fintype.card X : ℝ)⁻¹ • (L.T b * H * (L.T b)ᵀ)

lemma inflatePSD {p : V} (hp : 0 ≤ p) : (L.inflate p).PosSemidef := by
  apply posSemidef_sum
  intro i _
  exact (L.psd i).smul (div_nonneg (hp i) (by positivity))

lemma inflateAdd (p q : V) : L.inflate (p+q) = L.inflate p + L.inflate q := by
  simp only [inflate, Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]

lemma sectorPSD {H : M} (h : H.PosSemidef) (b : X) : (L.sector H b).PosSemidef := by
  have hb := h.mul_mul_conjTranspose_same (L.T b)
  rw [conjTranspose_eq_transpose_of_trivial] at hb
  exact hb.smul (by positivity)

lemma sectorPhase (H : M) (b : X) :
    phase b * L.sector H b * phase b = L.sector (L.D * H * L.D) b := by
  unfold sector
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    L.intertwine]
  simp only [Matrix.mul_assoc, L.intertwineT]

lemma frameSum (x y : X) (i j : I) :
    ∑ b, L.T b x i * L.T b y j =
      if i = j then L.P i x y / L.r i ^ 2 else 0 := by
  simp only [T, of_apply, col, div_mul_div_comm, ← Finset.sum_div]
  have he : ∑ b, L.P i x b * L.P j y b = (L.P i * L.P j) x y := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun b _ => by rw [L.symEntry j b y])
  rw [he, L.orth]
  split
  · rename_i h
    subst j
    rw [sq]
  · simp

lemma sectorSum (H : M) : ∑ b, L.sector H b = L.inflate (diag H) := by
  ext x y
  have he (b : X) : L.sector H b x y =
      ∑ j, ∑ i, ((Fintype.card X : ℝ)⁻¹ * H i j) * (L.T b x i * L.T b y j) := by
    simp only [sector, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      transpose_apply, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Matrix.sum_apply]
  simp_rw [he]
  rw [Finset.sum_comm, inflate, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, L.frameSum, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, diag_apply]
  ring

lemma pushRound {p : V} {H : M} (ha : allowed p H) :
    ∃ (E : Gram X) (G : X → Gram X), E.PosSemidef ∧ (∀ b, (G b).PosSemidef) ∧
      E + ∑ b, G b = L.inflate p ∧
      L.inflate (step L.D p H) = E + ∑ b, phase b * G b * phase b := by
  refine ⟨L.inflate (p - diag H), L.sector H, L.inflatePSD (sub_nonneg.mpr ha.2),
    L.sectorPSD ha.1, ?_, ?_⟩
  · rw [L.sectorSum, ← L.inflateAdd, sub_add_cancel]
  · simp_rw [L.sectorPhase]
    rw [L.sectorSum, ← L.inflateAdd]
    congr 1
    unfold step delta
    abel

lemma push {G₀ : Gram X} (hg : L.inflate start = G₀) (t : ℕ) {p : V}
    (hp : p ∈ reach L.D t) : L.inflate p ∈ full G₀ t := by
  induction t generalizing p with
  | zero =>
    rw [reach, Set.mem_singleton_iff] at hp
    simp [full,hp,hg]
  | succ t ih =>
    rw [reach] at hp
    obtain ⟨q,hq,H,ha,rfl⟩ := hp
    obtain ⟨E,G,he,hG,heq,hnext⟩ := L.pushRound ha
    rw [full]
    exact ⟨E,G,he,hG,by rw [heq]; exact ih hq,hnext⟩

lemma pull {G₀ : Gram X} (hg : L.mass G₀ = start) (t : ℕ) {G : Gram X}
    (hG : G ∈ full G₀ t) : L.mass G ∈ reach L.D t := by
  induction t generalizing G with
  | zero =>
    rw [full, Set.mem_singleton_iff] at hG
    simp [hG, hg, reach]
  | succ t ih =>
    rw [full] at hG
    obtain ⟨E,H,he,hh,hpre,rfl⟩ := hG
    obtain ⟨ha,hst⟩ := L.compress E H he hh
    rw [reach]
    exact ⟨_, ih hpre, _, ha, hst⟩
end Levels
end PartialSearch

namespace PartialSearch
open Matrix Real

abbrev Item (k n : ℕ) := Fin k × Fin n
def globalMean (k n : ℕ) : Gram (Item k n) :=
  Matrix.of fun _ _ => 1 / ((n:ℝ)*k)
def blockMean (k n : ℕ) : Gram (Item k n) :=
  Matrix.of fun x y => if x.1 = y.1 then 1 / (n:ℝ) else 0
def proj (k n : ℕ) : I → Gram (Item k n) :=
  ![globalMean k n, blockMean k n - globalMean k n, 1 - blockMean k n]

def BlockRead {k n : ℕ} (G : Gram (Item k n)) :=
  ∀ x y : Item k n, x.1 ≠ y.1 → G x y = 0
def GramExact (k n t : ℕ) :=
  ∃ G ∈ full (globalMean k n) t, BlockRead G

section
variable {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
include hk hn

lemma meanIdentities :
    globalMean k n * globalMean k n = globalMean k n ∧
    blockMean k n * globalMean k n = globalMean k n ∧
    globalMean k n * blockMean k n = globalMean k n ∧
    blockMean k n * blockMean k n = blockMean k n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨?_,?_,?_,?_⟩
  · ext x y
    simp [Matrix.mul_apply, globalMean, nsmul_eq_mul]
    field_simp
  · ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [blockMean, globalMean, nsmul_eq_mul, ite_mul]
    field_simp
  · ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [blockMean, globalMean, nsmul_eq_mul, mul_ite]
    field_simp
  · ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [blockMean, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    by_cases h : x.1 = y.1
    · simp [h, nsmul_eq_mul]
      field_simp
    · simp [h]

lemma projOrth (i j : I) :
    proj k n i * proj k n j = if i = j then proj k n i else 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := meanIdentities hk hn
  fin_cases i <;> fin_cases j <;>
    simp [proj, Matrix.mul_sub, Matrix.sub_mul, h1,h2,h3,h4]

lemma querySquares :
    let r := query k ((n:ℝ)*k)
    r 0 ^ 2 = 1 / ((n:ℝ)*k) ∧ r 1 ^ 2 = ((k:ℝ)-1) / ((n:ℝ)*k) ∧
      r 2 ^ 2 = 1 - 1 / (n:ℝ) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp' : (0:ℝ) < n := by linarith
  have hq' : (0:ℝ) < k := by linarith
  have hs : speed k ^ 2 = (k:ℝ)-1 := Real.sq_sqrt (by linarith)
  have he := epsSq (mul_pos hp' hq')
  refine ⟨he, ?_, ?_⟩
  · change (speed k * eps ((n:ℝ)*k))^2 = _
    rw [mul_pow, hs, he]
    ring
  · change (√(1-(k:ℝ)*eps ((n:ℝ)*k)^2))^2 = _
    rw [he, show (k:ℝ) * (1 / ((n:ℝ)*k)) = 1 / (n:ℝ) by field_simp]
    exact Real.sq_sqrt (sub_nonneg.mpr ((div_le_iff₀ hp').mpr (by linarith)))

def levels : Levels (Item k n) where
  P := proj k n
  r := query k ((n:ℝ)*k)
  pos := by
    have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hq : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (0:ℝ) < n := by linarith
    have hk' : (0:ℝ) < k := by linarith
    have hne := (levelParameters hp hq).2.2.2.1
    obtain ⟨h0,h1,h2⟩ := querySquares hk hn
    intro i
    apply lt_of_le_of_ne (hne i)
    intro h
    have hz : query k ((n:ℝ)*k) i ^ 2 = 0 := by rw [← h]; norm_num
    fin_cases i
    · exact (show (0:ℝ) < 1 / ((n:ℝ)*k) by positivity).ne' (h0.symm.trans hz)
    · have : (0:ℝ) < (k:ℝ)-1 := by linarith
      exact (show (0:ℝ) < ((k:ℝ)-1) / ((n:ℝ)*k) by positivity).ne' (h1.symm.trans hz)
    · have : 0 < 1 - 1/(n:ℝ) := sub_pos.mpr ((div_lt_iff₀ hn').mpr (by linarith))
      exact this.ne' (h2.symm.trans hz)
  unit := (levelParameters (n := n) (K := k) (by exact_mod_cast hn)
    (by exact_mod_cast hk)).2.2.2.2
  sym := by
    intro i
    ext x y
    fin_cases i <;> simp [proj, blockMean, globalMean, Matrix.one_apply, eq_comm]
  orth := projOrth hk hn
  total := by simp [proj, Fin.sum_univ_succ]
  constant := by
    intro i x
    have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hq : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨h0,h1,h2⟩ := querySquares hk hn
    fin_cases i
    · exact h0.symm
    · simp [proj, blockMean, globalMean, h1]
      field_simp
    · simp [proj, blockMean, h2]

lemma initialMass : (levels hk hn).mass (globalMean k n) = start := by
  let L := levels hk hn
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ht : (L.P 0).trace = 1 := by
    change (globalMean k n).trace = _
    simp [Matrix.trace, globalMean, nsmul_eq_mul]
    field_simp
  ext i
  change (L.P i * L.P 0).trace = start i
  rw [L.orth]
  fin_cases i <;> simp [start, ht]

lemma firstDims :
    let L := levels hk hn
    let N : ℝ := Fintype.card (Item k n)
    N * L.r 0 ^ 2 = 1 ∧ N * L.r 1 ^ 2 = (k:ℝ) - 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨h0,h1,_⟩ := querySquares hk hn
  simp only [levels, Item, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, h0, h1]
  constructor <;> field_simp

lemma initialInflate : (levels hk hn).inflate start = globalMean k n := by
  rw [Levels.inflate, Fin.sum_univ_three, (firstDims hk hn).1]
  simp [start]
  rfl

lemma readMass {G : Gram (Item k n)} (h : BlockRead G) :
    (levels hk hn).mass G 1 = ((k:ℝ)-1) * (levels hk hn).mass G 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  change ((blockMean k n - globalMean k n) * G).trace =
    ((k:ℝ)-1) * (globalMean k n * G).trace
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.sub_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases he : y.1 = x.1
  · simp [globalMean, blockMean, he.symm]
    field_simp
  · simp [h y x he]

lemma inflateRead {p : V} (he : p 1 = ((k:ℝ)-1)*p 0) :
    BlockRead ((levels hk hn).inflate p) := by
  have hq : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hd : (k:ℝ)-1 ≠ 0 := by linarith
  intro x y hx
  have hxy : x ≠ y := fun h => hx (congrArg Prod.fst h)
  obtain ⟨h0,h1⟩ := firstDims hk hn
  rw [Levels.inflate, Fin.sum_univ_three, h0, h1, he, div_one, mul_div_cancel_left₀ _ hd]
  simp [levels, proj, blockMean, hx, hxy]

theorem exactReduction (t : ℕ) :
    GramExact k n t ↔ 0 ≤ F (reflM (query k ((n:ℝ)*k))) k t := by
  let L := levels hk hn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  change GramExact k n t ↔ 0 ≤ F L.D k t
  rw [scoreZero L.mirror hk']
  constructor
  · rintro ⟨G,hG,hr⟩
    exact ⟨L.mass G, L.pull (initialMass hk hn) t hG, readMass hk hn hr⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨L.inflate p, L.push (initialInflate hk hn) t hp, inflateRead hk hn he⟩
end
end PartialSearch
namespace PartialSearch.Two
open Matrix Real

/-! Two blocks. Work in the original level order and use a scalar
support inequality for the dual, with an explicit sum of squares. -/
def R (w : ℝ) : M :=
  !![(1+cos w)/2, (cos w-1)/2, -√2*sin w/2;
     (cos w-1)/2, (1+cos w)/2, -√2*sin w/2;
     -√2*sin w/2, -√2*sin w/2, -cos w]

def f (x : ℝ) : V := ![(1+cos x)/2, (cos x-1)/2, √2*sin x/2]
def localMass (x : ℝ) := diag (outer (f x))
def gap (p : V) := p 0 - p 1

lemma root : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)

lemma sym (w : ℝ) : (R w)ᵀ = R w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R]

lemma localGap (x : ℝ) : gap (localMass x) = cos x := by
  simp [localMass, gap, outer, f]
  ring

lemma localStep (x w : ℝ) :
    step (R w) (localMass x) (outer (f x)) = localMass (x+w) := by
  have hm : R w *ᵥ f x =
      ![(1+cos (x+w))/2, (cos (x+w)-1)/2, -√2*sin (x+w)/2] := by
    ext i
    fin_cases i <;> simp [R, f, mulVec, dotProduct, Fin.sum_univ_succ, cos_add, sin_add] <;>
      first | ring1 | linear_combination -(sin w*sin x/4) * root
  have hv : f x ᵥ* R w = R w *ᵥ f x := by rw [← mulVec_transpose, sym]
  rw [step, delta, localMass, show ∀ a b : V, a + (b-a) = b from fun a b => by abel, outer, mul_vecMulVec, vecMulVec_mul, hv, hm]
  ext i
  fin_cases i <;> simp [localMass, outer, f]
  ring

lemma localReach (w : ℝ) (t : ℕ) : localMass (t*w) ∈ reach (R w) t := by
  induction t with
  | zero =>
    rw [reach, Set.mem_singleton_iff]
    ext i
    fin_cases i <;> norm_num [localMass, outer, vecMulVec_apply, f, start]
  | succ t ih =>
    rw [reach, Nat.cast_succ, add_mul, one_mul]
    exact ⟨_,ih,outer (f (t*w)),⟨outerPSD _,le_rfl⟩,localStep _ _⟩

lemma gapStep (w : ℝ) (p : V) {H : M} (h : H.PosSemidef) :
    gap (step (R w) p H) =
      gap p + (cos w-1)*gap (diag H) - sin w * (√2 * (H 0 2 - H 1 2)) := by
  simp only [gap, step, delta, Pi.add_apply, Pi.sub_apply, diag_apply,
    Matrix.mul_apply, Fin.sum_univ_three, symmEntry h 0 1, symmEntry h 0 2, symmEntry h 1 2]
  simp [R]
  ring

lemma support (x : ℝ) {H : M} (h : H.PosSemidef) :
    cos x * gap (diag H) + sin x * (√2 * (H 0 2 - H 1 2)) ≤ H.trace := by
  let a := sin (x/2)
  let b := cos (x/2)
  have hu : a^2+b^2 = 1 := sin_sq_add_cos_sq _
  have hs : sin x = 2*a*b := by
    simpa only [show 2*(x/2) = x by ring, a, b] using sin_two_mul (x/2)
  have hc : cos x = 2*b^2-1 := by
    simpa only [show 2*(x/2) = x by ring, b] using cos_two_mul (x/2)
  have pos (z : V) : 0 ≤ z ⬝ᵥ (H *ᵥ z) := by simpa using h.dotProduct_mulVec_nonneg z
  have h1 := pos ![√2*a,0,-b]
  have h2 := pos ![0,√2*b,a]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, symmEntry h 0 2, symmEntry h 1 2] at h1 h2
  rw [hs,hc]
  simp [gap, Matrix.trace, Fin.sum_univ_succ]
  nlinarith only [h1,h2,congrArg (fun z => z * (a^2*H 0 0 + b^2*H 1 1)) root,
    congrArg (fun z => z * (2*H 0 0 + H 2 2)) hu]

lemma idleCoeff {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (ht : x+w ≤ π) :
    |sin (x+w) - sin x| ≤ sin w := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hw (by linarith)
  have ha := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hb := sin_nonneg_of_nonneg_of_le_pi (add_nonneg hx hw) ht
  have he : sin x = sin (x+w)*cos w - cos (x+w)*sin w := by
    rw [← sin_sub, add_sub_cancel_right]
  rw [abs_le]
  constructor
  · nlinarith only [he, mul_le_of_le_one_right hb (cos_le_one w),
      mul_le_of_le_one_left hs (show -cos (x+w) ≤ 1 by linarith [neg_one_le_cos (x+w)])]
  · rw [sin_add]
    nlinarith only [mul_le_of_le_one_right ha (cos_le_one w), mul_le_of_le_one_left hs (cos_le_one x)]

lemma supportStep {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (ht : x+w ≤ π)
    {p : V} {H : M} (ha : allowed p H) (hp : ∑ i, p i = 1) :
    sin (x+w) * gap p - sin x * gap (step (R w) p H) ≤ sin w := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hw (by linarith)
  have hidle : |gap p - gap (diag H)| ≤ 1 - H.trace := by
    simp [Fin.sum_univ_succ] at hp
    have h0 : H 0 0 ≤ p 0 := ha.2 0
    have h1 : H 1 1 ≤ p 1 := ha.2 1
    have h2 : H 2 2 ≤ p 2 := ha.2 2
    simp [gap, Matrix.trace, Fin.sum_univ_succ, abs_le]
    constructor <;> linarith
  have hi := (le_abs_self ((sin (x+w)-sin x) * (gap p-gap (diag H)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul (idleCoeff hx hw ht) hidle (abs_nonneg _) hs))
  have hq := mul_le_mul_of_nonneg_left (support x ha.1) hs
  rw [gapStep w p ha.1]
  rw [sin_add] at hi ⊢
  linarith only [hi,hq]

lemma allGaps {w : ℝ} (hw : 0 < w) (hm : Mirror (R w)) (t : ℕ) (ht : t*w < π)
    {p : V} (hp : p ∈ reach (R w) t) : cos (t*w) ≤ gap p := by
  induction t generalizing p with
  | zero =>
    rw [reach, Set.mem_singleton_iff] at hp
    simp [hp, start, gap]
  | succ t ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at ht ⊢
    rw [reach] at hp
    obtain ⟨q,hq,H,ha,rfl⟩ := hp
    have hstep := gapStep w q ha.1
    by_cases hz : t = 0
    · subst t
      rw [reach, Set.mem_singleton_iff] at hq
      subst q
      obtain ⟨he,_,hu⟩ := startOnly ha
      rw [hstep]
      conv_rhs => rw [he]
      simp [gap, outer, start]
      nlinarith [cos_le_one w]
    have hpos : 0 < (t:ℝ)*w := mul_pos (by positivity) hw
    have hlt : (t:ℝ)*w < π := by linarith
    have ha' := mul_le_mul_of_nonneg_left (ih hlt hq)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) ht.le)
    have hb := supportStep hpos.le hw.le ht.le ha (reachableMass hm hq).2
    have he : sin (t*w+w)*cos (t*w) - cos (t*w+w)*sin (t*w) = sin w := by
      rw [← sin_sub, add_sub_cancel_left]
    apply le_of_mul_le_mul_left _ (sin_pos_of_pos_of_lt_pi hpos hlt)
    linarith only [ha',hb,he]

theorem twoValue {w : ℝ} (hw : 0 < w) (hm : Mirror (R w)) (t : ℕ) (ht : t*w < π) :
    F (R w) 2 t = -cos (t*w) := by
  have hs (p : V) : score 2 p = -gap p := by rw [score_eq, gap]; ring
  have h := maximum hm 2 t
  apply le_antisymm
  · obtain ⟨p,hp,he⟩ := h.1
    rw [← he, hs]
    exact neg_le_neg (allGaps hw hm t ht hp)
  · exact h.2 ⟨_, localReach w t, by rw [hs, localGap]⟩
end PartialSearch.Two

namespace PartialSearch.Two
open Matrix Real

def beta (n : ℝ) := arcsin (eps n)
def depth (n : ℝ) := ⌈π / (4 * beta n)⌉₊
def V₂ := π / (4 * √2)

lemma angle {n : ℝ} (hn : 2 ≤ n) :
    0 < beta n ∧ beta n ≤ π/4 ∧ sin (beta n) = eps n := by
  have hp : 0 < n := by linarith
  have he : 0 < eps n := by unfold eps; positivity
  have hu : eps n ≤ √2 / 2 := by
    have hl : eps n ^ 2 ≤ 1/2 := by
      rw [epsSq hp]
      exact one_div_le_one_div_of_le (by norm_num) hn
    nlinarith [root, Real.sqrt_nonneg 2]
  have hu' : eps n ≤ 1 := by linarith [sqrt_two_lt_three_halves]
  have hi : eps n ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith,hu'⟩
  refine ⟨arcsin_pos.mpr he, ?_, sin_arcsin' hi⟩
  apply (arcsin_le_iff_le_sin hi (show π/4 ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)).mpr
  rwa [sin_pi_div_four]

lemma twoQuery {n : ℝ} (hn : 2 ≤ n) :
    query 2 (n*2) = ![√2*sin (beta n)/2, √2*sin (beta n)/2, cos (beta n)] := by
  have hp : 0 < n := by linarith
  have he : eps (n*2) = √2 * sin (beta n) / 2 := by
    rw [(angle hn).2.2, eps, eps, Real.sqrt_mul hp.le]
    field_simp
    nlinarith [root]
  have hs : speed 2 = 1 := by norm_num [speed]
  ext i
  fin_cases i
  · exact he
  · change speed 2 * eps (n*2) = _
    rw [hs, one_mul]
    exact he
  · change √(1-2*eps (n*2)^2) = cos (arcsin (eps n))
    rw [cos_arcsin, epsSq hp, epsSq (by positivity : 0 < n*2),
      show 2 * (1 / (n*2)) = 1/n by field_simp]

lemma reflection (x : ℝ) :
    reflM ![√2*sin x/2, √2*sin x/2, cos x] = R (2*x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflM, outer, R, cos_two_mul_eq_one_sub, sin_two_mul] <;>
    first | ring1 | linear_combination -(sin x ^ 2 / 2) * root
          | linear_combination -2 * sin_sq_add_cos_sq x

lemma actualValue {n : ℝ} (hn : 2 ≤ n) (t : ℕ) (ht : 2*t*beta n < π) :
    F (reflM (query 2 (n*2))) 2 t = -cos (2*t*beta n) := by
  have hm := reflMirror (levelParameters hn (by norm_num : (2:ℝ) ≤ 2)).2.2.2.2
  rw [twoQuery hn, reflection] at hm ⊢
  rw [show 2*(t:ℝ)*beta n = t*(2*beta n) by ring] at ht ⊢
  exact twoValue (by linarith [(angle hn).1]) hm t ht

lemma ceilRange {n : ℝ} (hn : 2 ≤ n) :
    π/2 ≤ 2*(depth n:ℝ)*beta n ∧ 2*(depth n:ℝ)*beta n < π := by
  obtain ⟨hp,hu,_⟩ := angle hn
  have hpos : 0 < 4*beta n := by positivity
  have hl : π ≤ (depth n:ℝ)*(4*beta n) := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hr : (depth n:ℝ) - 1 < π/(4*beta n) :=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
  have h := (lt_div_iff₀ hpos).mp hr
  constructor <;> linarith

theorem leastDepth {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {t | GramExact 2 n t} (depth n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have red (t : ℕ) : GramExact 2 n t ↔ 0 ≤ F (reflM (query 2 ((n:ℝ)*2))) 2 t := by
    simpa using exactReduction (by decide : 2 ≤ 2) hn t
  constructor
  · obtain ⟨hl,hu⟩ := ceilRange hn'
    change GramExact 2 n (depth n)
    rw [red, actualValue hn' _ hu]
    exact neg_nonneg.mpr (cos_nonpos_of_pi_div_two_le_of_le hl (by linarith [pi_pos]))
  · intro t ht
    change GramExact 2 n t at ht
    have hp := (angle hn').1
    apply Nat.ceil_le.mpr
    by_contra! h
    have hx := (lt_div_iff₀ (show 0 < 4*beta n by positivity)).mp h
    have hy : 2*(t:ℝ)*beta n < π/2 := by linarith
    rw [red, actualValue hn' _ (by linarith [pi_pos])] at ht
    have hz := cos_pos_of_mem_Ioo (x := 2*(t:ℝ)*beta n)
      ⟨by linarith [show 0 ≤ 2*(t:ℝ)*beta n by positivity,pi_pos],hy⟩
    linarith

lemma rounding {n : ℝ} (hn : 2 ≤ n) :
    V₂ * √(n*2) - 1.12 / √(n*2) ≤ (depth n:ℝ) ∧
    (depth n:ℝ) < V₂ * √(n*2) + 1 := by
  obtain ⟨hp,hu,hs⟩ := angle hn
  have hn' : 0 < n := by linarith
  have he : 0 < eps n := by unfold eps; positivity
  have hc : 0 < cos (beta n) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hv : 0 < V₂ := by unfold V₂; positivity
  have hV : 2*V₂ ≤ 1.12 := by
    have hroot : (1.41:ℝ) ≤ √2 := by nlinarith [root, Real.sqrt_nonneg 2]
    unfold V₂
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [pi_lt_d2]
  have hL : V₂ * √(n*2) = π/(4*eps n) := by
    rw [Real.sqrt_mul hn'.le, V₂, eps]
    field_simp
  have hub : π/(4*beta n) ≤ V₂ * √(n*2) := by
    rw [hL]
    have hsb := sin_le hp.le
    rw [hs] at hsb
    exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)
  have hlb : V₂ * √(n*2) * cos (beta n) ≤ π/(4*beta n) := by
    have ht := le_tan hp.le (show beta n < π/2 by linarith [pi_pos])
    rw [tan_eq_sin_div_cos, hs, le_div_iff₀ hc] at ht
    rw [hL, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht pi_pos.le]
  have he1 : 1 - cos (beta n) ≤ 1/n := by
    have h := sin_sq_add_cos_sq (beta n)
    rw [hs,epsSq hn'] at h
    nlinarith [cos_le_one (beta n)]
  have herr : V₂ * √(n*2) * (1 - cos (beta n)) ≤ 1.12 / √(n*2) := by
    calc
      _ ≤ V₂ * √(n*2) * (1/n) := mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = 2*V₂ / √(n*2) := by
        rw [eq_div_iff (by positivity : √(n*2) ≠ 0)]
        calc
          _ = V₂ * (√(n*2))^2 / n := by ring
          _ = _ := by rw [Real.sq_sqrt (by positivity)]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hV (by positivity)
  constructor
  · exact (by linarith only [herr,hlb] : _ ≤ π/(4*beta n)).trans (Nat.le_ceil _)
  · exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ π/(4*beta n))).trans_le
      (add_le_add hub le_rfl)

theorem ktwo {n : ℕ} (hn : 2 ≤ n) :
    beta n = arcsin (√(2 / ((n:ℝ)*2))) ∧
    (∀ t : ℕ, 2*t*beta n < π →
      F (reflM (query 2 ((n:ℝ)*2))) 2 t = -cos (2*t*beta n)) ∧
    IsLeast {t | GramExact 2 n t} ⌈π/(4*beta n)⌉₊ ∧
    V₂ * √((n:ℝ)*2) - 1.12/√((n:ℝ)*2) ≤ (depth n:ℝ) ∧
    (depth n:ℝ) < V₂ * √((n:ℝ)*2) + 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  exact ⟨by rw [beta, eps, show 2/((n:ℝ)*2) = 1/(n:ℝ) by field_simp,
    Real.sqrt_div (by norm_num), Real.sqrt_one], actualValue hn', leastDepth hn, rounding hn'⟩

end PartialSearch.Two

namespace PartialSearch.Quantum
open Matrix WithLp
open scoped InnerProductSpace

/-! Operational realization of the Gram program. A free operation acts by
one complex linear isometry on the span of the current input states. -/
variable {X E B : Type} [Fintype X] [DecidableEq X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

abbrev states (u : X → E) := LinearMap.range (Fintype.linearCombination ℂ u)
def state (u : X → E) (i : X) : states u :=
  (Fintype.linearCombination ℂ u).rangeRestrict (Pi.single i 1)

lemma state_val (u : X → E) (i : X) : (state u i : E) = u i := by
  change Fintype.linearCombination ℂ u (Pi.single i 1) = _
  simp

/-- Countable Kraus outcomes kept in orthogonal record subspaces of B.
The operators may act on all previously recorded outcomes. The input
span is finite dimensional, even when the ambient workspace is not. -/
def Free (u : X → E) (v : X → B) : Prop :=
  ∃ (J : Type) (_ : Countable J) (K : J → states u →ₗ[ℂ] B),
    (∀ i j, i ≠ j → ∀ x y, ⟪K i x,K j y⟫_ℂ = 0) ∧
    (∀ x, HasSum (fun j => ‖K j x‖^2) (‖x‖^2)) ∧
    (∀ x, Summable (fun j => K j x)) ∧
    ∀ i, (∑' j, K j (state u i)) = v i

theorem instrument (u : X → E) (v : X → B) :
    Free u v ↔ ∃ W : states u →ₗᵢ[ℂ] B, ∀ i, W (state u i) = v i := by
  constructor
  · rintro ⟨J,_,K,ho,hp,hs,he⟩
    let W : states u →ₗ[ℂ] B := {
      toFun := fun x => ∑' j, K j x
      map_add' := by
        intro x y
        simp only [map_add]
        exact (hs x).tsum_add (hs y)
      map_smul' := by
        intro c x
        simp only [map_smul, RingHom.id_apply]
        exact (hs x).tsum_const_smul c }
    have hw (x : states u) : ‖W x‖ = ‖x‖ := by
      have hf (s : Finset J) : ‖∑ j ∈ s, K j x‖^2 = ∑ j ∈ s, ‖K j x‖^2 := by
        classical
        have hh : ⟪∑ j ∈ s, K j x, ∑ j ∈ s, K j x⟫_ℂ =
            ∑ j ∈ s, ⟪K j x,K j x⟫_ℂ := by
          rw [sum_inner]
          apply Finset.sum_congr rfl
          intro j hj
          rw [inner_sum, Finset.sum_eq_single_of_mem j hj]
          intro i _ hne
          exact ho j i hne.symm x x
        have hnorm (z : B) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
        simpa only [Complex.re_sum, hnorm] using congrArg Complex.re hh
      have ht : Filter.Tendsto (fun s : Finset J => ∑ j ∈ s, K j x) Filter.atTop
          (nhds (W x)) := (hs x).hasSum
      have ht' := ht.norm.pow 2
      have heq : (fun s : Finset J => ‖∑ j ∈ s, K j x‖^2) = (fun s => ∑ j ∈ s, ‖K j x‖^2) :=
        funext hf
      change Filter.Tendsto (fun s : Finset J => ‖∑ j ∈ s, K j x‖^2) Filter.atTop
        (nhds (‖W x‖^2)) at ht'
      rw [heq] at ht'
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tendsto_nhds_unique ht' (hp x))
    exact ⟨⟨W,hw⟩,he⟩
  · rintro ⟨W,hw⟩
    refine ⟨Unit,inferInstance, fun _ => W.toLinearMap, ?_, ?_, ?_, ?_⟩
    · intro i j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro x
      simp
    · intro x
      exact (hasSum_fintype _).summable
    · intro i
      simpa using hw i

theorem free_iff (u : X → E) (v : X → B) :
    Free u v ↔ ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ := by
  rw [instrument]
  constructor
  · rintro ⟨W,h⟩ i j
    rw [← h, ← h, W.inner_map_map]
    change _ = ⟪(state u i : E), (state u j : E)⟫_ℂ
    rw [state_val,state_val]
  intro h
  let U := Fintype.linearCombination ℂ u
  let V' := Fintype.linearCombination ℂ v
  have he : Matrix.gram ℂ u = Matrix.gram ℂ v := Matrix.ext h
  have hinner (x y : X → ℂ) : ⟪V' x,V' y⟫_ℂ = ⟪U x,U y⟫_ℂ := by
    simp only [V',U,Fintype.linearCombination_apply, ← Matrix.star_dotProduct_gram_mulVec, he]
  obtain ⟨g,hg⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  have hg' (x : states u) : U (g x) = (x : E) :=
    congrArg Subtype.val (LinearMap.congr_fun hg x)
  have hi (x y : states u) : ⟪(V'.comp g) x, (V'.comp g) y⟫_ℂ = ⟪x,y⟫_ℂ := by
    change ⟪V' (g x),V' (g y)⟫_ℂ = ⟪(x : E),(y : E)⟫_ℂ
    rw [hinner, hg', hg']
  refine ⟨(V'.comp g).isometryOfInner hi, fun i => ?_⟩
  change V' (g (state u i)) = v i
  have hz : U (g (state u i) - Pi.single i 1) = 0 := by
    rw [map_sub,hg',state_val]
    simp [U]
  have hzero := hinner (g (state u i) - Pi.single i 1) (g (state u i) - Pi.single i 1)
  rw [hz, inner_zero_left, inner_self_eq_zero, map_sub, sub_eq_zero] at hzero
  rw [hzero]
  simp [V']

def realGram (u : X → E) : Gram X := Matrix.of fun i j => (⟪u i,u j⟫_ℂ).re

omit [DecidableEq X] in
lemma realPSD (u : X → E) : (realGram u).PosSemidef := by
  let := InnerProductSpace.rclikeToReal ℂ E
  exact Matrix.posSemidef_gram ℝ u

open scoped MatrixOrder in
lemma vectors {G : Gram X} (h : G.PosSemidef) :
    ∃ u : X → EuclideanSpace ℂ X, ∀ i j, ⟪u i,u j⟫_ℂ = (G i j : ℂ) := by
  obtain ⟨A,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i => toLp 2 (fun k => (A k i : ℂ)), fun i j => ?_⟩
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, star_eq_conjTranspose, Matrix.mul_apply, mul_comm]

/-- The empty summand collects all + marker components. The remaining
summands are the address spaces with marker -. -/
abbrev Reg (X E : Type) := PiLp 2 (fun _ : Option X => E)

def oracle (u : X → Reg X E) (x : X) : Reg X E :=
  toLp 2 (fun b => if b = some x then -(u x b) else u x b)

omit [DecidableEq X] in
lemma regInner (u : X → Reg X E) (i j : X) :
    ⟪u i, u j⟫_ℂ = ⟪u i none,u j none⟫_ℂ + ∑ b, ⟪u i (some b),u j (some b)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_option]

lemma oracleInner (u : X → Reg X E) (i j : X) :
    ⟪oracle u i, oracle u j⟫_ℂ = ⟪u i none,u j none⟫_ℂ +
      ∑ b, (if i = b then (-1:ℂ) else 1) * ⟪u i (some b),u j (some b)⟫_ℂ *
        (if j = b then (-1:ℂ) else 1) := by
  rw [regInner]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hi : i = b <;> by_cases hj : j = b <;>
    simp_all [oracle, eq_comm]

lemma realSplit (u : X → Reg X E) :
    let G := fun s => realGram (fun x => u x s)
    realGram u = G none + ∑ b, G (some b) ∧
    realGram (oracle u) = G none + ∑ b, phase b * G (some b) * phase b := by
  constructor
  · ext i j
    simp [realGram, regInner, Matrix.sum_apply]
  · ext i j
    simp only [realGram, of_apply, oracleInner, Complex.add_re, Complex.re_sum,
      Matrix.add_apply, Matrix.sum_apply, phase, mul_diagonal, diagonal_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp

def matchesGram (u : X → E) (G : Gram X) : Prop :=
  ∀ i j, ⟪u i,u j⟫_ℂ = (G i j : ℂ)

lemma makeRound (A : Gram X) (H : X → Gram X) (ha : A.PosSemidef)
    (hh : ∀ b, (H b).PosSemidef) :
    ∃ u : X → Reg X (EuclideanSpace ℂ X),
      matchesGram u (A + ∑ b, H b) ∧
      matchesGram (oracle u) (A + ∑ b, phase b * H b * phase b) := by
  obtain ⟨a,hA⟩ := vectors ha
  choose v hv using fun b => vectors (hh b)
  let u : X → Reg X (EuclideanSpace ℂ X) :=
    fun i => toLp 2 (fun s => Option.elim s (a i) (fun b => v b i))
  refine ⟨u,fun i j => ?_,fun i j => ?_⟩
  · rw [regInner]
    simp [u, hA, hv, Matrix.sum_apply]
  · rw [oracleInner]
    simp only [u, Option.elim_none, Option.elim_some, hA, hv,
      Matrix.add_apply, Matrix.sum_apply, Complex.ofReal_add, Complex.ofReal_sum,
      phase, mul_diagonal, diagonal_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp

end PartialSearch.Quantum

namespace PartialSearch.Quantum
open Matrix WithLp
open scoped InnerProductSpace

variable {k n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Vectors are divided by √N throughout so that the initial Gram matrix has trace 1. -/
def run (k n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → Set (Item k n → Reg (Item k n) E)
  | 0 => {u | (∀ i j, u i = u j) ∧ ∀ i, ‖u i‖^2 = 1/((n:ℝ)*k)}
  | t+1 => {v | ∃ u ∈ run k n E t, ∃ w : Item k n → Reg (Item k n) E, Free u w ∧ oracle w = v}

def readout (u : Item k n → E) : Prop :=
  ∃ w : Item k n → PiLp 2 (fun _ : Fin k => E), Free u w ∧
    ∀ i j, j ≠ i.1 → w i j = 0

lemma readout_iff (u : Item k n → E) :
    readout u ↔ ∀ i j : Item k n, i.1 ≠ j.1 → ⟪u i,u j⟫_ℂ = 0 := by
  constructor
  · rintro ⟨w,h,ho⟩ i j hij
    rw [(free_iff u w).mp h, PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = i.1
    · rw [ho j b (by rw [hb]; exact hij), inner_zero_right]
    · rw [ho i b hb, inner_zero_left]
  intro hu
  let w : Item k n → PiLp 2 (fun _ : Fin k => E) :=
    fun i => toLp 2 (fun j => if j = i.1 then u i else 0)
  refine ⟨w,(free_iff _ _).mpr ?_,fun i j h => by simp [w,h]⟩
  intro i j
  rw [PiLp.inner_apply]
  simp only [w]
  rw [Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _)]
  · by_cases h : i.1 = j.1
    · simp [h]
    · simp [h,hu i j h]
  · intro b _ hb
    simp [hb]

lemma runGram {t : ℕ} {u : Item k n → Reg (Item k n) E} (h : u ∈ run k n E t) :
    realGram u ∈ full (globalMean k n) t := by
  induction t generalizing u with
  | zero =>
    rw [run] at h
    rw [full, Set.mem_singleton_iff]
    ext i j
    change (⟪u i,u j⟫_ℂ).re = 1/((n:ℝ)*k)
    rw [h.1 i j, ← h.2 j]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  | succ t ih =>
    rw [run] at h
    obtain ⟨v,hv,w,hf,rfl⟩ := h
    have he : realGram w = realGram v := by
      ext i j
      exact congrArg Complex.re ((free_iff v w).mp hf i j).symm
    rw [full]
    obtain ⟨hpre,hpost⟩ := realSplit w
    exact ⟨_,_,realPSD _,fun _ => realPSD _,by rw [← hpre, he]; exact ih hv,hpost⟩

lemma runOfGram (hk : 2 ≤ k) (hn : 2 ≤ n) {t : ℕ} {G : Gram (Item k n)}
    (h : G ∈ full (globalMean k n) t) :
    ∃ u ∈ run k n (EuclideanSpace ℂ (Item k n)) t, matchesGram u G := by
  induction t generalizing G with
  | zero =>
    rw [full, Set.mem_singleton_iff] at h
    subst G
    have hg : (globalMean k n).PosSemidef := (levels hk hn).psd 0
    obtain ⟨u,hg',_⟩ := makeRound _ (fun _ => 0) hg (fun _ => PosSemidef.zero)
    simp only [Finset.sum_const_zero, add_zero] at hg'
    refine ⟨u,?_,hg'⟩
    rw [run]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ, inner_sub_left, inner_sub_right,
        inner_sub_right, hg', hg', hg', hg']
      simp [globalMean]
    · have hi := congrArg Complex.re (hg' i i)
      rw [Complex.ofReal_re] at hi
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (u i)).symm.trans hi
  | succ t ih =>
    rw [full] at h
    obtain ⟨A,H,ha,hh,hpre,rfl⟩ := h
    obtain ⟨u,hu,hug⟩ := ih hpre
    obtain ⟨w,hw,hw'⟩ := makeRound A H ha hh
    rw [run]
    refine ⟨oracle w, ⟨u,hu,w,?_,rfl⟩,hw'⟩
    exact (free_iff _ _).mpr (fun i j => (hug i j).trans (hw i j).symm)

def Exact (k n t : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E),
    ∃ u ∈ run k n E t, readout u

theorem gramEquivalence (hk : 2 ≤ k) (hn : 2 ≤ n) (t : ℕ) :
    Exact k n t ↔ GramExact k n t := by
  constructor
  · rintro ⟨E,hE,hI,u,hu,hr⟩
    let _ := hE
    let _ := hI
    refine ⟨_, runGram hu, fun i j hij => ?_⟩
    simp [realGram, (readout_iff u).mp hr i j hij]
  · rintro ⟨G,hg,hr⟩
    obtain ⟨u,hu,he⟩ := runOfGram hk hn hg
    refine ⟨EuclideanSpace ℂ (Item k n),inferInstance,inferInstance,u,hu,(readout_iff u).mpr ?_⟩
    intro i j hij
    rw [he, hr i j hij, Complex.ofReal_zero]

theorem reduction (hk : 2 ≤ k) (hn : 2 ≤ n) (t : ℕ) :
    Exact k n t ↔ 0 ≤ F (reflM (query k ((n:ℝ)*k))) k t :=
  (gramEquivalence hk hn t).trans (exactReduction hk hn t)

theorem twoDepth (hn : 2 ≤ n) : IsLeast {t | Exact 2 n t} (Two.depth n) := by
  have h : {t | Exact 2 n t} = {t | GramExact 2 n t} := by
    ext t
    exact gramEquivalence le_rfl hn t
  rw [h]
  exact Two.leastDepth hn

end PartialSearch.Quantum

namespace PartialSearch.Quantum
open Matrix WithLp
open scoped InnerProductSpace

/-! Expected cost. After a query the isometry splits the state into
orthogonal live and halted registers. The halted part has an exact readout. -/
variable {X E : Type} [Fintype X] [DecidableEq X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {k n : ℕ}

def splitState (u h : X → E) (x : X) : PiLp 2 (fun _ : Bool => E) :=
  toLp 2 fun b => if b then h x else u x

lemma freeReal {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {u : X → E} {v : X → B} (h : Free u v) : realGram u = realGram v := by
  ext i j
  exact congrArg Complex.re ((free_iff u v).mp h i j)

omit [Fintype X] [DecidableEq X] in
lemma splitGram (u h : X → E) :
    realGram (splitState u h) = realGram u + realGram h := by
  ext i j
  simp only [realGram, of_apply, PiLp.inner_apply, Fintype.sum_bool, Matrix.add_apply]
  simp [splitState, add_comm]

lemma massNonneg (L : Levels X) (u : X → E) : 0 ≤ L.mass (realGram u) :=
  fun i => tracePSD (L.psd i) (realPSD u)

lemma massAlive (L : Levels X) (u : X → E) :
    alive (L.mass (realGram u)) = ∑ x, ‖u x‖^2 := by
  unfold alive Levels.mass
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, L.total, one_mul]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) (u i)

lemma readCone (hk : 2 ≤ k) (hn : 2 ≤ n) {u : Item k n → E} (hr : readout u) :
    haltCone k ((levels hk hn).mass (realGram u)) := by
  have hs : BlockRead (realGram u) := by
    intro i j hij
    simp [realGram, (readout_iff u).mp hr i j hij]
  have hp := massNonneg (levels hk hn) u
  refine ⟨_,_,hp 0,hp 2,?_⟩
  ext i
  fin_cases i
  · rfl
  · exact readMass hk hn hs
  · rfl

abbrev Live (k n : ℕ) (E : Type) := Item k n → Reg (Item k n) E

/-- c bounds the expected number of calls at every input. The 1/N
normalization is already included in the squared norms. -/
structure LasVegas (u : ℕ → Live k n E) (c : ℝ) : Prop where
  init : u 0 ∈ run k n E 0
  next : ∀ t, ∃ w h : Live k n E, Free (u t) w ∧
    Free (oracle w) (splitState (u (t+1)) h) ∧ readout h
  expected : ∀ x, ∃ a : ℝ, HasSum (fun t => ‖u t x‖^2) a ∧ a ≤ c / ((n:ℝ)*k)

lemma liveRound (hk : 2 ≤ k) (hn : 2 ≤ n) {u : ℕ → Live k n E} {c : ℝ}
    (hu : LasVegas u c) (t : ℕ) :
    let L := levels hk hn
    let p := fun t => L.mass (realGram (u t))
    ∃ H g, allowed (p t) H ∧ haltCone k g ∧ g ≤ step L.D (p t) H ∧
      p (t+1) = step L.D (p t) H - g := by
  let L := levels hk hn
  obtain ⟨w,h,hpre,hpost,hr⟩ := hu.next t
  obtain ⟨hs,hq⟩ := realSplit w
  have he := (freeReal hpre).trans hs
  have he' := (freeReal hpost).symm.trans hq
  rw [splitGram] at he'
  let G := fun s => realGram (fun x => w x s)
  have hc := L.compress (G none) (fun b => G (some b)) (realPSD _) (fun _ => realPSD _)
  dsimp only [G, L] at hc ⊢
  rw [← he, ← he', Levels.massAdd] at hc
  refine ⟨_,_,hc.1,readCone hk hn hr,?_,?_⟩
  · rw [hc.2]
    exact le_add_of_nonneg_left (massNonneg L _)
  · rw [hc.2,add_sub_cancel_right]

lemma expectedBound (hk : 2 ≤ k) (hn : 2 ≤ n) {u : ℕ → Live k n E} {c : ℝ}
    (hu : LasVegas u c) {y : ℕ → V} (hy : LVCertificate (levels hk hn).D k y) :
    y 0 0 ≤ c := by
  let L := levels hk hn
  let p := fun t => L.mass (realGram (u t))
  choose a ha hb using hu.expected
  have hsum : HasSum (fun t => alive (p t)) (∑ x, a x) := by
    simp only [p,massAlive]
    exact hasSum_sum (fun x _ => ha x)
  have hcost : ∑ x, a x ≤ c := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hb x)).trans ?_
    simp [Item,nsmul_eq_mul]
    field_simp
    exact le_rfl
  have hp : LVRun L.D k p := by
    refine ⟨?_,liveRound hk hn hu,hsum.summable⟩
    have hi := runGram hu.init
    rw [full,Set.mem_singleton_iff] at hi
    unfold p
    rw [hi, initialMass hk hn]
  exact (lvBound hp hy).trans (hsum.tsum_eq.le.trans hcost)

/-- The infimum is in the extended reals, so no existence premise is
needed. Bounding the worst input cost by a real c restricts to finite costs. -/
def expectedOpt (k n : ℕ) : EReal :=
  sInf {z | ∃ (c : ℝ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (u : ℕ → Live k n E), LasVegas u c ∧ z = (c : EReal)}

theorem lasVegasDual (hk : 2 ≤ k) (hn : 2 ≤ n) {y : ℕ → V}
    (hy : LVCertificate (reflM (query k ((n:ℝ)*k))) k y) :
    (y 0 0 : EReal) ≤ expectedOpt k n := by
  apply le_sInf
  rintro _ ⟨c,E,hE,hI,u,hu,rfl⟩
  let _ := hE
  let _ := hI
  exact EReal.coe_le_coe (expectedBound hk hn hu hy)

end PartialSearch.Quantum

namespace PartialSearch
open Matrix Real

/-! Link the explicit address triple to the input-space projectors. -/
namespace Levels
variable {X : Type} [Fintype X] [DecidableEq X] (L : Levels X)

lemma orthoT (b : X) : (L.T b)ᵀ * L.T b = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply, T, of_apply, col, div_mul_div_comm, ← Finset.sum_div]
  have he : ∑ x, L.P i x b * L.P j x b = (L.P i * L.P j) b b := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun x _ => by rw [L.symEntry i b x])
  rw [he, L.orth, Matrix.one_apply]
  split
  · rename_i h
    subst j
    rw [L.constant, sq, div_self (mul_ne_zero (L.pos i).ne' (L.pos i).ne')]
  · simp

lemma selectT (b : X) (i j : I) (x : X) :
    (L.P i * L.T b) x j = if i = j then L.T b x i else 0 := by
  simp only [Matrix.mul_apply, T, of_apply, col, ← mul_div_assoc, ← Finset.sum_div]
  rw [← Matrix.mul_apply, L.orth]
  split
  · rename_i h
    subst j
    rfl
  · simp

lemma rotateT (b : X) (C : M) (i : I) :
    (L.T b * C)ᵀ * L.P i * (L.T b * C) = outer (C i) := by
  have he : (L.T b)ᵀ * L.P i * L.T b =
      Matrix.of (fun j l => (if j = i then (1:ℝ) else 0) * (if i = l then 1 else 0)) := by
    rw [Matrix.mul_assoc]
    ext j l
    rw [Matrix.mul_apply, of_apply]
    simp only [L.selectT]
    have ht := congrArg (fun A : M => A j i) (L.orthoT b)
    simp only [Matrix.mul_apply, Matrix.one_apply] at ht
    by_cases h : i = l
    · simp only [ite_eq_left h, mul_one]
      exact ht
    · simp [h]
  rw [transpose_mul, Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc _ _ C, Matrix.mul_assoc Cᵀ, he]
  ext j l
  simp [outer, vecMulVec_apply, Matrix.mul_apply, ite_mul, mul_ite]

end Levels

def triple {k n : ℕ} (b : Item k n) : Matrix (Item k n) I ℝ :=
  Matrix.of fun x => ![if x = b then 1 else 0,
    if x.1 = b.1 ∧ x ≠ b then eps ((n:ℝ)-1) else 0,
    if x.1 = b.1 then 0 else eps ((n:ℝ)*k-n)]

def Cmat (k n : ℕ) :=
  basis (eps n) (√(1-1/(n:ℝ))) (eps k) (speed k * eps k)

lemma normFactors {n k : ℝ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    eps (n-1) * √(1-1/n) = eps n ∧
    eps (n*k-n) * (speed k * eps k) = eps (n*k) := by
  have hn' : 0 < n := by linarith
  have h1 : 0 < n-1 := by linarith
  have h2 : 0 < k-1 := by linarith
  constructor
  · rw [show 1-1/n = (n-1)/n by field_simp, Real.sqrt_div h1.le]
    unfold eps
    field_simp
  · unfold eps speed
    rw [show n*k-n = n*(k-1) by ring, Real.sqrt_mul hn'.le, Real.sqrt_mul hn'.le]
    field_simp

section
variable {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
include hk hn

lemma tripleFrame (b : Item k n) : triple b * (Cmat k n)ᵀ = (levels hk hn).T b := by
  let L := levels hk hn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := normFactors hn' hk'
  rw [one_div] at h₁
  have hr : (fun i => Cmat k n i 0) = L.r := (levelParameters hn' hk').2.2.1
  have hr0 : eps n * eps k = L.r 0 := congrFun hr 0
  have hr1 : eps n * (speed k * eps k) = L.r 1 := congrFun hr 1
  have hr2 : √(1 - 1/(n:ℝ)) = L.r 2 := congrFun hr 2
  have he : L.r 0 ^ 2 = 1/((n:ℝ)*k) := (querySquares hk hn).1
  have ha : eps n ^ 2 = 1/(n:ℝ) := epsSq (by linarith)
  ext x i
  change (triple b * (Cmat k n)ᵀ) x i = L.P i x b / L.r i
  rw [eq_div_iff (L.pos i).ne', Matrix.mul_apply, Fin.sum_univ_three]
  by_cases h : x = b
  · subst x
    have hh : Cmat k n i 0 = L.r i := congrFun hr i
    simp [triple, hh, L.constant, sq]
  by_cases hx : x.1 = b.1
  · have hp (j : I) (hj : j ≠ 2) : L.P j x b = L.r j ^ 2 := by
      rw [← L.constant j b]
      fin_cases j <;> simp [L, levels, proj, globalMean, blockMean, hx] at hj ⊢
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl|rfl|rfl
    · rw [hp 0 (by decide)]
      simp [triple, hx, h, Cmat, basis]
      linear_combination eps k * L.r 0 * h₁ + L.r 0 * hr0
    · rw [hp 1 (by decide)]
      simp [triple, hx, h, Cmat, basis]
      linear_combination (speed k * eps k) * L.r 1 * h₁ + L.r 1 * hr1
    · have hz : L.P 2 x b = -(1/(n:ℝ)) := by
        simp [L, levels, proj, blockMean, h, hx]
      rw [hz, ← hr2]
      simp [triple, hx, h, Cmat, basis]
      linear_combination eps n*h₁ + ha
  · have hp0 : L.P 0 x b = L.r 0 ^ 2 := he.symm
    have hp1 : L.P 1 x b = -(L.r 0 ^ 2) := by
      rw [he]
      simp [L, levels, proj, globalMean, blockMean, hx]
    have hp2 : L.P 2 x b = 0 := by simp [L, levels, proj, blockMean, hx, h]
    have hd : eps ((n:ℝ)*k-n) * (speed k * eps k) = L.r 0 := h₂
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl|rfl|rfl
    · rw [hp0]
      simp [triple, hx, h, Cmat, basis]
      linear_combination L.r 0 * hd
    · rw [hp1]
      simp [triple, hx, h, Cmat, basis]
      linear_combination -(eps ((n:ℝ)*k-n)*eps k) * hr1 + L.r 0 * hd +
          (eps ((n:ℝ)*k-n)*(speed k*eps k)) * hr0
    · rw [hp2]
      simp [triple, hx, h, Cmat, basis]

theorem tripleRestriction (b : Item k n) :
    (triple b)ᵀ * triple b = 1 ∧
    ∀ i, (triple b)ᵀ * proj k n i * triple b =
      Q (eps n) (√(1-1/(n:ℝ))) (eps k) (speed k * eps k) i := by
  let L := levels hk hn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hab,hcd,_⟩ := levelParameters hn' hk'
  have hc : (Cmat k n)ᵀ * Cmat k n = 1 := mul_eq_one_comm.mp (basisOrth hab hcd)
  have ht : triple b = L.T b * Cmat k n := by
    rw [← tripleFrame hk hn b, Matrix.mul_assoc, hc, Matrix.mul_one]
  rw [ht]
  constructor
  · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (L.T b)ᵀ, L.orthoT,
      mul_one, hc]
  · intro i
    rw [Qouter hab hcd]
    exact L.rotateT b (Cmat k n) i
end
end PartialSearch

namespace PartialSearch.Paper
open Matrix Real

/-! The program and the dual in the address triple, before diagonalization. -/
def P (k n : ℕ) := Q (eps n) (√(1-1/(n:ℝ))) (eps k) (speed k * eps k)
def D : M := diagonal ![-1,1,1]
def D' (k n : ℕ) := reflM (query k ((n:ℝ)*k))
def m (k n : ℕ) (H : M) : V := fun i => (P k n i * H).trace
def A (k n : ℕ) (H : M) : V := fun i =>
  ((D * P k n i * D - P k n i) * H).trace
def schedules (k n : ℕ) : ℕ → Set V
  | 0 => {start}
  | t+1 => {q | ∃ p ∈ schedules k n t, ∃ H : M, H.PosSemidef ∧
      m k n H ≤ p ∧ p + A k n H = q}
def value (k n t : ℕ) := sSup (score k '' schedules k n t)
def weighted (k n : ℕ) (z : V) : M := ∑ i, z i • P k n i
def Y (k n : ℕ) (z : V) : M := ∑ i, z i • (D * P k n i * D - P k n i)
def certificate (k n t : ℕ) (l v : V) : Prop :=
  (0 ≤ l ∧ (weighted k n l - Y k n v).PosSemidef) ∨
  (t = 0 ∧ 0 ≤ l 0 ∧ Cmat k n 0 ⬝ᵥ (Y k n v *ᵥ Cmat k n 0) ≤ l 0)

lemma addressFlip : D = reflM start := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, reflM, outer, vecMulVec_apply, start, diagonal_apply]

variable {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
include hk hn

lemma basisFacts :
    Cmat k n * (Cmat k n)ᵀ = 1 ∧
    (∀ i, P k n i = outer (Cmat k n i)) ∧ change (Cmat k n) D = D' k n := by
  obtain ⟨ha,hb,he,_⟩ := levelParameters (n := n) (K := k)
    (by exact_mod_cast hn) (by exact_mod_cast hk)
  have hc : Cmat k n * (Cmat k n)ᵀ = 1 := basisOrth ha hb
  refine ⟨hc, Qouter ha hb, ?_⟩
  rw [addressFlip, changeRefl hc]
  exact congrArg reflM he

lemma equivalent (t : ℕ) : schedules k n t = reach (D' k n) t := by
  obtain ⟨hc,hp,hd⟩ := basisFacts hk hn
  have hm (H : M) : m k n H = diag (change (Cmat k n) H) := by
    ext i
    rw [m, hp, traceRow]
    rfl
  have ha (H : M) : A k n H = delta (D' k n) (change (Cmat k n) H) := by
    ext i
    rw [A, hp, changeDelta hc, hd]
  induction t with
  | zero => rw [schedules, reach]
  | succ t ih =>
    rw [schedules, reach, ih]
    ext q
    constructor
    · rintro ⟨p,hp',H,hh,hb,rfl⟩
      rw [hm] at hb
      exact ⟨p,hp',_,⟨psdChange hh _,hb⟩,by rw [ha]; rfl⟩
    · rintro ⟨p,hp',H,⟨hh,hb⟩,rfl⟩
      obtain ⟨G,hg,rfl⟩ := (coneBijection hc).2.2 hh
      exact ⟨p,hp',G,hg,by rwa [hm],by rw [ha]; rfl⟩

lemma valueEq (t : ℕ) : value k n t = F (D' k n) k t := by
  rw [value, equivalent hk hn, F]

lemma changeWeighted (z : V) : change (Cmat k n) (weighted k n z) = diagonal z := by
  obtain ⟨hc,hp,_⟩ := basisFacts hk hn
  let C := Cmat k n
  have he : weighted k n z = Cᵀ * diagonal z * C := by
    ext i j
    simp only [weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hp, outer, vecMulVec_apply]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_diagonal,transpose_apply]
    unfold C
    ring
  change C * weighted k n z * Cᵀ = _
  have hh : C * Cᵀ = 1 := hc
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hh, one_mul, Matrix.mul_assoc, hh, mul_one]

lemma changeY (z : V) : change (Cmat k n) (Y k n z) =
    D' k n * diagonal z * D' k n - diagonal z := by
  obtain ⟨hc,_,hd⟩ := basisFacts hk hn
  have ht := mul_eq_one_comm.mp hc
  have h (X Z : M) : change (Cmat k n) (X*Z) =
      change (Cmat k n) X * change (Cmat k n) Z := by
    unfold change
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Cmat k n)ᵀ (Cmat k n),ht,one_mul]
  have he : Y k n z = D * weighted k n z * D - weighted k n z := by
    simp only [Y, weighted, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub,Finset.sum_sub_distrib]
  have hs (X Z : M) : change (Cmat k n) (X-Z) =
      change (Cmat k n) X - change (Cmat k n) Z := by
    simp only [change, Matrix.mul_sub, Matrix.sub_mul]
  rw [he, hs, h, h, changeWeighted hk hn, hd]

lemma levelTest (t : ℕ) (l v : V) (h : certificate k n t l v) :
    test (D' k n) t (v+l) (-v) := by
  let C := Cmat k n
  have he : slack (D' k n) (v+l) (-v) = diagonal l - change C (Y k n v) := by
    unfold C
    rw [slack, show diagonal (v+l) = diagonal v + diagonal l from (diagonal_add v l).symm,
      show diagonal (-v) = -diagonal v from (diagonal_neg v).symm,
      Matrix.mul_neg, Matrix.neg_mul, changeY hk hn]
    abel
  have hz : v+l + -v = l := by abel
  have fallback (ht : t = 0) (hl : 0 ≤ l 0)
      (hd : 0 ≤ slack (D' k n) (v+l) (-v) 0 0) :
      test (D' k n) t (v+l) (-v) := by
    rw [test, ite_eq_left ht]
    exact ⟨by rw [← Pi.add_apply, hz]; exact hl, hd⟩
  rcases h with ⟨hnn,hps⟩ | ⟨ht,hl,hq⟩
  · have hp : (slack (D' k n) (v+l) (-v)).PosSemidef := by
      have hu := psdChange hps (Cmat k n)
      have hh (X Z : M) : change (Cmat k n) (X-Z) =
          change (Cmat k n) X - change (Cmat k n) Z := by
        simp only [change, Matrix.mul_sub, Matrix.sub_mul]
      rw [hh, changeWeighted hk hn] at hu
      rw [he]
      exact hu
    by_cases ht : t = 0
    · exact fallback ht (hnn 0) hp.diag_nonneg
    · rw [test, ite_eq_right ht, hz]
      exact ⟨hnn,hp⟩
  · apply fallback ht hl
    have hh : change C (Y k n v) 0 0 = C 0 ⬝ᵥ (Y k n v *ᵥ C 0) := by
      rw [change, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec]
    rw [he, Matrix.sub_apply, diagonal_apply_eq, hh]
    exact sub_nonneg.mpr hq

theorem reduction (T : ℕ) :
    (Quantum.Exact k n T ↔ 0 ≤ value k n T) ∧
    value k n T ≤ value k n (T+1) ∧
    (∀ y l : ℕ → V, y T = weight k →
      (∀ t < T, y t = y (t+1) + l t ∧ certificate k n t (l t) (y (t+1))) →
      value k n T ≤ y 0 0) := by
  have hm : Mirror (D' k n) := (levels hk hn).mirror
  rw [valueEq hk hn, valueEq hk hn]
  refine ⟨Quantum.reduction hk hn T, monotoneF hm _ _, fun y l hy hl => ?_⟩
  apply weakDual hm _ T y hy
  intro t ht
  obtain ⟨he,hcert⟩ := hl t ht
  rw [he]
  exact levelTest hk hn t _ _ hcert

omit hk in
theorem ktwo :
    Two.beta n = arcsin (√(2 / ((n:ℝ)*2))) ∧
    (∀ t : ℕ, 2*t*Two.beta n < π → value 2 n t = -cos (2*t*Two.beta n)) ∧
    IsLeast {t | Quantum.Exact 2 n t} ⌈π/(4*Two.beta n)⌉₊ ∧
    Two.V₂ * √((n:ℝ)*2) - 1.12/√((n:ℝ)*2) ≤ (Two.depth n:ℝ) ∧
    (Two.depth n:ℝ) < Two.V₂ * √((n:ℝ)*2) + 1 := by
  obtain ⟨hb,hval,_,hbound⟩ := Two.ktwo hn
  refine ⟨hb,fun t ht => ?_,Quantum.twoDepth hn,hbound⟩
  rw [valueEq le_rfl hn,D']
  norm_num
  exact hval t ht

end PartialSearch.Paper

namespace PartialSearch.Quantum
open WithLp
open scoped InnerProductSpace

/-! The address/bit oracle and the signed-sector oracle simulate each
other with one call. Both encodings preserve all inner products. -/
variable {X E : Type} [Fintype X] [DecidableEq X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Bank (X E : Type) := PiLp 2 (fun _ : X => E)
abbrev Bits (X E : Type) := Bank X (Bank Bool E)

def plus (u v : E) := (eps 2 : ℂ) • (u + v)
def minus (u v : E) := (eps 2 : ℂ) • (u - v)

lemma markerInner (a b c d : E) :
    ⟪plus a b,plus c d⟫_ℂ + ⟪minus a b,minus c d⟫_ℂ = ⟪a,c⟫_ℂ + ⟪b,d⟫_ℂ := by
  have he : (eps 2 : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,epsSq (by norm_num : (0:ℝ) < 2)]
    norm_num
  simp [plus, minus]
  linear_combination (2*⟪a,c⟫_ℂ + 2*⟪b,d⟫_ℂ)*he

def bitCall (v : X → Bits X E) (x : X) : Bits X E :=
  toLp 2 fun i => toLp 2 fun b => v x i (if i = x then !b else b)

def pack (j : X) (u : Reg X E) : Bits X E :=
  toLp 2 fun i =>
    let a := if i = j then u none else 0
    toLp 2 fun b => if b then plus a (u (some i)) else minus a (u (some i))

def put (i : X) (a : E) : Bank X E := toLp 2 fun j => if j = i then a else 0

def unpack (u : Bits X E) : Reg X (Bank X E) :=
  toLp 2 fun s => Option.elim s
    (toLp 2 fun i => plus (u i true) (u i false))
    (fun i => put i (minus (u i true) (u i false)))

lemma putInner (i : X) (a b : E) : ⟪put i a,put i b⟫_ℂ = ⟪a,b⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [put]
  · intro j _ h
    simp [put,h]

lemma packInner (j : X) (u v : Reg X E) : ⟪pack j u,pack j v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply u v, Fintype.sum_option]
  have hf (i : X) : ⟪pack j u i,pack j v i⟫_ℂ =
      (if i = j then ⟪u none,v none⟫_ℂ else 0) + ⟪u (some i),v (some i)⟫_ℂ := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    by_cases h : i = j <;> simp [pack, h, markerInner]
  simp only [hf,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma unpackInner (u v : Bits X E) : ⟪unpack u,unpack v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_option, PiLp.inner_apply u v]
  simp only [unpack, Option.elim_none, Option.elim_some, putInner]
  rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.inner_apply (u i) (v i), Fintype.sum_bool]
  exact markerInner _ _ _ _

theorem sectorToBit (j : X) (u : X → Reg X E) :
    Free u (fun x => pack j (u x)) ∧
    Free (bitCall (fun x => pack j (u x))) (oracle u) := by
  have h (x : X) : bitCall (fun y => pack j (u y)) x = pack j (oracle u x) := by
    ext i b
    cases b <;> by_cases he : i = x <;>
      simp [bitCall,pack,oracle,he,plus,minus,sub_eq_add_neg]
  exact ⟨(free_iff _ _).mpr fun _ _ => (packInner _ _ _).symm,
    (free_iff _ _).mpr fun i l => by rw [h,h,packInner]⟩

theorem bitToSector (u : X → Bits X E) :
    Free u (fun x => unpack (u x)) ∧
    Free (oracle (fun x => unpack (u x))) (bitCall u) := by
  have h (x : X) : oracle (fun y => unpack (u y)) x = unpack (bitCall u x) := by
    ext s i
    cases s with
    | none =>
      by_cases hi : i = x <;> simp [oracle,unpack,bitCall,hi,plus,add_comm]
    | some b =>
      by_cases hb : b = x <;> by_cases hi : i = b <;>
        simp_all [oracle,unpack,bitCall,put,minus,← smul_neg, neg_sub]
  exact ⟨(free_iff _ _).mpr fun _ _ => (unpackInner _ _).symm,
    (free_iff _ _).mpr fun i l => by rw [h,h,unpackInner]⟩

end PartialSearch.Quantum

namespace PartialSearch.Quantum
open WithLp
open scoped InnerProductSpace

/-! The bit-query statements below use instruments on the whole ambient
space. Only the intermediate Gram arguments work on input spans. -/
variable {X E B Z : Type} [Fintype X] [DecidableEq X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {k n : ℕ}

/-- A countable instrument on the whole workspace. Distinct Kraus
outcomes are stored in orthogonal subspaces. -/
def Channel (u : X → E) (v : X → B) : Prop :=
  ∃ (J : Type) (_ : Countable J) (K : J → E →ₗ[ℂ] B),
    (∀ i j, i ≠ j → ∀ x y, ⟪K i x,K j y⟫_ℂ = 0) ∧
    (∀ x, HasSum (fun j => ‖K j x‖^2) (‖x‖^2)) ∧
    (∀ x, Summable (fun j => K j x)) ∧
    ∀ i, (∑' j, K j (u i)) = v i

lemma Channel.restrict {u : X → E} {v : X → B} (h : Channel u v) : Free u v := by
  obtain ⟨J,hJ,K,ho,hp,hs,he⟩ := h
  refine ⟨J,hJ,fun j => (K j).comp (states u).subtype,
    fun i j hij x y => ho i j hij x y, fun x => hp x, fun x => hs x, fun i => ?_⟩
  change (∑' j, K j (state u i : E)) = v i
  rw [state_val,he]

lemma Free.rev {u : X → E} {v : X → B} (h : Free u v) : Free v u :=
  (free_iff _ _).mpr fun i j => ((free_iff _ _).mp h i j).symm

lemma Free.seq {u : X → E} {v : X → B} {w : X → Z} (h : Free u v) (g : Free v w) :
    Free u w :=
  (free_iff _ _).mpr fun i j => ((free_iff _ _).mp h i j).trans ((free_iff _ _).mp g i j)

lemma Free.normEq {u : X → E} {v : X → B} (h : Free u v) (i : X) : ‖u i‖ = ‖v i‖ := by
  obtain ⟨W,hW⟩ := (instrument u v).mp h
  rw [← hW,W.norm_map]
  change _ = ‖(state u i : E)‖
  rw [state_val]

lemma extendChannel [FiniteDimensional ℂ B] {u : X → E} {v : X → B}
    (ι : E →ₗᵢ[ℂ] B) (h : Free u v) : Channel u v := by
  have h' : Free (fun i => ι (u i)) v := by
    apply (free_iff _ _).mpr
    intro i j
    rw [ι.inner_map_map]
    exact (free_iff _ _).mp h i j
  obtain ⟨W,hW⟩ := (instrument _ _).mp h'
  let L := W.extend.comp ι
  have he (i : X) : L (u i) = v i := by
    have hh := W.extend_apply (state (fun i => ι (u i)) i)
    rw [state_val,hW] at hh
    exact hh
  refine ⟨Unit,inferInstance, fun _ => L.toLinearMap, ?_, ?_, ?_, ?_⟩
  · intro i j hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro x; simp
  · intro x; exact (hasSum_fintype _).summable
  · intro i; simpa using he i

def putIso (i : X) : E →ₗᵢ[ℂ] Bank X E where
  toFun := put i
  map_add' := by
    intro x y
    ext j
    by_cases h : j = i <;> simp [put,h]
  map_smul' := by
    intro c x
    ext j
    by_cases h : j = i <;> simp [put,h]
  norm_map' := by
    intro x
    change ‖put i x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), putInner, inner_self_eq_norm_sq]

abbrev BitLive (k n : ℕ) (E : Type) := Item k n → Bits (Item k n) E

def bitRun (k n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → Set (BitLive k n E)
  | 0 => {u | (∀ i j, u i = u j) ∧ ∀ i, ‖u i‖^2 = 1/((n:ℝ)*k)}
  | t+1 => {v | ∃ u ∈ bitRun k n E t, ∃ w : BitLive k n E, Channel u w ∧ bitCall w = v}

def measure (u : Item k n → E) : Prop :=
  ∃ w : Item k n → Bank (Fin k) E, Channel u w ∧ ∀ i j, j ≠ i.1 → w i j = 0

def BitExact (k n t : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E),
    ∃ u ∈ bitRun k n E t, measure u

lemma transferRead {u : Item k n → E} {v : Item k n → B} (h : Free u v) (hr : readout v) :
    readout u := by
  apply (readout_iff u).mpr
  intro i j hij
  rw [(free_iff _ _).mp h]
  exact (readout_iff v).mp hr i j hij

lemma measure.read {u : Item k n → E} (h : measure u) : readout u := by
  obtain ⟨w,hw,hr⟩ := h
  exact ⟨w, hw.restrict, hr⟩

lemma unpackRun {t : ℕ} {u : BitLive k n E} (hu : u ∈ bitRun k n E t) :
    ∃ v ∈ run k n (Bank (Item k n) E) t, Free v u := by
  induction t generalizing u with
  | zero =>
    rw [bitRun] at hu
    have h := (bitToSector u).1
    rw [run]
    exact ⟨_, ⟨fun i j => congrArg unpack (hu.1 i j),
      fun i => by rw [← h.normEq i]; exact hu.2 i⟩, h.rev⟩
  | succ t ih =>
    rw [bitRun] at hu
    obtain ⟨z,hz,w,hzw,rfl⟩ := hu
    obtain ⟨v,hv,hv'⟩ := ih hz
    obtain ⟨hpre,hpost⟩ := bitToSector w
    rw [run]
    exact ⟨_,⟨v,hv,_,(hv'.seq hzw.restrict).seq hpre,rfl⟩,hpost⟩

lemma packRun [FiniteDimensional ℂ E] (j : Item k n) {t : ℕ} {u : Live k n E}
    (hu : u ∈ run k n E t) : ∃ v ∈ bitRun k n E t, Free v u := by
  induction t generalizing u with
  | zero =>
    rw [run] at hu
    have h := (sectorToBit j u).1
    rw [bitRun]
    exact ⟨_, ⟨fun i l => congrArg (pack j) (hu.1 i l),
      fun i => by rw [← h.normEq i]; exact hu.2 i⟩, h.rev⟩
  | succ t ih =>
    rw [run] at hu
    obtain ⟨z,hz,w,hzw,rfl⟩ := hu
    obtain ⟨v,hv,hv'⟩ := ih hz
    obtain ⟨hpre,hpost⟩ := sectorToBit j w
    have hc := extendChannel (LinearIsometry.id) ((hv'.seq hzw).seq hpre)
    rw [bitRun]
    exact ⟨_,⟨v,hv,_,hc,rfl⟩,hpost⟩

theorem bitExact_iff (hk : 2 ≤ k) (hn : 2 ≤ n) (t : ℕ) : BitExact k n t ↔ Exact k n t := by
  constructor
  · rintro ⟨E,hE,hI,_,_,u,hu,hr⟩
    let _ := hE
    let _ := hI
    obtain ⟨v,hv,hvu⟩ := unpackRun hu
    exact ⟨Bank (Item k n) E,inferInstance,inferInstance,v,hv,transferRead hvu hr.read⟩
  · intro h
    obtain ⟨G,hg,hr⟩ := (gramEquivalence hk hn t).mp h
    obtain ⟨u,hu,he⟩ := runOfGram hk hn hg
    let j : Item k n := (⟨0,by omega⟩,⟨0,by omega⟩)
    obtain ⟨v,hv,hvu⟩ := packRun j hu
    have hread : readout u := (readout_iff u).mpr (fun i l hil => by
      rw [he,hr i l hil,Complex.ofReal_zero])
    obtain ⟨w,hw,ho⟩ := transferRead hvu hread
    exact ⟨EuclideanSpace ℂ (Item k n), inferInstance, inferInstance, inferInstance,
      inferInstance, v,hv,w,extendChannel (putIso j.1) hw,ho⟩

end PartialSearch.Quantum
namespace PartialSearch.Quantum
open WithLp
open scoped InnerProductSpace

variable {k n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The live register is the one immediately before the next query.
Probabilities are N times squared norms under the chosen normalization. -/
structure BitLasVegas (u : ℕ → BitLive k n E) (c : ℝ) : Prop where
  init : u 0 ∈ bitRun k n E 0
  next : ∀ t, ∃ w h : BitLive k n E, Channel (u t) w ∧
    Channel (bitCall w) (splitState (u (t+1)) h) ∧ measure h
  expected : ∀ x, ∃ a : ℝ, HasSum (fun t => ‖u t x‖^2) a ∧ a ≤ c / ((n:ℝ)*k)

def bitExpectedOpt (k n : ℕ) : EReal :=
  sInf {z | ∃ (c : ℝ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E)
    (u : ℕ → BitLive k n E), BitLasVegas u c ∧ z = (c : EReal)}

lemma unpackSplit (u h : BitLive k n E) :
    Free (splitState u h) (splitState (fun x => unpack (u x)) (fun x => unpack (h x))) := by
  apply (free_iff _ _).mpr
  intro i j
  rw [PiLp.inner_apply,PiLp.inner_apply (splitState (fun x => unpack (u x)) _ i)]
  simp only [Fintype.sum_bool,splitState]
  simp [unpackInner]

lemma unpackLV {u : ℕ → BitLive k n E} {c : ℝ} (hu : BitLasVegas u c) :
    LasVegas (fun t x => unpack (u t x)) c := by
  refine ⟨?_,?_,?_⟩
  · have hi := hu.init
    rw [bitRun] at hi
    rw [run]
    refine ⟨fun i j => congrArg unpack (hi.1 i j), fun i => ?_⟩
    rw [← (bitToSector (u 0)).1.normEq i]
    exact hi.2 i
  · intro t
    obtain ⟨w,h,hw,hs,hr⟩ := hu.next t
    obtain ⟨ha,hb⟩ := bitToSector w
    exact ⟨_,_,((bitToSector (u t)).1.rev.seq hw.restrict).seq ha,
      (hb.seq hs.restrict).seq (unpackSplit _ _),transferRead (bitToSector h).1.rev hr.read⟩
  · intro x
    have he (t : ℕ) : ‖unpack (u t x)‖ = ‖u t x‖ := ((bitToSector (u t)).1.normEq x).symm
    simp only [he]
    exact hu.expected x

end PartialSearch.Quantum

namespace PartialSearch.Paper
open Quantum Real
variable {k n : ℕ}

/-- Proposition reduction, in the bit-oracle model with ambient-space instruments. -/
theorem propReduction (hk : 2 ≤ k) (hn : 2 ≤ n) (T : ℕ) :
    (BitExact k n T ↔ 0 ≤ value k n T) ∧
    value k n T ≤ value k n (T+1) ∧
    (∀ y l : ℕ → V, y T = weight k →
      (∀ t < T, y t = y (t+1) + l t ∧ certificate k n t (l t) (y (t+1))) →
      value k n T ≤ y 0 0) := by
  rw [bitExact_iff hk hn]
  exact reduction hk hn T

/-- Exact value, least depth and numerical inequalities, including n=2. -/
theorem thmKTwo (hn : 2 ≤ n) :
    Two.beta n = arcsin (√(2 / ((n:ℝ)*2))) ∧
    (∀ t : ℕ, 2*t*Two.beta n < π → value 2 n t = -cos (2*t*Two.beta n)) ∧
    IsLeast {t | BitExact 2 n t} ⌈π/(4*Two.beta n)⌉₊ ∧
    Two.V₂ * √((n:ℝ)*2) - 1.12/√((n:ℝ)*2) ≤ (Two.depth n:ℝ) ∧
    (Two.depth n:ℝ) < Two.V₂ * √((n:ℝ)*2) + 1 := by
  have h : {t | BitExact 2 n t} = {t | Exact 2 n t} := by
    ext t
    exact bitExact_iff le_rfl hn t
  rw [h]
  exact ktwo hn

/-- The infimum over finite worst-input expected costs. -/
theorem propLVDual (hk : 2 ≤ k) (hn : 2 ≤ n) {y : ℕ → V}
    (hy : LVCertificate (D' k n) k y) :
    (y 0 0 : EReal) ≤ bitExpectedOpt k n := by
  apply le_sInf
  rintro _ ⟨c,E,hE,hI,_,_,u,hu,rfl⟩
  let _ := hE
  let _ := hI
  exact EReal.coe_le_coe (expectedBound hk hn (unpackLV hu) hy)
end PartialSearch.Paper

namespace PartialSearch.Quantum
open Matrix Real Filter Topology
open scoped InnerProductSpace

variable {k n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma bitNorm (u : BitLive k n E) (i : Item k n) : ‖bitCall u i‖^2 = ‖u i‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply (u i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.inner_apply, PiLp.inner_apply (u i j), Fintype.sum_bool, Fintype.sum_bool]
  by_cases h : j = i <;> simp [bitCall,h,add_comm]

/-- The bit-query recurrence preserves input normalization. -/
theorem bitRunNorm {u : BitLive k n E} {t : ℕ} (hu : u ∈ bitRun k n E t) (i : Item k n) :
    ‖u i‖^2 = 1 / ((n:ℝ)*k) := by
  induction t generalizing u with
  | zero => rw [bitRun] at hu; exact hu.2 i
  | succ t ih =>
    rw [bitRun] at hu
    obtain ⟨v,hv,w,hw,rfl⟩ := hu
    rw [bitNorm,← hw.restrict.normEq, ih hv]

/-- Finite cost implies termination with total probability one on each
input. The witness gives the actual halted registers with exact readouts. -/
theorem almostSure {u : ℕ → BitLive k n E} {c : ℝ} (hu : BitLasVegas u c) :
    ∃ h : ℕ → BitLive k n E, (∀ t, measure (h t)) ∧
      (∀ t, ∃ w : BitLive k n E, Channel (u t) w ∧ Channel (bitCall w) (splitState (u (t+1)) (h t))) ∧
      ∀ i, HasSum (fun t => ‖h t i‖^2) (1/((n:ℝ)*k)) := by
  choose w h hh using hu.next
  have hpre := fun t => (hh t).1
  have hpost := fun t => (hh t).2.1
  have hr := fun t => (hh t).2.2
  refine ⟨h,hr,fun t => ⟨w t,hpre t,hpost t⟩,fun i => ?_⟩
  have hcons (t : ℕ) : ‖u t i‖^2 = ‖u (t+1) i‖^2 + ‖h t i‖^2 := by
    rw [(hpre t).restrict.normEq, ← bitNorm, (hpost t).restrict.normEq]
    have hm := congrArg (fun G : Gram (Item k n) => G i i) (splitGram (u (t+1)) (h t))
    have hn (v : Bits (Item k n) E) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    have hb (v : Bank Bool (Bits (Item k n) E)) : (⟪v,v⟫_ℂ).re = ‖v‖^2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) v
    simpa only [realGram,of_apply,Matrix.add_apply,hn,hb] using hm
  have htel (T : ℕ) : ∑ t ∈ Finset.range T, ‖h t i‖^2 = 1/((n:ℝ)*k) - ‖u T i‖^2 := by
    induction T with
    | zero => rw [bitRunNorm hu.init]; simp
    | succ t ih =>
      rw [Finset.sum_range_succ,ih,hcons t]
      ring
  obtain ⟨a,ha,_⟩ := hu.expected i
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun t => sq_nonneg _)]
  simp only [htel]
  simpa only [sub_zero] using (ha.summable.tendsto_atTop_zero.const_sub (1/((n:ℝ)*k)))
end PartialSearch.Quantum
namespace PartialSearch.Paper
open Real Quantum

/-- The endpoint at N = 4, evaluated without numerical approximation. -/
theorem fourItems : IsLeast {t | BitExact 2 2 t} 1 := by
  have h : eps 2 = sin (π/4) := by
    rw [sin_pi_div_four, eps, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [Two.root]
  have hβ : Two.beta 2 = π/4 := by
    rw [Two.beta,h]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have hT := (thmKTwo (n := 2) le_rfl).2.2.1
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hβ, show 4*(π/4) = π by ring,
    div_self pi_pos.ne',Nat.ceil_one] at hT
  exact hT

end PartialSearch.Paper

#print axioms PartialSearch.tripleRestriction
#print axioms PartialSearch.levelParameters
#print axioms PartialSearch.levelBasis
#print axioms PartialSearch.expansion
#print axioms PartialSearch.velocityBox
#print axioms PartialSearch.velocitySet
#print axioms PartialSearch.maximum
#print axioms PartialSearch.monotoneF
#print axioms PartialSearch.scoreZero
#print axioms PartialSearch.weakDual
#print axioms PartialSearch.lvBound
#print axioms PartialSearch.lvDual
#print axioms PartialSearch.Levels.pull
#print axioms PartialSearch.Levels.push
#print axioms PartialSearch.exactReduction
#print axioms PartialSearch.Two.twoValue
#print axioms PartialSearch.Two.ktwo
#print axioms PartialSearch.Quantum.instrument
#print axioms PartialSearch.Quantum.free_iff
#print axioms PartialSearch.Quantum.makeRound
#print axioms PartialSearch.Quantum.gramEquivalence
#print axioms PartialSearch.Quantum.reduction
#print axioms PartialSearch.Quantum.twoDepth
#print axioms PartialSearch.Quantum.lasVegasDual
#print axioms PartialSearch.Quantum.sectorToBit
#print axioms PartialSearch.Quantum.bitToSector
#print axioms PartialSearch.Paper.equivalent
#print axioms PartialSearch.Paper.reduction
#print axioms PartialSearch.Paper.ktwo
#print axioms PartialSearch.Quantum.bitExact_iff
#print axioms PartialSearch.Paper.propReduction
#print axioms PartialSearch.Paper.thmKTwo
#print axioms PartialSearch.Paper.propLVDual
#print axioms PartialSearch.Two.leastDepth
#print axioms PartialSearch.Paper.basisFacts
#print axioms PartialSearch.Quantum.bitRunNorm
#print axioms PartialSearch.Quantum.almostSure
#print axioms PartialSearch.Paper.fourItems
