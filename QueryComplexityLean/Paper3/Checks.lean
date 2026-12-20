import QueryComplexityLean.Paper3.ZeroError

/-!
# Paper 3, bounded error, finite size and Las Vegas costs

* `Readout.readout` and `OneMark.onemark_a`, `OneMark.onemark_b` use full input
  Gram matrices. The bounded-error minimization is in the separate module Relaxed.
* `Paper3.Finite.lbN` and `k34` bound every successful reduced schedule.
* `Paper3.Coeff.aK` combines estimates for an analytic phase with a proof
  that the rounded switch is an admissible choice in Theorem UN.
* `Paper3.LV.lvprogram` treats the halt split. `lvprogram_full` isolates the
  two directions of the query reduction in the explicit premise `OneStep`.
  `lvktwo` solves the reduced program without this premise.
* `Paper3.Continuum.lvclosed_inf` and `expansion` concern the continuum
  problem directly.

All dependency reports appear at the end. The namespace is reopened in separate
sections to keep local notation and typeclass assumptions scoped.
-/

section
/-! Optimal block readout in the full input space. The PSD summands of the
upper bound need not be covariant, or even have invariant sum. -/
noncomputable section
open Matrix
open scoped Matrix
namespace Readout

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
abbrev Mat (ι : Type) := Matrix ι ι ℝ

structure Proj (P : Mat ι) : Prop where
  sym : Pᴴ = P
  sq : P * P = P

variable {P E W H : Mat ι}

lemma Proj.compl (h : Proj P) : Proj (1-P) := by
  constructor
  · rw [conjTranspose_sub,conjTranspose_one,h.sym]
  · simp [mul_sub, sub_mul, h.sq]

omit [DecidableEq ι] in
lemma Proj.prod (h : Proj P) (g : Proj E) (hc : P*E = E*P) : Proj (P*E) := by
  constructor
  · rw [conjTranspose_mul,h.sym,g.sym,hc]
  · rw [← mul_assoc, mul_assoc P E P, ← hc, ← mul_assoc, h.sq, mul_assoc, g.sq]

omit [DecidableEq ι] in
lemma Proj.diff (h : Proj W) (g : Proj P) (hl : W*P = P) (hr : P*W = P) :
    Proj (W-P) := by
  constructor
  · rw [conjTranspose_sub,h.sym,g.sym]
  · simp [mul_sub, sub_mul, hl, hr, h.sq, g.sq]

omit [DecidableEq ι] in
lemma square_trace (h : H.PosSemidef) {L : Mat ι} (hs : Lᴴ = L) :
    0 ≤ trace (L*L*H) := by
  have hn := (h.mul_mul_conjTranspose_same L).trace_nonneg
  rwa [hs, trace_mul_cycle] at hn

omit [DecidableEq ι] in
lemma Proj.nonneg (g : Proj P) (h : H.PosSemidef) : 0 ≤ trace (P*H) := by
  simpa only [g.sq] using square_trace h g.sym

/-- Compression to a subspace with constant squared overlap d. -/
lemma compression (hp : Proj P) (he : Proj E) (h : H.PosSemidef)
    {d : ℝ} (hd : 0 < d) (hrel : E*P*E = d • E) :
    trace (P*E*P*H) ≤ d * trace (P*H) := by
  let L := P*E*P
  have hL : Lᴴ = L := by simp only [L,conjTranspose_mul,hp.sym,he.sym,mul_assoc]
  have hl : P*L = L := by unfold L; rw [← mul_assoc, ← mul_assoc, hp.sq]
  have hr : L*P = L := by unfold L; rw [mul_assoc, hp.sq]
  have hh : L*L = d • L := by
    change L*(P*E*P) = _
    rw [← mul_assoc, ← mul_assoc,hr]
    unfold L
    rw [mul_assoc P E P, mul_assoc P (E*P) E, hrel,mul_smul_comm,smul_mul_assoc,mul_assoc]
  have hn := square_trace h (L := d • P - L) (by simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,hp.sym,hL])
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, hp.sq,
    smul_mul_assoc, hl, mul_smul_comm, hr, hh, sub_self, sub_zero,
    sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    trace_sub, trace_smul, trace_smul, trace_smul] at hn
  simp only [smul_eq_mul] at hn
  exact le_of_mul_le_mul_left (sub_nonneg.mp hn) hd

lemma cross_bound (hp : Proj P) (hq : Proj W) (he : Proj E) (h : H.PosSemidef)
    (x : ℝ) :
    0 ≤ trace (P*E*P*H)*(x*x) + (trace (P*E*W*H) + trace (W*E*P*H))*x +
      trace (W*E*W*H) := by
  let L := x • P + W
  have hs : Lᴴ = L := by simp only [L,conjTranspose_add,conjTranspose_smul,star_trivial,hp.sym,hq.sym]
  have hn := (h.conjTranspose_mul_mul_same (L*E)).trace_nonneg
  rw [conjTranspose_mul,hs,he.sym,← mul_assoc,trace_mul_cycle,
      ← mul_assoc,← mul_assoc,he.sq,trace_mul_cycle,← mul_assoc] at hn
  unfold L at hn
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,trace_add,trace_smul,
    smul_eq_mul] at hn
  linarith only [hn]

lemma sum_bound {a b c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (_ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : a ≤ x^2) (hc' : c ≤ y^2)
    (h : ∀ z, 0 ≤ a*(z*z) + b*z + c) : a+b+c ≤ (x+y)^2 := by
  have hd := discrim_le_zero h
  unfold discrim at hd
  have hprod := mul_le_mul ha' hc' hc (sq_nonneg x)
  have hmid : b ≤ 2*x*y := by
    by_contra! hh
    have ht : 0 ≤ 2*x*y := by positivity
    nlinarith only [hd,hprod,mul_pos (sub_pos.mpr hh) (show 0 < b+2*x*y by linarith)]
  linarith

omit [DecidableEq ι] in
lemma proj_trace (hp : Proj P) (he : Proj E) (h : H.PosSemidef) :
    0 ≤ trace (P*E*P*H) := by
  have ht := he.nonneg (h.mul_mul_conjTranspose_same P)
  rwa [hp.sym,← mul_assoc,← mul_assoc,trace_mul_cycle,← mul_assoc] at ht

/-- The orthogonal complement of W contributes at most its full mass. -/
lemma rest_bound (hw : Proj W) (he : Proj E) (h : H.PosSemidef) (hc : E*W = W*E) :
    trace (E*H) ≤ trace (E*W*H) + trace ((1-W)*H) := by
  have ht := (he.compl.prod hw.compl (by simp [mul_sub,sub_mul,hc]; abel)).nonneg h
  simp only [sub_mul,mul_sub,one_mul,mul_one,trace_sub] at ht ⊢
  linarith

omit [DecidableEq ι] in
lemma total_trace (M : Mat ι) (G : β → Mat ι) :
    trace (M * ∑ i, G i) = ∑ i, trace (M * G i) := by
  rw [Finset.mul_sum,trace_sum]

theorem level_bound (hp : Proj P) (hw : Proj W) (hl : W*P = P) (hr : P*W = P)
    (D : β → Mat ι) (hd : ∀ i, Proj (D i)) (hm : ∀ i, D i*W = W*D i)
    {d : ℝ} (hd1 : d < 1)
    (hdp : ∀ i, P*(D i*W)*P = d • P)
    (hep : ∀ i, (D i*W)*P*(D i*W) = d • (D i*W))
    (G : β → Mat ι) (hg : ∀ i, (G i).PosSemidef)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : d * trace (P * ∑ i, G i) ≤ x^2)
    (hb : (1-d) * trace ((W-P) * ∑ i, G i) ≤ y^2) :
    ∑ i, trace (D i*G i) ≤ trace ((1-W)*∑ i, G i) + (x+y)^2 := by
  let Q := W-P
  let E := fun i => D i*W
  have hq : Proj Q := hw.diff hp hl hr
  have he (i) : Proj (E i) := (hd i).prod hw (hm i)
  have hwe (i) : W*E i = E i := by unfold E; rw [← mul_assoc,← hm,mul_assoc,hw.sq]
  have hew (i) : E i*W = E i := by unfold E; rw [mul_assoc,hw.sq]
  have hqe (i) : E i*Q*E i = (1-d) • E i := by
    rw [show Q = W-P from rfl,mul_sub,hew,sub_mul,(he i).sq,hep,sub_smul,one_smul]
  let A := fun i => trace (P*E i*P*G i)
  let B := fun i => trace (P*E i*Q*G i) + trace (Q*E i*P*G i)
  let C := fun i => trace (Q*E i*Q*G i)
  have hsum (i) : trace (E i*G i) = A i + B i + C i := by
    have ht : (P+Q)*E i*(P+Q) = E i := by
      rw [show P+Q = W by unfold Q; abel,hwe,hew]
    have hh := congrArg (fun X => trace (X * G i)) ht
    simp only [add_mul,mul_add,trace_add] at hh
    unfold A B C
    linarith only [hh]
  rw [total_trace] at ha hb ⊢
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => rest_bound hw (hd i) (hg i) (hm i))).trans
  rw [Finset.sum_add_distrib,add_comm]
  apply add_le_add le_rfl
  change ∑ i, trace (E i*G i) ≤ _
  simp_rw [hsum]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  apply sum_bound hx hy
  · exact Finset.sum_nonneg fun i _ => proj_trace hp (he i) (hg i)
  · exact Finset.sum_nonneg fun i _ => proj_trace hq (he i) (hg i)
  · apply le_trans _ ha
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold A E
    rw [hdp,smul_mul_assoc,trace_smul,smul_eq_mul]
  · apply le_trans _ hb
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => compression hq (he i) (hg i) (sub_pos.mpr hd1) (hqe i)
  · intro z
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => cross_bound hp hq (he i) (hg i) z

end Readout

namespace Readout
abbrev Item (k n : ℕ) := Fin k × Fin n

def P0 (k n : ℕ) : Mat (Item k n) := Matrix.of fun _ _ => 1 / ((k:ℝ)*n)
def PW (k n : ℕ) : Mat (Item k n) :=
  Matrix.of fun i j => if i.1 = j.1 then 1 / (n:ℝ) else 0
def block (k n : ℕ) (b : Fin k) : Mat (Item k n) :=
  diagonal fun i => if i.1 = b then 1 else 0

variable {k n : ℕ}
local notation "P" => P0 k n
local notation "W" => PW k n
local notation "D" => block k n

lemma proj0 (hk : 2 ≤ k) (hn : 2 ≤ n) : Proj P := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · ext; simp [P0]
  · ext; simp [P0,Matrix.mul_apply,Item]; field_simp

lemma block_sum (f : Fin k → ℝ) :
    (∑ i : Item k n, f i.1) = (n:ℝ) * ∑ j, f j := by
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

lemma projW (hn : 2 ≤ n) : Proj W := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · ext i j; simp [PW,eq_comm]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [PW,of_apply]
    rw [block_sum (n := n) (fun l => (if i.1 = l then 1/(n:ℝ) else 0) *
      (if l = j.1 then 1/(n:ℝ) else 0))]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    split <;> field_simp

lemma WP (hn : 2 ≤ n) : W*P = P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  ext i j
  rw [Matrix.mul_apply]
  simp only [PW,P0,of_apply]
  rw [block_sum (n := n) (fun l => (if i.1 = l then 1/(n:ℝ) else 0) *
    (1/((k:ℝ)*n)))]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  field_simp

lemma PW_eq (hk : 2 ≤ k) (hn : 2 ≤ n) : P*W = P := by
  simpa only [conjTranspose_mul,(proj0 hk hn).sym,(projW hn).sym] using
    congrArg Matrix.conjTranspose (WP (k := k) hn)

lemma projD (b : Fin k) : Proj (D b) := by
  constructor
  · ext i j; simp [block,diagonal_apply,eq_comm]; split <;> simp_all
  · ext i j; simp [block,diagonal_apply]; grind

lemma DW (b : Fin k) : D b*W = W*D b := by
  ext i j
  simp [block,diagonal_mul,mul_diagonal,PW]
  split_ifs <;> simp_all

lemma PDP (hn : 2 ≤ n) (b : Fin k) : P*(D b*W)*P = (1/(k:ℝ)) • P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mul_assoc, mul_assoc,WP hn]
  ext i j
  rw [Matrix.mul_apply]
  simp only [block,P0,diagonal_mul,of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [block_sum (n := n) (fun l : Fin k =>
    1/((k:ℝ)*n)*((if l = b then 1 else 0)*(1/((k:ℝ)*n))))]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,one_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  field_simp

lemma DPD (b : Fin k) : D b*P*D b = (1/(k:ℝ)) • (D b*W) := by
  ext i j
  simp [block,mul_diagonal,diagonal_mul,P0,PW]
  by_cases hi : i.1 = b
  · simp [hi,eq_comm]; split <;> simp [mul_comm]
  · simp [hi]

lemma EPE (hk : 2 ≤ k) (hn : 2 ≤ n) (b : Fin k) :
    (D b*W)*P*(D b*W) = (1/(k:ℝ)) • (D b*W) := by
  rw [mul_assoc (D b) W P,WP hn,DW b,← mul_assoc,mul_assoc (D b) P W,PW_eq hk hn,DPD,DW]

lemma Dsum : ∑ b, D b = 1 := by
  ext i j
  simp [Matrix.sum_apply,block,diagonal_apply,Matrix.one_apply]

def gram (k n : ℕ) (p q r : ℝ) : Mat (Item k n) :=
  p • P0 k n + (q / ((k:ℝ)-1)) • (PW k n-P0 k n) + (r / ((k:ℝ)*n-k)) • (1-PW k n)

def S (k : ℕ) (p q r : ℝ) := r + (√p / √(k:ℝ) + √q * √(((k:ℝ)-1)/k))^2

def success (G : Fin k → Mat (Item k n)) := ∑ b, trace (D b*G b)

theorem upper (hk : 2 ≤ k) (hn : 2 ≤ n) (G : Fin k → Mat (Item k n))
    (hg : ∀ b, (G b).PosSemidef) :
    success G ≤ S k (trace (P*∑ b, G b)) (trace ((W-P)*∑ b, G b))
      (trace ((1-W)*∑ b, G b)) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hs : (∑ b, G b).PosSemidef := posSemidef_sum _ (fun b _ => hg b)
  have hp := proj0 hk hn
  have hw := projW (k := k) hn
  have hq := hw.diff hp (WP hn) (PW_eq hk hn)
  unfold success S
  refine level_bound hp hw (WP hn) (PW_eq hk hn) D projD DW
    ((div_lt_iff₀ hk0).mpr (by linarith)) (PDP hn) (EPE hk hn) G hg
    (by positivity) (by positivity) ?_ ?_
  · rw [div_pow,Real.sq_sqrt (hp.nonneg hs),Real.sq_sqrt hk0.le]
    exact le_of_eq (by ring)
  · rw [mul_pow,Real.sq_sqrt (hq.nonneg hs),Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)

def root (k n : ℕ) (a b c : ℝ) : Mat (Item k n) :=
  a • P0 k n + b • (PW k n-P0 k n) + c • (1-PW k n)

lemma root_sq (hk : 2 ≤ k) (hn : 2 ≤ n) (a b c : ℝ) :
    root k n a b c * root k n a b c = root k n (a^2) (b^2) (c^2) := by
  have hp := proj0 hk hn
  have hw := projW (k := k) hn
  have hq := hw.diff hp (WP hn) (PW_eq hk hn)
  have h1 : P*(W-P) = 0 := by rw [mul_sub,PW_eq hk hn,hp.sq,sub_self]
  have h2 : (W-P)*P = 0 := by rw [sub_mul,WP hn,hp.sq,sub_self]
  have h3 : P*(1-W) = 0 := by simp [mul_sub,PW_eq hk hn]
  have h4 : (1-W)*P = 0 := by simp [sub_mul,WP hn]
  have h5 : (W-P)*(1-W) = 0 := by simp [mul_sub,sub_mul,hw.sq,PW_eq hk hn]
  have h6 : (1-W)*(W-P) = 0 := by simp [mul_sub,sub_mul,hw.sq,WP hn]
  simp only [root,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hp.sq,hq.sq,hw.compl.sq,
    h1,h2,h3,h4,h5,h6,smul_zero,add_zero,zero_add,smul_smul,sq]

lemma root_block (hn : 2 ≤ n) (a b c : ℝ) (i : Item k n) :
    (root k n a b c * D i.1 * root k n a b c) i i =
      ((a/k+b*(1-1/(k:ℝ)))^2/n + c^2*(1-1/(n:ℝ))) := by
  have hd := projD (n := n) i.1
  have hw := projW (k := k) hn
  let d := D i.1
  let X := root k n a b c
  let e := d*W
  have he : Proj e := hd.prod hw (DW _)
  have hdE : d*e = e := by unfold e; rw [← mul_assoc,hd.sq]
  have hEd : e*d = e := by unfold e; rw [mul_assoc,← DW,← mul_assoc,hd.sq]
  have hff : Proj (d-e) := hd.diff he hdE hEd
  have h0 : e*(d-e) = 0 := by rw [mul_sub,hEd,he.sq,sub_self]
  have h1 : (d-e)*e = 0 := by rw [sub_mul,hdE,he.sq,sub_self]
  let z := a/k+b*(1-1/(k:ℝ))
  have hc : d*X*d = z • e + c • (d-e) := by
    have he' : d*W*d = e := hEd
    have hp' : d*P*d = (1/(k:ℝ)) • e := DPD _
    have hd' : d*d = d := hd.sq
    unfold X root
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc, mul_sub,sub_mul,
      mul_one,hd',he',hp']
    unfold z
    simp only [smul_smul,smul_sub,add_smul,sub_smul,mul_sub,mul_one,div_eq_mul_inv,one_mul]
  have h2 : d*(X*d*X)*d = (z^2) • e + (c^2) • (d-e) := by
    rw [show d*(X*d*X)*d = (d*X*d)*(d*X*d) by
      have hd' : d*d = d := hd.sq
      simp only [← mul_assoc]
      rw [mul_assoc (d*X) d d,hd'],hc]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,he.sq,hff.sq,h0,h1,
      smul_zero,add_zero,zero_add,smul_smul,sq]
  have ht := congrArg (fun M : Mat (Item k n) => M i i) h2
  simpa [d,e,block,diagonal_mul,mul_diagonal,diagonal_apply,PW,z,X,div_eq_mul_inv] using ht

lemma masses (hk : 2 ≤ k) (hn : 2 ≤ n) (p q r : ℝ) :
    trace (P*gram k n p q r) = p ∧ trace ((W-P)*gram k n p q r) = q ∧
    trace ((1-W)*gram k n p q r) = r := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : 0 < (k:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hkn : 0 < (k:ℝ)*n-k := by nlinarith
  have ht : trace P = 1 := by simp [trace,P0,Item]; field_simp
  have hu : trace W = (k:ℝ) := by simp [trace,PW,Item]; field_simp
  have hp := proj0 hk hn
  have hw := projW (k := k) hn
  have haa : P*gram k n p q r = p • P := by
    simp [gram,mul_add,mul_sub,hp.sq,PW_eq hk hn]
  have hbb : W*gram k n p q r = p • P + (q/((k:ℝ)-1)) • (W-P) := by
    simp [gram,mul_add,mul_sub,hw.sq,WP hn]
  rw [sub_mul,sub_mul,one_mul,haa,hbb]
  simp only [gram,trace_smul,trace_add,trace_sub,smul_eq_mul,ht,hu,trace_one,
    Item,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  constructor
  · ring
  constructor
  · rw [div_mul_cancel₀ q hk1.ne']; ring
  · rw [div_mul_cancel₀ q hk1.ne',div_mul_cancel₀ r hkn.ne']; ring

theorem attain (hk : 2 ≤ k) (hn : 2 ≤ n) {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ∃ G : Fin k → Mat (Item k n), (∀ i, (G i).PosSemidef) ∧
      ∑ i, G i = gram k n p q r ∧ success G = S k p q r ∧
      ∀ i : Item k n, ((k:ℝ)*n)*G i.1 i i = S k p q r := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : 0 < (k:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hkn : 0 < (k:ℝ)*n-k := by nlinarith
  let b := √q/√((k:ℝ)-1)
  let c := √r/√((k:ℝ)*n-k)
  let X := root k n (√p) b c
  let G := fun i => X*D i*X
  have hx : Xᴴ = X := by
    simp only [X,root,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,
      star_trivial,conjTranspose_one,(proj0 hk hn).sym,(projW (k := k) hn).sym]
  have hg (i) : (G i).PosSemidef := by
    have hh := posSemidef_conjTranspose_mul_self (D i*X)
    rw [conjTranspose_mul,hx,(projD i).sym,← mul_assoc,mul_assoc X (D i) (D i),
      (projD i).sq] at hh
    exact hh
  have hb : b^2 = q/((k:ℝ)-1) := by
    unfold b; rw [div_pow,Real.sq_sqrt hq,Real.sq_sqrt hk1.le]
  have hc : c^2 = r/((k:ℝ)*n-k) := by
    unfold c; rw [div_pow,Real.sq_sqrt hr,Real.sq_sqrt hkn.le]
  have hsum : ∑ i, G i = gram k n p q r := by
    unfold G
    rw [← Finset.sum_mul,← Finset.mul_sum,Dsum,mul_one]
    unfold X
    rw [root_sq hk hn,Real.sq_sqrt hp,hb,hc]
    rfl
  have hdiag (i : Item k n) : ((k:ℝ)*n)*G i.1 i i = S k p q r := by
    unfold G X S
    rw [root_block hn,hc,Real.sqrt_div hk1.le]
    have hz : √p/k+b*(1-1/(k:ℝ)) = (√p + √q*√((k:ℝ)-1))/k := by
      unfold b
      field_simp
      nlinarith only [congrArg (fun z => √q * z) (Real.sq_sqrt hk1.le)]
    rw [hz,← mul_div_assoc,← add_div,div_pow,div_pow,Real.sq_sqrt hk0.le]
    have hnc : 0 < (n:ℝ)-1 := by linarith
    rw [show (k:ℝ)*n-k = (k:ℝ)*(n-1) by ring]
    field_simp
    ring
  refine ⟨G,hg,hsum,?_,hdiag⟩
  unfold success
  simp only [trace,diag_apply,block,diagonal_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have htotal := congrArg (fun f : Item k n → ℝ => ∑ i, f i) (funext hdiag)
  simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Item,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,nsmul_eq_mul] at htotal
  exact mul_left_cancel₀ (by positivity : (k:ℝ)*n ≠ 0) htotal

theorem readout (hk : 2 ≤ k) (hn : 2 ≤ n) {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : p+q+r = 1) :
    IsGreatest {z | ∃ G : Fin k → Mat (Item k n), (∀ i, (G i).PosSemidef) ∧
      ∑ i, G i = gram k n p q r ∧ success G = z} (S k p q r) ∧
    1-S k p q r = (√((k:ℝ)-1)*√p-√q)^2/k ∧
    1-S k p q r = ((k:ℝ)-1)*(√p-√q/√((k:ℝ)-1))^2/k := by
  obtain ⟨G,hg,hs,he,_⟩ := attain hk hn hp hq hr
  refine ⟨⟨⟨G,hg,hs,he⟩,?_⟩,?_⟩
  · rintro z ⟨F,hf,htot,rfl⟩
    obtain ⟨h1,h2,h3⟩ := masses hk hn p q r
    simpa only [htot,h1,h2,h3] using upper hk hn F hf
  · have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : 0 < (k:ℝ) := by linarith
    have hk1 : 0 < (k:ℝ)-1 := by linarith
    have h : 1-S k p q r = (√((k:ℝ)-1)*√p-√q)^2/k := by
      unfold S
      rw [Real.sqrt_div hk1.le,← mul_div_assoc,← add_div,div_pow,Real.sq_sqrt hk0.le]
      field_simp
      simp only [add_sq,sub_sq,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq,Real.sq_sqrt hk1.le]
      linarith only [congrArg (fun z => (k:ℝ)*z) ht]
    refine ⟨h,?_⟩
    rw [h,show √((k:ℝ)-1)*√p-√q =
      √((k:ℝ)-1)*(√p-√q/√((k:ℝ)-1)) by field_simp]
    rw [mul_pow,Real.sq_sqrt hk1.le]

end Readout
end
end

section
/-! One-mark angle bound. Use the unnormalized trace of the surviving Gram
matrix, with an idle sector. Projection onto the query-reflected constant
vector and final readout use the same Cauchy inequality. -/
noncomputable section
open Real Matrix Readout Set Filter
open scoped Matrix Topology
namespace OneMark

variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]

def mass (P : Mat ι) (G : γ → Mat ι) := trace (P * ∑ i, G i)
def score (E : γ → Mat ι) (G : γ → Mat ι) := ∑ i, trace (E i*G i)
def common (P : Mat ι) (E : γ → Mat ι) (G : γ → Mat ι) :=
  ∑ i, trace (P*E i*P*G i)
def cross (P : Mat ι) (E : γ → Mat ι) (G : γ → Mat ι) :=
  ∑ i, (trace (P*E i*G i)+trace (E i*P*G i))

variable {P : Mat ι} {E G : γ → Mat ι}

lemma cross_le (hp : Proj P) (he : ∀ i, Proj (E i)) (hg : ∀ i, (G i).PosSemidef) :
    cross P E G ≤ 2 * √(common P E G) * √(score E G) := by
  have ho : Proj (1 : Mat ι) := ⟨conjTranspose_one,one_mul _⟩
  have hq (x : ℝ) : 0 ≤ common P E G*(x*x) + cross P E G*x + score E G := by
    unfold common cross score
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    simpa only [mul_one,one_mul] using cross_bound hp ho (he i) (hg i) x
  have ha : 0 ≤ common P E G := Finset.sum_nonneg fun i _ => proj_trace hp (he i) (hg i)
  have hb : 0 ≤ score E G := Finset.sum_nonneg fun i _ => (he i).nonneg (hg i)
  have h := sum_bound (sqrt_nonneg _) (sqrt_nonneg _) ha hb
    (sq_sqrt ha).ge (sq_sqrt hb).ge hq
  nlinarith only [h,sq_sqrt ha,sq_sqrt hb]

lemma geometry (hp : Proj P) (he : ∀ i, Proj (E i)) (hg : ∀ i, (G i).PosSemidef) :
    0 ≤ common P E G ∧ common P E G ≤ mass P G ∧ 0 ≤ score E G ∧
    score E G ≤ trace (∑ i, G i) ∧
    mass P G ≤ √(common P E G)*√(score E G) +
      √(mass P G-common P E G)*√(trace (∑ i, G i)-score E G) := by
  let F := fun i => 1-E i
  have hf (i) : Proj (F i) := (he i).compl
  have hc : common P F G = mass P G-common P E G := by
    simp only [F,common,mass,total_trace,mul_sub,mul_one,sub_mul,hp.sq,
      trace_sub,Finset.sum_sub_distrib]
  have hs : score F G = trace (∑ i, G i)-score E G := by
    simp only [F,score,sub_mul,one_mul,trace_sub,Finset.sum_sub_distrib,trace_sum]
  have hx : cross P E G + cross P F G = 2*mass P G := by
    unfold cross mass F
    rw [total_trace,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_sub,mul_one,sub_mul,one_mul,trace_sub]
    ring
  refine ⟨Finset.sum_nonneg fun i _ => proj_trace hp (he i) (hg i),?_,
    Finset.sum_nonneg fun i _ => (he i).nonneg (hg i),?_,?_⟩
  · rw [← sub_nonneg,← hc]
    exact Finset.sum_nonneg fun i _ => proj_trace hp (hf i) (hg i)
  · rw [← sub_nonneg,← hs]
    exact Finset.sum_nonneg fun i _ => (hf i).nonneg (hg i)
  · rw [← hc,← hs]
    linarith only [hx,cross_le hp he hg,cross_le hp hf hg]

def angle (A M : ℝ) := arccos (√(A/M))
variable {A C F M α x y : ℝ}

lemma range (A M : ℝ) : angle A M ∈ Icc 0 (π/2) :=
  ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr (sqrt_nonneg _)⟩

lemma coordinates (hM : 0 < M) (ha : 0 ≤ A) (ha' : A ≤ M) :
    cos (angle A M) = √A / √M ∧ sin (angle A M) = √(M-A) / √M := by
  have h : √(A/M) ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by rw [div_le_iff₀ hM]; linarith⟩
  unfold angle
  rw [cos_arccos (by linarith [sqrt_nonneg (A/M)]) h,sin_arccos,sq_sqrt (by positivity),
    show 1-A/M = (M-A)/M by field_simp,sqrt_div ha,sqrt_div (sub_nonneg.mpr ha')]
  exact ⟨rfl,rfl⟩

lemma triangle (hm : 0 < M) (ha : 0 < A) (ha' : A ≤ M)
    (hc : 0 ≤ C) (hc' : C ≤ M) (hf : 0 ≤ F) (hf' : F ≤ A)
    (h : A ≤ √F*√C + √(A-F)*√(M-C)) :
    |angle F A - angle C M| ≤ angle A M := by
  have he : cos (angle A M) ≤ cos |angle F A - angle C M| := by
    rw [cos_abs,cos_sub,(coordinates hm ha.le ha').1,
      (coordinates ha hf hf').1,(coordinates ha hf hf').2,
      (coordinates hm hc hc').1,(coordinates hm hc hc').2]
    field_simp
    nlinarith only [h,sq_sqrt ha.le]
  have hl := range F A
  have hr := range C M
  have h1 : |angle F A-angle C M| ≤ π := by
    rw [abs_le]; constructor <;> linarith [hl.1,hl.2,hr.1,hr.2,pi_pos]
  simpa only [arccos_cos (abs_nonneg _) h1,arccos_cos (range A M).1
    (show angle A M ≤ π by linarith [(range A M).2,pi_pos])] using arccos_le_arccos he

variable {N r T : ℕ}

def constant (N : ℕ) : Mat (Fin N) := Matrix.of fun _ _ => 1 / (N:ℝ)
def select (L : Finset (Fin N)) : Mat (Fin N) := diagonal fun i => if i ∈ L then 1 else 0
def sector (b : Option (Fin N)) : Mat (Fin N) :=
  1 - (2:ℝ) • select b.toFinset
def beta (N : ℕ) := 2 * arcsin (√(1/(N:ℝ)))
def phi (N r : ℕ) := arccos (√((r:ℝ)/N))

lemma constant_proj (hn : 2 ≤ N) : Proj (constant N) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  constructor
  · ext; simp [constant]
  · ext; simp [constant,Matrix.mul_apply]; field_simp

lemma select_proj (L : Finset (Fin N)) : Proj (select L) := by
  constructor
  · ext i j; simp [select,diagonal_apply,eq_comm]; grind
  · ext i j; simp [select,diagonal_apply]; grind

lemma overlap (L : Finset (Fin N)) :
    constant N * select L * constant N = ((L.card:ℝ)/N) • constant N := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [constant,select,mul_diagonal,of_apply,Matrix.smul_apply,smul_eq_mul,
    mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
  rw [← Finset.sum_filter,show Finset.univ.filter (fun u => u ∈ L) = L by ext; simp,
    Finset.sum_const,nsmul_eq_mul]
  ring

lemma beta_data (hn : 2 ≤ N) :
    0 < beta N ∧ beta N ≤ π/2 ∧ cos (beta N) = 1-2/(N:ℝ) ∧ 0 ≤ cos (beta N) := by
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h : 0 < (N:ℝ) := by linarith
  have hs : √(1/(N:ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by rw [div_le_iff₀ h]; linarith⟩
  have hb : 0 < beta N := mul_pos (by norm_num) (arcsin_pos.mpr (by positivity))
  have hcos : cos (beta N) = 1-2/(N:ℝ) := by
    unfold beta
    rw [Real.cos_two_mul,Real.cos_arcsin,Real.sq_sqrt (by nlinarith [Real.sqrt_nonneg (1/(N:ℝ))]),
      Real.sq_sqrt (by positivity)]
    ring
  have hc : 0 ≤ cos (beta N) := by rw [hcos,sub_nonneg,div_le_iff₀ h]; linarith
  refine ⟨hb,?_,hcos,hc⟩
  have ht : beta N ≤ π := by unfold beta; linarith [arcsin_le_pi_div_two (√(1/(N:ℝ)))]
  rw [← arccos_cos hb.le ht]
  exact arccos_le_pi_div_two.mpr hc

lemma sector_props (b : Option (Fin N)) :
    (sector b)ᴴ = sector b ∧ sector b*sector b = 1 := by
  have hp := select_proj b.toFinset
  constructor
  · simp only [sector,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,hp.sym]
  · simp only [sector,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hp.sq]
    module

def after (b : Option (Fin N)) := sector b * constant N * sector b

lemma after_proj (hn : 2 ≤ N) (b : Option (Fin N)) : Proj (after b) := by
  obtain ⟨hs,hi⟩ := sector_props b
  have hp := constant_proj hn
  constructor
  · simp only [after,conjTranspose_mul,hs,hp.sym,mul_assoc]
  · unfold after
    simp only [← mul_assoc]
    rw [mul_assoc (sector b * constant N) (sector b) (sector b),hi,mul_one,
      mul_assoc (sector b) (constant N) (constant N),hp.sq]

lemma step_overlap (hn : 2 ≤ N) (b : Option (Fin N)) :
    constant N * after b * constant N =
      (1-2*(b.toFinset.card:ℝ)/N)^2 • constant N := by
  have hp := constant_proj hn
  have h0 : constant N * sector b * constant N =
      (1-2*(b.toFinset.card:ℝ)/N) • constant N := by
    simp only [sector,mul_sub,mul_one,mul_smul_comm,sub_mul,smul_mul_assoc,overlap,hp.sq]
    rw [smul_smul,← mul_div_assoc,sub_smul,one_smul]
  unfold after
  simp only [← mul_assoc]
  rw [h0,smul_mul_assoc,smul_mul_assoc,h0,smul_smul,sq]

structure Query (X Y : Mat (Fin N)) where
  G : Option (Fin N) → Mat (Fin N)
  psd : ∀ b, (G b).PosSemidef
  pre : ∑ b, G b = X
  post : ∑ b, sector b*G b*sector b = Y

def A0 (X : Mat (Fin N)) := trace (constant N * X)
def theta (X : Mat (Fin N)) := angle (A0 X) (trace X)

variable {X Y : Mat (Fin N)}

lemma Query.conserve (q : Query X Y) : trace Y = trace X := by
  conv => lhs; rw [← q.post,trace_sum]
  conv => rhs; rw [← q.pre,trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_mul_cycle,(sector_props i).2,one_mul]

lemma Query.out_psd (q : Query X Y) : Y.PosSemidef := by
  rw [← q.post]
  apply posSemidef_sum
  intro i _
  simpa only [(sector_props i).1] using (q.psd i).mul_mul_conjTranspose_same (sector i)

lemma const_mass (hn : 2 ≤ N) (hx : X.PosSemidef) : 0 ≤ A0 X ∧ A0 X ≤ trace X := by
  refine ⟨(constant_proj hn).nonneg hx,?_⟩
  have ht := (constant_proj hn).compl.nonneg hx
  rwa [sub_mul,one_mul,trace_sub,sub_nonneg] at ht

theorem Query.speed (hn : 2 ≤ N) (q : Query X Y) : theta Y ≤ theta X + beta N := by
  have hp := constant_proj hn
  have hx : X.PosSemidef := by rw [← q.pre]; exact posSemidef_sum _ (fun i _ => q.psd i)
  have ha := const_mass hn hx
  obtain ⟨hb,hb',hc,hc'⟩ := beta_data hn
  have hs : score after q.G = A0 Y := by
    unfold score A0
    conv => rhs; rw [← q.post,total_trace]
    apply Finset.sum_congr rfl
    intro i _
    unfold after
    simp only [← mul_assoc]
    rw [trace_mul_cycle (constant N*sector i) (q.G i) (sector i),← mul_assoc]
  have hm : mass (constant N) q.G = A0 X := by rw [mass,q.pre]; rfl
  obtain ⟨hf,hf',hy,hy',hh⟩ := geometry hp (after_proj hn) q.psd
  rw [hm] at hf'
  rw [hs] at hy
  rw [hs,q.pre] at hy'
  rw [hs,hm,q.pre] at hh
  unfold theta
  rw [q.conserve]
  rcases ha.1.eq_or_lt with hz|hz
  · rw [← hz,show angle 0 (trace X) = π/2 by simp [angle]]
    linarith [(range (A0 Y) (trace X)).2]
  have ht := triangle (hz.trans_le ha.2) hz ha.2 hy hy' hf hf' hh
  have hbound : cos (beta N)^2*A0 X ≤ common (constant N) after q.G := by
    rw [← hm,mass,total_trace,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [step_overlap hn,smul_mul_assoc,trace_smul,smul_eq_mul,hc]
    apply mul_le_mul_of_nonneg_right _ (hp.nonneg (q.psd i))
    cases i with
    | none =>
      have ht := Real.cos_le_one (beta N)
      rw [hc] at hc' ht
      simp only [Option.toFinset_none,Finset.card_empty,Nat.cast_zero,mul_zero,zero_div,sub_zero]
      exact pow_le_pow_left₀ hc' ht _
    | some b => simp
  have hd : angle (common (constant N) after q.G) (A0 X) ≤ beta N := by
    have hlow := Real.sqrt_le_sqrt ((le_div_iff₀ hz).mpr hbound)
    rw [Real.sqrt_sq hc'] at hlow
    exact (arccos_le_arccos hlow).trans (arccos_cos hb.le (by linarith [pi_pos])).le
  linarith [(abs_le.mp ht).1]

lemma final_angle {G : γ → Mat (Fin N)} (hn : 2 ≤ N) (L : γ → Finset (Fin N))
    (hr : ∀ i, (L i).card ≤ r) (hg : ∀ i, (G i).PosSemidef)
    (hm : trace (∑ i, G i) = 1) :
    phi N r ≤ theta (∑ i, G i) + angle (score (select ∘ L) G) 1 := by
  have hp := constant_proj hn
  have hx := const_mass hn (posSemidef_sum Finset.univ (fun i _ => hg i))
  rw [hm] at hx
  let E := select ∘ L
  have he (i) : Proj (E i) := select_proj _
  obtain ⟨hf,hf',hc,hc',hh⟩ := geometry hp he hg
  rw [hm] at hc' hh
  unfold theta
  rw [hm]
  change phi N r ≤ angle (mass (constant N) G) 1 + angle (score E G) 1
  have ha : 0 ≤ mass (constant N) G := hx.1
  rcases ha.eq_or_lt with hz|hz
  · rw [← hz,show angle 0 1 = π/2 by simp [angle]]
    have hφ : phi N r ≤ π/2 := arccos_le_pi_div_two.mpr (sqrt_nonneg _)
    linarith [(range (score E G) 1).1]
  have ht := triangle zero_lt_one hz hx.2 hc hc' hf hf' hh
  have hbound : common (constant N) E G ≤ ((r:ℝ)/N)*mass (constant N) G := by
    rw [mass,total_trace,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold E
    rw [Function.comp_apply,overlap,smul_mul_assoc,trace_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast hr i) (by positivity)) (hp.nonneg (hg i))
  have hu : phi N r ≤ angle (common (constant N) E G) (mass (constant N) G) :=
    arccos_le_arccos (Real.sqrt_le_sqrt ((div_le_iff₀ hz).mpr hbound))
  linarith [(abs_le.mp ht).2]

lemma start (hn : 2 ≤ N) : trace (constant N) = 1 ∧ theta (constant N) = 0 := by
  have h : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht : trace (constant N) = 1 := by simp [constant,trace]; field_simp
  exact ⟨ht,by simp [theta,A0,(constant_proj hn).sq,ht,angle]⟩

theorem onemark_a {G : γ → Mat (Fin N)} (hn : 2 ≤ N) (X : ℕ → Mat (Fin N)) (h0 : X 0 = constant N)
    (hq : ∀ t < T, Query (X t) (X (t+1)))
    (L : γ → Finset (Fin N)) (hr : ∀ i, (L i).card ≤ r)
    (hg : ∀ i, (G i).PosSemidef) (hout : ∑ i, G i = X T) :
    let s := score (select ∘ L) G
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 → 1-ε ≤ s → (phi N r-arcsin (√ε))/beta N ≤ T) ∧
    ((T:ℝ)*beta N ≤ phi N r → s ≤ cos (phi N r-T*beta N)^2) := by
  have hrun (t : ℕ) (ht : t ≤ T) : trace (X t) = 1 ∧ theta (X t) ≤ (t:ℝ)*beta N := by
    induction t with
    | zero => simp [h0,(start hn).1,(start hn).2]
    | succ t ih =>
      have h := hq t ht
      obtain ⟨hm,ha⟩ := ih (by omega)
      refine ⟨h.conserve.trans hm,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (h.speed hn).trans (add_le_add ha le_rfl)
  obtain ⟨hm,hθ⟩ := hrun T le_rfl
  let s := score (select ∘ L) G
  have hfin := final_angle hn L hr hg (by rw [hout,hm])
  rw [hout] at hfin
  have hb : phi N r-(T:ℝ)*beta N ≤ angle s 1 := by
    change phi N r ≤ theta (X T) + angle s 1 at hfin
    linarith
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => (select_proj (L i)).nonneg (hg i)
  have hs' : s ≤ 1 := by
    have h := (geometry (constant_proj hn) (fun i => select_proj (L i)) hg).2.2.2.1
    rwa [hout,hm] at h
  constructor
  · intro ε he he' hsucc
    have heq : angle s 1 ≤ arcsin (√ε) := by
      rw [angle,div_one,arccos_eq_arcsin (sqrt_nonneg _),sq_sqrt hs]
      exact arcsin_le_arcsin (sqrt_le_sqrt (by change 1-ε ≤ s at hsucc; linarith))
    rw [div_le_iff₀ (beta_data hn).1]
    linarith
  · intro ht
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr ht)
      (show angle s 1 ≤ π by linarith [(range s 1).2,pi_pos]) hb
    rw [(coordinates zero_lt_one hs hs').1,Real.sqrt_one,div_one] at hh
    exact (Real.sq_sqrt hs).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hh 2)

end OneMark
end
end

section
/-! Angle bound for expected cost. The proof of monotonicity under halts
uses slopes of cos² on the closed interval, avoiding division at zero. -/
noncomputable section
open Real Matrix Readout Set Filter
open scoped Matrix Topology
namespace OneMark

def price (α : ℝ) := π/4 + 1/2 - α
def value (α x : ℝ) := if x ≤ π/4 then price α-x else max 0 (cos x ^ 2-α)
def potential (α A M : ℝ) := M*value α (angle A M)

variable {α x y A B M m : ℝ}

lemma cos_slope (h : x < y) :
    ∃ z ∈ Ioo x y, cos x ^ 2 - cos y ^ 2 = sin (2*z)*(y-x) := by
  have hd (z : ℝ) : HasDerivAt (fun t => cos t ^ 2) (-sin (2*z)) z := by
    convert (hasDerivAt_cos z).pow 2 using 1
    rw [sin_two_mul]
    ring
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t => cos t ^ 2)
    (fun z => -sin (2*z)) h (by fun_prop) (fun z _ => hd z)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact ⟨z,hz,by linarith⟩

lemma cos_fall (h : x ≤ y) : cos x ^ 2-cos y ^ 2 ≤ y-x := by
  rcases h.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨z,_,he⟩ := cos_slope hl
  rw [he]
  exact mul_le_of_le_one_left (sub_nonneg.mpr h) (sin_le_one _)

lemma early_slope (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ π/4) :
    sin (2*x)*(y-x) ≤ cos x ^ 2-cos y ^ 2 ∧
    cos x ^ 2-cos y ^ 2 ≤ sin (2*y)*(y-x) := by
  rcases h.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨z,hz,he⟩ := cos_slope hl
  rw [he]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h) <;>
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [hz.1,hz.2,pi_pos]

lemma halfway : cos (π/4)^2 = 1/2 := by
  rw [cos_pi_div_four,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma later (hx : π/4 ≤ x) (hx' : x ≤ π/2) : cos x ^ 2 ≤ 1/2 := by
  have hm := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/4)
    (by linarith [pi_pos] : x ≤ π) hx
  rw [← halfway]
  exact pow_le_pow_left₀ (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hx'⟩) hm 2

lemma value_bounds (hα : α ≤ 1/2) (hx : x ∈ Icc 0 (π/2)) :
    0 ≤ value α x ∧ value α x ≤ price α ∧ cos x ^ 2-α ≤ value α x := by
  unfold value price
  split
  next h =>
    have hh := cos_fall h
    rw [halfway] at hh
    exact ⟨by linarith,by linarith [hx.1],by linarith⟩
  next h =>
    exact ⟨le_max_left _ _,max_le (by linarith [pi_pos])
      (by linarith [later (not_le.mp h).le hx.2,pi_pos]),le_max_right _ _⟩

lemma value_step (hα : α ≤ 1/2) (hx : x ∈ Icc 0 (π/2)) (hy : y ∈ Icc 0 (π/2))
    {b : ℝ} (hb : 0 ≤ b) (h : y ≤ x + b) : value α x ≤ value α y + b := by
  have h0 := (value_bounds hα hy).1
  have h1 := (value_bounds hα hy).2.2
  by_cases ha : x ≤ π/4
  · rw [value,ite_eq_left ha]
    by_cases hc : y ≤ π/4
    · rw [value,ite_eq_left hc]; linarith
    · have hh := cos_fall (not_le.mp hc).le
      rw [halfway] at hh
      unfold price
      linarith
  rw [value,ite_eq_right ha]
  apply max_le (by linarith)
  rcases le_total x y with hxy|hyx
  · linarith [cos_fall hxy]
  have hm := cos_le_cos_of_nonneg_of_le_pi hy.1 (show x ≤ π by linarith [hx.2,pi_pos]) hyx
  linarith [pow_le_pow_left₀ (cos_nonneg_of_mem_Icc
    (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hx.1,pi_pos],hx.2⟩)) hm 2]

lemma angle_eq (ha : 0 ≤ A) (ha' : A ≤ M) : M*cos (angle A M)^2 = A := by
  have hm := ha.trans ha'
  rcases hm.eq_or_lt with hz|hz
  · rw [← hz,zero_mul]; linarith
  rw [(coordinates hz ha ha').1,div_pow,sq_sqrt ha,sq_sqrt hz.le,mul_div_cancel₀ _ hz.ne']

lemma early_ratio (hα : α ≤ 1/2) (hx : 0 ≤ x) (hx' : x ≤ π/4) :
    (price α-x)*sin (2*x) ≤ cos x ^ 2-α := by
  have hs := (early_slope hx hx' le_rfl).1
  rw [halfway] at hs
  unfold price
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr (sin_le_one (2*x)))]

lemma halt_mono (hα : α ≤ 1/2) (ha : 0 ≤ A) (ha' : A ≤ M)
    (hb : 0 ≤ B) (hb' : B ≤ m) (hm : m ≤ M) (h : A-B ≤ α*(M-m)) :
    potential α A M ≤ potential α B m := by
  let u := angle A M
  let v := angle B m
  have hu := range A M
  have hv := range B m
  have he : M*cos u ^ 2 = A := angle_eq ha ha'
  have hf : m*cos v ^ 2 = B := angle_eq hb hb'
  have hm0 := hb.trans hb'
  have hM := ha.trans ha'
  change M*value α u ≤ m*value α v
  have hl : M*(cos u ^ 2-α) ≤ m*value α v := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (value_bounds hα hv).2.2 hm0)
    unfold v u at *
    linarith
  by_cases hh : u ≤ π/4
  · rw [value,ite_eq_left hh]
    rcases hh.eq_or_lt with hh'|hu'
    · rw [hh',halfway] at hl
      unfold price
      rw [hh']
      linarith
    have hcos : 1/2 < cos u ^ 2 := by
      have ht := Real.cos_lt_cos_of_nonneg_of_le_pi hu.1 (by linarith [pi_pos] : π/4 ≤ π) hu'
      have hs : 0 < cos (π/4) := by rw [cos_pi_div_four]; positivity
      rw [← halfway]
      nlinarith
    have hpos : 0 < cos u ^ 2-α := by linarith
    have haid : (M-m)*(cos u ^ 2-α) ≤ m*(cos v ^ 2-cos u ^ 2) := by linarith
    rcases hm.eq_or_lt with hm'|hm'
    · have haB : A ≤ B := by
        rw [hm',sub_self,mul_zero] at h
        exact sub_nonpos.mp h
      have hvu : v ≤ u := by
        unfold u v angle
        rw [hm']
        exact arccos_le_arccos (sqrt_le_sqrt (div_le_div_of_nonneg_right haB hM))
      rw [value,ite_eq_left (hvu.trans hh),hm']
      exact mul_le_mul_of_nonneg_left (by linarith) hM
    have hlt : 0 < m*(cos v ^ 2-cos u ^ 2) :=
      (mul_pos (sub_pos.mpr hm') hpos).trans_le haid
    have hcos' := pos_of_mul_pos_right hlt hm0
    have hvu : v < u := by
      by_contra! ht
      have hle := cos_le_cos_of_nonneg_of_le_pi hu.1
        (show v ≤ π by linarith [hv.2,pi_pos]) ht
      have hnn : 0 ≤ cos v := cos_nonneg_of_mem_Icc ⟨by linarith [hv.1,pi_pos],hv.2⟩
      linarith [pow_le_pow_left₀ hnn hle 2]
    have hs := (early_slope hv.1 hvu.le hh).2
    have hsin : 0 < sin (2*u) := sin_pos_of_pos_of_lt_pi
      (by linarith [hv.1]) (by linarith [pi_pos])
    rw [value,ite_eq_left (hvu.le.trans hh)]
    apply le_of_mul_le_mul_right _ hsin
    linarith only [mul_le_mul_of_nonneg_left (early_ratio hα hu.1 hh) (sub_nonneg.mpr hm),
      haid,mul_le_mul_of_nonneg_left hs hm0]
  · rw [value,ite_eq_right hh,mul_max_of_nonneg _ _ hM,mul_zero]
    exact max_le (mul_nonneg hm0 (value_bounds hα hv).1) hl

variable {N r : ℕ} {γ : Type} [Fintype γ]

/-- A zero-error stop is a PSD decomposition supported on the answer sets. -/
structure Stop (Y X : Mat (Fin N)) (L : γ → Finset (Fin N)) where
  G : γ → Mat (Fin N)
  psd : ∀ i, (G i).PosSemidef
  support : ∀ i, select (L i) * G i * select (L i) = G i
  split : Y = X + ∑ i, G i
  survive : X.PosSemidef

variable {X Y : Mat (Fin N)} {L : γ → Finset (Fin N)}

lemma Stop.cone (hn : 2 ≤ N) (h : Stop Y X L) (hr : ∀ i, (L i).card ≤ r) :
    trace X ≤ trace Y ∧ A0 Y - A0 X ≤ ((r:ℝ)/N)*(trace Y - trace X) := by
  have hp := constant_proj hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht (i) : trace (select (L i) * h.G i) = trace (h.G i) := by
    exact congrArg trace (show select (L i) * h.G i = h.G i by
      calc
        _ = select (L i)*(select (L i)*h.G i*select (L i)) := by rw [h.support]
        _ = _ := by rw [← mul_assoc,← mul_assoc,(select_proj _).sq,h.support])
  have hs (i) : trace (constant N*h.G i) ≤ (r:ℝ)/N * trace (h.G i) := by
    by_cases he : (L i).card = 0
    · have hz := h.support i
      have hd : select (L i) = 0 := by simp [select,Finset.card_eq_zero.mp he]
      rw [hd,zero_mul,zero_mul] at hz
      simp [← hz]
    have hi : 0 < ((L i).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have hu := compression (select_proj (L i)) hp (h.psd i) (div_pos hi hn') (overlap (L i))
    rw [ht] at hu
    have hid : trace (select (L i)*constant N*select (L i)*h.G i) =
        trace (constant N*h.G i) := by
      conv => rhs; rw [← h.support i]
      simp only [← mul_assoc]
      rw [trace_mul_cycle (constant N*select (L i)) (h.G i) (select (L i)),← mul_assoc]
    rw [hid] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast hr i) hn'.le) (h.psd i).trace_nonneg)
  unfold A0
  rw [h.split,trace_add,add_sub_cancel_left,mul_add,trace_add,add_sub_cancel_left,
    total_trace,trace_sum,Finset.mul_sum]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (h.psd i).trace_nonneg),
    Finset.sum_le_sum fun i _ => hs i⟩

def cost (α : ℝ) (X : Mat (Fin N)) := potential α (A0 X) (trace X)

theorem onemark_b (hn : 2 ≤ N) (hrn : 2*r ≤ N)
    (L : γ → Finset (Fin N)) (hr : ∀ i, (L i).card ≤ r)
    (X Y : ℕ → Mat (Fin N)) (h0 : X 0 = constant N)
    (hq : ∀ t, Query (X t) (Y t)) (hs : ∀ t, Stop (Y t) (X (t+1)) L)
    (hf : Summable (fun t => trace (X t))) :
    (π/4+1/2-(r:ℝ)/N)/beta N ≤ ∑' t, trace (X t) := by
  let a := (r:ℝ)/N
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha : a ≤ 1/2 := by
    unfold a
    rw [div_le_iff₀ hn']
    linarith [show (2:ℝ)*r ≤ N by exact_mod_cast hrn]
  have hpsd (t : ℕ) : (X t).PosSemidef := by
    rw [← (hq t).pre]; exact posSemidef_sum _ (fun i _ => (hq t).psd i)
  have step (t : ℕ) : cost a (X t) ≤ cost a (X (t+1)) + beta N * trace (X t) := by
    obtain ⟨hm,hc⟩ := (hs t).cone hn hr
    obtain ⟨hay,hay'⟩ := const_mass hn (hq t).out_psd
    obtain ⟨hax,hax'⟩ := const_mass hn (hpsd (t+1))
    have he : cost a (Y t) ≤ cost a (X (t+1)) :=
      halt_mono ha hay hay' hax hax' hm hc
    have hu : value a (theta (X t)) ≤ value a (theta (Y t)) + beta N :=
      value_step ha (range _ _) (range _ _) (beta_data hn).1.le ((hq t).speed hn)
    apply le_trans _ (add_le_add he le_rfl)
    change trace (X t)*value a (theta (X t)) ≤ trace (Y t)*value a (theta (Y t)) + _
    rw [(hq t).conserve,mul_comm (beta N),← mul_add]
    exact mul_le_mul_of_nonneg_left hu (hpsd t).trace_nonneg
  have init : cost a (X 0) = price a := by
    change trace (X 0)*value a (theta (X 0)) = _
    rw [h0,(start hn).1,(start hn).2,value,ite_eq_left (by positivity),sub_zero,one_mul]
  have pref (T : ℕ) : price a ≤ cost a (X T) + beta N * ∑ t ∈ Finset.range T, trace (X t) := by
    induction T with
    | zero => simp [init]
    | succ t ih => rw [Finset.sum_range_succ]; linarith [step t]
  have lim : Tendsto (fun T => price a * trace (X T) +
      beta N * ∑ t ∈ Finset.range T, trace (X t)) atTop
      (𝓝 (beta N * ∑' t, trace (X t))) := by
    simpa using (hf.tendsto_atTop_zero.const_mul (price a)).add
      (hf.hasSum.tendsto_sum_nat.const_mul (beta N))
  rw [div_le_iff₀ (beta_data hn).1,mul_comm]
  apply ge_of_tendsto lim
  apply Eventually.of_forall
  intro T
  apply (pref T).trans
  refine add_le_add ?_ le_rfl
  rw [mul_comm (price a)]
  exact mul_le_mul_of_nonneg_left (value_bounds ha (range (A0 (X T)) (trace (X T)))).2.1
    (hpsd T).trace_nonneg

lemma root_rate : Tendsto (fun n : ℕ => 1/√(n:ℝ)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hl : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simp only [one_div]
    exact hl.inv_tendsto_atTop
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact show 0 < 1/√(n:ℝ) by positivity

lemma beta_limit : Tendsto (fun n : ℕ => beta n * √(n:ℝ)) atTop (𝓝 2) := by
  have hd : HasDerivAt arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have ht : Tendsto (fun z : ℝ => arcsin z/z) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add,arcsin_zero,sub_zero,div_eq_inv_mul,smul_eq_mul] using
      hd.tendsto_slope_zero_right
  have hh := (ht.comp root_rate).const_mul 2
  simpa only [Function.comp_def,beta,Real.sqrt_div (show (0:ℝ) ≤ 1 by norm_num),
    Real.sqrt_one,div_div_eq_mul_div,div_one,mul_assoc,mul_one] using hh

theorem equal_blocks (K : ℝ) :
    Tendsto (fun n : ℕ => ((π/4+1/2-1/K)/beta n)/√(n:ℝ)) atTop
      (𝓝 (π/8+1/4-1/(2*K))) := by
  have ht := (tendsto_const_nhds (x := π/4+1/2-1/K)).div beta_limit (by norm_num)
  rw [show π/8+1/4-1/(2*K) = (π/4+1/2-1/K)/2 by ring]
  apply ht.congr'
  exact Eventually.of_forall fun n => by simp only [Pi.div_apply,div_mul_eq_div_div]

end OneMark
end
end

section
open Matrix Readout
noncomputable section
namespace OneMark

/-- The necessity of y₁ ≥ 1 in the proof of the corollary has an exception
when the largest allowed output is a singleton. The bound itself holds. -/
theorem singleton_dual (i : Fin 2) :
    (2/3:ℝ) < 1 ∧
    ((2:ℝ) • constant 2 + (2/3:ℝ) • (1 - constant 2) - select {i}).PosSemidef := by
  let w : Fin 2 → ℝ := fun j => if j = i then 1 else 2
  have hw : (vecMulVec w w).PosSemidef := by simpa using posSemidef_vecMulVec_self_star w
  have he : (2:ℝ) • constant 2 + (2/3:ℝ) • (1 - constant 2) - select {i} =
      (1/3:ℝ) • vecMulVec w w := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [constant,select,w,diagonal_apply,Matrix.one_apply,vecMulVec_apply]
  rw [he]
  exact ⟨by norm_num,hw.smul (by norm_num)⟩

end OneMark
end
end

section
/-! Every finite reduced schedule, including a last round which overshoots
the readout line. Along each chord use the a.e. derivative of the value. -/
open Set MeasureTheory Filter Matrix
open scoped Topology Interval
noncomputable section
namespace Paper3.Finite

variable {k s ε ρ d : ℝ} {p q r : Mass} {H : Mat3}

def seg (ρ a b t : ℝ) := ρ*((1-t)*a+t*b)

lemma segD (ρ a b t : ℝ) : HasDerivAt (seg ρ a b) (ρ*(b-a)) t :=
  (lineD a b t).const_mul _

lemma segDif (a b t z : ℝ) (hr : 0 < ρ) :
    |seg ρ a b t - seg ρ a b z| = ρ * |b-a| * |t-z| := by
  rw [show seg ρ a b t - seg ρ a b z = ρ*(b-a)*(t-z) by unfold seg; ring,
    abs_mul,abs_mul,abs_of_pos hr]

lemma shrink_chord (hk : 2 ≤ k) (he : k = 1+s^2) (hr : r ⬝ᵥ r = 1)
    (h : Round s ε r p q H) (hp : p 0+p 1+p 2 = 1) (ρ z : ℝ)
    (hz : z ∈ Icc (0:ℝ) 1) : roundQ k s ρ p q z ≤ ρ^2 := by
  have hb := gapBound hk he hr h hp (by norm_num : (0:ℝ)<1) le_rfl hz
  have hgap : 0 ≤ gap (√(p 2)) (√(q 2)) z :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (sq_nonneg _))
      (mul_nonneg hz.1 (sq_nonneg _))
  have hunit : roundQ k s 1 p q z ≤ 1 := by linarith
  unfold roundQ at hunit ⊢
  rw [qscale]
  simp only [one_mul] at hunit
  exact mul_le_of_le_one_right (sq_nonneg _) hunit

lemma chord (hk : 2 ≤ k) (he : k = 1+s^2) (hr : r ⬝ᵥ r = 1)
    (h : Round s ε r p q H) (hp : p 0+p 1+p 2 = 1)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hv : ∀ t ∈ Icc (0:ℝ) d, 0 ≤ seg ρ (V0 s p) (V0 s q) t) :
    V1 k (ρ*U0 s p) (ρ*V0 s p) ≤
      V1 k (seg ρ (U0 s p) (U0 s q) d) (seg ρ (V0 s p) (V0 s q) d) + ε/r 2 := by
  let f := seg ρ (U0 s p) (U0 s q)
  let g := seg ρ (V0 s p) (V0 s q)
  let v := fun z => V1 k (f z) (g z)
  let F := fun z => W (roundQ k s ρ p q z)*ρ*length1 s p q
  have hM : ρ^2 < 1 := by nlinarith
  have hbox := shrink_chord hk he hr h hp ρ
  have hi (z) (hz : z ∈ Icc (0:ℝ) 1) := (hbox z hz).trans_lt hM
  have sub : Icc (0:ℝ) d ⊆ Icc 0 1 := Icc_subset_Icc_right hd.2
  have hin (z) (hz : z ∈ Icc (0:ℝ) d) : Inside k (f z) (g z) := by
    have hs := h.hs
    have ord (a : Mass) : V0 s a ≤ U0 s a := by
      unfold V0 U0
      linarith only [show 0 ≤ √(a 1)/s by positivity]
    refine ⟨hv z hz,?_,hi z (sub hz)⟩
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (ord p) (sub_nonneg.mpr (sub hz).2))
      (mul_le_mul_of_nonneg_left (ord q) hz.1)) hρ.le
  have hL : 0 ≤ W (ρ^2)*ρ*length1 s p q := by unfold W length1; positivity
  have hl : Lip (Icc 0 d) v (W (ρ^2)*ρ*length1 s p q) := by
    intro t ht z hz
    apply (pairBound hk (hin t ht) (hin z hz) (hbox t (sub ht)) (hbox z (sub hz)) hM).trans
    unfold f g length1
    rw [segDif _ _ _ _ hρ,segDif _ _ _ _ hρ]
    exact le_of_eq (by ring)
  have hac := hl.ac (a := 0) (b := d) hL (by rw [uIcc_of_le hd.1])
  have hint : IntervalIntegrable F volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro z hz
    have hz' := sub_pos.mpr (hi z hz)
    apply ContinuousAt.continuousWithinAt
    unfold F W; unfold roundQ Q at *
    fun_prop (disch := positivity)
  have hdv : (fun z => -deriv v z) ≤ᵐ[volume.restrict (Icc 0 d)] F := by
    have hne : ∀ᵐ z : ℝ, z ≠ d := by simp [ae_iff,measure_singleton]
    change ∀ᵐ z ∂volume.restrict (Icc 0 d), -deriv v z ≤ F z
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hl.diff hL hd.1,hne] with z dv hn hz
    have df : HasDerivAt f _ z := segD _ _ _ _
    have dg : HasDerivAt g _ z := segD _ _ _ _
    have hspeed := valSpeed hk (lt_of_le_of_ne hz.2 hn)
      (fun w hw => hin w ⟨hz.1.trans hw.1,hw.2⟩)
      df.differentiableAt dg.differentiableAt (dv hz)
    apply (neg_le_abs _).trans (hspeed.trans _)
    rw [df.deriv,dg.deriv,abs_mul,abs_mul,abs_of_pos hρ,← mul_add,← mul_assoc]
    exact le_rfl
  have hsub := hint.mono_set (show uIcc 0 d ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le hd.1,uIcc_of_le zero_le_one]; exact sub)
  have hdecr := intervalIntegral.integral_mono_ae_restrict hd.1
    hac.intervalIntegrable_deriv.neg hsub hdv
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,hac.integral_deriv_eq_sub] at hdecr
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] F :=
    Filter.Eventually.of_forall fun t => by change 0 ≤ F t; unfold F W length1; positivity
  have hall := hdecr.trans ((intervalIntegral.integral_mono_interval le_rfl hd.1 hd.2
    hpos hint).trans (weightround hk he hr h hp hρ hρ'.le hi))
  have hv0 : v 0 = V1 k (ρ*U0 s p) (ρ*V0 s p) := by simp [v,f,g,seg]
  rw [← hv0]
  change v 0 ≤ v d + _
  linarith

lemma drop_round (hk : 2 ≤ k) (he : k = 1+s^2) (hr : r ⬝ᵥ r = 1)
    (h : Round s ε r p q H) (hp : p 0+p 1+p 2 = 1)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hv : 0 ≤ V0 s p) :
    V1 k (ρ*U0 s p) (ρ*V0 s p) ≤
      (if V0 s q ≤ 0 then 0 else V1 k (ρ*U0 s q) (ρ*V0 s q)) + ε/r 2 := by
  let f := seg ρ (U0 s p) (U0 s q)
  let g := seg ρ (V0 s p) (V0 s q)
  have hv0 : 0 ≤ g 0 := by simpa [g,seg] using mul_nonneg hρ.le hv
  split
  next hq =>
    have hv1 : g 1 ≤ 0 := by simpa [g,seg] using mul_nonpos_of_nonneg_of_nonpos hρ.le hq
    have hc : ContinuousOn g (Icc (0:ℝ) 1) := by unfold g seg; fun_prop
    obtain ⟨z,hz,hzg,hg⟩ := firstHit zero_le_one hc hv0 hv1
    have hin : Inside k (f z) (g z) := by
      have hs := h.hs
      have hm (a : Mass) : 0 ≤ U0 s a := by unfold U0; positivity
      have hf : 0 ≤ f z := mul_nonneg hρ.le (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hz.2) (hm p)) (mul_nonneg hz.1 (hm q)))
      exact ⟨hzg.ge,by rwa [hzg],(shrink_chord hk he hr h hp ρ z hz).trans_lt (by nlinarith)⟩
    have hh := chord hk he hr h hp hρ hρ' hz hg
    change _ ≤ V1 k (f z) (g z) + _ at hh
    rw [hzg] at hin hh
    rwa [(Vlip hk).2.1 _ hin] at hh
  next hq =>
    have hg (z) (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ g z :=
      mul_nonneg hρ.le (add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) hv)
        (mul_nonneg hz.1 (not_le.mp hq).le))
    simpa [seg] using chord hk he hr h hp hρ hρ' (right_mem_Icc.mpr zero_le_one) hg

lemma telescope (hk : 2 ≤ k) (he : k = 1+s^2) (hr : r ⬝ᵥ r = 1)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (T : ℕ) (m : ℕ → Mass)
    (hstep : ∀ t < T, ∃ H, Round s ε r (m t) (m (t+1)) H)
    (hp : m 0 0+m 0 1+m 0 2 = 1)
    (hv : 0 < V0 s (m 0)) (hend : V0 s (m T) ≤ 0) :
    V1 k (ρ*U0 s (m 0)) (ρ*V0 s (m 0)) ≤ (T:ℝ)*(ε/r 2) := by
  induction T generalizing m with
  | zero => exact (hv.not_ge hend).elim
  | succ t ih =>
    obtain ⟨H,h⟩ := hstep 0 (Nat.succ_pos _)
    have hh := drop_round hk he hr h hp hρ hρ' hv.le
    rw [Nat.cast_succ,add_mul,one_mul]
    apply hh.trans
    apply add_le_add _ le_rfl
    split
    next => exact mul_nonneg (by positivity) (div_nonneg h.eps h.r2.le)
    next hn =>
      exact ih (fun i => m (i+1)) (fun i hi => hstep (i+1) (by omega))
        ((sumMass h hr).trans hp) (not_le.mp hn) hend

def dir (k N : ℝ) : Mass := ![1/√N, √(k-1)*(1/√N), √(N-k)/√N]

structure Exact (k N : ℝ) (T : ℕ) (m : ℕ → Mass) : Prop where
  start : m 0 = ![1,0,0]
  steps : ∀ t < T, ∃ H, Round (√(k-1)) (1/√N) (dir k N) (m t) (m (t+1)) H
  finish : (k-1)*m T 0 ≤ m T 1

lemma unit_dir {N : ℝ} (hk : 2 ≤ k) (hn : k < N) : dir k N ⬝ᵥ dir k N = 1 := by
  have hn0 : 0 < N := by linarith
  rw [dotProduct,Fin.sum_univ_three]
  change (1/√N)*(1/√N) + (√(k-1)*(1/√N))*(√(k-1)*(1/√N)) +
    (√(N-k)/√N)*(√(N-k)/√N) = 1
  rw [← sq,← sq,← sq,mul_pow,div_pow,div_pow,Real.sq_sqrt hn0.le,
    Real.sq_sqrt (sub_nonneg.mpr hn.le),Real.sq_sqrt (show 0 ≤ k-1 by linarith)]
  field_simp
  ring

lemma vk_pos (hk : 2 ≤ k) : 0 < tau k (Cstar k) := by
  have hk0 : 0 < k := by linarith
  have hc := (starData hk).1
  have hr := rdiag hk hc
  have hx : 0 < Cstar k := Real.sqrt_pos.mpr (rootData hk).1
  have hs : 0 ≤ k-2 := by linarith
  rw [closedform hk hc]
  exact add_pos_of_nonneg_of_pos (div_nonneg (Real.arccos_nonneg _) (by norm_num))
    (mul_pos (by positivity) (add_pos_of_pos_of_nonneg
      (Real.arcsin_pos.mpr (by positivity)) (Real.arcsin_nonneg.mpr (by positivity))))

theorem lbN {N : ℝ} {T : ℕ} {m : ℕ → Mass} (hk : 2 ≤ k) (hn : k < N)
    (h : Exact k N T m) :
    tau k (Cstar k)*√(N-k) ≤ T ∧
      tau k (Cstar k)*√N - tau k (Cstar k)*k/√N < T := by
  have hn0 : 0 < N := by linarith
  have hnk := sub_pos.mpr hn
  have hs : 0 < √(k-1) := Real.sqrt_pos.mpr (by linarith)
  have he : k = 1+(√(k-1))^2 := by rw [Real.sq_sqrt (by linarith)]; ring
  have hend : V0 (√(k-1)) (m T) ≤ 0 := by
    unfold V0
    rw [sub_nonpos,le_div_iff₀ hs,mul_comm]
    have hh := Real.sqrt_le_sqrt h.finish
    rwa [Real.sqrt_mul (show 0 ≤ k-1 by linarith)] at hh
  have ht : tau k (Cstar k) ≤ (T:ℝ)/√(N-k) := by
    let a := (T:ℝ)/√(N-k)
    have hl : Tendsto (fun z : ℝ => a + Real.arccos z/2) (𝓝[<] 1) (𝓝 a) := by
      have hi : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [Real.arccos_one] using (tendsto_const_nhds (x := a)).add
        ((Real.continuous_arccos.continuousAt.tendsto.comp hi).div_const 2)
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with ρ hρ' hρ
    apply (startCost hk (le_of_lt hρ) hρ').trans
    apply add_le_add _ le_rfl
    have hh := telescope hk he (unit_dir hk hn) hρ hρ' T m h.steps
      (by simp [h.start]) (by simp [h.start,V0]) hend
    have hd : (1/√N)/(dir k N 2) = 1/√(N-k) := by simp [dir]; field_simp
    rw [hd] at hh
    simpa [a,h.start,U0,V0,div_eq_mul_inv] using hh
  have ht' := (le_div_iff₀ (by positivity : 0 < √(N-k))).mp ht
  refine ⟨ht',lt_of_lt_of_le ?_ ht'⟩
  have hv := vk_pos hk
  have hh : √(N-k) < √N := Real.sqrt_lt_sqrt hnk.le (by linarith)
  rw [mul_div_assoc,← mul_sub]
  apply mul_lt_mul_of_pos_left _ hv
  rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
  nlinarith only [Real.sq_sqrt hn0.le,Real.sq_sqrt hnk.le,
    mul_lt_mul_of_pos_left hh (Real.sqrt_pos.mpr hnk)]

theorem k34 {N T : ℕ} {m : ℕ → Mass} :
    (6 ≤ N → 3 ∣ N → Exact 3 N T m → ⌈tau 3 (Cstar 3)*√((N:ℝ)-3)⌉₊ ≤ T) ∧
    (20 ≤ N → 4 ∣ N → Exact 4 N T m → ⌈tau 4 (Cstar 4)*√((N:ℝ)-4)⌉₊ ≤ T) := by
  constructor
  · intro hn _ h
    exact Nat.ceil_le.mpr (lbN (by norm_num) (by exact_mod_cast (show 3 < N by omega)) h).1
  · intro hn _ h
    exact Nat.ceil_le.mpr (lbN (by norm_num) (by exact_mod_cast (show 4 < N by omega)) h).1

end Paper3.Finite
end
end

section
/-! Discretization loss. The reciprocal arcsine estimate is also used in
the two-block expected cost. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace Paper3.Coeff

variable {x t k : ℝ}

lemma reciprocal_sin (ht : 0 < t) (ht' : t ≤ 1) :
    t/2 ≤ sin t ∧ |sin t / t - (1 - sin t ^ 2/6)| ≤ t^4 := by
  have hb := sin_bound (show |t| ≤ 1 by rwa [abs_of_pos ht])
  rw [abs_of_pos ht,abs_le] at hb
  have hp3 : t^3 ≤ t := by
    linarith only [mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith) ht.le]
  have hp5 : t^5 ≤ t^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith)
      (show 0 ≤ t^3 by positivity)]
  have hlow : t/2 ≤ sin t := by linarith [hb.1]
  have hhigh := sin_le ht.le
  have hs1 : sin t ^ 2 ≤ t^2 := by nlinarith
  have hs2 : t^2 - sin t ^ 2 ≤ t^4 := by
    have he : t-sin t ≤ t^3/2 := by linarith [hb.1,show 0 ≤ t^3 by positivity]
    have hn := mul_le_mul he (show t+sin t ≤ 2*t by linarith)
      (show 0 ≤ t+sin t by linarith) (by positivity)
    linarith only [hn]
  refine ⟨hlow,?_⟩
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ ht]
    linarith only [hb.1,mul_le_mul_of_nonneg_right hs2 ht.le,show 0 ≤ t^5 by positivity]
  · rw [sub_le_iff_le_add,div_le_iff₀ ht]
    linarith only [hb.2,mul_le_mul_of_nonneg_right hs1 ht.le,show 0 ≤ t^5 by positivity]

lemma reciprocal (hx : 0 < x) (hx' : x ≤ 1) (ht : arcsin x ≤ 1) :
    |x / arcsin x - (1 - x^2/6)| ≤ 16*x^4 := by
  obtain ⟨h1,h2⟩ := reciprocal_sin (arcsin_pos.mpr hx) ht
  rw [sin_arcsin (by linarith) hx'] at h1 h2
  apply h2.trans
  convert pow_le_pow_left₀ (arcsin_pos.mpr hx).le (show arcsin x ≤ 2*x by linarith) 4 using 1
  ring

def V (k : ℝ) := tau k (Cstar k)
def coeff (k : ℝ) := (2*k*V k-(k-1)*arccos (Cstar k))/12
def localTime (u : ℝ) := π/(4*arcsin (√2*u))

theorem two : coeff 2 = V 2/3 ∧ V 2 = π/(4*√2) := by
  have h := twoBlocks
  unfold coeff V
  rw [h.1,h.2,arccos_one]
  exact ⟨by ring,rfl⟩

/-- Here u is 1 / √N. The error bound is O(u³), hence also O(1/N). -/
theorem aK_two (hu : 0 < x) (hs : √2*x ≤ 1) (ht : arcsin (√2*x) ≤ 1) :
    |localTime x - (V 2/x - coeff 2*x)| ≤ 64*V 2*x^3 := by
  have h2 : (√2)^2 = 2 := sq_sqrt (by norm_num)
  have hv : 0 < V 2 := by rw [two.2]; positivity
  have hh := reciprocal (show 0 < √2*x by positivity) hs ht
  rw [mul_pow,h2,mul_pow,show (√2)^4 = 4 by nlinarith [congrArg (fun t : ℝ => t^2) h2] ] at hh
  have he : localTime x - (V 2/x - coeff 2*x) =
      V 2/x * (√2*x/arcsin (√2*x)-(1-2*x^2/6)) := by
    unfold localTime
    rw [two.1,two.2]
    have ht' := arcsin_pos.mpr (show 0 < √2*x by positivity)
    field_simp; ring
  rw [he,abs_mul,abs_of_pos (div_pos hv hu)]
  apply (mul_le_mul_of_nonneg_left hh (div_pos hv hu).le).trans
  exact le_of_eq (by field_simp; ring)

/-- Local angle after subtracting the initial half rotation β. Here c = cos x,
x = φ - θ, and z = sin² θ. -/
def phase (k c z : ℝ) :=
  arcsin (c * √(1-k*z) / √(R k c-k*z)) +
  arcsin ((k-2)*c / (2*√(R k c-k*z)))

def J (k c u : ℝ) := arccos c/(2*arcsin u) + phase k c (u^2)/(2*arcsin (√k*u))

lemma phase_zero (hk : 2 ≤ k) (hc : Feasible k 1 x) :
    tau k x = arccos x/2 + phase k x 0/(2*√k) := by
  rw [closedform hk hc]
  simp only [phase,mul_zero,sub_zero,sqrt_one,mul_one]
  ring

lemma combine (hk : 2 ≤ k) :
    coeff k = arccos (Cstar k)/12 + k*phase k (Cstar k) 0/(12*√k) := by
  unfold coeff V
  rw [phase_zero hk (starData hk).1]
  ring

/-- In the frame of Theorem UN, a backwards rotation of (B,C) by β
has second component sin x. The shift cancels the half-round in m₁. -/
lemma unrotate {c d u v a b h : ℝ} (hh : 0 < h) (hv : 0 < v)
    (hk : h^2 = k) (hu : u^2 + v^2 = 1) (hb : b^2 = 1-k*u^2)
    (ha : a = h*u) :
    let B := ((c*v-d*u) - (k-1)*(u/v)*(d*v+c*u))/h
    let C := b/v*(d*v+c*u)
    B*b + C*a = c*b/(h*v) ∧ C*b - B*a = d := by
  subst a k
  dsimp only
  constructor
  · field_simp
    linear_combination c*b*hu
  · field_simp
    linear_combination (d*v+c*u)*hb - c*u*hu

lemma stationary (hk : 2 < k) :
    let c := Cstar k
    0 < c ∧ c < 1 ∧ k*c^2 < 4 ∧
    (k-2) = (k-1)*√(1-c^2)*√(4-k*c^2) := by
  have hk1 : 0 < k-1 := by linarith
  have hk0 : 0 < k := by linarith
  have hk2 := sub_pos.mpr hk
  obtain ⟨hp,_,_,he⟩ := rootData hk.le
  have hc := (starData hk.le).2
  have hc' : 0 < Cstar k := sqrt_pos.mpr hp
  have h1 : Xstar k < 1 := sub_lt_self _ (by positivity)
  have h4 : k*Xstar k < 4 := by
    unfold Xstar; field_simp; nlinarith
  have ha : 0 < 1-(Cstar k)^2 := by linarith
  have hb : 0 < 4-k*(Cstar k)^2 := by rw [hc]; linarith
  refine ⟨hc',by nlinarith,by rw [hc]; exact h4,?_⟩
  apply (sq_eq_sq₀ hk2.le (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt ha.le,sq_sqrt hb.le,hc]
  unfold Poly at he
  linarith

end Paper3.Coeff
end
end

section
/-! An exact angle parametrization, with coordinates (cos x, sin² θ).
The phase after undoing β has zero derivative in its second coordinate
at the optimal switch. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace Paper3.Coeff

variable {k c u z : ℝ}
def mainTime (k : ℝ) (p : ℝ × ℝ) := arccos p.1/2 + phase k p.1 p.2/(2*√k)

lemma smooth_args (hk : 2 < k) (hc : 0 < c) (hc1 : c < 1) (hc4 : k*c^2 < 4) :
    0 < R k c ∧ 0 < 1-(c/√(R k c))^2 ∧ 0 < 1-((k-2)*c/(2*√(R k c)))^2 := by
  have hq : Q k c c < 1 := by rw [qdiag]; nlinarith
  have hq0 : Q k c 0 < 1 := by rw [qzero]; linarith
  have hr := rpos hk.le hq
  have h0 : 0 < k := by linarith
  refine ⟨hr,?_,?_⟩
  · rw [← show Z k c c = c/√(R k c) by unfold Z; ring,zIdentity hr]
    have := sub_pos.mpr hq
    positivity
  · rw [← neg_sq ((k-2)*c/(2*√(R k c))),← show Z k c 0 = -((k-2)*c/(2*√(R k c))) by
      unfold Z; ring,zIdentity hr]
    have := sub_pos.mpr hq0
    positivity

lemma smooth_main (hk : 2 < k) (hc : 0 < c) (hc1 : c < 1) (hc4 : k*c^2 < 4) :
    ContDiffAt ℝ 2 (mainTime k) (c,0) := by
  obtain ⟨hr,h1,h2⟩ := smooth_args hk hc hc1 hc4
  have hsin {f : ℝ × ℝ → ℝ} (hd : ContDiffAt ℝ 2 f (c,0))
      (hh : 0 < 1-(f (c,0))^2) : ContDiffAt ℝ 2 (fun x => arcsin (f x)) (c,0) :=
    (Real.contDiffAt_arcsin (by intro h; rw [h] at hh; norm_num at hh)
      (by intro h; rw [h] at hh; norm_num at hh)).comp _ hd
  unfold mainTime phase
  apply ContDiffAt.add
  · exact ((Real.contDiffAt_arccos (show c ≠ -1 by linarith) hc1.ne).comp
      (c,(0:ℝ)) contDiffAt_fst).div_const _
  · apply ContDiffAt.div_const
    apply ContDiffAt.add
    · refine hsin ?_ ?_
      · unfold R at *
        fun_prop (disch := simp <;> positivity)
      · simpa using h1
    · refine hsin ?_ ?_
      · unfold R at *
        fun_prop (disch := simp; positivity)
      · simpa using h2

lemma scale_derivative (hk : 2 < k) (hc : 0 < c) (hc1 : c < 1) (hc4 : k*c^2 < 4)
    (hs : k-2 = (k-1)*√(1-c^2)*√(4-k*c^2)) :
    HasDerivAt (phase k c) 0 0 := by
  have hk0 : 0 < k := by linarith
  have h1 : 0 < 1-c^2 := by nlinarith
  have h4 := sub_pos.mpr hc4
  obtain ⟨hr,hx,hy⟩ := smooth_args hk hc hc1 hc4
  let f := fun z => √(1-k*z)
  let g := fun z => √(R k c-k*z)
  have df : HasDerivAt f (-k/2) 0 := by
    simpa [f] using ((((hasDerivAt_id' (0:ℝ)).const_mul k).const_sub 1).sqrt (by simp))
  have dg : HasDerivAt g (-k/(2*√(R k c))) 0 := by
    simpa [g] using ((((hasDerivAt_id' (0:ℝ)).const_mul k).const_sub (R k c)).sqrt
      (by simpa using hr.ne'))
  have da := (df.const_mul c).div dg (by simpa [g] using (sqrt_pos.mpr hr).ne')
  have db := (hasDerivAt_const (0:ℝ) ((k-2)*c)).div (dg.const_mul 2)
    (by simp [g]; positivity)
  have ha := (dAsin (z := c*f 0/g 0) (by simpa [f,g] using hx)).comp 0 da
  have hb := (dAsin (z := (k-2)*c/(2*g 0)) (by simpa [g] using hy)).comp 0 db
  have hxa : 1-(c/√(R k c))^2 = k*(1-c^2)/R k c := by
    rw [← show Z k c c = c/√(R k c) by unfold Z; ring,zIdentity hr,qdiag]
  have hya : 1-((k-2)*c/(2*√(R k c)))^2 = k*(4-k*c^2)/4/R k c := by
    rw [← neg_sq ((k-2)*c/(2*√(R k c))),← show Z k c 0 = -((k-2)*c/(2*√(R k c))) by
      unfold Z; ring,zIdentity hr,qzero]
    ring
  convert ha.add hb using 1 <;> try rfl
  simp only [f,g,mul_zero,sub_zero,sqrt_one,mul_one,hxa,hya,
    Real.sqrt_div (by positivity : 0 ≤ k*(1-c^2)),
    Real.sqrt_div (by positivity : 0 ≤ k*(4-k*c^2)/4),
    Real.sqrt_div (by positivity : 0 ≤ k*(4-k*c^2)),sqrt_mul hk0.le]
  rw [show √(4:ℝ) = 2 by norm_num]
  field_simp
  rw [sq_sqrt hr.le]
  unfold R
  have hs' : k-2 = (k-1)*√(1-c^2)*√(4-c^2*k) := by rw [mul_comm (c^2),← hs]
  rw [hs']
  have h4' : 0 < 4-c^2*k := by rw [mul_comm (c^2)]; exact h4
  field_simp
  linear_combination -c*k*(k-1)*√(4-c^2*k) * (sq_sqrt h1.le)

lemma stationary_main (hk : 2 < k) : fderiv ℝ (mainTime k) (Cstar k,0) = 0 := by
  let c := Cstar k
  obtain ⟨hc,h1,h4,he⟩ := stationary hk
  have hd := ((smooth_main hk hc h1 h4).differentiableAt (by norm_num)).hasFDerivAt
  let F := fderiv ℝ (mainTime k) (c,0)
  have htime : (fun x => mainTime k (x,0)) = Tform k := by
    ext x
    simp only [mainTime,phase,mul_zero,sub_zero,sqrt_one,mul_one,Tform,A]
    rw [show Z k x x = x/√(R k x) by unfold Z; ring,
      show Z k x 0 = -((k-2)*x/(2*√(R k x))) by unfold Z; ring,arcsin_neg]
    ring
  have hdx : HasDerivAt (fun x => mainTime k (x,0)) 0 c := by
    rw [htime]
    have ht := dT hk.le hc.le h1 h4
    have hz : Tprime k c = 0 := by unfold Tprime c; rw [← he,sub_self,zero_div]
    rwa [hz] at ht
  have hdy : HasDerivAt (fun z => mainTime k (c,z)) 0 0 := by
    simpa only [mainTime,zero_div] using
      (((scale_derivative hk hc h1 h4 he).div_const (2*√k)).const_add (arccos c/2))
  have hx : F (1,0) = 0 := by
    have dx := hd.comp_hasDerivAt_of_eq c ((hasDerivAt_id' c).prodMk (hasDerivAt_const c (0:ℝ))) rfl
    exact dx.unique hdx
  have hy : F (0,1) = 0 := by
    have dy := hd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0:ℝ) c).prodMk (hasDerivAt_id' 0)) rfl
    exact dy.unique hdy
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  change F (x,y) = 0
  rw [show (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) by ext <;> simp,
    map_add,map_smul,map_smul,hx,hy,smul_zero,smul_zero,add_zero]

lemma quadratic {f : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f a) (hs : fderiv ℝ f a = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ p, ‖p-a‖ < δ → |f p-f a| ≤ C*‖p-a‖^2 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by norm_num)
  obtain ⟨C,U,hU,hL⟩ := hd.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (hf.eventually (by simp)))
  refine ⟨C,C.coe_nonneg,δ,hδ,?_⟩
  intro p hp
  let S := Metric.closedBall a ‖p-a‖
  have hs' (q) (hq : q ∈ S) := hsub (show q ∈ Metric.ball a δ from (Metric.mem_closedBall.mp hq).trans_lt hp)
  have hdiff (q) (hq : q ∈ S) : DifferentiableAt ℝ f q :=
    (show ContDiffAt ℝ 2 f q from (hs' q hq).2).differentiableAt (by norm_num)
  have hbound (q) (hq : q ∈ S) : ‖fderiv ℝ f q‖ ≤ (C:ℝ)*‖p-a‖ := by
    have h := hL.dist_le_mul q (hs' q hq).1 a (mem_of_mem_nhds hU)
    rw [hs,dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hq) C.coe_nonneg)
  have hh := (convex_closedBall a ‖p-a‖).norm_image_sub_le_of_norm_fderiv_le hdiff
    hbound (Metric.mem_closedBall_self (norm_nonneg _)) (show p ∈ S by
      rw [Metric.mem_closedBall,dist_eq_norm])
  simpa only [Real.norm_eq_abs,mul_assoc,sq] using hh

def loss (k c z : ℝ) := arccos c/12 + k*phase k c z/(12*√k)
def remConst (k : ℝ) := 16*π*(1+k^2)

lemma phase_bound (k c z : ℝ) : |phase k c z| ≤ π := by
  unfold phase
  rw [abs_le]
  generalize c*√(1-k*z)/√(R k c-k*z) = a
  generalize (k-2)*c/(2*√(R k c-k*z)) = b
  constructor <;> linarith [(arcsin_mem_Icc a).1,(arcsin_mem_Icc a).2,
    (arcsin_mem_Icc b).1,(arcsin_mem_Icc b).2]

lemma phases (hk : 2 ≤ k) (c z : ℝ) :
    |arccos c/2| ≤ π ∧ |phase k c z/(2*√k)| ≤ π := by
  have h : 1 ≤ √k := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  constructor
  · rw [abs_of_nonneg (div_nonneg (arccos_nonneg _) (by norm_num))]
    linarith [arccos_le_pi c,pi_pos]
  · rw [abs_div,abs_of_pos (show 0 < 2*√k by linarith),div_le_iff₀ (by linarith)]
    linarith only [phase_bound k c z,mul_le_mul_of_nonneg_left h pi_pos.le,pi_pos]

lemma small_rates (_hk : 2 ≤ k) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ u ≤ 1 ∧ arcsin u ≤ 1 ∧
      √k*u ≤ 1 ∧ arcsin (√k*u) ≤ 1 ∧ arcsin u ≤ 2*u := by
  have ht : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun u : ℝ => √k*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (√k)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (ge_mem_nhds zero_lt_one),
    ht'.eventually (ge_mem_nhds zero_lt_one),
    ht.arcsin.eventually (ge_mem_nhds (show arcsin 0 < 1 by simp)),
    ht'.arcsin.eventually (ge_mem_nhds (show arcsin 0 < 1 by simp))]
    with u hu hu1 hk1 ha hb
  have hp : 0 < u := hu
  have hl := (reciprocal_sin (arcsin_pos.mpr hp) ha).1
  rw [sin_arcsin (by linarith) hu1] at hl
  exact ⟨hp,hu1,ha,hk1,hb,by linarith⟩

lemma estimate (hk : 2 ≤ k) (hu : 0 < u) (hu' : u ≤ 1) (ha : arcsin u ≤ 1)
    (hv : √k*u ≤ 1) (hb : arcsin (√k*u) ≤ 1) (c : ℝ) :
    |u*J k c u-mainTime k (c,u^2)+u^2*loss k c (u^2)| ≤ remConst k*u^4 := by
  have hk0 : 0 < k := by linarith
  have ht := arcsin_pos.mpr hu
  have hv0 : 0 < √k*u := by positivity
  have hs := arcsin_pos.mpr hv0
  have h1 := reciprocal hu hu' ha
  have h2 := reciprocal hv0 hv hb
  rw [mul_pow,sq_sqrt hk0.le,mul_pow,show (√k)^4 = k^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt hk0.le] ] at h2
  obtain ⟨hx,hy⟩ := phases hk c (u^2)
  have he : u*J k c u-mainTime k (c,u^2)+u^2*loss k c (u^2) =
      arccos c/2*(u/arcsin u-(1-u^2/6)) +
      phase k c (u^2)/(2*√k)*(√k*u/arcsin (√k*u)-(1-k*u^2/6)) := by
    unfold J mainTime loss
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  unfold remConst
  linarith only [mul_le_mul hx h1 (abs_nonneg _) pi_pos.le,
    mul_le_mul hy h2 (abs_nonneg _) pi_pos.le]

lemma time_error (hk : 2 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ c z : ℝ,
    max |c-Cstar k| |z| < δ →
      |mainTime k (c,z)-V k| ≤ C*(max |c-Cstar k| |z|)^2 := by
  obtain ⟨hc,h1,h4,_⟩ := stationary hk
  obtain ⟨C,hC,δ,hδ,h⟩ := quadratic (smooth_main hk hc h1 h4) (stationary_main hk)
  refine ⟨C,hC,δ,hδ,?_⟩
  intro c z hz
  have ht : mainTime k (Cstar k,0) = V k := (phase_zero hk.le (starData hk.le).1).symm
  have hn : ‖(c,z)-(Cstar k,0)‖ = max |c-Cstar k| |z| := by
    rw [Prod.norm_def]; simp
  rw [← ht,← hn]
  exact h _ (hn.trans_lt hz)

theorem aK_aligned (hk : 2 < k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      |J k (Cstar k) u-(V k/u-coeff k*u)| ≤ M*u^3 := by
  obtain ⟨C,hC,δ,hδ,ht⟩ := time_error hk
  have hk0 : 0 < k := by linarith
  refine ⟨remConst k+C+k*C,by unfold remConst; positivity,?_⟩
  have hi : Tendsto (fun u : ℝ => u^2) (𝓝[>] 0) (𝓝 0) := by
    have hbase : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hbase.pow 2
  filter_upwards [small_rates hk.le,hi.eventually (gt_mem_nhds hδ)] with u hu hδ'
  obtain ⟨h0,h1,ha,hv,hb,_⟩ := hu
  have hmax : max |Cstar k-Cstar k| |u^2| = u^2 := by
    simp [abs_of_nonneg (sq_nonneg u),sq_nonneg]
  have herr := ht (Cstar k) (u^2) (hmax.trans_lt hδ')
  rw [hmax,← pow_mul] at herr
  have hm := estimate hk.le h0 h1 ha hv hb (Cstar k)
  have hd : loss k (Cstar k) (u^2)-coeff k =
      k/6*(mainTime k (Cstar k,u^2)-V k) := by
    unfold loss mainTime
    rw [combine hk.le,V,phase_zero hk.le (starData hk.le).1]; ring
  have he : u*(J k (Cstar k) u-(V k/u-coeff k*u)) =
      (u*J k (Cstar k) u-mainTime k (Cstar k,u^2)+u^2*loss k (Cstar k) (u^2)) +
      (1-u^2*k/6)*(mainTime k (Cstar k,u^2)-V k) := by
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ h0.ne']
    linarith only [congrArg (fun z => u^2*z) hd]
  apply le_of_mul_le_mul_left _ h0
  have hprod (y : ℝ) : u * |y| = |u*y| := by rw [abs_mul,abs_of_pos h0]
  rw [hprod,he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hl : |1-u^2*k/6| ≤ 1+k := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right
      (show u^2 ≤ 1 by nlinarith) hk0.le,mul_nonneg (sq_nonneg u) hk0.le]
  linarith only [hm,mul_le_mul hl herr (abs_nonneg _) (by positivity)]

lemma grid_estimate (hk : 2 < k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ c : ℝ, |c-Cstar k| ≤ 2*u →
      J k c u ≤ V k/u + M*u := by
  obtain ⟨C,hC,δ,hδ,ht⟩ := time_error hk
  have hk0 : 0 < k := by linarith
  refine ⟨remConst k+4*C+π*(1+k),by unfold remConst; positivity,?_⟩
  filter_upwards [small_rates hk.le,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (half_pos hδ))] with u hu hδ' c hc
  obtain ⟨h0,h1,ha,hv,hb,_⟩ := hu
  have hm : max |c-Cstar k| |u^2| ≤ 2*u := max_le hc (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hh := ht c (u^2) (hm.trans_lt (by change u < δ/2 at hδ'; linarith))
  have hm' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_trans (abs_nonneg _) (le_max_left _ _)) hm 2) hC
  have hest := estimate hk.le h0 h1 ha hv hb c
  have hl : -(π*(1+k)) ≤ loss k c (u^2) := by
    obtain ⟨hx,hy⟩ := phases hk.le c (u^2)
    have hlow := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hk0.le
    rw [show loss k c (u^2) = (arccos c/2 + k*(phase k c (u^2)/(2*√k)))/6 by unfold loss; ring]
    linarith only [hlow,(abs_le.mp hx).1,pi_pos,mul_pos pi_pos hk0]
  have hc' : 0 ≤ remConst k := by unfold remConst; positivity
  have h4 : u^4 ≤ u^2 := by nlinarith [show u^2 ≤ u by nlinarith]
  apply le_of_mul_le_mul_left _ h0
  rw [mul_add,mul_div_cancel₀ _ h0.ne']
  linarith only [(abs_le.mp hest).2,(abs_le.mp hh).2,hm',
    mul_le_mul_of_nonneg_left hl (sq_nonneg u),mul_le_mul_of_nonneg_left h4 hc']

def index (k u : ℝ) := ⌊arccos (Cstar k)/(2*arcsin u)⌋₊+1
def shift (k u : ℝ) := 2*(index k u:ℝ)*arcsin u - arcsin u

lemma rounding (k : ℝ) (hu : 0 < u) :
    |shift k u-arccos (Cstar k)| ≤ arcsin u := by
  have ht := arcsin_pos.mpr hu
  have hx := arccos_nonneg (Cstar k)
  have h0 := Nat.floor_le (a := arccos (Cstar k)/(2*arcsin u)) (by positivity)
  have h1 := Nat.lt_floor_add_one (arccos (Cstar k)/(2*arcsin u))
  rw [le_div_iff₀ (by positivity)] at h0
  rw [div_lt_iff₀ (by positivity)] at h1
  unfold shift index
  rw [Nat.cast_succ,abs_le]
  constructor <;> linarith

theorem aK_grid (hk : 2 < k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      J k (cos (shift k u)) u ≤ V k/u+M*u ∧
      0 ≤ shift k u ∧ 2*(index k u:ℝ)*arcsin u ≤ π/2 := by
  obtain ⟨M,hM,hest⟩ := grid_estimate hk
  obtain ⟨hc,hc1,_,_⟩ := stationary hk
  have hx := arccos_pos.mpr hc1
  have hx' := arccos_lt_pi_div_two.mpr hc
  refine ⟨M,hM,?_⟩
  filter_upwards [hest,small_rates hk.le,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (half_pos hx)),mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < (π/2-arccos (Cstar k))/4 by linarith))]
    with u hu hh ha hb
  have hr := rounding k hh.1
  have h2 := hh.2.2.2.2.2
  have hcos := Real.abs_cos_sub_cos_le (shift k u) (arccos (Cstar k))
  rw [cos_arccos (by linarith) hc1.le] at hcos
  refine ⟨hu _ (hcos.trans (hr.trans h2)),?_⟩
  rw [mem_Iio] at ha hb
  rw [abs_le] at hr
  unfold shift at *
  constructor <;> linarith [hr.1,hr.2]

end Paper3.Coeff
end
end

section
/-! Bridge from the analytic expansion to the exact frame of Theorem UN.
For the upper half circle atan2(C,B) is arccos(B/ρ). We also verify
the polar coordinates, including the sign of C. -/
open Filter Set Real
open scoped Topology
noncomputable section
namespace Paper3.Coeff
variable {k u x c t : ℝ}

def fa (k u φ : ℝ) :=
  √(k-1)/√k*(cos φ + tan (arcsin u)*sin φ)
def fb (k u φ : ℝ) :=
  (cos φ - (k-1)*tan (arcsin u)*sin φ)/√k
def fc (k u φ : ℝ) :=
  cos (arcsin (√k*u))/cos (arcsin u)*sin φ
def radius (k u φ : ℝ) := √(1-fa k u φ^2)
def startAngle (k u φ : ℝ) := arccos (fb k u φ/radius k u φ)
def endAngle (k u φ : ℝ) :=
  arccos (-((k-2)*fa k u φ)/(2*√(k-1)*radius k u φ))

def valid (k u t : ℝ) : Prop :=
  let φ := 2*t*arcsin u
  φ ≤ π/2 ∧ 0 < radius k u φ ∧
  radius k u φ*cos (startAngle k u φ) = fb k u φ ∧
  radius k u φ*sin (startAngle k u φ) = fc k u φ ∧
  (k-2)*fa k u φ ≤ 2*√(k-1)*radius k u φ ∧
  startAngle k u φ ≤ endAngle k u φ ∧ endAngle k u φ + arcsin (√k*u) ≤ π

def paperJ (k u t : ℝ) :=
  let φ := 2*t*arcsin u
  t + (endAngle k u φ-startAngle k u φ)/(2*arcsin (√k*u))

def values (k u : ℝ) : Set ℝ := {q | ∃ i : ℕ, valid k u i ∧ q = paperJ k u i}
def U (k u : ℝ) := sInf (values k u)

def arg0 (k c u : ℝ) := c*√(1-k*u^2)/√(R k c-k*u^2)
def argF (k c u : ℝ) := (k-2)*c/(2*√(R k c-k*u^2))

structure Interior (k c u : ℝ) : Prop where
  pos : 0 < u
  small : u < 1
  smallK : √k*u < 1
  rad : 0 < R k c-k*u^2
  low : √k*u ≤ arg0 k c u
  last : argF k c u ≤ √(1-k*u^2)

lemma regular (hk : 2 < k) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (Cstar k))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, Interior k (f u) u := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨hc,h1,h4,_⟩ := stationary hk
  obtain ⟨hr,_,hy⟩ := smooth_args hk hc h1 h4
  have ht := (hu.pow 2).const_mul k
  have hv : Tendsto (fun u : ℝ => R k (f u)-k*u^2) (𝓝[>] 0) (𝓝 (R k (Cstar k))) := by
    simpa [R] using ((tendsto_const_nhds (x := k)).sub ((hf.pow 2).const_mul (k-1))).sub ht
  have hb : Tendsto (fun u : ℝ => √(1-k*u^2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).sqrt
  have ha : Tendsto (fun u => arg0 k (f u) u) (𝓝[>] 0) (𝓝 (Cstar k/√(R k (Cstar k)))) := by
    simpa [arg0] using! (hf.mul hb).div hv.sqrt (by positivity)
  have hd : Tendsto (fun u => argF k (f u) u) (𝓝[>] 0)
      (𝓝 ((k-2)*Cstar k/(2*√(R k (Cstar k))))) :=
    (hf.const_mul (k-2)).div (hv.sqrt.const_mul 2) (by positivity)
  have hx : Tendsto (fun u : ℝ => √k*u) (𝓝[>] 0) (𝓝 0) := by simpa using hu.const_mul (√k)
  filter_upwards [self_mem_nhdsWithin,hu.eventually (gt_mem_nhds zero_lt_one),
    hx.eventually (gt_mem_nhds zero_lt_one),hv.eventually (lt_mem_nhds hr),
    hx.eventually_lt ha (by positivity),hd.eventually_lt hb (by nlinarith only [hy])]
    with u hp hs hs' hr' hl hh
  exact ⟨hp,hs,hs',hr',hl.le,hh.le⟩

lemma normalize_frame (hk : 2 < k) (hi : Interior k (cos x) u) :
    let v := cos (arcsin u)
    let b := cos (arcsin (√k*u))
    let φ := x+arcsin u
    fa k u φ = √(k-1)*cos x/(√k*v) ∧
    radius k u φ = √(R k (cos x)-k*u^2)/(√k*v) ∧
    fb k u φ*b + fc k u φ*(√k*u) = cos x*b/(√k*v) ∧
    fc k u φ*b - fb k u φ*(√k*u) = sin x := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hu := hi.pos
  have h1 := hi.small
  have h2 := hi.smallK
  have hv : 0 < cos (arcsin u) := by rw [cos_arcsin]; exact sqrt_pos.mpr (by nlinarith)
  have hv' : u^2+cos (arcsin u)^2 = 1 := by
    rw [cos_arcsin,sq_sqrt (by nlinarith)]; ring
  have hb : cos (arcsin (√k*u))^2 = 1-k*u^2 := by
    rw [cos_arcsin,sq_sqrt (by nlinarith [show 0 < √k*u by positivity]),mul_pow,sq_sqrt hk0.le]
  dsimp only
  have ha : fa k u (x+arcsin u) = √(k-1)*cos x/(√k*cos (arcsin u)) := by
    rw [fa,tan_eq_sin_div_cos,cos_add,sin_add,sin_arcsin (by linarith) h1.le]
    field_simp
    linear_combination cos x*hv'
  refine ⟨ha,?_,?_⟩
  · rw [radius,ha,div_pow,mul_pow,mul_pow,sq_sqrt hk1.le,sq_sqrt hk0.le,
      show 1-(k-1)*cos x^2/(k*cos (arcsin u)^2) =
        (R k (cos x)-k*u^2)/(k*cos (arcsin u)^2) by
        unfold R; field_simp; linear_combination k*hv',
      sqrt_div hi.rad.le,sqrt_mul hk0.le,sqrt_sq hv.le]
  · simp only [fb,fc,tan_eq_sin_div_cos,cos_add,sin_add,sin_arcsin (by linarith) h1.le]
    exact unrotate (c := cos x) (d := sin x) (sqrt_pos.mpr hk0) hv
      (sq_sqrt hk0.le) hv' hb rfl
end Paper3.Coeff
end
end

section
open Filter Set Real
open scoped Topology
noncomputable section
namespace Paper3.Coeff
variable {k u x : ℝ}

lemma angle_back {r B C a β : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ π/2)
    (hx : B*cos β+C*sin β = r*a) (hy : C*cos β-B*sin β = r*√(1-a^2)) :
    arccos (B/r) = π/2-arcsin a+β ∧ r*cos (arccos (B/r)) = B ∧
    r*sin (arccos (B/r)) = C := by
  have h0 : 0 ≤ arccos a + β := add_nonneg (arccos_nonneg _) hb
  have hh : r*cos (arccos a + β) = B := by
    rw [cos_add,cos_arccos (by linarith) ha',sin_arccos]
    linear_combination -cos β*hx + sin β*hy + B*(sin_sq_add_cos_sq β)
  have hv : r*sin (arccos a + β) = C := by
    rw [sin_add,cos_arccos (by linarith) ha',sin_arccos]
    linear_combination -sin β*hx - cos β*hy + C*(sin_sq_add_cos_sq β)
  have he : arccos (B/r) = arccos a + β := by
    rw [show B/r = cos (arccos a + β) by rw [← hh,mul_div_cancel_left₀ _ hr.ne'],
      arccos_cos h0 (by linarith [arccos_le_pi_div_two.mpr ha])]
  rw [he]
  exact ⟨by rw [arccos_eq_pi_div_two_sub_arcsin],hh,hv⟩

lemma sine_length (hk : 2 < k) (hi : Interior k (cos x) u)
    (h0 : 0 ≤ x) (hx : x ≤ π/2) :
    let r := √(R k (cos x)-k*u^2)/(√k*cos (arcsin u))
    arg0 k (cos x) u ≤ 1 ∧ sin x = r*√(1-arg0 k (cos x) u^2) := by
  have hk0 : 0 < k := by linarith
  have hu := hi.pos
  have hu' := hi.small
  have hv : 0 < 1-u^2 := by nlinarith
  have hb : 0 < 1-k*u^2 := by
    have hh := hi.smallK
    have h := show (√k*u)^2 < 1 by nlinarith [show 0 < √k*u by positivity]
    rw [mul_pow,sq_sqrt hk0.le] at h; linarith
  have hr := hi.rad
  have he : 1-arg0 k (cos x) u^2 =
      (k*(1-u^2)*sin x^2)/(R k (cos x)-k*u^2) := by
    rw [arg0,div_pow,mul_pow,sq_sqrt hb.le,sq_sqrt hr.le]
    field_simp
    unfold R
    linear_combination -k*(1-u^2)*(sin_sq_add_cos_sq x)
  have hs := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hn : 0 ≤ 1-arg0 k (cos x) u^2 := by rw [he]; positivity
  refine ⟨by nlinarith only [hn],?_⟩
  rw [he,sqrt_div (by positivity),sqrt_mul (by positivity),sqrt_sq hs,sqrt_mul hk0.le,
    cos_arcsin]
  field_simp

end Paper3.Coeff
end
end

section
open Filter Set Real
open scoped Topology
noncomputable section
namespace Paper3.Coeff
variable {k u x t : ℝ}

lemma frame_angles (hk : 2 < k) (hi : Interior k (cos x) u)
    (h0 : 0 ≤ x) (hx : x ≤ π/2) :
    let φ := x+arcsin u
    let β := arcsin (√k*u)
    0 < radius k u φ ∧
    radius k u φ*cos (startAngle k u φ) = fb k u φ ∧
    radius k u φ*sin (startAngle k u φ) = fc k u φ ∧
    (k-2)*fa k u φ ≤ 2*√(k-1)*radius k u φ ∧
    startAngle k u φ ≤ endAngle k u φ ∧ endAngle k u φ + β ≤ π ∧
    endAngle k u φ - startAngle k u φ = phase k (cos x) (u^2) - β := by
  have hk0 : 0 < k := by linarith
  have hs : 0 < k-1 := by linarith
  have hu := hi.pos
  have hu' := hi.small
  have hr := hi.rad
  have hv : 0 < cos (arcsin u) := by rw [cos_arcsin]; exact sqrt_pos.mpr (by nlinarith)
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hx⟩
  have hb : 0 < √k*u := by positivity
  have hp := arcsin_pos.mpr hb
  have hp' := (arcsin_mem_Icc (√k*u)).2
  have hβ : cos (arcsin (√k*u)) = √(1-k*u^2) := by rw [cos_arcsin,mul_pow,sq_sqrt hk0.le]
  let φ := x+arcsin u
  obtain ⟨ha,hρ,hb0,hb1⟩ := normalize_frame hk hi
  obtain ⟨ha0,hc0⟩ := sine_length hk hi h0 hx
  have hρ0 : 0 < radius k u φ := by unfold φ; rw [hρ]; positivity
  have hα := hb.le.trans hi.low
  have hω := angle_back (B := fb k u φ) (C := fc k u φ) hρ0 hα ha0 hp.le hp' (by
    unfold φ
    rw [sin_arcsin (by linarith) hi.smallK.le,hb0,hρ,hβ,arg0]
    field_simp) (by
    unfold φ
    rw [sin_arcsin (by linarith) hi.smallK.le,hb1,hρ]
    exact hc0)
  have he : (k-2)*fa k u φ/(2*√(k-1)*radius k u φ) = argF k (cos x) u := by
    unfold φ
    rw [ha,hρ,argF]
    field_simp
  have hωf : endAngle k u φ = π/2 + arcsin (argF k (cos x) u) := by
    rw [endAngle,neg_div,he,arccos_eq_pi_div_two_sub_arcsin,arcsin_neg,sub_neg_eq_add]
  have hω0 : startAngle k u φ = π/2 - arcsin (arg0 k (cos x) u) + arcsin (√k*u) := hω.1
  have hf : 0 ≤ argF k (cos x) u := by
    have := sub_pos.mpr hk
    unfold argF; positivity
  have hlast := hi.last
  rw [← hβ] at hlast
  have hff := arcsin_le_arcsin hlast
  rw [← sin_pi_div_two_sub (arcsin (√k*u)),arcsin_sin (by linarith [pi_pos]) (by linarith)] at hff
  refine ⟨hρ0,hω.2.1,hω.2.2,?_,?_⟩
  · have hh := he.trans_le (hlast.trans (cos_le_one _))
    rw [div_le_iff₀ (by positivity),one_mul] at hh
    exact hh
  · change startAngle k u φ ≤ endAngle k u φ ∧ endAngle k u φ + arcsin (√k*u) ≤ π ∧
      endAngle k u φ - startAngle k u φ = _
    rw [hω0,hωf]
    exact ⟨by linarith [arcsin_le_arcsin hi.low,arcsin_nonneg.mpr hf],
      by linarith,by unfold phase arg0 argF; ring⟩

theorem frame_link (hk : 2 < k) (hi : Interior k (cos x) u)
    (h0 : 0 ≤ x) (hx : x+arcsin u ≤ π/2) (ht : 2*t*arcsin u = x+arcsin u) :
    valid k u t ∧ paperJ k u t = J k (cos x) u := by
  have hk0 : 0 < k := by linarith
  have hu := hi.pos
  have hθ := arcsin_pos.mpr hu
  have hβ := arcsin_pos.mpr (show 0 < √k*u by positivity)
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := frame_angles hk hi h0 (by linarith)
  unfold valid paperJ
  dsimp only
  rw [ht]
  refine ⟨⟨hx,ha,hb,hc,hd,he,hf⟩,?_⟩
  rw [hg,J,arccos_cos h0 (by linarith [pi_pos])]
  field_simp
  linear_combination arcsin (u*√k)*ht

end Paper3.Coeff
end
end

section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Paper3.Coeff
variable {k u : ℝ}

lemma two_link (hu : 0 < u) :
    valid 2 u 0 ∧ paperJ 2 u 0 = localTime u := by
  have h0 : 0 < √2 := by positivity
  have h2 : (√2)^2 = 2 := sq_sqrt (by norm_num)
  have hρ : radius 2 u 0 = 1/√2 := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    have ha : fa 2 u 0 = 1/√2 := by norm_num [fa]
    rw [ha,sq_sqrt (by rw [div_pow,h2]; norm_num),div_pow,h2]; norm_num
  have hb : fb 2 u 0 = 1/√2 := by simp [fb]
  have hc : fc 2 u 0 = 0 := by simp [fc]
  have hw : startAngle 2 u 0 = 0 := by
    rw [startAngle,hb,hρ,div_self (by positivity),arccos_one]
  have hf : endAngle 2 u 0 = π/2 := by simp [endAngle]
  unfold valid paperJ
  dsimp only
  rw [mul_zero,zero_mul,hw,hf,hρ,hb,hc]
  have hh := (arcsin_mem_Icc (√2*u)).2
  have hβ := arcsin_pos.mpr (show 0 < √2*u by positivity)
  refine ⟨⟨by linarith [pi_pos],by positivity,by simp,by simp,
    by rw [sub_self,zero_mul]; positivity,by linarith [pi_pos],by linarith⟩,?_⟩
  unfold localTime
  field_simp
  ring

lemma shift_limit (hk : 2 < k) :
    Tendsto (fun u => cos (shift k u)) (𝓝[>] 0) (𝓝 (Cstar k)) := by
  obtain ⟨hc,h1,_,_⟩ := stationary hk
  have hi : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hθ : Tendsto (fun u : ℝ => arcsin u) (𝓝[>] 0) (𝓝 0) := by simpa using hi.arcsin
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hθ
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hh := abs_cos_sub_cos_le (shift k u) (arccos (Cstar k))
  rw [cos_arccos (by linarith) h1.le] at hh
  rw [Real.norm_eq_abs]
  exact hh.trans (rounding k hu)

lemma U_le (hk : 2 ≤ k) (hu : 0 < u) {q : ℝ} (h : q ∈ values k u) : U k u ≤ q := by
  have hk0 : 0 < k := by linarith
  apply csInf_le _ h
  refine ⟨0,?_⟩
  rintro _ ⟨m,hm,rfl⟩
  have h1 := sub_nonneg.mpr hm.2.2.2.2.2.1
  exact add_nonneg (Nat.cast_nonneg m)
    (div_nonneg h1 (mul_nonneg (by norm_num) (arcsin_nonneg.mpr (by positivity))))

theorem aK_upper (hk : 2 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, (values k u).Nonempty ∧ U k u ≤ V k/u+M*u := by
  rcases hk.eq_or_lt with he|hk
  · subst k
    have hv := Finite.vk_pos (show (2:ℝ) ≤ 2 by norm_num)
    change 0 < V 2 at hv
    refine ⟨64*V 2,by positivity,?_⟩
    filter_upwards [small_rates (le_refl (2:ℝ))] with u hh
    obtain ⟨h0,h1,_,hs,ht,_⟩ := hh
    obtain ⟨ha,hb⟩ := two_link h0
    have hm : localTime u ∈ values 2 u := ⟨0,by simpa using ha,by simpa using hb.symm⟩
    refine ⟨⟨_,hm⟩,(U_le (by norm_num) h0 hm).trans ?_⟩
    have hl := (abs_le.mp (aK_two h0 hs ht)).2
    rw [two.1] at hl
    have h3 : u^3 ≤ u := by nlinarith [show u^2 ≤ u by nlinarith]
    linarith only [hl,mul_le_mul_of_nonneg_left h3 hv.le,mul_pos hv h0]
  · obtain ⟨M,hM,h⟩ := aK_grid hk
    refine ⟨M,hM,?_⟩
    filter_upwards [h,regular hk (shift_limit hk)] with u hg hi
    have ht : 2*(index k u:ℝ)*arcsin u = shift k u + arcsin u := by unfold shift; ring
    obtain ⟨ha,hb⟩ := frame_link hk hi hg.2.1 (ht.symm.trans_le hg.2.2) ht
    have hm : J k (cos (shift k u)) u ∈ values k u := ⟨index k u,ha,hb.symm⟩
    exact ⟨⟨_,hm⟩,(U_le hk.le hi.pos hm).trans hg.1⟩

theorem aK_exact (hk : 2 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ m : ℕ,
      (if k = 2 then m = 0 else 2*m*arcsin u-arcsin u = arccos (Cstar k)) →
      valid k u m ∧ |paperJ k u m - (V k/u-coeff k*u)| ≤ M*u^3 := by
  rcases hk.eq_or_lt with he|hk
  · subst k
    have hv : 0 < V 2 := Finite.vk_pos (by norm_num)
    refine ⟨64*V 2,by positivity,?_⟩
    filter_upwards [small_rates (le_refl (2:ℝ))] with u hh m hm
    simp at hm
    subst m
    rw [Nat.cast_zero,(two_link hh.1).2]
    exact ⟨(two_link hh.1).1,aK_two hh.1 hh.2.2.2.1 hh.2.2.2.2.1⟩
  · obtain ⟨M,hM,h⟩ := aK_aligned hk
    obtain ⟨hc,h1,_,_⟩ := stationary hk
    have hx := arccos_lt_pi_div_two.mpr hc
    refine ⟨M,hM,?_⟩
    filter_upwards [h,regular hk (tendsto_const_nhds (x := Cstar k)),
      small_rates hk.le,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (half_pos (sub_pos.mpr hx)))] with u hh hi hu hb m hm
    simp [hk.ne'] at hm
    rw [mem_Iio] at hb
    have hcos := cos_arccos (show -1 ≤ Cstar k by linarith) h1.le
    have hreg : Interior k (cos (arccos (Cstar k))) u := by rwa [hcos]
    obtain ⟨ha,hj⟩ := frame_link hk hreg (arccos_nonneg _)
      (by linarith [hu.2.2.2.2.2]) (sub_eq_iff_eq_add.mp hm)
    rw [hj,hcos]
    exact ⟨ha,hh⟩

end Paper3.Coeff
end
end

section
/-! Finite-cost Las Vegas schedules in the level basis. -/
noncomputable section
open Matrix Real Filter Set
open scoped Topology
namespace Paper3.LV

def alive (p : Mass) := p 0+p 1+p 2
def gap (p : Mass) := p 0-p 1
def cone (s : ℝ) (g : Mass) := (∀ i, 0 ≤ g i) ∧ g 1 = s^2*g 0

/-- The post-query state is the sum of the live state and the halt. -/
structure Step (s e : ℝ) (r p p' : Mass) : Prop where
  live : ∀ i, 0 ≤ p' i
  move : ∃ (H : Mat3) (g : Mass), cone s g ∧ Round s e r p (p'+g) H

structure Schedule (s e : ℝ) (r : Mass) (p : ℕ → Mass) : Prop where
  step : ∀ t, Step s e r (p t) (p (t+1))
  finite : Summable (fun t => alive (p t))

def cost (p : ℕ → Mass) := ∑' t, alive (p t)

def costs (s e : ℝ) (r : Mass) : Set ℝ :=
  {a | ∃ p, p 0 = (![1,0,0] : Mass) ∧ Schedule s e r p ∧ cost p = a}

variable {s e : ℝ} {r p p' q q' : Mass} {m n : ℕ → Mass}

lemma Step.nonneg (h : Step s e r p p') (i : Fin 3) : 0 ≤ p i := by
  obtain ⟨H,_,_,hm⟩ := h.move
  exact hm.psd.diag_nonneg.trans (hm.cap i)

lemma Step.mono (h : Step s e r p p') (hr : r ⬝ᵥ r = 1) : alive p' ≤ alive p := by
  obtain ⟨H,g,hg,hm⟩ := h.move
  have hh := sumMass hm hr
  simp only [Pi.add_apply] at hh
  unfold alive
  linarith only [hh,hg.1 0,hg.1 1,hg.1 2]

lemma Step.add (h : Step s e r p p') (j : Step s e r q q') :
    Step s e r (p+q) (p'+q') := by
  obtain ⟨H,g,hg,hm⟩ := h.move
  obtain ⟨J,f,hf,hj⟩ := j.move
  refine ⟨fun i => add_nonneg (h.live i) (j.live i),H+J,g+f,⟨?_,?_⟩,
    hm.hs,hm.eps,hm.r0,hm.r1,hm.r2,hm.psd.add hj.psd,?_,?_⟩
  · exact fun i => add_nonneg (hg.1 i) (hf.1 i)
  · simp only [Pi.add_apply,hg.2,hf.2,mul_add]
  · exact fun i => add_le_add (hm.cap i) (hj.cap i)
  · intro i
    have ha := hm.step i
    have hb := hj.step i
    simp only [Pi.add_apply,mul_add,add_mul,Matrix.add_apply] at ha hb ⊢
    linarith

lemma alive_add (p q : Mass) : alive (p+q) = alive p + alive q := by
  simp only [alive,Pi.add_apply]; ring

theorem program_add (h : Schedule s e r m) (j : Schedule s e r n) :
    Schedule s e r (m+n) ∧ cost (m+n) = cost m+cost n := by
  constructor
  · refine ⟨fun t => (h.step t).add (j.step t),?_⟩
    simpa only [Pi.add_apply,alive_add] using h.finite.add j.finite
  · simpa only [cost,Pi.add_apply,alive_add] using h.finite.tsum_add j.finite

theorem vanishes (h : Schedule s e r m) :
    Tendsto (fun t => alive (m t)) atTop (𝓝 0) := h.finite.tendsto_atTop_zero

lemma Schedule.nonneg (h : Schedule s e r m) (t : ℕ) : 0 ≤ alive (m t) :=
  add_nonneg (add_nonneg ((h.step t).nonneg 0) ((h.step t).nonneg 1)) ((h.step t).nonneg 2)

lemma Schedule.abs_gap (h : Schedule s e r m) (t : ℕ) : |gap (m t)| ≤ alive (m t) := by
  rw [abs_le]; unfold gap alive
  constructor <;> linarith [(h.step t).nonneg 0,(h.step t).nonneg 1,(h.step t).nonneg 2]

section Two

def dir (e z : ℝ) : Mass := ![e,e,z]
structure Rotation (e z b : ℝ) : Prop where
  ep : 0 < e
  zp : 0 < z
  norm : 2*e^2+z^2 = 1
  co : cos b = 1-4*e^2
  si : sin b = 2*√2*e*z
  pos : 0 < b
  stop : b ≤ π/2

variable {z b : ℝ}

lemma Rotation.unit (h : Rotation e z b) : dir e z ⬝ᵥ dir e z = 1 := by
  rw [dotProduct,Fin.sum_univ_three]
  change e*e+e*e+z*z = 1
  linarith [h.norm]

def tr3 (H : Mat3) := H 0 0 + H 1 1 + H 2 2
def dx (H : Mat3) := H 0 0 - H 1 1
def dy (H : Mat3) := √2*(H 0 2-H 1 2)

lemma symm_entry {H : Mat3} (h : H.PosSemidef) (i j : Fin 3) : H i j = H j i := by
  simpa using congrArg (fun M : Mat3 => M j i) h.isHermitian.eq

/-- The two coordinates of a queried state lie in a disk of radius tr H.
No rank restriction on H is used. -/
lemma disk {H : Mat3} (h : H.PosSemidef) : dx H ^ 2 + dy H ^ 2 ≤ tr3 H ^ 2 := by
  let a := H 0 0+H 1 1+2*H 0 1
  let c := H 0 0+H 1 1-2*H 0 1
  have h1 (t : ℝ) : 0 ≤ a*(t*t) + (2*dx H)*t + c := by
    have ht := psdEval h ![1+t,-1+t,0]
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_three,symm_entry h 1 0] at ht
    unfold a c dx
    linarith only [ht]
  have h2 (t : ℝ) : 0 ≤ H 2 2*(t*t) + (2*(H 0 2-H 1 2))*t + c := by
    have ht := psdEval h ![1,-1,t]
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_three,symm_entry h 1 0,
      symm_entry h 2 0,symm_entry h 2 1] at ht
    unfold c
    linarith only [ht]
  have hd1 := discrim_le_zero h1
  have hd2 := discrim_le_zero h2
  unfold discrim a c at hd1
  unfold discrim c at hd2
  unfold dy tr3
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hd1,hd2,sq_nonneg (2*H 0 1+H 2 2)]

set_option maxHeartbeats 1200000 in
lemma move_gap (hb : Rotation e z b) {H : Mat3} (h : Round 1 e (dir e z) p q H) :
    gap q = gap p + (cos b - 1)*dx H - sin b*dy H := by
  unfold gap dx dy
  rw [h.step 0,h.step 1,hb.co,hb.si]
  simp only [Matrix.mul_apply,Fin.sum_univ_three,reflect_entry,dir]
  norm_num [symm_entry h.psd 1 0,symm_entry h.psd 2 0,symm_entry h.psd 2 1]
  linear_combination 2*e*z*(H 0 2-H 1 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma support (hb : Rotation e z b) (h : Step 1 e (dir e z) p p')
    {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hs : (u-v*cos b)^2 + (v*sin b)^2 ≤ d^2) :
    u*gap p-v*gap p' ≤ d*alive p := by
  obtain ⟨H,g,hg,hr⟩ := h.move
  have hh := move_gap hb hr
  have hcone : gap (p'+g) = gap p' := by simp [gap,hg.2]
  rw [hcone] at hh
  have htr : 0 ≤ tr3 H :=
    add_nonneg (add_nonneg hr.psd.diag_nonneg hr.psd.diag_nonneg) hr.psd.diag_nonneg
  have hdiff : |u-v| ≤ d := by
    apply (sq_le_sq₀ (abs_nonneg _) hd).mp
    rw [sq_abs]
    linarith only [hs,mul_nonneg (mul_nonneg hu hv) (sub_nonneg.mpr (cos_le_one b)),
      congrArg (fun t => v^2*t) (sin_sq_add_cos_sq b)]
  have hrem : |gap p-dx H| ≤ alive p-tr3 H := by
    unfold gap dx alive tr3
    rw [abs_le]
    constructor <;> linarith [hr.cap 0,hr.cap 1,hr.cap 2]
  have hrest := (le_abs_self ((u-v)*(gap p-dx H))).trans
    ((abs_mul _ _).le.trans (mul_le_mul hdiff hrem (abs_nonneg _) hd))
  have ht : (u-v*cos b)*dx H + (v*sin b)*dy H ≤ d*tr3 H := by
    have hu' := mul_le_mul hs (disk hr.psd) (by positivity) (sq_nonneg d)
    apply le_of_sq_le_sq _ (mul_nonneg hd htr)
    linarith only [hu',sq_nonneg ((u-v*cos b)*dy H-v*sin b*dx H)]
  rw [hh]
  linarith only [hrest,ht]

lemma initial (hb : Rotation e z b) (h : Step 1 e (dir e z) ![1,0,0] p) :
    cos b ≤ gap p := by
  obtain ⟨H,g,hg,hr⟩ := h.move
  have h0 : H 0 0 ≤ 1 := hr.cap 0
  have h1 : H 1 1 = 0 := le_antisymm (hr.cap 1) hr.psd.diag_nonneg
  have h2 : H 2 2 = 0 := le_antisymm (hr.cap 2) hr.psd.diag_nonneg
  have hd := disk hr.psd
  unfold dx tr3 at hd
  rw [h1,h2] at hd
  have hy : dy H = 0 := by nlinarith
  have hh := move_gap hb hr
  have hcone : gap (p+g) = gap p := by simp [gap,hg.2]
  rw [hcone,hy,show gap ![1,0,0] = 1 by simp [gap],dx,h1] at hh
  linarith only [hh,mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr (cos_le_one b))]

lemma Rotation.sin_pos (h : Rotation e z b) : 0 < sin b :=
  Real.sin_pos_of_pos_of_lt_pi h.pos (by linarith [h.stop,pi_pos])

lemma Rotation.cos_nn (h : Rotation e z b) : 0 ≤ cos b :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.pos,pi_pos],h.stop⟩

lemma next_lower (hb : Rotation e z b) (h : Step 1 e (dir e z) p p')
    {a w : ℝ} (ha : 0 < a) (ha' : a+b ≤ π/2)
    (hw : 0 ≤ w) (ht : alive p ≤ 1) (hg : cos a + sin b*w ≤ gap p) :
    cos (a+b) + sin b*(w+(1-alive p)) ≤ gap p' := by
  have hsin := hb.sin_pos
  have hs : 0 < sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [hb.pos,pi_pos])
  have hc : sin a ≤ sin (a+b) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ha' (by linarith [hb.pos])
  have hid : (sin (a+b)-sin a*cos b)^2 + (sin a*sin b)^2 ≤ sin b^2 := by
    rw [sin_add]
    linarith only [congrArg (fun t => t * sin b^2) (sin_sq_add_cos_sq a)]
  have hu := support hb h (hs.le.trans hc) hs.le hsin.le hid
  have hdiff : sin (a+b)*cos a - sin a*cos (a+b) = sin b := by
    rw [mul_comm (sin a),← sin_sub,add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hu,hdiff,mul_le_mul_of_nonneg_left hg (hs.le.trans hc),
    mul_le_mul_of_nonneg_right hc (mul_nonneg hsin.le hw),
    mul_le_mul_of_nonneg_right (sin_le_one a) (mul_nonneg hsin.le (sub_nonneg.mpr ht))]

def pref (m : ℕ → Mass) (t : ℕ) := ∑ i ∈ Finset.range t, alive (m i)

lemma savings (hb : Rotation e z b) (h : Schedule 1 e (dir e z) m) (hi : m 0 = ![1,0,0])
    (t : ℕ) (ht : (t:ℝ)*b ≤ π/2) :
    alive (m t) ≤ 1 ∧ 0 ≤ (t:ℝ)-pref m t ∧
      cos (t*b)+sin b*(t-pref m t) ≤ gap (m t) := by
  induction t with
  | zero => simp [hi,alive,pref,gap]
  | succ t ih =>
    have hcast : ((t+1:ℕ):ℝ)*b = t*b+b := by push_cast; ring
    rw [hcast] at ht
    obtain ⟨hm,hw,hg⟩ := ih (by linarith [hb.pos])
    have he : ((t+1:ℕ):ℝ)-pref m (t+1) = (t-pref m t)+(1-alive (m t)) := by
      rw [pref,Finset.sum_range_succ,pref,Nat.cast_succ]; ring
    rw [hcast,he]
    refine ⟨((h.step t).mono hb.unit).trans hm,add_nonneg hw (sub_nonneg.mpr hm),?_⟩
    rcases Nat.eq_zero_or_pos t with hz|hp
    · subst t
      have hh := h.step 0
      rw [hi] at hh
      simpa [pref,hi,alive] using initial hb hh
    · exact next_lower hb (h.step t) (mul_pos (by positivity) hb.pos) ht hw hm hg

lemma tail_step (hb : Rotation e z b) (h : Step 1 e (dir e z) p p') :
    max 0 (gap p) ≤ sin b*alive p + max 0 (gap p') := by
  have hd : (1-cos b*cos b)^2+(cos b*sin b)^2 ≤ sin b^2 := by
    rw [show 1-cos b*cos b = sin b^2 by nlinarith [sin_sq_add_cos_sq b] ]
    linarith only [congrArg (fun t => sin b^2*t) (sin_sq_add_cos_sq b)]
  have hu := support hb h zero_le_one hb.cos_nn hb.sin_pos.le hd
  have hm : 0 ≤ alive p := add_nonneg (add_nonneg (h.nonneg 0) (h.nonneg 1)) (h.nonneg 2)
  apply max_le (add_nonneg (mul_nonneg hb.sin_pos.le hm) (le_max_left _ _))
  have hh : cos b * gap p' ≤ max 0 (gap p') := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.cos_nn)
    exact mul_le_of_le_one_left (le_max_left _ _) (cos_le_one b)
  linarith

lemma tail_bound (hb : Rotation e z b) (h : Schedule 1 e (dir e z) m) (t : ℕ) :
    sin b*pref m t + gap (m t) ≤ sin b*cost m := by
  have hp (i : ℕ) (hi : t ≤ i) :
      sin b*pref m t + gap (m t) ≤ sin b*pref m i + max 0 (gap (m i)) := by
    induction i,hi using Nat.le_induction with
    | base => exact add_le_add le_rfl (le_max_right _ _)
    | succ i hi ih =>
      have he : pref m (i+1) = pref m i + alive (m i) := Finset.sum_range_succ _ _
      rw [he]
      linarith [tail_step hb (h.step i)]
  have ht : Tendsto (fun i => sin b*pref m i + alive (m i)) atTop (𝓝 (sin b*cost m)) := by
    simpa [cost,pref] using (h.finite.hasSum.tendsto_sum_nat.const_mul (sin b)).add (vanishes h)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop t] with i hi
  exact (hp i hi).trans (add_le_add le_rfl
    (max_le (h.nonneg i) ((le_abs_self _).trans (h.abs_gap i))))

theorem lower (hb : Rotation e z b) (t : ℕ) (ht : (t:ℝ)*b ≤ π/2)
    (h : Schedule 1 e (dir e z) m) (hi : m 0 = ![1,0,0]) :
    (t:ℝ)+cos (t*b)/sin b ≤ cost m := by
  rw [← le_sub_iff_add_le',div_le_iff₀ hb.sin_pos]
  linarith only [(savings hb h hi t ht).2.2,tail_bound hb h t]


/-! An attaining schedule. Coordinates are the sum and difference of the
first two signed amplitudes and √2 times the third. -/
def state (u v w : ℝ) : Mass := ![((u+v)/2)^2, ((u-v)/2)^2,w^2/2]
def localVec (u v w : ℝ) : Mass := ![(u+v)/2,(v-u)/2,w/√2]

lemma state_pos (u v w : ℝ) (i : Fin 3) : 0 ≤ state u v w i := by
  fin_cases i <;> simp [state] <;> positivity

lemma state_gap (u v w : ℝ) : gap (state u v w) = u*v := by
  simp [state,gap]; ring

lemma state_alive (u v w : ℝ) : alive (state u v w) = (u^2+v^2+w^2)/2 := by
  simp [state,alive]; ring

lemma swing (hb : Rotation e z b) (u v w : ℝ) :
    reflect (dir e z) *ᵥ localVec u v w =
    localVec u (cos b*v-sin b*w) (-(sin b*v+cos b*w)) := by
  have h2 : (√2)^2 = 2 := sq_sqrt (by norm_num)
  have hn := hb.norm
  ext i
  fin_cases i <;>
    simp [mulVec,dotProduct,Fin.sum_univ_three,reflect_entry,dir,localVec,hb.co,hb.si]
  · field_simp
    ring_nf
    rw [h2]
    ring
  · field_simp
    ring_nf
    rw [h2]
    ring
  · field_simp
    linear_combination -2*w*hn

lemma swing_step (hb : Rotation e z b) (u v w : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hg : cone 1 q)
    (hout : p+q = state u (cos b*v-sin b*w) (sin b*v+cos b*w)) :
    Step 1 e (dir e z) (state u v w) p := by
  let f := localVec u v w
  let R := reflect (dir e z)
  have hs : Rᵀ = R := by
    ext i j
    simp only [R,transpose_apply,reflect_entry]
    by_cases hij : i = j
    · subst j; rfl
    · simp [hij,Ne.symm hij]; ring
  have hv : f ᵥ* R = R *ᵥ f := by rw [← mulVec_transpose,hs]
  have diag (a d t : ℝ) (i : Fin 3) :
      localVec a d t i * localVec a d t i = state a d t i := by
    fin_cases i <;> simp [localVec,state,← sq,div_pow,Real.sq_sqrt]; ring
  have hh : (vecMulVec f f).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star f
  refine ⟨hp,vecMulVec f f,q,hg,by norm_num,hb.ep.le,rfl,?_,hb.zp,hh,
    fun i => (diag _ _ _ i).le,?_⟩
  · change e = 1*e
    ring
  · intro i
    rw [hout,mul_vecMulVec,vecMulVec_mul,vecMulVec_apply,vecMulVec_apply]
    change _ = _ + (R *ᵥ f) i * (f ᵥ* R) i - f i*f i
    rw [hv,show R *ᵥ f = _ from swing hb u v w]
    unfold f
    rw [diag,diag]
    simp only [state,neg_sq]; ring

def path (b : ℝ) (t : ℕ) := state 1 (cos (t*b)) (sin (t*b))

lemma path_alive (b : ℝ) (t : ℕ) : alive (path b t) = 1 := by
  rw [path,state_alive]
  linarith [sin_sq_add_cos_sq (t*b)]

lemma path_step (hb : Rotation e z b) (t : ℕ) (hp : ∀ i, 0 ≤ p i)
    (hg : cone 1 q) (he : p+q = path b (t+1)) :
    Step 1 e (dir e z) (path b t) p := by
  apply swing_step hb _ _ _ hp hg
  rw [he,path,Nat.cast_succ,add_mul,one_mul,cos_add,sin_add]
  congr 1 <;> ring

lemma stay (hb : Rotation e z b) : Step 1 e (dir e z) 0 0 := by
  refine ⟨fun _ => le_rfl,0,0,⟨fun _ => le_rfl,by simp⟩,by norm_num,hb.ep.le,rfl,
    show e = 1*e by simp,hb.zp,PosSemidef.zero,fun _ => le_rfl,?_⟩
  intro i; simp

def rest (b u : ℝ) := state u (u*sin b) (u*cos b)

lemma rest_alive (b u : ℝ) : alive (rest b u) = u^2 := by
  rw [rest,state_alive]
  linarith only [congrArg (fun t => u^2*t) (sin_sq_add_cos_sq b)]

lemma finish_rest (hb : Rotation e z b) (u : ℝ) :
    Step 1 e (dir e z) (rest b u) 0 := by
  let v := u*sin b
  let w := u*cos b
  let g := state u (cos b*v-sin b*w) (sin b*v+cos b*w)
  apply swing_step hb u v w (fun i => le_rfl) (q := g) _ (zero_add _)
  refine ⟨state_pos _ _ _,?_⟩
  simp [g,state,show cos b*v-sin b*w = 0 by unfold v w; ring]

lemma remove (hb : Rotation e z b) (t : ℕ) (ht : (t:ℝ)*b ≤ π/2)
    (ht' : π/2 < (t:ℝ)*b+b) :
    let u := √(cos (t*b)/sin b)
    cone 1 (path b t-rest b u) := by
  let u := √(cos (t*b)/sin b)
  have hs := hb.sin_pos
  have hc := hb.cos_nn
  have hz : 0 ≤ (t:ℝ)*b := mul_nonneg (by positivity) hb.pos.le
  have hc' : 0 ≤ cos (t*b) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],ht⟩
  have hle : cos (t*b) ≤ sin b := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hb.stop]) (by linarith [pi_pos]) (by linarith)
  have hle' : cos b ≤ sin (t*b) := by
    rw [← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hb.stop,pi_pos]) ht (by linarith)
  have hu : 0 ≤ u := sqrt_nonneg _
  have hu' : u ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by rw [div_le_iff₀ hs]; linarith⟩
  have he : u^2*sin b = cos (t*b) := by
    unfold u; rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hs.ne']
  have ha : 0 ≤ path b t 0-rest b u 0 := by
    simp only [path,rest,state,Matrix.cons_val_zero,sub_nonneg]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [he,mul_nonneg (sub_nonneg.mpr hu')
      (sub_nonneg.mpr ((mul_le_of_le_one_left hs.le hu').trans (sin_le_one _)))]
  have hc2 : 0 ≤ path b t 2-rest b u 2 := by
    change 0 ≤ sin (t*b)^2/2-(u*cos b)^2/2
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hu hc)
      ((mul_le_of_le_one_left hc hu').trans hle') 2) (by norm_num))
  have hd : path b t 1-rest b u 1 = path b t 0-rest b u 0 := by
    have hh : gap (path b t) = gap (rest b u) := by
      rw [path,rest,state_gap,state_gap]; linarith
    unfold gap at hh; linarith
  refine ⟨?_,by simpa [Pi.sub_apply] using hd⟩
  intro i
  fin_cases i
  · exact ha
  · exact ha.trans hd.ge
  · exact hc2

theorem upper (hb : Rotation e z b) (t : ℕ) (ht0 : 0 < t)
    (ht : (t:ℝ)*b ≤ π/2) (ht' : π/2 < (t:ℝ)*b+b) :
    (t:ℝ)+cos (t*b)/sin b ∈ costs 1 e (dir e z) := by
  let u := √(cos (t*b)/sin b)
  let m := fun i : ℕ => if i < t then path b i else if i = t then rest b u else 0
  have hstart : m 0 = ![1,0,0] := by
    simp [m,ht0,path,state]
  have hs (i : ℕ) : Step 1 e (dir e z) (m i) (m (i+1)) := by
    rcases lt_trichotomy i t with hi|hi|hi
    · rw [show m i = path b i by simp [m,hi] ]
      rcases (show i+1 ≤ t by omega).eq_or_lt with hh|hh
      · have he : m (i+1) = rest b u := by simp [m,hh]
        rw [he]
        exact path_step hb i (state_pos _ _ _) (remove hb t ht ht')
          (by rw [hh]; abel)
      · rw [show m (i+1) = path b (i+1) by simp [m,hh] ]
        exact path_step hb i (state_pos _ _ _) (q := 0) ⟨fun _ => le_rfl,by simp⟩ (add_zero _)
    · subst i
      simpa [m] using finish_rest hb u
    · rw [show m i = 0 by simp [m,show ¬i<t by omega,hi.ne'],show m (i+1) = 0 by
        simp [m,show ¬i+1<t by omega,show i+1 ≠ t by omega] ]
      exact stay hb
  have hz (i : ℕ) (hi : i ∉ Finset.range (t+1)) : alive (m i) = 0 := by
    rw [Finset.mem_range] at hi
    simp [m,show ¬i<t by omega,show i ≠ t by omega,alive]
  refine ⟨m,hstart,⟨hs,summable_of_ne_finset_zero hz⟩,?_⟩
  unfold cost
  rw [tsum_eq_sum hz,Finset.sum_range_succ]
  have hh : ∑ i ∈ Finset.range t, alive (m i) = ∑ _i ∈ Finset.range t, (1:ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [m,Finset.mem_range.mp hi,path_alive]
  have hc : 0 ≤ cos (t*b) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hb.pos.le],ht⟩
  have hsin := hb.sin_pos
  rw [hh,show m t = rest b u by simp [m],rest_alive]
  simp [u,sq_sqrt (div_nonneg hc hsin.le)]

theorem exact_two (hb : Rotation e z b) :
    let t := ⌊π/(2*b)⌋₊
    IsLeast (costs 1 e (dir e z)) ((t:ℝ)+cos (t*b)/sin b) := by
  let t := ⌊π/(2*b)⌋₊
  have hp := hb.pos
  have hu : 1 ≤ π/(2*b) := (le_div_iff₀ (by positivity)).mpr (by linarith [hb.stop])
  have ht0 : 0 < t := Nat.floor_pos.mpr hu
  have ht : (t:ℝ)*b ≤ π/2 := by
    have hh := Nat.floor_le (show 0 ≤ π/(2*b) by positivity)
    rw [le_div_iff₀ (by positivity)] at hh
    unfold t; linarith
  have ht' : π/2 < (t:ℝ)*b+b := by
    have hh := Nat.lt_floor_add_one (π/(2*b))
    rw [div_lt_iff₀ (by positivity)] at hh
    unfold t; linarith
  refine ⟨upper hb t ht0 ht ht',?_⟩
  rintro c ⟨m,h0,h,rfl⟩
  exact lower hb t ht h h0

theorem lvktwo {N : ℝ} (hN : 4 ≤ N) :
    let β := arcsin (√(2/N))
    let t := ⌊π/(4*β)⌋₊
    IsLeast (costs 1 (1/√N) (dir (1/√N) (√(1-2/N))))
      ((t:ℝ)+cos (2*β*t)/sin (2*β)) := by
  let β := arcsin (√(2/N))
  have hn : 0 < N := by linarith
  have hs : 0 < 1-2/N := by rw [sub_pos,div_lt_iff₀ hn]; linarith
  have hp : 0 < β := arcsin_pos.mpr (by positivity)
  have hx : √(2/N) ≤ √2/2 := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ hn]; linarith
  have hy : β ≤ π/4 := by
    have h := arcsin_le_arcsin hx
    rw [← sin_pi_div_four,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at h
    exact h
  have hr : Rotation (1/√N) (√(1-2/N)) (2*β) := by
    refine ⟨by positivity,by positivity,?_,?_,?_,by linarith,by linarith [pi_pos]⟩
    · rw [div_pow,sq_sqrt hn.le,sq_sqrt hs.le]; ring
    · rw [cos_two_mul,show cos β = √(1-2/N) by unfold β; rw [cos_arcsin,sq_sqrt (by positivity)],
        sq_sqrt hs.le,div_pow,sq_sqrt hn.le]
      ring
    · have hx' : √(2/N) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
      unfold β
      rw [sin_two_mul,sin_arcsin (by linarith [sqrt_nonneg (2/N)]) hx',cos_arcsin,
        sq_sqrt (by positivity),sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
      ring
  have hh := exact_two hr
  dsimp only at hh ⊢
  rw [show 2*(2*β) = 4*β by ring,mul_comm (↑⌊π/(4*β)⌋₊ : ℝ)] at hh
  exact hh

end Two
end Paper3.LV
end
end

section
/-! The halt part of the program reduction with full invariant input Gram
matrices. A query is specified by the paper's single-round reduction.
The split after a query takes place in the full input space. -/
open Matrix Readout Set
noncomputable section
namespace Paper3.LV

variable {k n : ℕ}

def invGram (k n : ℕ) (p : Mass) := Readout.gram k n (p 0) (p 1) (p 2)

lemma inv_add (p q : Mass) : invGram k n (p+q) = invGram k n p + invGram k n q := by
  simp only [invGram,Readout.gram,Pi.add_apply,add_div,add_smul]
  abel

lemma inv_inj (hk : 2 ≤ k) (hn : 2 ≤ n) : Function.Injective (invGram k n) := by
  intro p q he
  obtain ⟨h0,h1,h2⟩ := masses hk hn (p 0) (p 1) (p 2)
  obtain ⟨g0,g1,g2⟩ := masses hk hn (q 0) (q 1) (q 2)
  unfold invGram at he
  rw [he] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0.symm.trans g0
  · exact h1.symm.trans g1
  · exact h2.symm.trans g2

lemma inv_pos (hk : 2 ≤ k) (hn : 2 ≤ n) (p : Mass) :
    (invGram k n p).PosSemidef ↔ ∀ i, 0 ≤ p i := by
  constructor
  · intro h i
    obtain ⟨h0,h1,h2⟩ := masses hk hn (p 0) (p 1) (p 2)
    have hp := proj0 hk hn
    have hw := projW (k := k) hn
    fin_cases i
    · exact (hp.nonneg h).trans_eq h0
    · exact ((hw.diff hp (WP hn) (PW_eq hk hn)).nonneg h).trans_eq h1
    · exact (hw.compl.nonneg h).trans_eq h2
  · intro h
    obtain ⟨G,hg,he,_⟩ := attain hk hn (h 0) (h 1) (h 2)
    unfold invGram; rw [← he]
    exact posSemidef_sum _ (fun i _ => hg i)

def readable (H : Mat (Item k n)) :=
  ∀ i j : Item k n, i.1 ≠ j.1 → H i j = 0

lemma read_cone (hk : 2 ≤ k) (hn : 2 ≤ n) (p : Mass) :
    (invGram k n p).PosSemidef ∧ readable (invGram k n p) ↔ cone (√((k:ℝ)-1)) p := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : 0 < (k:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hx (i j : Item k n) (hij : i.1 ≠ j.1) :
      invGram k n p i j = 0 ↔ p 1 = ((k:ℝ)-1)*p 0 := by
    have hne : i ≠ j := fun he => hij (congrArg Prod.fst he)
    simp [invGram,Readout.gram,PW,P0,hij,hne]
    field_simp
    constructor <;> intro h <;> linarith
  rw [inv_pos hk hn,cone,Real.sq_sqrt hk1.le]
  refine and_congr_right fun _ => ⟨fun hr => ?_,fun hh i j hij => (hx i j hij).mpr hh⟩
  let i : Item k n := (⟨0,by omega⟩,⟨0,by omega⟩)
  let j : Item k n := (⟨1,by omega⟩,⟨0,by omega⟩)
  have h : i.1 ≠ j.1 := by simp [i,j]
  exact (hx i j h).mp (hr i j h)

lemma inv_diag (hk : 2 ≤ k) (hn : 2 ≤ n) (p : Mass) (x : Item k n) :
    ((k:ℝ)*n)*invGram k n p x x = alive p := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : 0 < (k:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  simp [invGram,Readout.gram,P0,PW,alive]
  rw [show (k:ℝ)*n-k = (k:ℝ)*(n-1) by ring]
  field_simp

/-- Here the query uses the level basis. Its live/halt decomposition is
tested on the full matrices, including the off-block zero conditions. -/
def splitStep (k n : ℕ) (e : ℝ) (r p p' : Mass) : Prop :=
  (invGram k n p').PosSemidef ∧ ∃ (H : Mat3) (q : Mass) (F : Mat (Item k n)),
    Round (√((k:ℝ)-1)) e r p q H ∧ F.PosSemidef ∧ readable F ∧
    invGram k n q = invGram k n p' + F

lemma split_iff (hk : 2 ≤ k) (hn : 2 ≤ n) {e : ℝ} {r p p' : Mass} :
    splitStep k n e r p p' ↔ Step (√((k:ℝ)-1)) e r p p' := by
  unfold splitStep
  rw [inv_pos hk hn]
  constructor
  · rintro ⟨hp,H,q,F,hr,hf,he,hg⟩
    have ht : invGram k n (q-p') = F := by
      apply add_left_cancel (a := invGram k n p')
      rw [← inv_add,← hg]
      congr 1; abel
    refine ⟨hp,H,q-p', (read_cone hk hn _).mp (by rw [ht]; exact ⟨hf,he⟩),?_⟩
    rw [show p'+(q-p') = q by abel]
    exact hr
  · rintro ⟨hp,H,g,hg,hr⟩
    obtain ⟨h1,h2⟩ := (read_cone hk hn _).mpr hg
    exact ⟨hp,H,p'+g,invGram k n g,hr,h1,h2,inv_add _ _⟩

def splitCosts (k n : ℕ) (e : ℝ) (r : Mass) : Set ℝ :=
  {c | ∃ p : ℕ → Mass, p 0 = ![1,0,0] ∧ (∀ i, splitStep k n e r (p i) (p (i+1))) ∧
    ∀ x : Item k n, HasSum (fun i => ((k:ℝ)*n) * invGram k n (p i) x x) c}

theorem lvprogram (hk : 2 ≤ k) (hn : 2 ≤ n) (e : ℝ) (r : Mass) :
    splitCosts k n e r = costs (√((k:ℝ)-1)) e r ∧
    sInf (splitCosts k n e r) = sInf (costs (√((k:ℝ)-1)) e r) := by
  suffices hh : splitCosts k n e r = costs (√((k:ℝ)-1)) e r by exact ⟨hh,congrArg sInf hh⟩
  ext c
  constructor
  · rintro ⟨p,h0,hs,hf⟩
    have hh : HasSum (fun i => alive (p i)) c := by
      simpa only [inv_diag hk hn] using hf (⟨0,by omega⟩,⟨0,by omega⟩)
    exact ⟨p,h0,⟨fun i => (split_iff hk hn).mp (hs i),hh.summable⟩,hh.tsum_eq⟩
  · rintro ⟨p,h0,hs,rfl⟩
    refine ⟨p,h0,fun i => (split_iff hk hn).mpr (hs.step i),?_⟩
    intro x
    simp only [inv_diag hk hn]
    exact hs.finite.hasSum

end Paper3.LV
end
end

section
/-! Extension to arbitrary input Gram matrices. OneStep states exactly
the single-query projection and realization facts used from model.tex.
Neither direction assumes a reduction for a schedule, a halt or a cost. -/
open Matrix Readout Set
open scoped Matrix
noncomputable section
namespace Paper3.LV

variable {k n : ℕ} {e a : ℝ} {r : Mass}
abbrev Full (k n : ℕ) := Mat (Item k n)

def level (X : Full k n) : Mass :=
  ![trace (P0 k n*X),trace ((PW k n - P0 k n)*X),trace ((1-PW k n)*X)]

lemma level_inv (hk : 2 ≤ k) (hn : 2 ≤ n) (p : Mass) :
    level (invGram k n p) = p := by
  obtain ⟨h0,h1,h2⟩ := masses hk hn (p 0) (p 1) (p 2)
  ext i
  fin_cases i <;> simp [level,invGram,h0,h1,h2]

lemma level_pos (hk : 2 ≤ k) (hn : 2 ≤ n) {X : Full k n} (h : X.PosSemidef) (i : Fin 3) :
    0 ≤ level X i := by
  have hp := proj0 hk hn
  have hw := projW (k := k) hn
  fin_cases i
  · exact hp.nonneg h
  · exact (hw.diff hp (WP hn) (PW_eq hk hn)).nonneg h
  · exact hw.compl.nonneg h

lemma level_add (X F : Full k n) : level (X+F) = level X + level F := by
  ext i
  fin_cases i <;> simp [level,mul_add,trace_add]

lemma level_trace (X : Full k n) : alive (level X) = trace X := by
  simp [alive,level,sub_mul,trace_sub]

lemma full_cone (hk : 2 ≤ k) (hn : 2 ≤ n) {F : Full k n}
    (hp : F.PosSemidef) (h : readable F) : cone (√((k:ℝ)-1)) (level F) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : trace (PW k n*F) = (k:ℝ)*trace (P0 k n*F) := by
    simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j.1 = i.1
    · simp only [PW,P0,of_apply,hij.symm,↓reduceIte]
      field_simp
    · simp [h j i hij]
  refine ⟨level_pos hk hn hp,?_⟩
  rw [Real.sq_sqrt (by linarith)]
  simp [level,sub_mul,trace_sub,he]

def Dfull (b : Option (Item k n)) : Full k n :=
  diagonal fun i => if b = some i then -1 else 1

def oracle (X Y : Full k n) : Prop :=
  ∃ H : Option (Item k n) → Full k n, (∀ b, (H b).PosSemidef) ∧
    ∑ b, H b = X ∧ ∑ b, Dfull b * H b * Dfull b = Y

structure OneStep (k n : ℕ) (e : ℝ) (r : Mass) : Prop where
  project : ∀ X Y : Full k n, oracle X Y →
    ∃ H, Round (√((k:ℝ)-1)) e r (level X) (level Y) H
  realize : ∀ p q H, Round (√((k:ℝ)-1)) e r p q H →
    oracle (invGram k n p) (invGram k n q)

def outputs (F : Full k n) : Prop :=
  ∃ H : Fin k → Full k n, (∀ b, (H b).PosSemidef) ∧
    (∀ b i j, i.1 ≠ b ∨ j.1 ≠ b → H b i j = 0) ∧ ∑ b, H b = F

lemma outputs_iff (F : Full k n) : outputs F ↔ F.PosSemidef ∧ readable F := by
  constructor
  · rintro ⟨H,hp,hs,rfl⟩
    refine ⟨posSemidef_sum _ (fun b _ => hp b),?_⟩
    intro i j hij
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun b _ => hs b i j (by by_cases hb : i.1 = b <;> grind)
  · rintro ⟨hp,hs⟩
    refine ⟨fun b => block k n b*F*block k n b,fun b => ?_,?_,?_⟩
    · have hh := hp.mul_mul_conjTranspose_same (block k n b)
      rwa [(projD b).sym] at hh
    · intro b i j hij
      rcases hij with hi|hj
      · simp [block,Matrix.diagonal_mul,Matrix.mul_diagonal,hi]
      · simp [block,Matrix.diagonal_mul,Matrix.mul_diagonal,hj]
    · ext i j
      rw [Matrix.sum_apply]
      by_cases he : i.1 = j.1
      · simp [block,Matrix.diagonal_mul,Matrix.mul_diagonal,he]
      · simp [block,Matrix.diagonal_mul,Matrix.mul_diagonal,hs i j he]

/-- An upper bound on the worst-input expectation. X is the Gram matrix of
live histories immediately before the next query, normalized by k n. -/
def budgets (k n : ℕ) : Set ℝ :=
  {d | ∃ X Y : ℕ → Full k n, X 0 = P0 k n ∧
    (∀ t, oracle (X t) (Y t)) ∧
    (∀ t, ∃ F, outputs F ∧ Y t = X (t+1)+F) ∧
    (∀ i : Item k n, ∃ b ≤ d, HasSum (fun t => ((k:ℝ)*n)*X t i i) b)}

lemma average_cost (hk : 2 ≤ k) (hn : 2 ≤ n) {X : ℕ → Full k n}
    (h : ∀ i : Item k n, ∃ b ≤ a, HasSum (fun t => ((k:ℝ)*n)*X t i i) b) :
    ∃ c ≤ a, HasSum (fun t => alive (level (X t))) c := by
  have hN : 0 < (k:ℝ)*n := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) (by linarith)
  choose b hb hh using h
  have hsum : HasSum (fun t => ∑ i, ((k:ℝ)*n)*X t i i) (∑ i, b i) :=
    hasSum_sum fun i _ => hh i
  refine ⟨(∑ i, b i)/((k:ℝ)*n),?_,?_⟩
  · rw [div_le_iff₀ hN]
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    simpa [Item,mul_comm] using ht
  · simp only [← Finset.mul_sum] at hsum
    simpa only [level_trace,trace,diag_apply, mul_div_cancel_left₀ _ hN.ne'] using
      hsum.div_const ((k:ℝ)*n)

theorem budget_iff (hk : 2 ≤ k) (hn : 2 ≤ n) (h : OneStep k n e r) :
    a ∈ budgets k n ↔ ∃ c ∈ costs (√((k:ℝ)-1)) e r, c ≤ a := by
  have init : invGram k n ![1,0,0] = P0 k n := by simp [invGram,Readout.gram]
  constructor
  · rintro ⟨X,Y,h0,hq,hf,hc⟩
    obtain ⟨c,hca,hs⟩ := average_cost hk hn hc
    refine ⟨c,⟨fun t => level (X t),?_,⟨?_,hs.summable⟩,hs.tsum_eq⟩,hca⟩
    · change level (X 0) = _
      rw [h0,← init,level_inv hk hn]
    intro t
    obtain ⟨F,hout,hy⟩ := hf t
    obtain ⟨hp,hr⟩ := (outputs_iff F).mp hout
    obtain ⟨H,hH⟩ := h.project _ _ (hq t)
    rw [hy,level_add] at hH
    refine ⟨level_pos hk hn ?_,H,level F,full_cone hk hn hp hr,hH⟩
    obtain ⟨G,hg,he,_⟩ := hq (t+1)
    rw [← he]
    exact posSemidef_sum _ (fun i _ => hg i)
  · rintro ⟨c,⟨p,h0,hs,rfl⟩,hle⟩
    choose H g hg hstep using fun t => (hs.step t).move
    refine ⟨fun t => invGram k n (p t),fun t => invGram k n (p (t+1)+g t),
      by change invGram k n (p 0) = _; rw [h0,init],fun t => h.realize _ _ _ (hstep t),?_,?_⟩
    · exact fun t => ⟨_,(outputs_iff _).mpr ((read_cone hk hn _).mpr (hg t)),inv_add _ _⟩
    · intro i
      refine ⟨_,hle,?_⟩
      simpa only [inv_diag hk hn,cost] using hs.finite.hasSum

theorem lvprogram_full (hk : 2 ≤ k) (hn : 2 ≤ n) (h : OneStep k n e r) :
    sInf (budgets k n) = sInf (costs (√((k:ℝ)-1)) e r) := by
  have hl : lowerBounds (budgets k n) = lowerBounds (costs (√((k:ℝ)-1)) e r) := by
    ext x
    constructor
    · exact fun hb c hc => hb ((budget_iff hk hn h).mpr ⟨c,hc,le_rfl⟩)
    · intro hc b hb
      obtain ⟨c,hc',hle⟩ := (budget_iff hk hn h).mp hb
      exact (hc hc').trans hle
  by_cases hb : (budgets k n).Nonempty
  · obtain ⟨b,hb'⟩ := hb
    obtain ⟨c,hc,_⟩ := (budget_iff hk hn h).mp hb'
    have hc0 : BddBelow (costs (√((k:ℝ)-1)) e r) := by
      refine ⟨0,?_⟩
      rintro _ ⟨p,_,hs,rfl⟩
      exact tsum_nonneg fun i => add_nonneg
        (add_nonneg ((hs.step i).nonneg 0) ((hs.step i).nonneg 1)) ((hs.step i).nonneg 2)
    have hb0 : BddBelow (budgets k n) := by unfold BddBelow; rw [hl]; exact hc0
    rw [← csSup_lowerBounds_eq_csInf hb0 ⟨b,hb'⟩,hl,csSup_lowerBounds_eq_csInf hc0 ⟨c,hc⟩]
  · have hc : ¬ (costs (√((k:ℝ)-1)) e r).Nonempty := by
      rintro ⟨c,hc⟩
      exact hb ⟨c,(budget_iff hk hn h).mpr ⟨c,hc,le_rfl⟩⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hb,Set.not_nonempty_iff_eq_empty.mp hc]

end Paper3.LV
end
end

section
open Real
noncomputable section
namespace Paper3.LV

/-- Exact cost in the full zero-error Gram program, conditional only on
the single-round reduction from model.tex. -/
theorem lvktwo_full {n : ℕ} (hn : 2 ≤ n)
    (h : OneStep 2 n (1/√(2*(n:ℝ))) (dir (1/√(2*(n:ℝ))) (√(1-2/(2*(n:ℝ))))) ) :
    let N := 2*(n:ℝ)
    let β := arcsin (√(2/N))
    let t := ⌊π/(4*β)⌋₊
    IsLeast (budgets 2 n) ((t:ℝ)+cos (2*β*t)/sin (2*β)) := by
  have he := lvktwo (N := 2*(n:ℝ)) (by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn])
  have hi (a : ℝ) := budget_iff (a := a) (by norm_num : 2 ≤ 2) hn h
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1 = 1 by norm_num,Real.sqrt_one] at hi
  exact ⟨(hi _).mpr ⟨_,he.1,le_rfl⟩,fun a ha => by
    obtain ⟨c,hc,hca⟩ := (hi a).mp ha
    exact (he.2 hc).trans hca⟩

end Paper3.LV
end
end

section
open Real Set Filter
open scoped Topology
noncomputable section
namespace Paper3.LV

def expectation (b : ℝ) :=
  let t := ⌊π/(2*b)⌋₊
  (t:ℝ)+cos (t*b)/sin b

lemma fractional {b θ : ℝ} (hb : 0 < b) (hb' : b ≤ π/2)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ ≤ sin (θ*b)/sin b ∧ sin (θ*b)/sin b ≤ θ*b/sin b := by
  have hs : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  refine ⟨(le_div_iff₀ hs).mpr ?_,div_le_div_of_nonneg_right (sin_le (by positivity)) hs.le⟩
  simpa using strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    ⟨hb.le,show b ≤ π by linarith [pi_pos]⟩ (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 θ)

theorem lv_fraction {b : ℝ} (hb : 0 < b) (hb' : b ≤ π/2) :
    let t := ⌊π/(2*b)⌋₊
    let θ := π/(2*b)-(t:ℝ)
    θ ≤ expectation b-t ∧ expectation b-t ≤ θ*b/sin b := by
  let t := ⌊π/(2*b)⌋₊
  let θ := π/(2*b)-(t:ℝ)
  have ht : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have ht' : θ < 1 := by unfold θ t; linarith [Nat.lt_floor_add_one (π/(2*b))]
  have hs : sin (θ*b) = cos (t*b) := by
    rw [show θ*b = π/2-t*b by unfold θ; field_simp,sin_pi_div_two_sub]
  have hh := fractional hb hb' ht ht'.le
  rw [hs] at hh
  dsimp only [expectation]
  rw [add_sub_cancel_left]
  exact hh

lemma expectation_error {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    |expectation b-π/(2*b)| ≤ b^2 := by
  have hp : b ≤ π/2 := by linarith [Real.pi_gt_three]
  have hs : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  have hh := lv_fraction hb hp
  dsimp only at hh
  have hr := (Coeff.reciprocal_sin hb hb').1
  have h0 : b-sin b ≤ b^3/2 := by
    have ht := sin_bound (show |b| ≤ 1 by rwa [abs_of_pos hb])
    rw [abs_of_pos hb,abs_le] at ht
    linarith only [ht.1,mul_le_mul_of_nonneg_left (show b^2 ≤ 1 by nlinarith)
      (show 0 ≤ b^3 by positivity),show 0 ≤ b^3 by positivity]
  have hdiff : b/sin b-1 ≤ b^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ hs]
    linarith only [h0,mul_le_mul_of_nonneg_left hr (sq_nonneg b)]
  have hratio : 0 ≤ b/sin b-1 := by rw [sub_nonneg,le_div_iff₀ hs]; simpa using sin_le hb.le
  have hu := mul_le_mul_of_nonneg_right
    (show π/(2*b)-(⌊π/(2*b)⌋₊:ℝ) ≤ 1 by linarith [Nat.lt_floor_add_one (π/(2*b))]) hratio
  rw [mul_div_assoc] at hh
  rw [abs_of_nonneg (by linarith [hh.1] : 0 ≤ expectation b-π/(2*b))]
  linarith only [hu,hdiff,hh.2]

def lvTime (u : ℝ) := expectation (2*arcsin (√2*u))

theorem lv_error :
    ∀ᶠ u : ℝ in 𝓝[>] 0, |lvTime u-Coeff.localTime u| ≤ 32*u^2 := by
  have h1 : Tendsto (fun u : ℝ => √2*u) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul (√2)
  filter_upwards [self_mem_nhdsWithin,h1.eventually (ge_mem_nhds zero_lt_one),
    h1.arcsin.eventually (ge_mem_nhds (show arcsin 0 < 1/2 by norm_num))] with u hu h2 h3
  have hx : 0 < √2*u := mul_pos (by positivity) hu
  have hp := arcsin_pos.mpr hx
  have hh := (Coeff.reciprocal_sin hp (by linarith)).1
  rw [sin_arcsin (by linarith) h2] at hh
  have he := expectation_error (show 0 < 2*arcsin (√2*u) by positivity) (by linarith)
  rw [show 2*(2*arcsin (√2*u)) = 4*arcsin (√2*u) by ring] at he
  apply he.trans
  have ht := pow_le_pow_left₀ (show 0 ≤ 2*arcsin (√2*u) by positivity)
    (show 2*arcsin (√2*u) ≤ 4*(√2*u) by linarith) 2
  rw [mul_pow 4,mul_pow (√2),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at ht
  linarith

theorem lv_limit : Tendsto (fun u : ℝ => u*lvTime u) (𝓝[>] 0) (𝓝 (Coeff.V 2)) := by
  have hi : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun u : ℝ => √2*u) (𝓝[>] 0) (𝓝 0) := by simpa using hi.const_mul (√2)
  have he : Tendsto (fun u : ℝ => u*lvTime u-Coeff.V 2) (𝓝[>] 0) (𝓝 0) := by
    have hf : Tendsto (fun u : ℝ => 32*u^3+64*Coeff.V 2*u^4+|Coeff.coeff 2| *u^2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hi.pow 3).const_mul 32).add ((hi.pow 4).const_mul (64*Coeff.V 2))).add
        ((hi.pow 2).const_mul |Coeff.coeff 2|)
    apply squeeze_zero_norm' _ hf
    filter_upwards [lv_error,self_mem_nhdsWithin,hu.eventually (ge_mem_nhds zero_lt_one),
      hu.arcsin.eventually (ge_mem_nhds (show arcsin 0 < 1 by simp))] with u hh h0 hs ht
    have h : 0 < u := h0
    have ha := Coeff.aK_two h hs ht
    rw [Real.norm_eq_abs,abs_le]
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 h.le
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 h.le
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 h.le
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 h.le
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self (Coeff.coeff 2)) (sq_nonneg u)
    have h6 := mul_le_mul_of_nonneg_right (neg_le_abs (Coeff.coeff 2)) (sq_nonneg u)
    constructor <;> linarith only [h1,h2,h3,h4,h5,h6,mul_div_cancel₀ (Coeff.V 2) h.ne']
  simpa using he.add_const (Coeff.V 2)

end Paper3.LV
end
end

section
/-! Continuum Las Vegas bound. Apply smooth potentials to Y, the continuous
part of the trajectory. A small shift of the clock avoids the pole at zero.
The halts occur only as nonnegative terms in the derivative estimate. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology Interval
namespace Paper3.Continuum

def total (p : ℝ → Mass) (t : ℝ) := p t 0 + p t 1 + p t 2
def coord (Y : ℝ → Mass) (i : Fin 3) (t : ℝ) := Y t i
def weight (s : ℝ) := s/(2*√(1+s^2))
def target (k : ℝ) :=
  (k-2)/(4*√(k*(k-1))) + 1/(4*√(k-1)) + arccos (1/√k)/4

structure Flow (s : ℝ) (p Y G : ℝ → Mass) : Prop where
  initial : Y 0 = ![1,0,0]
  lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, Lip (Ici 0) (coord Y i) L
  start : G 0 = 0
  halt : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    (∀ i, G a i ≤ G b i) ∧ G b 1-G a 1 = s^2*(G b 0-G a 0)
  split : ∀ t : ℝ, 0 ≤ t → ∀ i, Y t i = p t i + G t i
  positive : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ p t i
  velocity : ∀ᵐ t : ℝ, 0 ≤ t → InVelocity s (p t 0) (p t 1) (p t 2)
    (deriv (coord Y 0) t) (deriv (coord Y 1) t) (deriv (coord Y 2) t)

variable {p Y G : ℝ → Mass} {s a b t k : ℝ}

lemma Flow.halts (h : Flow s p Y G) (ht : 0 ≤ t) :
    (∀ i, 0 ≤ G t i) ∧ G t 1 = s^2*G t 0 := by
  simpa [h.start] using h.halt 0 t le_rfl ht

lemma Flow.ac (h : Flow s p Y G) (i : Fin 3) (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (coord Y i) a b := by
  obtain ⟨L,hL,hl⟩ := h.lip
  apply (hl i).ac hL
  rw [uIcc_of_le hab]
  exact fun t ht => ha.trans ht.1

lemma Flow.ae (h : Flow s p Y G) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ t : ℝ, t ∈ Icc a b → ∀ i, DifferentiableAt ℝ (coord Y i) t := by
  have hi (i : Fin 3) : ∀ᵐ t : ℝ, t ∈ Icc a b → DifferentiableAt ℝ (coord Y i) t := by
    simpa only [uIcc_of_le hab] using (h.ac i ha hab).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [hi 0,hi 1,hi 2] with t h0 h1 h2 ht i
  fin_cases i
  · exact h0 ht
  · exact h1 ht
  · exact h2 ht

def tail (s : ℝ) (Y : ℝ → Mass) (t : ℝ) :=
  weight s * (coord Y 0 t - coord Y 1 t / s^2)

lemma tail_ineq (hs : 1 ≤ s) {u v w x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : |x| ≤ √(u*w)) (hy : |y| ≤ √(v*w)) :
    4*weight s*(x-y/s) ≤ u+v+w := by
  have hs' : 0 < s := by linarith
  have hsq : (s*x-y)^2 ≤ (1+s^2)*((u+v)*w) := by
    have hx' := (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr hx
    have hy' := (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr hy
    rw [sq_abs,sq_sqrt (mul_nonneg hu hw)] at hx'
    rw [sq_abs,sq_sqrt (mul_nonneg hv hw)] at hy'
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hx' hy') (show 0 ≤ 1+s^2 by positivity),
      sq_nonneg (x+s*y)]
  unfold weight
  have hp : 0 < √(1+s^2) := by positivity
  rw [show 4*(s/(2*√(1+s^2)))*(x-y/s) = (2*(s*x-y))/√(1+s^2) by field_simp; ring,
    div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (u+v+w),sq_sqrt (by positivity)]
  linarith only [hsq,mul_nonneg (show 0 ≤ 1+s^2 by positivity) (sq_nonneg (u+v-w))]

def early0 (A t : ℝ) := A + sin (2*t)/(4*cos (2*t))-t
def early1 (A t : ℝ) := A - cos (2*t)/(4*sin (2*t))-t
def early (A δ : ℝ) (Y : ℝ → Mass) (t : ℝ) :=
  early0 A (t+δ)*coord Y 0 t + early1 A (t+δ)*(coord Y 1 t+coord Y 2 t)

lemma trig (ht : 0 < t) (ht' : t ≤ π/8) :
    0 < sin (2*t) ∧ 0 < cos (2*t) ∧ sin (2*t)^2 ≤ 1/2 := by
  have hs : 0 < sin (2*t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos (2*t) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hh := cos_nonneg_of_mem_Icc (show 2*(2*t) ∈ Icc (-(π/2)) (π/2) by
    constructor <;> linarith [pi_pos])
  rw [cos_two_mul] at hh
  exact ⟨hs,hc,by linarith [sin_sq_add_cos_sq (2*t)]⟩

lemma early_deriv (A δ : ℝ) (h : 0 < t+δ) (h' : t+δ ≤ π/8) :
    HasDerivAt (fun x => early0 A (x+δ)) (1/(2*cos (2*(t+δ))^2)-1) t ∧
    HasDerivAt (fun x => early1 A (x+δ)) (1/(2*sin (2*(t+δ))^2)-1) t := by
  obtain ⟨hs,hc,_⟩ := trig h h'
  have ht := ((hasDerivAt_id' t).add_const δ).const_mul 2
  have ds := ht.sin
  have dc := ht.cos
  have dt := (hasDerivAt_id' t).add_const δ
  constructor
  · convert (((ds.div (dc.const_mul 4) (by dsimp; positivity)).const_add A).sub dt) using 1 <;> try rfl
    field_simp
    have he := sin_sq_add_cos_sq (2*(t+δ))
    nlinarith only [he,congrArg (fun z => cos (2*(t+δ))^2*z) he,
      congrArg (fun z => sin (2*(t+δ))^2*z) he]
  · convert (((dc.div (ds.const_mul 4) (by dsimp; positivity)).const_sub A).sub dt) using 1 <;> try rfl
    field_simp
    have he := sin_sq_add_cos_sq (2*(t+δ))
    nlinarith only [he,congrArg (fun z => cos (2*(t+δ))^2*z) he,
      congrArg (fun z => sin (2*(t+δ))^2*z) he]

lemma early_ineq (hs : 1 ≤ s) {u v w x h j a c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hx : |x| ≤ √(u*w)) (ha : 0 < a) (hc : 0 < c) (he : a^2+c^2 = 1) (ha' : a^2 ≤ 1/2) :
    -(u+v+w) ≤ (1/(2*c^2)-1)*(u+h)+(1/(2*a^2)-1)*(v+s^2*h+w+j) - x/(a*c) := by
  have hs2 : 1 ≤ s^2 := by nlinarith
  have hd : 0 ≤ 1/(2*a^2)-1 := by rw [sub_nonneg,le_div_iff₀ (by positivity)]; linarith
  have hm : 0 ≤ (1/(2*c^2)-1)+(1/(2*a^2)-1) := by
    field_simp
    nlinarith only [he,sq_nonneg (a^2-c^2),congrArg (fun z : ℝ => z^2) he]
  have hhalt : 0 ≤ (1/(2*c^2)-1)*h+(1/(2*a^2)-1)*(s^2*h+j) := by
    linarith only [mul_nonneg hm hh,mul_nonneg hd hj,
      mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hs2) hh)]
  have hbox : x/(a*c) ≤ (1/(2*c^2))*u+(1/(2*a^2))*w := by
    have hx' := (le_abs_self x).trans hx
    rw [Real.sqrt_mul hu] at hx'
    field_simp
    have hsq := sq_nonneg (a*√u-c*√w)
    rw [sub_sq,mul_pow,mul_pow,sq_sqrt hu,sq_sqrt hw] at hsq
    linarith only [hsq,mul_le_mul_of_nonneg_left hx' (mul_pos ha hc).le]
  linarith only [hbox,hhalt,div_nonneg hv (show 0 ≤ 2*a^2 by positivity),
    mul_nonneg (show 0 ≤ 1/(2*a^2) by positivity) hv]

lemma Flow.tail_speed (h : Flow s p Y G) (hs : 1 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ t : ℝ, t ∈ Icc a b → -deriv (tail s Y) t ≤ total p t := by
  filter_upwards [h.ae ha hab,h.velocity] with t hd hv ht
  have ht' := ha.trans ht.1
  obtain ⟨x,y,hx,hy,du,dv,_⟩ := hv ht'
  have hd' := (((hd ht 0).hasDerivAt.sub ((hd ht 1).hasDerivAt.div_const (s^2))).const_mul
    (weight s))
  have he : deriv (tail s Y) t = _ := hd'.deriv
  rw [he,du,dv]
  have hs' : 0 < s := by linarith
  rw [show -(weight s * (-4*x-(-4*s*y)/s^2)) = 4*weight s*(x-y/s) by field_simp; ring]
  exact tail_ineq hs (h.positive t ht' 0) (h.positive t ht' 1) (h.positive t ht' 2) hx hy

lemma Flow.early_speed (h : Flow s p Y G) (hs : 1 ≤ s) {δ A : ℝ} (hδ : 0 < δ)
    (hb : 0 ≤ b) (hb' : b+δ ≤ π/8) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 b → -deriv (early A δ Y) t ≤ total p t := by
  filter_upwards [h.ae le_rfl hb,h.velocity] with t hd hv ht
  obtain ⟨x,y,hx,_,du,dv,dw⟩ := hv ht.1
  have hp : 0 < t+δ := by linarith [ht.1]
  have hp' : t+δ ≤ π/8 := by linarith [ht.2]
  obtain ⟨ha,hc,ha'⟩ := trig hp hp'
  obtain ⟨d0,d1⟩ := early_deriv A δ hp hp'
  have dh := (d0.mul (hd ht 0).hasDerivAt).add
    (d1.mul ((hd ht 1).hasDerivAt.add (hd ht 2).hasDerivAt))
  have hh : deriv (early A δ Y) t = _ := dh.deriv
  rw [hh,du,dv,dw]
  simp only [Pi.add_apply,coord,h.split t ht.1,(h.halts ht.1).2]
  have hh' := early_ineq hs (h.positive t ht.1 0) (h.positive t ht.1 1)
    (h.positive t ht.1 2) ((h.halts ht.1).1 0) ((h.halts ht.1).1 2)
    hx ha hc (sin_sq_add_cos_sq _) ha'
  have ht' : (early0 A (t+δ)-early1 A (t+δ))*(4*x) =
      x/(sin (2*(t+δ))*cos (2*(t+δ))) := by
    unfold early0 early1
    field_simp
    linarith only [congrArg (fun z => x*z) (sin_sq_add_cos_sq (2*(t+δ)))]
  unfold total
  linarith only [hh',ht']

lemma integrate {f g : ℝ → ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc a b → -deriv f t ≤ g t) :
    f a - f b ≤ ∫ t in a..b, g t := by
  have hh := intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv.neg hg
    ((ae_restrict_iff' measurableSet_Icc).mpr hd)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,hf.integral_deriv_eq_sub,neg_sub] at hh
  exact hh

lemma Flow.early_ac (h : Flow s p Y G) {A δ : ℝ} (hδ : 0 < δ)
    (hb : 0 ≤ b) (hb' : b+δ ≤ π/8) :
    AbsolutelyContinuousOnInterval (early A δ Y) 0 b := by
  have h0 : ContDiffOn ℝ 1 (fun t => early0 A (t+δ)) (uIcc 0 b) := by
    rw [uIcc_of_le hb]
    intro t ht
    have hc := (trig (show 0 < t+δ by linarith [ht.1]) (by linarith [ht.2])).2.1
    unfold early0
    apply ContDiffAt.contDiffWithinAt
    fun_prop (disch := positivity)
  have h1 : ContDiffOn ℝ 1 (fun t => early1 A (t+δ)) (uIcc 0 b) := by
    rw [uIcc_of_le hb]
    intro t ht
    have hs := (trig (show 0 < t+δ by linarith [ht.1]) (by linarith [ht.2])).1
    unfold early1
    apply ContDiffAt.contDiffWithinAt
    fun_prop (disch := positivity)
  exact (h0.absolutelyContinuousOnInterval.mul (h.ac 0 le_rfl hb)).add
    (h1.absolutelyContinuousOnInterval.mul ((h.ac 1 le_rfl hb).add (h.ac 2 le_rfl hb)))

lemma Flow.tail_ac (h : Flow s p Y G) (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (tail s Y) a b := by
  have ha' := (h.ac 0 ha hab).sub ((h.ac 1 ha hab).const_mul ((s^2)⁻¹))
  have he : tail s Y = fun t =>
      weight s * (coord Y 0 t-(s^2)⁻¹*coord Y 1 t) := by
    ext; simp only [tail,div_eq_inv_mul]
  rw [he]
  exact ha'.const_mul _

def cut (k : ℝ) := arccos (1/√k)/4

lemma junction (hs : 1 ≤ s) (hk : k = 1+s^2) :
    0 < cut k ∧ cut k ≤ π/8 ∧ early0 (target k) (cut k) = weight s ∧
    early1 (target k) (cut k) = -weight s/s^2 := by
  have hs' : 0 < s := by linarith
  have hk' : 1 < k := by nlinarith
  have hk0 : 0 < k := by linarith
  have hr : 1 < √k := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have h1 : 1/√k < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have h0 : 0 < cut k := div_pos (arccos_pos.mpr h1) (by norm_num)
  have h8 : cut k ≤ π/8 := by
    unfold cut
    linarith [arccos_le_pi_div_two.mpr (show 0 ≤ 1/√k by positivity)]
  obtain ⟨ha,hc,_⟩ := trig h0 h8
  have he : 2*(2*cut k) = arccos (1/√k) := by unfold cut; ring
  have hx : cos (2*(2*cut k)) = 1/√k := by
    rw [he,cos_arccos (by linarith [show 0 < 1/√k by positivity]) h1.le]
  have hy : sin (2*(2*cut k)) = s/√k := by
    rw [he,sin_arccos,div_pow,sq_sqrt hk0.le,
      show 1-1^2/k = s^2/k by field_simp; linarith,sqrt_div (sq_nonneg _),sqrt_sq hs'.le]
  have hta : sin (2*cut k)/(4*cos (2*cut k)) = (1-1/√k)/(4*(s/√k)) := by
    rw [← hx,← hy,cos_two_mul (2*cut k),sin_two_mul (2*cut k)]
    field_simp
    linarith [sin_sq_add_cos_sq (2*cut k)]
  have htc : cos (2*cut k)/(4*sin (2*cut k)) = (1+1/√k)/(4*(s/√k)) := by
    rw [← hx,← hy,cos_two_mul (2*cut k),sin_two_mul (2*cut k)]
    field_simp; ring
  have hh : √(k-1) = s := by rw [hk,add_sub_cancel_left,sqrt_sq hs'.le]
  refine ⟨h0,h8,?_⟩
  unfold early0 early1
  rw [hta,htc]
  unfold target weight cut
  rw [sqrt_mul hk0.le,hh,← hk]
  constructor <;> field_simp <;> linarith only [hk,sq_sqrt hk0.le]

lemma Flow.transfer (h : Flow s p Y G) (hs : 1 ≤ s) (hk : k = 1+s^2)
    {δ : ℝ} (ha : 0 ≤ a) (he : a+δ = cut k) :
    early (target k) δ Y a ≤ tail s Y a := by
  obtain ⟨_,_,h0,h1⟩ := junction hs hk
  have hpos : 0 ≤ coord Y 2 a := by
    rw [coord,h.split a ha]; exact add_nonneg (h.positive a ha 2) ((h.halts ha).1 2)
  have hn : 0 ≤ weight s/s^2 := by
    have : 0 < s := by linarith
    unfold weight; positivity
  unfold early tail
  rw [he,h0,h1,neg_div]
  simp only [div_eq_mul_inv] at *
  linarith only [mul_nonneg hn hpos]

lemma Flow.tail_le (h : Flow s p Y G) (hs : 1 ≤ s) (ht : 0 ≤ t) :
    tail s Y t ≤ weight s * total p t := by
  have hs' : 0 < s := by linarith
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ weight s by unfold weight; positivity)
  unfold coord total
  rw [h.split t ht 0,h.split t ht 1,(h.halts ht).2,add_div,mul_div_cancel_left₀ _
    (show s^2 ≠ 0 by positivity)]
  linarith only [h.positive t ht 1,h.positive t ht 2,div_nonneg (h.positive t ht 1) (sq_nonneg s)]

lemma Flow.int (hfi : IntegrableOn (total p) (Ici 0)) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (total p) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hfi.mono_set (fun _ ht => ha.trans ht.1.le))

lemma Flow.bound (h : Flow s p Y G) (hfi : IntegrableOn (total p) (Ici 0))
    (ha : 0 ≤ a) (hab : a ≤ b) : (∫ t in a..b, total p t) ≤ ∫ t in Ici 0, total p t := by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_set hfi _ (show Ioc a b ⊆ Ici (0:ℝ) from
    fun t ht => ha.trans ht.1.le).eventuallySubset
  change ∀ᵐ t ∂volume.restrict (Ici 0), 0 ≤ total p t
  rw [ae_restrict_iff' measurableSet_Ici]
  exact Eventually.of_forall fun t ht =>
    add_nonneg (add_nonneg (h.positive t ht 0) (h.positive t ht 1)) (h.positive t ht 2)

lemma shifted (h : Flow s p Y G) (hs : 1 ≤ s) (hk : k = 1+s^2)
    (hfi : IntegrableOn (total p) (Ici 0)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ cut k) :
    early0 (target k) δ ≤ ∫ t in Ici 0, total p t := by
  let a := cut k-δ
  let J := ∫ t in Ici 0, total p t
  have ha : 0 ≤ a := sub_nonneg.mpr hδ'
  have he : a+δ = cut k := sub_add_cancel _ _
  have he' := he.le.trans (junction hs hk).2.1
  have hinit : early (target k) δ Y 0 = early0 (target k) δ := by
    simp [early,coord,h.initial]
  have hfirst := integrate ha (h.early_ac (A := target k) hδ ha he') (Flow.int hfi le_rfl ha)
    (h.early_speed hs hδ ha he')
  rw [hinit] at hfirst
  have ht := h.transfer hs hk ha he
  have hall (t) (hat : a ≤ t) : early0 (target k) δ-J ≤ weight s * total p t := by
    have ht' := integrate hat (h.tail_ac ha hat) (Flow.int hfi ha hat) (h.tail_speed hs ha hat)
    have hi := intervalIntegral.integral_add_adjacent_intervals (Flow.int hfi le_rfl ha)
      (Flow.int hfi ha hat)
    unfold J
    linarith only [hfirst,ht,ht',hi,h.bound hfi le_rfl (ha.trans hat),h.tail_le hs (ha.trans hat)]
  by_contra! hbad
  have hw : 0 < weight s := by
    have : 0 < s := by linarith
    unfold weight; positivity
  let c := (early0 (target k) δ-J)/weight s
  have hc : 0 < c := div_pos (sub_pos.mpr hbad) hw
  let b := a+(|J|+1)/c
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hl : (∫ _t in a..b, c) ≤ J := by
    apply le_trans _ (h.bound hfi ha hab)
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const (Flow.int hfi ha hab)
      fun t ht => (div_le_iff₀ hw).mpr (by rw [mul_comm]; exact hall t ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,show b-a = (|J|+1)/c by unfold b; ring,
    div_mul_cancel₀ _ hc.ne'] at hl
  linarith [le_abs_self J]

theorem lvclosed (hk : 2 ≤ k) (h : Flow (√(k-1)) p Y G)
    (hfi : IntegrableOn (total p) (Ici 0)) :
    target k ≤ ∫ t in Ici 0, total p t := by
  have hs : 1 ≤ √(k-1) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have he : k = 1+(√(k-1))^2 := by rw [sq_sqrt (by linarith)]; ring
  have hc : ContinuousAt (early0 (target k)) 0 := by
    unfold early0; fun_prop (disch := norm_num)
  have ht : Tendsto (early0 (target k)) (𝓝[>] 0) (𝓝 (target k)) := by
    simpa [early0] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (junction hs he).1)] with δ hδ hδ'
  exact shifted h hs he hfi hδ (le_of_lt hδ')

/-- Explicit error term with x = 1/√k. -/
lemma asin_error {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    |arcsin x-x| ≤ 8*x^3 := by
  have ht : 0 < arcsin x := arcsin_pos.mpr hx
  have ht' : arcsin x ≤ 1 := by
    have hh := arcsin_le_arcsin hx'
    rw [← sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at hh
    linarith [Real.pi_le_four]
  have hh := sin_bound (show |arcsin x| ≤ 1 by rwa [abs_of_pos ht])
  rw [sin_arcsin (by linarith) (by linarith),abs_of_pos ht,abs_le] at hh
  have h3 : arcsin x^3 ≤ arcsin x := by
    linarith only [mul_le_mul_of_nonneg_left (show arcsin x^2 ≤ 1 by nlinarith) ht.le]
  have h5 : arcsin x^5 ≤ arcsin x^3 := by
    linarith only [mul_le_mul_of_nonneg_left (show arcsin x^2 ≤ 1 by nlinarith)
      (show 0 ≤ arcsin x^3 by positivity)]
  have hu : arcsin x ≤ 2*x := by linarith
  have hw := pow_le_pow_left₀ ht.le hu 3
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ arcsin x^3 by positivity]

lemma expansion_aux {x b : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1) (he : b^2+x^2 = 1) :
    |(1-2*x^2+x)/b - arcsin x - (1-3*x^2/2)| ≤ 16*x^3 := by
  have hbp : 0 < b := by linarith
  have hdiff : 1-b ≤ x^2 := by nlinarith
  have hsq : (1-b)^2 ≤ x^3/2 := by
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hb') hdiff 2,
      mul_le_mul_of_nonneg_left hx' (show 0 ≤ x^3 by positivity)]
  have id : (1-2*x^2+x)/b-arcsin x-(1-3*x^2/2) =
      (x*(1-b)-(1-b)^2*(3*b+2)/2)/b-(arcsin x-x) := by
    field_simp
    linear_combination (3*b-4)*he
  have hl : |(x*(1-b)-(1-b)^2*(3*b+2)/2)/b| ≤ 8*x^3 := by
    rw [abs_div,abs_of_pos hbp,div_le_iff₀ hbp,abs_le]
    have h1 := mul_le_mul_of_nonneg_left hdiff hx.le
    have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ x^3 by positivity)
    constructor <;> linarith only [h1,h2,hsq,mul_nonneg hx.le (sub_nonneg.mpr hb'),
      mul_le_mul_of_nonneg_right hb' (sq_nonneg (1-b)),sq_nonneg (1-b),
      mul_nonneg (sq_nonneg (1-b)) hbp.le,show 0 ≤ x^3 by positivity]
  rw [id]
  exact (abs_sub _ _).trans (by linarith [asin_error hx hx'])

theorem expansion (hk : 4 ≤ k) :
    |target k - (π/8+1/4-3/(8*k))| ≤ 4*(1/√k)^3 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hx : 0 < 1/√k := by positivity
  have hx' : 1/√k ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) ((le_sqrt (by norm_num) hk0.le).mpr (by linarith))
  let b := √(k-1)/√k
  have hb : 0 < b := by unfold b; positivity
  have he : b^2+(1/√k)^2 = 1 := by
    unfold b
    rw [div_pow,div_pow,sq_sqrt hk1.le,sq_sqrt hk0.le]
    field_simp; ring
  have hh := expansion_aux hx hx' (show 1/2 ≤ b by nlinarith)
    (show b ≤ 1 by nlinarith [sq_nonneg (1/√k)]) he
  have id : 4*(target k-(π/8+1/4-3/(8*k))) =
      (1-2*(1/√k)^2+1/√k)/b-arcsin (1/√k)-(1-3*(1/√k)^2/2) := by
    unfold target b
    rw [arccos_eq_pi_div_two_sub_arcsin,sqrt_mul hk0.le,div_pow,sq_sqrt hk0.le]
    field_simp
    ring_nf
    rw [sq_sqrt hk0.le]
    ring
  rw [← id,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hh
  linarith

end Paper3.Continuum
end
end

section
open Set Real MeasureTheory
noncomputable section

theorem OneMark.equal_parameters {k n : ℕ} (hn : 0 < n) :
    (n:ℝ)/↑(k*n) = 1/(k:ℝ) ∧ OneMark.phi (k*n) n = arccos (1/√(k:ℝ)) := by
  have he : (n:ℝ)/↑(k*n) = 1/(k:ℝ) := by
    rw [Nat.cast_mul,mul_comm,div_mul_eq_div_div,div_self (by positivity)]
  exact ⟨he,by rw [OneMark.phi,he,sqrt_div (by norm_num),sqrt_one]⟩

namespace Paper3
namespace Finite

def depths (k N : ℝ) := {t : ℕ | ∃ m, Exact k N t m}

theorem lbN_min {k N : ℕ} (hk : 2 ≤ k) (hn : k < N) (_hd : k ∣ N)
    (h : (depths k N).Nonempty) :
    tau k (Cstar k)*√((N:ℝ)-k) ≤ ↑(sInf (depths k N)) ∧
    tau k (Cstar k)*√(N:ℝ) - tau k (Cstar k)*k/√(N:ℝ) < ↑(sInf (depths k N)) := by
  obtain ⟨m,hm⟩ := Nat.sInf_mem h
  exact lbN (by exact_mod_cast hk) (by exact_mod_cast hn) hm

end Finite
namespace LV

theorem C0_range {b : ℝ} (hb : 0 < b) (hb' : b ≤ π/2) :
    let t := ⌊π/(2*b)⌋₊
    cos (b*t) ∈ Ico 0 (sin b) := by
  have ht := Nat.floor_le (show 0 ≤ π/(2*b) by positivity)
  have ht' := Nat.lt_floor_add_one (π/(2*b))
  rw [le_div_iff₀ (by positivity)] at ht
  rw [div_lt_iff₀ (by positivity)] at ht'
  dsimp only
  rw [← sin_pi_div_two_sub]
  have hx : 0 ≤ π/2 - b*↑⌊π/(2*b)⌋₊ := by linarith
  have hy : π/2 - b*↑⌊π/(2*b)⌋₊ < b := by linarith
  exact ⟨sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos]),
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hb' hy⟩
end LV
namespace Continuum

/-- Infinite cost does not affect the infimum. Using EReal makes this true
even when there are no finite-cost trajectories. -/
def Jinf (k : ℝ) : EReal :=
  sInf {c : EReal | ∃ p Y G, Flow (√(k-1)) p Y G ∧ IntegrableOn (total p) (Ici 0) ∧
    c = ↑(∫ t in Ici 0, total p t)}

theorem lvclosed_inf {k : ℝ} (hk : 2 ≤ k) : (target k : EReal) ≤ Jinf k := by
  apply le_sInf
  rintro _ ⟨p,Y,G,h,hi,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (lvclosed hk h hi)

end Continuum
end Paper3
end
end

section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Paper3.Coeff
variable {k u : ℝ}

lemma minimum (hu : 0 < u) (h : (values k u).Nonempty) :
    IsLeast (values k u) (U k u) := by
  have ht := arcsin_pos.mpr hu
  let S := {i : ℕ | valid k u i}
  have hf : S.Finite := by
    apply (finite_Iic ⌊π/(4*arcsin u)⌋₊).subset
    intro i hi
    have hphi := (show valid k u i from hi).1
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    linarith
  have he : values k u = (fun i : ℕ => paperJ k u i) '' S := by
    ext c; simp only [values,Set.mem_ofPred_eq,Set.mem_image,S,eq_comm]
  have hh : (values k u).Finite := by rw [he]; exact hf.image _
  obtain ⟨q,hq,hle⟩ := Set.exists_min_image _ id hh h
  have hl : IsLeast (values k u) q := ⟨hq,fun _ hp => hle _ hp⟩
  rw [U,hl.csInf_eq]
  exact hl

/-- The two asymptotic clauses together, for integer N. The second
constant multiplies 1/N, as in the statement of the proposition. -/
theorem aK (hk : 2 ≤ k) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      let u := 1/√(N:ℝ)
      IsLeast (values k u) (U k u) ∧ U k u ≤ V k*√(N:ℝ) + A/√(N:ℝ) ∧
      ∀ m : ℕ, (if k = 2 then m = 0 else 2*m*arcsin u-arcsin u = arccos (Cstar k)) →
        valid k u m ∧ |paperJ k u m - (V k*√(N:ℝ)-coeff k/√(N:ℝ))| ≤ B/N := by
  obtain ⟨A,hA,ha⟩ := aK_upper hk
  obtain ⟨B,hB,hb⟩ := aK_exact hk
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [OneMark.root_rate.eventually ha,OneMark.root_rate.eventually hb,
    eventually_gt_atTop (0:ℕ)] with N h1 h2 hN
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : 0 < (N:ℝ) := by positivity
  have hg : 1 ≤ √(N:ℝ) := (le_sqrt (by norm_num) hn'.le).mpr (by linarith)
  have hu := one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) hg
  have hpow : (1/√(N:ℝ))^3 ≤ 1/(N:ℝ) := by
    rw [pow_succ,div_pow,sq_sqrt hn'.le,one_pow]
    exact mul_le_of_le_one_right (by positivity) (by simpa using hu)
  simp only [div_div_eq_mul_div,div_one,mul_one_div] at h1 h2
  refine ⟨minimum (by positivity) h1.1,h1.2,?_⟩
  intro m hm
  obtain ⟨hv,hj⟩ := h2 m hm
  exact ⟨hv,hj.trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hpow hB)⟩
end Paper3.Coeff

namespace Paper3.LV

def answer (N : ℕ) := lvTime (1/√(N:ℝ))

theorem lvktwo_N {N : ℕ} (hn : 4 ≤ N) :
    IsLeast (costs 1 (1/√(N:ℝ)) (dir (1/√(N:ℝ)) (√(1-2/(N:ℝ))))) (answer N) := by
  have h := lvktwo (N := N) (by exact_mod_cast hn)
  dsimp only [answer,lvTime,expectation]
  dsimp only at h
  rw [sqrt_div (by norm_num : (0:ℝ) ≤ 2),← mul_one_div (√2)] at h
  rw [show 2*(2*arcsin (√2*(1/√(N:ℝ)))) = 4*arcsin (√2*(1/√(N:ℝ))) by ring,
    mul_comm (↑⌊π/(4*arcsin (√2*(1/√(N:ℝ))))⌋₊:ℝ)]
  exact h

theorem lv_asymptotics :
    (∀ᶠ N : ℕ in atTop, |answer N-π/(4*arcsin (√(2/(N:ℝ))))| ≤ 32/(N:ℝ)) ∧
    Tendsto (fun N : ℕ => answer N/√(N:ℝ)) atTop (𝓝 (π/(4*√2))) := by
  constructor
  · filter_upwards [OneMark.root_rate.eventually lv_error] with N h
    rw [div_pow,sq_sqrt (Nat.cast_nonneg N),one_pow,mul_one_div] at h
    rw [sqrt_div (by norm_num : (0:ℝ) ≤ 2),← mul_one_div (√2)]
    exact h
  · simpa only [Function.comp_def,one_div,inv_mul_eq_div,Coeff.two.2,answer] using
      lv_limit.comp OneMark.root_rate
end Paper3.LV
end
end

section
/-! Analytic part of the finite upper bounds. The certificate supplies
a valid switch and a bound for its unrounded cost. The following lemmas
construct the required sequence of PSD rounds. -/
open Matrix Set Real Paper3.Coeff
open scoped Matrix
noncomputable section
namespace Paper3.Finite
variable {k N x y z t : ℝ} {i : ℕ} {p : Mass}

def Reach (k N : ℝ) (i : ℕ) (p : Mass) : Prop :=
  ∃ m : ℕ → Mass, m 0 = ![1,0,0] ∧
    (∀ j < i, ∃ H, Round (√(k-1)) (1/√N) (dir k N) (m j) (m (j+1)) H) ∧ m i = p

lemma Reach.step (h : Reach k N i p) {q : Mass} {H : Mat3}
    (hs : Round (√(k-1)) (1/√N) (dir k N) p q H) : Reach k N (i+1) q := by
  obtain ⟨m,h0,hm,rfl⟩ := h
  refine ⟨fun j => if j ≤ i then m j else q,by simp [h0],?_,by simp⟩
  intro j hj
  by_cases hji : j = i
  · subst j; simpa using (show ∃ H, Round (√(k-1)) (1/√N) (dir k N) (m i) q H from ⟨H,hs⟩)
  · simpa [show j ≤ i by omega,show j+1 ≤ i by omega] using hm j (by omega)

def sq3 (a b c : ℝ) : Mass := ![a^2,b^2,c^2]

lemma pure_round (hk : 2 ≤ k) (hn : k < N) {d : ℝ}
    (hd : d = (1/√N)*x + √(k-1)*(1/√N)*y + (√(N-k)/√N)*z) :
    ∃ H, Round (√(k-1)) (1/√N) (dir k N) (sq3 x y z) (sq3 (x-2*(1/√N)*d)
      (-y+2*(√(k-1)*(1/√N))*d) (-z+2*(√(N-k)/√N)*d)) H := by
  have hn0 : 0 < N := by linarith
  have hs : 0 < k-1 := by linarith
  have hz : 0 < N-k := by linarith
  let f : Mass := ![x,y,z]
  let D := reflect (dir k N)
  have hdiag (j : Fin 3) : f j * f j = sq3 x y z j := by
    fin_cases j <;> simp [f,sq3,sq]
  have hv : f ᵥ* D = D *ᵥ f := by
    have he : Dᵀ = D := by
      ext a b
      simp only [D,transpose_apply,reflect_entry]
      by_cases hij : a = b
      · subst b; rfl
      · simp [hij,Ne.symm hij]; ring
    rw [← mulVec_transpose,he]
  have hps : (vecMulVec f f).PosSemidef := by simpa using posSemidef_vecMulVec_self_star f
  refine ⟨vecMulVec f f,by positivity,by positivity,rfl,rfl,
    show 0 < √(N-k)/√N by positivity,hps,fun j => (hdiag j).le,?_⟩
  intro j
  rw [mul_vecMulVec,vecMulVec_mul,vecMulVec_apply,vecMulVec_apply]
  change _ = _ + (D *ᵥ f) j * (f ᵥ* D) j - f j*f j
  rw [hv,hdiag,add_sub_cancel_left]
  have he : (D *ᵥ f) j = f j - 2*dir k N j*d := by
    rw [hd]
    fin_cases j <;> simp [D,mulVec,dotProduct,Fin.sum_univ_three,reflect_entry,dir,f] <;> ring
  rw [he]
  fin_cases j <;> simp [f,dir,sq3] <;> ring

lemma rank (hk : 2 ≤ k) (hn : k < N) (h : Reach k N i (sq3 x y z)) {d : ℝ}
    (hd : d = (1/√N)*x + √(k-1)*(1/√N)*y + (√(N-k)/√N)*z) :
    Reach k N (i+1) (sq3 (x-2*(1/√N)*d)
      (-y+2*(√(k-1)*(1/√N))*d) (-z+2*(√(N-k)/√N)*d)) := by
  obtain ⟨H,hH⟩ := pure_round hk hn hd
  exact h.step hH

/-- Parameters of the two rotations. -/
structure Geometry (k N s u z v j θ β : ℝ) : Prop where
  hk : 2 ≤ k
  hn : k < N
  es : s = √(k-1)
  eu : u = 1/√N
  ez : z = √(N-k)/√N
  ev : v = cos θ
  ej : j = √k
  eθ : θ = arcsin u
  eβ : β = arcsin (j*u)
  s0 : 0 < s
  u0 : 0 < u
  z0 : 0 < z
  v0 : 0 < v
  j0 : 0 < j
  θ0 : 0 < θ
  β0 : 0 < β
  st : sin θ = u
  sb : sin β = j*u
  cb : cos β = z
  ss : 1+s^2 = k
  jj : j^2 = k
  uv : u^2+v^2 = 1
  uz : k*u^2+z^2 = 1

variable {s u v j θ β A B C : ℝ}

lemma geometry (hk : 2 ≤ k) (hn : k < N) :
    Geometry k N (√(k-1)) (1/√N) (√(N-k)/√N) (cos (arcsin (1/√N))) (√k)
      (arcsin (1/√N)) (arcsin (√k*(1/√N))) := by
  have hk0 : 0 < k := by linarith
  have hs : 0 < k-1 := by linarith
  have hnk := sub_pos.mpr hn
  have hN : 0 < N := by linarith
  have hu : 0 < 1/√N := by positivity
  have h1 : 1/√N < 1 := by
    rw [div_lt_iff₀ (by positivity),one_mul,lt_sqrt (by norm_num)]; linarith
  have hj : 0 < √k*(1/√N) := by positivity
  have h2 : √k*(1/√N) < 1 := by
    rw [mul_one_div,div_lt_iff₀ (by positivity),one_mul]
    exact sqrt_lt_sqrt hk0.le hn
  have hub : k*(1/√N)^2+(√(N-k)/√N)^2 = 1 := by
    rw [div_pow,div_pow,sq_sqrt hN.le,sq_sqrt hnk.le]; field_simp; ring
  refine ⟨hk,hn,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by positivity,hu,by positivity,?_,
    by positivity,arcsin_pos.mpr hu,arcsin_pos.mpr hj,sin_arcsin (by linarith) h1.le,
    sin_arcsin (by linarith) h2.le,?_,?_,sq_sqrt hk0.le,?_,hub⟩
  · rw [cos_arcsin]; exact sqrt_pos.mpr (by nlinarith)
  · rw [cos_arcsin,mul_pow,sq_sqrt hk0.le,show 1-k*(1/√N)^2 = (√(N-k)/√N)^2 by linarith,
      sqrt_sq (by positivity)]
  · rw [sq_sqrt hs.le]; ring
  · rw [cos_arcsin,sq_sqrt (by nlinarith)]; ring

end Paper3.Finite
end
end

section
open Set Real Paper3.Coeff
noncomputable section
namespace Paper3.Finite
variable {k N s u z v j θ β A B C t : ℝ} {i : ℕ}

def glob (s u z v t : ℝ) := sq3 (cos t) (s*(u/v)*sin t) (z/v*sin t)
def loc (s j A B C : ℝ) := sq3 ((s*A+B)/j) ((A-s*B)/j) C

lemma Geometry.advance (h : Geometry k N s u z v j θ β)
    {X Y Z d : ℝ} (hr : Reach k N i (sq3 X Y Z))
    (hd : d = u*X + s*u*Y + z*Z) :
    Reach k N (i+1) (sq3 (X-2*u*d) (-Y+2*(s*u)*d) (-Z+2*z*d)) := by
  have he := rank h.hk h.hn hr (d := d) (by rw [← h.eu,← h.es,← h.ez]; exact hd)
  rw [← h.eu,← h.es,← h.ez] at he
  exact he

lemma Geometry.global_step (h : Geometry k N s u z v j θ β)
    (hr : Reach k N i (glob s u z v t)) :
    Reach k N (i+1) (glob s u z v (t+2*θ)) := by
  have hv := h.v0
  have hd : u*cos t + v*sin t =
      u*cos t + s*u*(s*(u/v)*sin t) + z*(z/v*sin t) := by
    field_simp
    linear_combination sin t*h.uv - sin t*h.uz - u^2*sin t*h.ss
  have hh := h.advance hr hd
  have hw : cos (t+2*θ) = cos t*(2*v^2-1)-sin t*(2*u*v) := by
    rw [cos_add,cos_two_mul θ,sin_two_mul θ,h.st,← h.ev]
  have hs : sin (t+2*θ) = sin t*(2*v^2-1)+cos t*(2*u*v) := by
    rw [sin_add,cos_two_mul θ,sin_two_mul θ,h.st,← h.ev]
  unfold glob
  rw [hw,hs]
  convert hh using 1
  congr 1
  · linear_combination 2*cos t*h.uv
  · field_simp; ring
  · field_simp; ring

lemma Geometry.global_run (h : Geometry k N s u z v j θ β) (i : ℕ) :
    Reach k N i (glob s u z v (2*(i:ℝ)*θ)) := by
  induction i with
  | zero =>
    refine ⟨fun _ => ![1,0,0],rfl,by simp,?_⟩
    simp [glob,sq3]
  | succ i ih =>
    rw [Nat.cast_succ,show 2*((i:ℝ)+1)*θ = 2*(i:ℝ)*θ+2*θ by ring]
    exact h.global_step ih

lemma Geometry.local_step (h : Geometry k N s u z v j θ β)
    (hr : Reach k N i (loc s j A B C)) :
    Reach k N (i+1) (loc s j A (cos (2*β)*B-sin (2*β)*C)
      (sin (2*β)*B+cos (2*β)*C)) := by
  have hj := h.j0
  have hx : Reach k N i (sq3 ((s*A+B)/j) (-((A-s*B)/j)) C) := by
    simpa only [loc,sq3,neg_sq] using hr
  have hd : j*u*B+z*C = u*((s*A+B)/j)+s*u*(-((A-s*B)/j))+z*C := by
    field_simp
    linear_combination u*B*h.jj-u*B*h.ss
  have hh := h.advance hx hd
  have hb : (j*u)^2+z^2 = 1 := by rw [mul_pow,h.jj,h.uz]
  unfold loc
  rw [sin_two_mul,cos_two_mul,h.sb,h.cb]
  convert hh using 1
  congr 1
  · field_simp
    linear_combination 2*B*hb
  · field_simp
    linear_combination -2*s*B*hb
  · ring

lemma Geometry.local_run (h : Geometry k N s u z v j θ β) {r : ℝ}
    (hr : Reach k N i (loc s j A (r*cos t) (r*sin t))) (l : ℕ) :
    Reach k N (i+l) (loc s j A (r*cos (t+l*(2*β))) (r*sin (t+l*(2*β)))) := by
  induction l with
  | zero => simpa using hr
  | succ l ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc t,cos_add _ (2*β),sin_add _ (2*β)]
    convert h.local_step ih using 1
    congr 1 <;> ring

end Paper3.Finite
end
end

section
open Set Real
noncomputable section
namespace Paper3.Finite
variable {k N s u z v j θ β : ℝ}

/-- Rounding π/(4θ) to a nearest integer puts the global phase in
the readout window. This supplies a depth even without interval data. -/
lemma nearest (hθ : 0 < θ) (ht : θ ≤ π/2) :
    ∃ m : ℕ, |cos (2*(m:ℝ)*θ)| ≤ sin θ := by
  let m := ⌊π/(4*θ)+1/2⌋₊
  have hlo : (m:ℝ) ≤ π/(4*θ)+1/2 := Nat.floor_le (by positivity)
  have hhi : π/(4*θ)+1/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)] at hlo
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)] at hhi
  have hr : π/2-2*(m:ℝ)*θ ≤ θ := by linarith
  have hl : -θ ≤ π/2-2*(m:ℝ)*θ := by linarith
  refine ⟨m,?_⟩
  rw [← sin_pi_div_two_sub,abs_le,← sin_neg]
  constructor <;> apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith

lemma Geometry.exists_depth (h : Geometry k N s u z v j θ β) :
    (depths k N).Nonempty := by
  obtain ⟨i,hi⟩ := nearest h.θ0 (by rw [h.eθ]; exact arcsin_le_pi_div_two _)
  let t := 2*(i:ℝ)*θ
  have hw : |cos t| ≤ u := hi.trans_eq h.st
  have hc : cos t^2 ≤ u^2 := by
    rw [abs_le] at hw
    nlinarith [hw.1,hw.2]
  obtain ⟨m,h0,hstep,hend⟩ := h.global_run i
  refine ⟨i,m,h0,hstep,?_⟩
  rw [hend]
  change (k-1)*cos t^2 ≤ (s*(u/v)*sin t)^2
  rw [← h.ss,add_sub_cancel_left,mul_pow,mul_pow,div_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hv := h.v0
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hc,congrArg (fun a => a*cos t^2) h.uv,
    congrArg (fun a => a*u^2) (sin_sq_add_cos_sq t)]

theorem lbN_all {K n : ℕ} (hk : 2 ≤ K) (hn : K < n) (hd : K ∣ n) :
    let T := sInf (depths K n)
    IsLeast (depths K n) T ∧ tau K (Cstar K)*√((n:ℝ)-K) ≤ (T:ℝ) ∧
      tau K (Cstar K)*√(n:ℝ)-tau K (Cstar K)*K/√(n:ℝ) < (T:ℝ) := by
  have he := (geometry (k := K) (N := n) (by exact_mod_cast hk) (by exact_mod_cast hn)).exists_depth
  exact ⟨⟨Nat.sInf_mem he,fun _ hx => Nat.sInf_le hx⟩,lbN_min hk hn hd he⟩

end Paper3.Finite
end
end

section
open Set Real Paper3.Coeff
noncomputable section
namespace Paper3.Finite
variable {k N s u z v j θ β A B C t : ℝ} {i : ℕ}

lemma Geometry.change_basis (h : Geometry k N s u z v j θ β) (φ : ℝ) :
    glob s u z v φ = loc s j (fa k u φ) (fb k u φ) (fc k u φ) := by
  have hj := h.j0
  have ht : tan (arcsin u) = u/v := by rw [← h.eθ,tan_eq_sin_div_cos,h.st,h.ev]
  have hα : cos (arcsin (√k*u)) = z := by rw [← h.ej,← h.eβ,h.cb]
  have hs : k-1 = s^2 := by linarith [h.ss]
  have hsj : 1+s^2 = j^2 := h.ss.trans h.jj.symm
  unfold glob loc fa fb fc
  rw [ht,hα,← h.es,← h.ej,← h.eθ,← h.ev,hs]
  congr 1
  · field_simp
    linear_combination -cos φ*hsj
  · field_simp
    linear_combination -s*(u/v)*sin φ*hsj

lemma arc {a f b : ℝ} (hf : 0 ≤ f) (ha : a ≤ f) (hb : 0 < b)
    (hend : f+b ≤ π) :
    let l := ⌈(f-a)/(2*b)⌉₊
    cos (a+l*(2*b)) ≤ cos f := by
  let l := ⌈(f-a)/(2*b)⌉₊
  have hp : 0 < 2*b := by positivity
  have hn := div_nonneg (sub_nonneg.mpr ha) hp.le
  have hl := Nat.le_ceil ((f-a)/(2*b))
  rw [div_le_iff₀ hp] at hl
  have hr := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hn) hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hr
  have h1 : f ≤ a+l*(2*b) := by unfold l; linarith
  have h2 : a+l*(2*b) ≤ 2*π-f := by unfold l; linarith
  change cos (a+l*(2*b)) ≤ cos f
  by_cases hh : a+l*(2*b) ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi hf hh h1
  · rw [← cos_two_pi_sub (a+l*(2*b))]
    exact cos_le_cos_of_nonneg_of_le_pi hf (by linarith) (by linarith)

lemma stop_frame (hs : 1+s^2 = k) (hj : j^2 = k) (hk : 2 ≤ k)
    (ha : 0 ≤ A) (hb : 2*s*B ≤ -((k-2)*A)) :
    (k-1)*loc s j A B C 0 ≤ loc s j A B C 1 := by
  have hj0 : 0 < j^2 := by linarith
  have he : loc s j A B C 1 - (k-1)*loc s j A B C 0 =
      A*(-((k-2)*A)-2*s*B) := by
    change ((A-s*B)/j)^2 - (k-1)*((s*A+B)/j)^2 = _
    rw [div_pow,div_pow,← mul_div_assoc,← sub_div,div_eq_iff hj0.ne',hj,← hs]
    ring
  rw [← sub_nonneg,he]
  exact mul_nonneg ha (sub_nonneg.mpr hb)

lemma Geometry.close (h : Geometry k N s u z v j θ β) {r a f : ℝ}
    (hg : Reach k N i (loc s j A (r*cos a) (r*sin a)))
    (hh : 0 ≤ A) (hr : 0 < r) (hf0 : 0 ≤ f) (ha : a ≤ f) (hf : f+β ≤ π)
    (hw : cos f = -((k-2)*A)/(2*s*r)) :
    ⌈(i:ℝ)+(f-a)/(2*β)⌉₊ ∈ depths k N := by
  let l := ⌈(f-a)/(2*β)⌉₊
  have hp := h.β0
  have hs := h.s0
  have hcos := arc hf0 ha hp hf
  have hlast : 2*s*(r*cos (a+l*(2*β))) ≤ -((k-2)*A) := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2*s*r)).trans
    rw [hw,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨m,h0,hstep,hend⟩ := h.local_run hg l
  rw [add_comm (i:ℝ),Nat.ceil_add_natCast (div_nonneg (sub_nonneg.mpr ha) (by positivity)),
    Nat.add_comm]
  refine ⟨m,h0,hstep,?_⟩
  rw [hend]
  exact stop_frame h.ss h.jj h.hk hh hlast

lemma Geometry.hit (h : Geometry k N s u z v j θ β) (hv : valid k u i) :
    ⌈paperJ k u i⌉₊ ∈ depths k N := by
  let φ := 2*(i:ℝ)*arcsin u
  let r := radius k u φ
  let a := startAngle k u φ
  let f := endAngle k u φ
  let A := fa k u φ
  have hs := h.s0
  have hk := h.hk
  have he : arcsin (√k*u) = β := by rw [← h.ej,h.eβ]
  obtain ⟨ht,hr,hb,hc,hA,ha,hf⟩ := hv
  change φ ≤ π/2 at ht
  change 0 < r at hr
  change r*cos a = fb k u φ at hb
  change r*sin a = fc k u φ at hc
  change (k-2)*A ≤ 2*√(k-1)*r at hA
  rw [← h.es] at hA
  change a ≤ f at ha
  change f + arcsin (√k*u) ≤ π at hf
  rw [he] at hf
  have hφ : 0 ≤ φ := by unfold φ; rw [← h.eθ]; exact mul_nonneg (by positivity) h.θ0.le
  have hh : 0 ≤ A := by
    have hcos := cos_nonneg_of_mem_Icc (show φ ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],ht⟩)
    have hsin := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [pi_pos])
    have ht' : 0 ≤ tan (arcsin u) := by
      rw [← h.eθ,tan_eq_sin_div_cos,h.st,← h.ev]
      exact div_nonneg h.u0.le h.v0.le
    unfold A fa
    positivity
  have hw : cos f = -((k-2)*A)/(2*s*r) := by
    unfold f endAngle
    rw [← h.es,cos_arccos]
    · rw [le_div_iff₀ (by positivity)]
      change -1*(2*s*r) ≤ -((k-2)*A)
      linarith
    · change -((k-2)*A)/(2*s*r) ≤ 1
      exact (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (by linarith) hh)) (by positivity)).trans zero_le_one
  have hg : Reach k N i (glob s u z v φ) := by
    unfold φ; rw [← h.eθ]; exact h.global_run i
  rw [h.change_basis φ,← hb,← hc] at hg
  change ⌈(i:ℝ)+(f-a)/(2*arcsin (√k*u))⌉₊ ∈ depths k N
  rw [he]
  exact h.close hg hh hr (show 0 ≤ f from arccos_nonneg _) ha hf hw

def certificate (k N B : ℝ) :=
  ∃ m : ℕ, valid k (1/√N) m ∧ paperJ k (1/√N) m ≤ B

theorem from_certificate (hk : 2 ≤ k) (hn : k < N) (h : certificate k N B) :
    (depths k N).Nonempty ∧
    ⌈tau k (Cstar k)*√(N-k)⌉₊ ≤ sInf (depths k N) ∧ sInf (depths k N) ≤ ⌈B⌉₊ := by
  obtain ⟨m,hm,hb⟩ := h
  have hd := (geometry hk hn).hit hm
  have hn' : (depths k N).Nonempty := ⟨_,hd⟩
  obtain ⟨p,hp⟩ := Nat.sInf_mem hn'
  exact ⟨hn',Nat.ceil_le.mpr (lbN hk hn hp).1,(Nat.sInf_le hd).trans (Nat.ceil_mono hb)⟩

end Paper3.Finite
end
end

section
open Set Real Paper3.Coeff
noncomputable section
namespace Paper3.Finite
variable {k N s u z v j θ β x y w B : ℝ} {i : ℕ}

def part (k N x y w κ : ℝ) : Mass :=
  let u := 1/√N
  let s := √(k-1)
  let z := √(N-k)/√N
  let d := u*x+s*u*(κ*y)+z*w
  sq3 (x-2*u*d) (-(κ*y)+2*(s*u)*d) (-w+2*z*d) + ![0,(1-κ^2)*y^2,0]

lemma partial_step (hk : 2 ≤ k) (hn : k < N) {κ : ℝ} (hκ : |κ| ≤ 1)
    (h : Reach k N i (sq3 x y w)) : Reach k N (i+1) (part k N x y w κ) := by
  have he : sq3 x y w = sq3 x (κ*y) w + ![0,(1-κ^2)*y^2,0] := by
    ext j
    fin_cases j <;> simp [sq3]; ring
  have hp : 0 ≤ (1-κ^2)*y^2 := by
    rw [abs_le] at hκ
    exact mul_nonneg (by nlinarith [hκ.1,hκ.2]) (sq_nonneg y)
  have hx (j : Fin 3) : 0 ≤ (![0,(1-κ^2)*y^2,0] : Mass) j := by
    fin_cases j <;> simp [hp]
  obtain ⟨H,hH⟩ := pure_round (x := x) (y := κ*y) (z := w) hk hn rfl
  rw [he] at h
  refine h.step (H := H) ⟨hH.hs,hH.eps,hH.r0,hH.r1,hH.r2,hH.psd,?_,?_⟩
  · exact fun j => (hH.cap j).trans (le_add_of_nonneg_right (hx j))
  · intro j
    unfold part
    simp only [Pi.add_apply]
    rw [hH.step j]
    ring

def afterPartial (k N : ℝ) (m : ℕ) (κ : ℝ) : Mass :=
  let u := 1/√N
  let θ := arcsin u
  let φ := 2*(m:ℝ)*θ
  part k N (cos φ) (√(k-1)*(u/cos θ)*sin φ) ((√(N-k)/√N)/cos θ*sin φ) κ

/-- Numerical obligations for a global phase, one partial query and a
local phase. The equality checks the new frame against all three masses. -/
def partialData (k N B : ℝ) : Prop :=
  let u := 1/√N
  let β := arcsin (√k*u)
  ∃ (m : ℕ) (κ A r a f : ℝ),
    |κ| ≤ 1 ∧ 0 ≤ A ∧ 0 < r ∧ 0 ≤ f ∧ a ≤ f ∧ f+β ≤ π ∧
    cos f = -((k-2)*A)/(2*√(k-1)*r) ∧
    afterPartial k N m κ = loc (√(k-1)) (√k) A (r*cos a) (r*sin a) ∧
    (↑(m+1) : ℝ)+(f-a)/(2*β) ≤ B

theorem upper_data (hk : 2 ≤ k) (hn : k < N)
    (h : certificate k N B ∨ partialData k N B) :
    (depths k N).Nonempty ∧
    ⌈tau k (Cstar k)*√(N-k)⌉₊ ≤ sInf (depths k N) ∧ sInf (depths k N) ≤ ⌈B⌉₊ := by
  rcases h with hh|⟨m,κ,A,r,a,f,hκ,hA,hr,hf,ha,hend,hc,hm,hB⟩
  · exact from_certificate hk hn hh
  have hg := geometry hk hn
  have hx : Reach k N (m+1) (afterPartial k N m κ) := partial_step hk hn hκ (hg.global_run m)
  rw [hm] at hx
  have hd := hg.close hx hA hr hf ha hend hc
  have hn' : (depths k N).Nonempty := ⟨_,hd⟩
  obtain ⟨p,hp⟩ := Nat.sInf_mem hn'
  exact ⟨hn',Nat.ceil_le.mpr (lbN hk hn hp).1,(Nat.sInf_le hd).trans (Nat.ceil_mono hB)⟩

def top34 (k N : ℝ) :=
  if k = 4 ∧ N < 100000 then Coeff.V k*√N+0.1134/√N else Coeff.V k*√N

/-- All non-numerical implications. The last premise is the interval
certificate obligation at this N. -/
theorem k34_conditional {K n : ℕ}
    (hs : (K = 3 ∧ 6 ≤ n ∧ 3 ∣ n) ∨ (K = 4 ∧ 20 ≤ n ∧ 4 ∣ n))
    (h : certificate K n (top34 K n) ∨ partialData K n (top34 K n)) :
    (depths K n).Nonempty ∧
    ⌈Coeff.V K*√((n:ℝ)-K)⌉₊ ≤ sInf (depths K n) ∧ sInf (depths K n) ≤ ⌈top34 K n⌉₊ :=
  upper_data (by exact_mod_cast (show 2 ≤ K by omega))
    (by exact_mod_cast (show K < n by omega)) h

end Paper3.Finite
end
end

#print axioms Readout.level_bound
#print axioms Readout.upper
#print axioms Readout.attain
#print axioms Readout.readout
#print axioms OneMark.Query.speed
#print axioms OneMark.onemark_a
#print axioms OneMark.halt_mono
#print axioms OneMark.Stop.cone
#print axioms OneMark.onemark_b
#print axioms OneMark.equal_blocks
#print axioms OneMark.singleton_dual
#print axioms Paper3.Finite.chord
#print axioms Paper3.Finite.drop_round
#print axioms Paper3.Finite.lbN
#print axioms Paper3.Finite.k34
#print axioms Paper3.Coeff.reciprocal
#print axioms Paper3.Coeff.aK_two
#print axioms Paper3.Coeff.phase_zero
#print axioms Paper3.Coeff.combine
#print axioms Paper3.Coeff.unrotate
#print axioms Paper3.Coeff.stationary
#print axioms Paper3.Coeff.stationary_main
#print axioms Paper3.Coeff.aK_aligned
#print axioms Paper3.Coeff.aK_grid
#print axioms Paper3.Coeff.normalize_frame
#print axioms Paper3.Coeff.angle_back
#print axioms Paper3.Coeff.sine_length
#print axioms Paper3.Coeff.frame_link
#print axioms Paper3.Coeff.two_link
#print axioms Paper3.Coeff.aK_upper
#print axioms Paper3.Coeff.aK_exact
#print axioms Paper3.LV.program_add
#print axioms Paper3.LV.vanishes
#print axioms Paper3.LV.disk
#print axioms Paper3.LV.lower
#print axioms Paper3.LV.upper
#print axioms Paper3.LV.exact_two
#print axioms Paper3.LV.lvktwo
#print axioms Paper3.LV.read_cone
#print axioms Paper3.LV.inv_diag
#print axioms Paper3.LV.split_iff
#print axioms Paper3.LV.lvprogram
#print axioms Paper3.LV.full_cone
#print axioms Paper3.LV.outputs_iff
#print axioms Paper3.LV.average_cost
#print axioms Paper3.LV.budget_iff
#print axioms Paper3.LV.lvprogram_full
#print axioms Paper3.LV.lvktwo_full
#print axioms Paper3.LV.lv_fraction
#print axioms Paper3.LV.lv_error
#print axioms Paper3.LV.lv_limit
#print axioms Paper3.Continuum.shifted
#print axioms Paper3.Continuum.lvclosed
#print axioms Paper3.Continuum.expansion
#print axioms OneMark.equal_parameters
#print axioms Paper3.Finite.lbN_min
#print axioms Paper3.LV.C0_range
#print axioms Paper3.Continuum.lvclosed_inf
#print axioms Paper3.Coeff.minimum
#print axioms Paper3.Coeff.aK
#print axioms Paper3.LV.lvktwo_N
#print axioms Paper3.LV.lv_asymptotics
#print axioms Paper3.Finite.rank
#print axioms Paper3.Finite.geometry
#print axioms Paper3.Finite.Geometry.global_run
#print axioms Paper3.Finite.Geometry.local_run
#print axioms Paper3.Finite.Geometry.exists_depth
#print axioms Paper3.Finite.lbN_all
#print axioms Paper3.Finite.Geometry.hit
#print axioms Paper3.Finite.from_certificate
#print axioms Paper3.Finite.partial_step
#print axioms Paper3.Finite.upper_data
#print axioms Paper3.Finite.k34_conditional
#print axioms Paper3.Coeff.two
