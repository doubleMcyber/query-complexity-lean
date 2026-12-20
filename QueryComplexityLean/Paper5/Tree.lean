import QueryComplexityLean.Paper5.Analytic

/-! Countable adaptive trees in Paper 5, Definition 1.  Address a node by the
number q of queries already made, the number d of subsequent free operations
and a natural number recording the entire earlier history.  Children of
operation nodes append the Kraus index, children of query nodes append d
and reset the free depth.  Unused addresses carry zero amplitude. -/

noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace ENNReal
namespace Paper5.Tree
set_option maxHeartbeats 1000000

abbrev Rows (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℕ => H) 2
abbrev EndR (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] := H →L[ℝ] H

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma masses (x : Rows H) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using lp.hasSum_inner (𝕜 := ℝ) x x

def ev (i : ℕ) : Rows H →L[ℝ] H := lp.evalCLM ℝ (fun _ : ℕ => H) 2 i

def bundle (f : ℕ → E →L[ℝ] H) (a : E → ℝ)
    (hf : ∀ x, HasSum (fun i => ‖f i x‖^2) (a x)) (ha : ∀ x, a x ≤ ‖x‖^2) :
    E →L[ℝ] Rows H := by
  let L : E →ₗ[ℝ] Rows H :=
    { toFun := fun x => ⟨fun i => f i x, by
        apply memℓp_gen
        simpa using (hf x).summable⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (f i) x y)
      map_smul' := fun c x => lp.ext (funext fun i => map_smul (f i) c x) }
  refine L.mkContinuous 1 fun x => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact ((masses (L x)).unique (hf x)).trans_le (ha x)

lemma diag_sum (f : ℕ → H →L[ℝ] E) (h : ∀ i z, ‖f i z‖ ≤ ‖z‖) (x : Rows H) :
    Summable fun i => ‖f i (x i)‖^2 :=
  .of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => pow_le_pow_left₀ (norm_nonneg _) (h i _) 2) (masses x).summable

def diag (f : ℕ → H →L[ℝ] E) (h : ∀ i z, ‖f i z‖ ≤ ‖z‖) : Rows H →L[ℝ] Rows E :=
  bundle (fun i => (f i).comp (ev i)) (fun x => ∑' i, ‖f i (x i)‖^2)
    (fun x => (diag_sum f h x).hasSum) (fun x =>
      ((diag_sum f h x).tsum_le_tsum
        (fun i => pow_le_pow_left₀ (norm_nonneg _) (h i _) 2)
        (masses x).summable).trans_eq (masses x).tsum_eq)

@[simp] lemma diag_apply (f : ℕ → H →L[ℝ] E) (h : ∀ i z, ‖f i z‖ ≤ ‖z‖)
    (x : Rows H) (i : ℕ) : diag f h x i = f i (x i) := rfl

lemma diag_norm (f : ℕ → H →L[ℝ] E) (h : ∀ i z, ‖f i z‖ ≤ ‖z‖) : ‖diag f h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← (masses (diag f h x)).tsum_eq, ← (masses x).tsum_eq]
  exact (masses _).summable.tsum_le_tsum
    (fun i => pow_le_pow_left₀ (norm_nonneg _) (h i _) 2) (masses x).summable

lemma flat_sum (x : Rows (Rows H)) :
    HasSum (fun k => ‖x (Nat.unpair k).1 (Nat.unpair k).2‖^2) (‖x‖^2) := by
  let g : ℕ × ℕ → ℝ := fun p => ‖x p.1 p.2‖^2
  have he (i : ℕ) : (∑' j, g (i,j)) = ‖x i‖^2 := (masses (x i)).tsum_eq
  have hs : Summable g := (summable_prod_of_nonneg (f := g) (fun p => sq_nonneg _)).mpr
    ⟨fun i => (masses (x i)).summable, (masses x).summable.congr fun i => (he i).symm⟩
  have e : ∑' p, g p = ‖x‖^2 :=
    hs.tsum_prod.trans ((tsum_congr he).trans (masses x).tsum_eq)
  have hg : HasSum g (‖x‖^2) := e ▸ hs.hasSum
  exact Nat.pairEquiv.symm.hasSum_iff.mpr hg

def flat : Rows (Rows H) →L[ℝ] Rows H :=
  bundle (fun k => (ev (Nat.unpair k).2).comp (ev (Nat.unpair k).1))
    (fun x => ‖x‖^2) flat_sum (fun _ => le_rfl)

@[simp] lemma flat_pair (x : Rows (Rows H)) (d i : ℕ) :
    flat x (Nat.pair d i) = x d i := by
  change x (Nat.unpair (Nat.pair d i)).1 (Nat.unpair (Nat.pair d i)).2 = _
  rw [Nat.unpair_pair]

lemma flat_sq (x : Rows (Rows H)) : ‖flat x‖^2 = ‖x‖^2 :=
  (masses (flat x)).unique (flat_sum x)

/-- A Kraus family is the column of all its outcomes. The norm condition
is completeness on every vector, with zero padding for finite families. -/
inductive Node (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  | query
  | halt
  | op (M : H →L[ℝ] Rows H) (complete : ∀ z, ‖M z‖ = ‖z‖)

namespace Node
def q : Node H → EndR H
  | .query => 1
  | _ => 0
def d : Node H → EndR H
  | .halt => 1
  | _ => 0
def k : Node H → H →L[ℝ] Rows H
  | .op M _ => M
  | _ => 0

lemma conserve (v : Node H) (z : H) : ‖v.q z‖^2 + ‖v.d z‖^2 + ‖v.k z‖^2 = ‖z‖^2 := by
  cases v with
  | query => simp [q,d,k]
  | halt => simp [q,d,k]
  | op M h => simp [q,d,k,h]

lemma q_le (v : Node H) (z : H) : ‖v.q z‖ ≤ ‖z‖ := by
  cases v <;> simp [q]
lemma d_le (v : Node H) (z : H) : ‖v.d z‖ ≤ ‖z‖ := by
  cases v <;> simp [d]
lemma k_le (v : Node H) (z : H) : ‖v.k z‖ ≤ ‖z‖ := by
  cases v with
  | op M h => exact (h z).le
  | _ => simp [k]
end Node

/-- A whole level of free operations. All three outputs retain addresses. -/
structure Level (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ask : EndR E
  stop : EndR E
  next : EndR E
  conserve : ∀ x, ‖ask x‖^2 + ‖stop x‖^2 + ‖next x‖^2 = ‖x‖^2

def level (v : ℕ → Node H) : Level (Rows H) where
  ask := diag (fun i => (v i).q) (fun i => (v i).q_le)
  stop := diag (fun i => (v i).d) (fun i => (v i).d_le)
  next := flat.comp (diag (fun i => (v i).k) (fun i => (v i).k_le))
  conserve x := by
    rw [ContinuousLinearMap.comp_apply, flat_sq]
    refine (((masses _).add (masses _)).add (masses _)).unique ?_
    simpa only [diag_apply, Node.conserve] using (masses x)

lemma level_next (v : ℕ → Node H) (x : Rows H) (i j : ℕ) :
    (level v).next x (Nat.pair i j) = (v i).k (x i) j := by
  simp [level]

/-- Follow only operation children up to depth d. -/
def pending (L : ℕ → Level E) : ℕ → EndR E
  | 0 => 1
  | d+1 => (L d).next.comp (pending L d)

def askAt (L : ℕ → Level E) (d : ℕ) := (L d).ask.comp (pending L d)
def stopAt (L : ℕ → Level E) (d : ℕ) := (L d).stop.comp (pending L d)

lemma finite_depth (L : ℕ → Level E) (x : E) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖askAt L i x‖^2) +
    (∑ i ∈ Finset.range n, ‖stopAt L i x‖^2) + ‖pending L n x‖^2 = ‖x‖^2 := by
  induction n with
  | zero => simp [pending]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pending, askAt, stopAt]
    simp only [ContinuousLinearMap.comp_apply]
    linarith only [ih, (L n).conserve (pending L n x)]

lemma depth_sum (L : ℕ → Level E) (x : E) :
    Summable (fun i => ‖askAt L i x‖^2) ∧ Summable (fun i => ‖stopAt L i x‖^2) ∧
    (∑' i, ‖askAt L i x‖^2) + (∑' i, ‖stopAt L i x‖^2) ≤ ‖x‖^2 := by
  have a (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, ‖askAt L i x‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, ‖stopAt L i x‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have c (n : ℕ) := (le_of_eq (finite_depth L x n))
  have ha := summable_of_sum_range_le (f := fun i => ‖askAt L i x‖^2)
    (c := ‖x‖^2) (fun i => sq_nonneg _) (fun n => by
      linarith only [c n, b n, sq_nonneg ‖pending L n x‖])
  have hb := summable_of_sum_range_le (f := fun i => ‖stopAt L i x‖^2)
    (c := ‖x‖^2) (fun i => sq_nonneg _) (fun n => by
      linarith only [c n, a n, sq_nonneg ‖pending L n x‖])
  refine ⟨ha, hb, le_of_tendsto' (ha.hasSum.tendsto_sum_nat.add hb.hasSum.tendsto_sum_nat) ?_⟩
  intro n
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (c n)

def questions (L : ℕ → Level E) : E →L[ℝ] Rows E :=
  bundle (askAt L) (fun x => ∑' i, ‖askAt L i x‖^2)
    (fun x => (depth_sum L x).1.hasSum)
    (fun x => (le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)).trans
      (depth_sum L x).2.2)

def halts (L : ℕ → Level E) : E →L[ℝ] Rows E :=
  bundle (stopAt L) (fun x => ∑' i, ‖stopAt L i x‖^2)
    (fun x => (depth_sum L x).2.1.hasSum)
    (fun x => (le_add_of_nonneg_left (tsum_nonneg fun _ => sq_nonneg _)).trans
      (depth_sum L x).2.2)

/-- A cut includes all query nodes and all halt nodes reached before
another call.  An infinite free path can cause a strict inequality. -/
structure Cut (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ask : EndR E
  stop : EndR E
  bound : ∀ x, ‖ask x‖^2 + ‖stop x‖^2 ≤ ‖x‖^2

def cut (L : ℕ → Level (Rows H)) : Cut (Rows H) where
  ask := flat.comp (questions L)
  stop := flat.comp (halts L)
  bound x := by
    simp only [ContinuousLinearMap.comp_apply, flat_sq]
    have ha : ‖questions L x‖^2 = ∑' i, ‖askAt L i x‖^2 :=
      (masses (questions L x)).unique (depth_sum L x).1.hasSum
    have hb : ‖halts L x‖^2 = ∑' i, ‖stopAt L i x‖^2 :=
      (masses (halts L x)).unique (depth_sum L x).2.1.hasSum
    rw [ha,hb]
    exact (depth_sum L x).2.2

theorem cut_nodes (v : ℕ → ℕ → Node H) (x : Rows H) (d i : ℕ) :
    let L := fun t => level (v t)
    (cut L).ask x (Nat.pair d i) = (v d i).q (pending L d x i) ∧
    (cut L).stop x (Nat.pair d i) = (v d i).d (pending L d x i) := by
  dsimp only [cut, ContinuousLinearMap.comp_apply]
  rw [flat_pair, flat_pair]
  exact ⟨rfl,rfl⟩

lemma Cut.contract (c : Cut E) : ‖c.ask‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (c.bound x)

end Paper5.Tree


/-! Theorem B, from countable operation trees to the energy bound.
The interface to Lemma "One call" is local to each query node. No
analyticity of a branch, free-path loss or aggregate run is assumed. -/

noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace ENNReal
namespace Paper5.Tree
set_option maxHeartbeats 1000000
open Paper5.Interval

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real trigonometric polynomials of total degree at most n, in Horner
form in sin(t) and 1-cos(t). Coefficients live in the Hilbert space itself. -/
inductive Trig (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ℕ → (ℝ → E) → Prop
  | const (z : E) : Trig E 0 (fun _ => z)
  | step {n : ℕ} {a b c : ℝ → E} (ha : Trig E n a) (hb : Trig E n b) (hc : Trig E n c) :
      Trig E (n+1) (fun t => a t + sin t • b t + (1-cos t) • c t)

lemma Trig.map {n : ℕ} {f : ℝ → E} (hf : Trig E n f) (L : E →L[ℝ] H) :
    Trig H n (fun t => L (f t)) := by
  induction hf with
  | const x => exact .const _
  | step _ _ _ ha hb hc =>
    simp only [map_add, map_smul]
    exact .step ha hb hc

lemma Trig.analytic {n : ℕ} {f : ℝ → E} (hf : Trig E n f) (x : ℝ) : AnalyticAt ℝ f x := by
  induction hf with
  | const x => exact analyticAt_const
  | step _ _ _ ha hb hc =>
    exact (ha.add (Real.analyticAt_sin.smul hb)).add
      ((analyticAt_const.sub Real.analyticAt_cos).smul hc)

lemma analytic_sq {f : ℝ → E} {x : ℝ} (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun t => ‖f t‖^2) x := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have he : AnalyticAt ℝ (fun t => ⟪f t, f t⟫) x :=
    (B.analyticAt_bilinear (f x, f x)).comp₂ h h
  simpa only [real_inner_self_eq_norm_sq] using he

def put (n : ℕ) : E →L[ℝ] Rows E := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => E) 2 n

def history (f : ℕ → E) (n : ℕ) : Rows E :=
  ∑ i ∈ Finset.range (n+1), put i (f i)

lemma history_apply (f : ℕ → E) (n i : ℕ) :
    history f n i = if i < n+1 then f i else 0 := by
  rw [history, lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · exact lp.single_apply_self 2 i _
    · intro j _ hji
      exact lp.single_apply_ne 2 j _ (Ne.symm hji)
  · apply Finset.sum_eq_zero
    intro j hj
    exact lp.single_apply_ne 2 j _ (by rintro rfl; exact hi (Finset.mem_range.mp hj))

lemma history_sq (f : ℕ → E) (n : ℕ) :
    ‖history f n‖^2 = ∑ i ∈ Finset.range (n+1), ‖f i‖^2 := by
  rw [← (masses _).tsum_eq, tsum_eq_sum (s := Finset.range (n+1))]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [history_apply, ite_eq_left (Finset.mem_range.mp hi)]
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp [history_apply, hi]

/-- X indexes possible black boxes, L the hidden outputs. A query
address is the pair (free depth, history) after the q preceding queries.
The test at a halt address is the projection onto the wrong output.
Only contractivity and disjointness of its correct subspaces are used. -/
structure Algorithm (H X L : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  initial : H
  unit : ‖initial‖ = 1
  node : ℕ → ℕ → ℕ → Node H
  gate : X → ℕ → ℕ → EndR H
  unitary : ∀ A q i z, ‖gate A q i z‖ = ‖z‖
  wrong : L → ℕ → ℕ → EndR H
  proj : ∀ j q i z, ‖wrong j q i z‖ ≤ ‖z‖
  separate : ∀ j k, j ≠ k → ∀ q i z, wrong j q i z = 0 → wrong k q i z = 0 → z = 0

variable {X L : Type*}

namespace Algorithm
variable (a : Algorithm H X L)

def slice (q : ℕ) := cut (fun d => level (a.node q d))

def call (A : X) (q : ℕ) : EndR (Rows H) :=
  diag (a.gate A q) (fun i x => (a.unitary A q i x).le)

lemma call_sq (A : X) (q : ℕ) (x : Rows H) : ‖a.call A q x‖^2 = ‖x‖^2 := by
  rw [← (masses _).tsum_eq, ← (masses x).tsum_eq]
  simp only [call, diag_apply, a.unitary]

/-- The state just after q calls, before any further free operations. -/
def incoming (A : X) : ℕ → Rows H
  | 0 => put 0 a.initial
  | q+1 => a.call A q ((a.slice q).ask (incoming A q))

def query (A : X) (q : ℕ) := (a.slice q).ask (a.incoming A q)
def halt (A : X) (q : ℕ) := (a.slice q).stop (a.incoming A q)

theorem branch (A : X) (q d i : ℕ) :
    let x := pending (fun r => level (a.node q r)) d (a.incoming A q) i
    a.query A q (Nat.pair d i) = (a.node q d i).q x ∧
    a.halt A q (Nat.pair d i) = (a.node q d i).d x ∧
    a.incoming A (q+1) (Nat.pair d i) =
      a.gate A q (Nat.pair d i) ((a.node q d i).q x) := by
  obtain ⟨hq, hd⟩ := cut_nodes (a.node q) (a.incoming A q) d i
  exact ⟨hq, hd, congrArg (a.gate A q (Nat.pair d i)) hq⟩

def Exact (A : X) (j : L) : Prop :=
  HasSum (fun q => ‖a.halt A q‖^2) 1 ∧
    ∀ q i, a.wrong j q i (a.halt A q i) = 0

/-- All of the pre-query vector is charged, including idle controls. -/
def cost (A : X) : ℝ≥0∞ :=
  ∑' q, ∑' i, ENNReal.ofReal (‖a.query A q i‖^2)

theorem full_charge (A : X) :
    a.cost A = ∑' q, ENNReal.ofReal (‖a.query A q‖^2) := by
  apply tsum_congr
  intro q
  have h := masses (a.query A q)
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]

def spent (A : X) (n : ℕ) :=
  ‖a.query A n‖^2 + ∑ i ∈ Finset.range (n+1), ‖a.halt A i‖^2

lemma spent_drop (A : X) : Antitone (a.spent A) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : ‖a.query A (n+1)‖^2 + ‖a.halt A (n+1)‖^2 ≤ ‖a.incoming A (n+1)‖^2 :=
    (a.slice (n+1)).bound _
  rw [incoming, call_sq] at h
  change _ ≤ ‖a.query A n‖^2 at h
  unfold spent
  rw [Finset.sum_range_succ _ (n+1)]
  linarith only [h]

/-- The cumulative probability lost in the first n+1 free forests
vanishes at every exact input, including the forest before call one. -/
theorem no_loss {A : X} {j : L} (h : a.Exact A j) (n : ℕ) : a.spent A n = 1 := by
  have h0 : ‖a.query A 0‖^2 + ‖a.halt A 0‖^2 ≤ ‖a.incoming A 0‖^2 :=
    (a.slice 0).bound _
  have hi : ‖a.incoming A 0‖ = 1 := by
    rw [incoming, put, lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num), a.unit]
  rw [hi, one_pow] at h0
  refine le_antisymm ((a.spent_drop A (Nat.zero_le n)).trans (by simpa [spent] using h0)) ?_
  apply le_of_tendsto h.1.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (a.spent_drop A (by omega : n ≤ l))

/-- Lemma "One call" at ONE address, in the underlying real Hilbert
space. In particular the generator is independent of the angle. -/
structure Hidden (a : Algorithm H X L) (box : L → ℝ → X) [CompleteSpace H] where
  J : L → ℕ → ℕ → EndR H
  small : ∀ j q i z, ‖J j q i z‖ ≤ ‖z‖
  skew : ∀ j q i x y, ⟪x, J j q i y⟫ = -⟪J j q i x, y⟫
  action : ∀ j q i t z, a.gate (box j t) q i z = rotate (J j q i) z t
  linear : ∀ j q i t z, a.gate (box j t) q i z =
    z + sin t • J j q i z + (1-cos t) • J j q i (J j q i z)

variable [CompleteSpace H] {a : Algorithm H X L} {box : L → ℝ → X}
namespace Hidden
variable (h : a.Hidden box)

def generator (j : L) (q : ℕ) : EndR (Rows H) := diag (h.J j q) (h.small j q)

lemma skew_sum (j : L) (q : ℕ) (x y : Rows H) :
    ⟪x, h.generator j q y⟫ = -⟪h.generator j q x, y⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  exact tsum_congr fun i => h.skew j q i _ _

/-- The local exponential commutes with extraction of its coordinate. -/
theorem call_action (j : L) (q : ℕ) (t : ℝ) (z : Rows H) :
    a.call (box j t) q z = rotate (h.generator j q) z t := by
  apply lp.ext
  funext i
  let f := rotate (h.J j q i) (z i)
  let g := fun s => ev i (rotate (h.generator j q) z s)
  have dg (s : ℝ) : HasDerivAt g (h.J j q i (g s)) s := by
    simpa only [zero_apply, zero_add] using!
      (hasDerivAt_const s (ev (H := H) i)).clm_apply (rotate_deriv (h.generator j q) z s)
  have dz (s : ℝ) : HasDerivAt (fun r => ‖f r - g r‖^2) 0 s := by
    have hs (x : H) : ⟪x, h.J j q i x⟫ = 0 := by
      have he := h.skew j q i x x
      rw [real_inner_comm x (h.J j q i x)] at he
      linarith
    have df : HasDerivAt f (h.J j q i (f s)) s := rotate_deriv _ _ _
    have dd := df.sub (dg s)
    rw [← map_sub] at dd
    simpa only [Pi.sub_apply, hs, mul_zero] using! dd.norm_sq
  have ht := is_const_of_deriv_eq_zero (fun r => (dz r).differentiableAt)
    (fun r => (dz r).deriv) t 0
  have he : f t = g t := by
    have e0 : f 0 = g 0 := by simp only [f, g, rotate_zero]; rfl
    simpa [e0, sub_eq_zero] using ht
  exact (h.action j q i t (z i)).trans he

include h in
theorem degree (j : L) (q : ℕ) : Trig (Rows H) q (fun t => a.incoming (box j t) q) := by
  induction q with
  | zero => exact .const _
  | succ q ih =>
    have hv := ih.map (a.slice q).ask
    let J := h.generator j q
    have eq (t : ℝ) (z : Rows H) :
        a.call (box j t) q z = z + sin t • J z + (1-cos t) • J (J z) := by
      apply lp.ext
      funext i
      exact h.linear j q i t (z i)
    simp only [incoming, eq]
    exact .step hv (hv.map J) ((hv.map J).map J)

include h in
theorem query_degree (j : L) (q : ℕ) :
    Trig (Rows H) q (fun t => a.query (box j t) q) :=
  (h.degree j q).map (a.slice q).ask

include h in
lemma history_analytic (j : L) (n : ℕ) (x : ℝ) :
    AnalyticAt ℝ (fun t => history (a.halt (box j t)) n) x := by
  unfold history
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (((h.degree j i).map (a.slice i).stop).map (put i)).analytic x

include h in
lemma common (j k : L) (n : ℕ) : a.incoming (box j 0) n = a.incoming (box k 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [incoming, incoming, ih, h.call_action, h.call_action, rotate_zero, rotate_zero]

include h in
lemma null_step (j : L) (q : ℕ) :
    a.query (box j 0) (q+1) = (a.slice (q+1)).ask (a.query (box j 0) q) := by
  unfold query
  rw [incoming, h.call_action, rotate_zero]

end Hidden

variable (a : Algorithm H X L)
def test (j : L) : EndR (Rows (Rows H)) :=
  diag (fun q => diag (a.wrong j q) (a.proj j q)) (fun q z => by
    simpa only [one_mul] using
      (diag (a.wrong j q) (a.proj j q)).le_of_opNorm_le
        (diag_norm (a.wrong j q) (a.proj j q)) z)

omit [CompleteSpace H] in
lemma test_disjoint {j k : L} (hne : j ≠ k) (z : Rows (Rows H))
    (hj : a.test j z = 0) (hk : a.test k z = 0) : z = 0 := by
  apply lp.ext
  funext q
  apply lp.ext
  funext i
  exact a.separate j k hne q i (z q i) (congrArg (fun v : Rows (Rows H) => v q i) hj)
    (congrArg (fun v : Rows (Rows H) => v q i) hk)

omit [CompleteSpace H] in
lemma test_exact {A : X} {j : L} (h : a.Exact A j) (n : ℕ) :
    a.test j (history (a.halt A) n) = 0 := by
  apply lp.ext
  funext q
  apply lp.ext
  funext i
  change a.wrong j q i (history (a.halt A) n q i) = 0
  rw [history_apply]
  split
  · exact h.2 q i
  · exact map_zero _

def loss (A : X) (n : ℕ) := 1 - a.spent A n

namespace Hidden
variable {a : Algorithm H X L} (h : a.Hidden box)
include h

lemma loss_analytic (j : L) (n : ℕ) :
    AnalyticOnNhd ℝ (fun t => a.loss (box j t) n) univ := by
  intro x _
  simp only [loss, spent, ← history_sq]
  exact analyticAt_const.sub ((analytic_sq ((h.query_degree j n).analytic x)).add
    (analytic_sq (h.history_analytic j n x)))

/-- Construct the actual null data, including the accumulated halt vector
and the defect summed through the current cut. -/
theorem null_data {b B : ℝ} (p : Bool → L) (hp : p false ≠ p true)
    (he : ∀ k, ∀ t ∈ Icc b B, a.Exact (box (p k) t) (p k)) :
    NullData b B (a.query (box (p false) 0))
      (fun k n t => history (a.halt (box (p k) t)) n)
      (fun k => a.test (p k)) (fun n t => a.loss (box (p false) t) n) := by
  constructor
  · intro n
    have e : a.halt (box (p false) 0) = a.halt (box (p true) 0) := by
      funext i
      unfold halt
      rw [h.common (p false) (p true)]
    rw [e]
  · exact a.test_disjoint hp
  · intro k n x _
    exact ((a.test (p k)).analyticAt _).comp (h.history_analytic (p k) n x)
  · exact fun k n t ht => a.test_exact (he k t ht) n
  · exact fun n => h.loss_analytic (p false) n
  · intro n t ht
    rw [loss, a.no_loss (he false t ht), sub_self]
  · intro n
    rw [history_sq, loss, spent]
    ring

/-- Full-charge bound for each label. Only two labels need to be exact. -/
theorem pointwise_cost {b B θ : ℝ} (hb : 0 < b) (hB : b < B) (ht : θ ∈ Icc b B)
    {j k : L} (hne : j ≠ k)
    (hj : ∀ t ∈ Icc b B, a.Exact (box j t) j)
    (hk : ∀ t ∈ Icc b B, a.Exact (box k t) k) :
    ENNReal.ofReal ((π/4+1/2)/θ) ≤ a.cost (box j θ) := by
  by_cases htop : a.cost (box j θ) = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  let p : Bool → L := fun c => if c then k else j
  have he : ∀ c, ∀ t ∈ Icc b B, a.Exact (box (p c) t) (p c) := by
    intro c
    cases c
    · exact hj
    · exact hk
  have hd := h.null_data p hne he
  refine interval_lower (v := a.query (box j θ)) hb hB ht hd
    (h.generator j) (fun n => (a.slice (n+1)).ask)
    (fun n => diag_norm _ (h.small j n)) (fun n => (a.slice (n+1)).contract)
    (h.skew_sum j) rfl (h.null_step j) ?_ ?_
  · intro n
    unfold query
    rw [incoming, h.call_action]
  · intro n
    rw [← ENNReal.ofReal_le_iff_le_toReal htop,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), full_charge]
    exact ENNReal.sum_le_tsum _

/-- Legal inputs can include arbitrary other boxes. The relation good
specifies the correct-output condition on each input. -/
theorem interval_and_sup [Nontrivial L] {b B θ : ℝ} (hb : 0 < b) (hB : b < B)
    (ht : θ ∈ Icc b B) (legal : ℝ → Set X) (good : X → L → Prop)
    (family : ∀ j t, t ∈ Icc b B → box j t ∈ legal t ∧ good (box j t) j)
    (exact_on : ∀ t ∈ Icc b B, ∀ A ∈ legal t, ∀ j, good A j → a.Exact A j) :
    (∀ j, ENNReal.ofReal ((π/4+1/2)/θ) ≤ a.cost (box j θ)) ∧
    ENNReal.ofReal ((π/4+1/2)/θ) ≤ ⨆ A ∈ legal θ, a.cost A := by
  have he (j : L) (t : ℝ) (ht' : t ∈ Icc b B) : a.Exact (box j t) j :=
    exact_on t ht' _ (family j t ht').1 j (family j t ht').2
  have hl (j : L) : ENNReal.ofReal ((π/4+1/2)/θ) ≤ a.cost (box j θ) := by
    obtain ⟨k,hk⟩ := exists_ne j
    exact h.pointwise_cost hb hB ht hk.symm (he j) (he k)
  obtain ⟨j,_,_⟩ := exists_pair_ne L
  exact ⟨hl, (hl j).trans (le_iSup₂_of_le (box j θ) (family j θ ht).1 le_rfl)⟩

end Hidden
end Algorithm
end Paper5.Tree



/-! Appendix I. Lifting the compressed certificate in the Ω inner
product. The certificate checks and numerical data are hypotheses. -/
namespace Paper5.Certificate
open Real Set Filter
open scoped RealInnerProductSpace Topology

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- e is e₀, u and v are the columns of G₁ and G₂. The two transpose
terms are combined using symmetry of the stored Yc. -/
def form (y : ℝ) (e : E) (u v : ι → E) (Y : ι → ι → ℝ) (z : E) : ℝ :=
  ‖z‖^2 - 16*y*⟪e,z⟫^2 + 2 * ∑ i, ∑ j, Y i j * ⟪u i,z⟫ * ⟪v j,z⟫

theorem lift_compression (F : Submodule ℝ E) [F.HasOrthogonalProjection]
    {e : E} {u v : ι → E} {Y : ι → ι → ℝ} {y : ℝ}
    (he : e ∈ F) (hu : ∀ i, u i ∈ F) (hv : ∀ i, v i ∈ F)
    (check : ∀ f ∈ F, 0 ≤ form y e u v Y f) (z : E) :
    0 ≤ form y e u v Y z := by
  obtain ⟨f, hf, g, hg, rfl⟩ := F.exists_add_mem_mem_orthogonal z
  have h (x : E) (hx : x ∈ F) : ⟪x, f+g⟫ = ⟪x, f⟫ := by
    rw [inner_add_right, hg x hx, add_zero]
  have hd : form y e u v Y (f+g) = form y e u v Y f + ‖g‖^2 := by
    unfold form
    simp_rw [h e he, fun i => h (u i) (hu i), fun i => h (v i) (hv i)]
    rw [norm_add_sq_real, hg f hf]
    ring
  rw [hd]
  exact add_nonneg (check f hf) (sq_nonneg _)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- D changes sign under parity. A nonnegative quadratic form at +1
therefore gives all slopes in [-1,1], including the three sectors. -/
theorem sectors {base oddPart : E → ℝ} (parity : E → E)
    (hb : ∀ z, base (parity z) = base z)
    (ho : ∀ z, oddPart (parity z) = -oddPart z)
    (hplus : ∀ z, 0 ≤ base z + oddPart z) {l : ℝ} (hl : l ∈ Icc (-1:ℝ) 1)
    (z : E) : 0 ≤ base z + l * oddPart z := by
  have hm := hplus (parity z)
  rw [hb, ho] at hm
  linarith only [mul_nonneg (sub_nonneg.mpr hl.2) hm,
    mul_nonneg (show 0 ≤ 1+l by linarith [hl.1]) (hplus z)]

/-- The average-window estimate before the two limits. U bounds |V|;
C is the uniform coefficient of the smoothing error. -/
theorem window {L y U C η M I : ℝ} (hL : 0 < L)
    (moment : y*L - 2*U ≤ M)
    (smooth : 2*π*M - C*η*L ≤ I + 1 + η⁻¹^2) :
    2*π*y - C*η - (4*π*U + 1 + η⁻¹^2)/L ≤ I/L := by
  rw [le_div_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne']
  linarith only [smooth, mul_le_mul_of_nonneg_left moment (by positivity : 0 ≤ 2*π)]

/-- Quantifiers are uniform in the algorithm and upper endpoint.
The decimal lower endpoint is an explicit input from the replay. -/
theorem window_uniform {y U C : ℝ} (hc : 0 ≤ C)
    (cert : 1.003059516469448676292638 ≤ π*y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ I : ℝ,
      (∀ η ∈ Ioo (0:ℝ) 1, ∃ M, y*L - 2*U ≤ M ∧
        2*π*M - C*η*L ≤ I + 1 + η⁻¹^2) →
      2.006119032938897352585276 - ε ≤ I/L := by
  let η := min (1/2 : ℝ) (ε/(2*(C+1)))
  have hp : 0 < η := by unfold η; positivity
  have hu : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη : C*η ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp
      (show η ≤ ε/(2*(C+1)) from min_le_right _ _)
    linarith
  let D := 4*π*U + 1 + η⁻¹^2
  refine ⟨max 1 (2*D/ε), fun L hL I hI => ?_⟩
  have ht : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hd : D/L ≤ ε/2 := by
    rw [div_le_iff₀ ht]
    linarith only [(div_le_iff₀ he).mp ((le_max_right _ _).trans hL)]
  obtain ⟨M, hm, hs⟩ := hI η ⟨hp,hu⟩
  have hw : 2*π*y - C*η - D/L ≤ I/L := window ht hm hs
  linarith only [hw, hd, hη, cert]

end Paper5.Certificate


/-! Appendix II, operations on the invariant plane. R can be the
realification of a complex register. On the two real coordinates of the
plane the zero-state overlap is real, so reflection uses the real inner
product. No other input to the active reflection is needed. -/
namespace Paper5.Circuit
open Real WithLp Stationary
open scoped RealInnerProductSpace Topology

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]

structure Box (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℝ R] where
  A : R ≃ₗᵢ[ℝ] R
  s : R
  bad : R
  good : R
  flag : R →L[ℝ] R
  θ : ℝ
  bad_unit : ‖bad‖ = 1
  good_unit : ‖good‖ = 1
  orth : ⟪bad, good⟫ = 0
  prepare : A s = cos θ • bad + sin θ • good
  flag_bad : flag bad = bad
  flag_good : flag good = -good

namespace Box
variable (a : Box R)

def state (x z : ℝ) := x • a.bad + z • a.good
def zeroFlip (w : R) := w - (2*⟪a.s,w⟫) • a.s

/-- The control is represented by its two blocks. Both pass through
the same A⁻¹ and A. The sign and the two reflections are conditional. -/
def controlled (off on : R) : R × R :=
  (a.A (a.A.symm off), -a.A (a.zeroFlip (a.A.symm (a.flag on))))

lemma overlap (x z : ℝ) : ⟪a.s, a.A.symm (a.state x z)⟫ = cos a.θ*x + sin a.θ*z := by
  rw [← a.A.inner_map_map, LinearIsometryEquiv.apply_symm_apply, a.prepare]
  simp only [state, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, a.bad_unit, a.good_unit,
    a.orth, inner_eq_zero_symm.mp a.orth]
  ring

theorem controlled_plane (w : R) (x z : ℝ) :
    a.controlled w (a.state x z) = (w,
      a.state (cos (2*a.θ)*x - sin (2*a.θ)*z) (sin (2*a.θ)*x + cos (2*a.θ)*z)) := by
  have hf : a.flag (a.state x z) = a.state x (-z) := by
    simp [state, a.flag_bad, a.flag_good]
  rw [controlled, LinearIsometryEquiv.apply_symm_apply, hf, zeroFlip, overlap,
    map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, a.prepare]
  congr 1
  have tr : 2*cos a.θ*cos a.θ = cos (2*a.θ) + 1 := by
    rw [cos_two_mul]; ring
  have tr' : 1 - 2*sin a.θ*sin a.θ = cos (2*a.θ) := by
    rw [cos_two_mul_eq_one_sub]; ring
  have eq : (2*(cos a.θ*x + sin a.θ*(-z)))*cos a.θ - x = cos (2*a.θ)*x - sin (2*a.θ)*z := by
    rw [sin_two_mul]
    linear_combination x*tr
  have eq' : (2*(cos a.θ*x + sin a.θ*(-z)))*sin a.θ - (-z) = sin (2*a.θ)*x + cos (2*a.θ)*z := by
    rw [sin_two_mul]
    linear_combination z*tr'
  rw [← eq, ← eq']
  simp only [state, smul_add, smul_smul]
  module

lemma state_scale (c x z : ℝ) : c • a.state x z = a.state (c*x) (c*z) := by
  simp only [state, smul_add, smul_smul]

lemma state_add (x z y w : ℝ) :
    a.state x z + a.state y w = a.state (x+y) (z+w) := by
  simp only [state, add_smul]
  abel

def primaryGate (g : ℝ) (w : R) : R × R :=
  let u := √(1-g)
  let v := √g
  let p := a.controlled (u • w) (v • w)
  (u • p.1 + v • p.2, (-v) • p.1 + u • p.2)

def mainX (t g x z : ℝ) := (1-g)*x + g*(cos (2*t)*x - sin (2*t)*z)
def mainZ (t g x z : ℝ) := (1-g)*z + g*(sin (2*t)*x + cos (2*t)*z)
def handX (t g x z : ℝ) := √(1-g)*√g*(cos (2*t)*x - sin (2*t)*z - x)
def handZ (t g x z : ℝ) := √(1-g)*√g*(sin (2*t)*x + cos (2*t)*z - z)

theorem outcomes {g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1) (x z : ℝ) :
    a.primaryGate g (a.state x z) =
      (a.state (mainX a.θ g x z) (mainZ a.θ g x z),
       a.state (handX a.θ g x z) (handZ a.θ g x z)) := by
  simp only [primaryGate, state_scale, controlled_plane, state_add]
  have h₁ := Real.sq_sqrt hg.1
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr hg.2)
  apply Prod.ext
  · apply congrArg₂ a.state
    · unfold mainX
      linear_combination x*h₂ + (cos (2*a.θ)*x - sin (2*a.θ)*z)*h₁
    · unfold mainZ
      linear_combination z*h₂ + (sin (2*a.θ)*x + cos (2*a.θ)*z)*h₁
  · apply congrArg₂ a.state
    · unfold handX; ring
    · unfold handZ; ring

/-- Starting at A|0⟩ and applying r active iterates. -/
def trial : ℕ → R
  | 0 => a.A a.s
  | r+1 => (a.controlled 0 (trial r)).2

theorem trial_state (r : ℕ) :
    a.trial r = a.state (cos ((2*(r:ℝ)+1)*a.θ)) (sin ((2*(r:ℝ)+1)*a.θ)) := by
  induction r with
  | zero => simp [trial, a.prepare, state]
  | succ r ih =>
    rw [trial, ih, controlled_plane]
    push_cast
    rw [show (2*((r:ℝ)+1)+1)*a.θ = 2*a.θ + (2*r+1)*a.θ by ring, cos_add, sin_add]

def flagged (w : R) := (1/2:ℝ) • (w - a.flag w)

theorem trial_success (r : ℕ) :
    a.flagged (a.trial r) = sin ((2*(r:ℝ)+1)*a.θ) • a.good ∧
    ‖a.flagged (a.trial r)‖^2 = sin ((2*(r:ℝ)+1)*a.θ)^2 := by
  have hf (x z : ℝ) : a.flagged (a.state x z) = z • a.good := by
    simp only [flagged, state, map_add, map_smul, a.flag_bad, a.flag_good]
    module
  rw [trial_state, hf, norm_smul, a.good_unit, mul_one, Real.norm_eq_abs, sq_abs]
  exact ⟨rfl,rfl⟩

end Box

end Paper5.Circuit


namespace Paper5.Circuit
open Real Stationary WithLp Paper5.Interval
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000

section Spectrum
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Square root of the defect, constructed in an orthonormal eigenbasis.
Both Kraus outcomes act on the same finite workspace. -/
theorem complement (K : E →L[ℝ] E) (hc : ∀ z, ‖K z‖ ≤ ‖z‖) :
    ∃ D : E →L[ℝ] E, ∀ z, ‖K z‖^2 + ‖D z‖^2 = ‖z‖^2 := by
  let T : E →L[ℝ] E := 1 - (ContinuousLinearMap.adjoint K).comp K
  have ht (x : E) : ⟪T x,x⟫ = ‖x‖^2 - ‖K x‖^2 := by
    change ⟪x - ContinuousLinearMap.adjoint K (K x), x⟫ = _
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hp : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    constructor
    · intro x y
      change ⟪x - ContinuousLinearMap.adjoint K (K x), y⟫ =
        ⟪x, y - ContinuousLinearMap.adjoint K (K y)⟫
      rw [inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right]
    · intro x
      rw [ht]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hc x) 2)
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let e := hp.isSymmetric.eigenvalues rfl
  let d := diag (fun i => √(e i))
  let D := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (d.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨D, fun z => ?_⟩
  have hd : ‖D z‖ = ‖d (b.repr z)‖ := b.repr.symm.norm_map _
  have he : ‖D z‖^2 = ⟪T z,z⟫ := by
    rw [hd, ← b.repr.inner_map_map (T z) z, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hti : b.repr (T z) i = e i * b.repr z i :=
      hp.isSymmetric.eigenvectorBasis_apply_self_apply rfl z i
    change ‖√(e i) * b.repr z i‖^2 = _
    rw [hti, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt
      (show 0 ≤ e i from hp.toLinearMap.nonneg_eigenvalues rfl i)]
    change e i * (b.repr z i)^2 = b.repr z i * (e i * b.repr z i)
    ring
  rw [he, ht]
  ring
end Spectrum

section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma orbit (C : E →L[ℝ] E) (x : E) : Curve (fun _ => C) 0 (rotate C x) :=
  ⟨fun t _ => (rotate_deriv C x t).continuousAt.continuousWithinAt,
   fun t _ => rotate_deriv C x t⟩

lemma intertwine (A : E →L[ℝ] E) (C : H →L[ℝ] H) (p : E →L[ℝ] H)
    (hc : Diss C) (h : ∀ z, p (A z) = C (p z)) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    p (rotate A x t) = rotate C (p x) t := by
  have hd (s : ℝ) : HasDerivAt (fun r => p (rotate A x r)) (C (p (rotate A x s))) s := by
    rw [← h]
    simpa only [zero_apply, zero_add] using! (hasDerivAt_const s p).clm_apply (rotate_deriv A x s)
  have hf : Curve (fun _ => C) 0 (fun r => p (rotate A x r)) :=
    ⟨fun s _ => (hd s).continuousAt.continuousWithinAt, fun s _ => hd s⟩
  exact hf.unique (orbit C (p x)) (fun _ _ => hc) (by simp) ht
end

variable {ι : Type*} [Fintype ι]

/-- Blocks of the free step are independent of θ. An event has no
bad component, and its probability is the exact loss of squared norm. -/
theorem free_step {S C : Vec ι →L[ℝ] Vec ι} (hs : ∀ x, ⟪x,S x⟫ = 0) (hc : Diss C)
    {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ D : Vec ι →L[ℝ] Vec ι, ∀ z : State ι,
      let y := rotate (block S C) z τ
      y.fst = rotate S z.fst τ ∧ y.snd = rotate C z.snd τ ∧
      (block 0 D z).fst = 0 ∧ ‖y‖^2 + ‖block 0 D z‖^2 = ‖z‖^2 := by
  have hC (x : Vec ι) : ‖rotate C x τ‖ ≤ ‖x‖ := by
    simpa using (orbit C x).bound (fun _ _ => hc) ht
  obtain ⟨D,hd⟩ := complement (NormedSpace.exp (τ • C)) hC
  refine ⟨D, fun z => ?_⟩
  have hx : (rotate (block S C) z τ).fst = rotate S z.fst τ :=
    intertwine (block S C) S (fstL 2 ℝ (Vec ι) (Vec ι))
      (fun x => (hs x).le) (fun _ => rfl) z ht
  have hz : (rotate (block S C) z τ).snd = rotate C z.snd τ :=
    intertwine (block S C) C (sndL 2 ℝ (Vec ι) (Vec ι)) hc (fun _ => rfl) z ht
  refine ⟨hx,hz,rfl,?_⟩
  rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
  change ‖(rotate (block S C) z τ).fst‖^2 + ‖(rotate (block S C) z τ).snd‖^2 +
    (‖(0 : Vec ι)‖^2 + ‖D z.snd‖^2) = ‖z.fst‖^2 + ‖z.snd‖^2
  rw [hx, hz, rotate_norm hs _ ht, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    add_assoc]
  exact congrArg (‖z.fst‖^2 + ·) (hd z.snd)

/-- Mode-wise control, including the measured hand-over outcome. -/
def handedVector (g : ι → ℝ) (θ : ℝ) (z : State ι) : State ι :=
  toLp 2 (toLp 2 (fun i => Box.handX θ (g i) (z.fst i) (z.snd i)),
          toLp 2 (fun i => Box.handZ θ (g i) (z.fst i) (z.snd i)))

theorem mode_action {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    (a : Box R) {g : ι → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) (z : State ι) (i : ι) :
    let y := primary (block (diag g) (diag g)) (turn (diag g)) a.θ z
    let d := handedVector g a.θ z
    a.primaryGate (g i) (a.state (z.fst i) (z.snd i)) =
      (a.state (y.fst i) (y.snd i), a.state (d.fst i) (d.snd i)) := by
  dsimp only
  rw [a.outcomes (hg i), (rotation g a.θ z i).1, (rotation g a.θ z i).2]
  rfl

lemma pair_mass {g : ℝ} (hg : g ∈ Set.Icc (0:ℝ) 1) (θ x z : ℝ) :
    Box.mainX θ g x z ^ 2 + Box.mainZ θ g x z ^ 2 +
      (Box.handX θ g x z ^ 2 + Box.handZ θ g x z ^ 2) = x^2 + z^2 := by
  unfold Box.mainX Box.mainZ Box.handX Box.handZ
  simp only [mul_pow, Real.sq_sqrt hg.1, Real.sq_sqrt (sub_nonneg.mpr hg.2)]
  linear_combination g * (x^2+z^2) * Real.sin_sq_add_cos_sq (2*θ)

lemma state_sq (z : State ι) : ‖z‖^2 = ∑ i, ((z.fst i)^2 + (z.snd i)^2) := by
  rw [prod_norm_sq_eq_of_L2, Finset.sum_add_distrib]
  change ‖z.fst‖^2 + ‖z.snd‖^2 = _
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem handover_mass {g : ι → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1)
    (θ : ℝ) (z : State ι) :
    ‖handedVector g θ z‖^2 =
      ‖z‖^2 - ‖primary (block (diag g) (diag g)) (turn (diag g)) θ z‖^2 := by
  rw [eq_sub_iff_add_eq, add_comm, state_sq, state_sq, state_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(rotation g θ z i).1, (rotation g θ z i).2]
  exact pair_mass (hg i) θ _ _

end Paper5.Circuit

/-! A discrete backup implementation. Keep the measured flag until the
last reserved slot of a trial. Until then no result of the random draw
can influence primary survival. Within an attempt allocate its 2r+1
calls in order, two per slot except for the final singleton. -/
namespace Paper5.Circuit
open Real Set Filter Cost
open scoped Topology RealInnerProductSpace ENNReal

def width (n : ℕ) := 2^n + 1

lemma stage_step (n : ℕ) : slots (n+1) = slots n + 8*width n := rfl

lemma slots_strict : StrictMono slots := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [stage_step]
  have : 0 < 8*width n := by unfold width; positivity
  omega

structure Position (t : ℕ) where
  n : ℕ
  k : ℕ
  j : ℕ
  hk : k < 8
  hj : j < width n
  time : t = slots n + k*width n + j

lemma position_exists (t : ℕ) : Nonempty (Position t) := by
  classical
  let p : ℕ → Prop := fun n => t < slots n
  have hp : ∃ n, p n := ⟨t+1, (Nat.lt_succ_self t).trans_le (slots_bounds _).1⟩
  have h := Nat.find_spec hp
  have hne : Nat.find hp ≠ 0 := by
    intro he
    rw [he] at h
    exact Nat.not_lt_zero _ h
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have lo : slots n ≤ t := le_of_not_gt (Nat.find_min hp (by omega : n < Nat.find hp))
  change t < slots (Nat.find hp) at h
  rw [hn, stage_step] at h
  have hw : 0 < width n := by unfold width; positivity
  refine ⟨n, (t-slots n)/width n, (t-slots n)%width n,
    (Nat.div_lt_iff_lt_mul hw).mpr (by omega), Nat.mod_lt _ hw, ?_⟩
  rw [Nat.mul_comm _ (width n), add_assoc, Nat.div_add_mod]
  omega

def clock (t : ℕ) : Position t := Classical.choice (position_exists t)

lemma Position.stage {t : ℕ} (p : Position t) : slots p.n ≤ t ∧ t < slots (p.n+1) := by
  have h := Nat.mul_le_mul_right (width p.n) p.hk
  rw [Nat.succ_mul] at h
  rw [stage_step]
  have ht := p.time
  have hj := p.hj
  omega

theorem position_unique {t : ℕ} (p q : Position t) : p = q := by
  have hn : p.n = q.n := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · exact (p.stage.2.not_ge ((slots_strict.monotone h).trans q.stage.1))
    · exact (q.stage.2.not_ge ((slots_strict.monotone h).trans p.stage.1))
  rcases p with ⟨n,k,i,hk,hi,ti⟩
  rcases q with ⟨n',l,j,hl,hj,tj⟩
  change n = n' at hn
  subst n'
  have he : k = l := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hm := Nat.mul_le_mul_right (width n) h
      rw [Nat.succ_mul] at hm
      omega
    · have hm := Nat.mul_le_mul_right (width n) h
      rw [Nat.succ_mul] at hm
      omega
  subst l
  have : i = j := by omega
  subst j
  rfl

def failure (θ : ℝ) (t : ℕ) : ℝ :=
  if (clock t).j + 1 = width (clock t).n then 1 - success θ (2^(clock t).n) else 1

def survival (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => survival θ t * failure θ t

lemma failure_range (θ : ℝ) (t : ℕ) : failure θ t ∈ Icc (0:ℝ) 1 := by
  unfold failure
  split
  · let b := 2^(clock t).n
    have hb : (0:ℝ) < (b:ℕ) := by unfold b; positivity
    have hu : success θ b ≤ 1 := by
      rw [success, div_le_iff₀ hb, one_mul]
      calc
        _ ≤ ∑ _ ∈ Finset.range b, (1:ℝ) := Finset.sum_le_sum fun i _ => by
          linarith only [Real.sin_sq_add_cos_sq ((2*(i:ℝ)+1)*θ),
            sq_nonneg (cos ((2*(i:ℝ)+1)*θ))]
        _ = _ := by simp
    have h0 : 0 ≤ success θ b := by unfold success; positivity
    exact ⟨sub_nonneg.mpr hu, sub_le_self _ h0⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma survival_nonneg (θ : ℝ) (t : ℕ) : 0 ≤ survival θ t := by
  induction t with
  | zero => exact zero_le_one
  | succ t ih => exact mul_nonneg ih (failure_range θ t).1

lemma failure_at (θ : ℝ) (n k j : ℕ) (hk : k < 8) (hj : j < width n) :
    failure θ (slots n + k*width n + j) =
      if j+1 = width n then 1 - success θ (2^n) else 1 := by
  let p : Position (slots n + k*width n + j) := ⟨n,k,j,hk,hj,rfl⟩
  rw [failure, position_unique (clock (slots n + k*width n + j)) p]

lemma before_end (θ : ℝ) (n k : ℕ) (hk : k < 8) (j : ℕ) (hj : j < width n) :
    survival θ (slots n + k*width n + j) = survival θ (slots n + k*width n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, survival, failure_at θ n k j hk (by omega),
      ite_eq_right (by omega), ih (by omega), mul_one]

theorem attempts (θ : ℝ) : Attempts θ (survival θ) := by
  refine ⟨rfl, survival_nonneg θ, antitone_nat_of_succ_le ?_, ?_⟩
  · intro t
    exact mul_le_of_le_one_right (survival_nonneg θ t) (failure_range θ t).2
  · intro n k hk
    change survival θ (slots n + (k+1)*width n) = survival θ (slots n + k*width n) * _
    have ht : slots n + (k+1)*width n = slots n + k*width n + 2^n + 1 := by
      unfold width; ring
    have hw : 2^n < width n := Nat.lt_succ_self _
    rw [ht, survival, failure_at θ n k _ hk hw, ite_eq_left (show 2^n+1 = width n from rfl), before_end θ n k hk _ hw]

/-- The slot containing the last preparation/iterate call has one call.
Postponing flag readout until the attempt boundary does not add calls. -/
def load (r j : ℕ) : ℕ := if j < r then 2 else if j = r then 1 else 0

theorem load_sum {b r : ℕ} (hr : r < b) :
    ∑ j ∈ Finset.range (b+1), load r j = 1 + 2*r := by
  have main : ∑ j ∈ Finset.range (r+1), load r j = 1 + 2*r := by
    rw [Finset.sum_range_succ]
    have he : ∑ j ∈ Finset.range r, load r j = ∑ _ ∈ Finset.range r, (2:ℕ) :=
      Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
    rw [he]
    simp [load, Nat.mul_comm, Nat.add_comm]
  rw [← main]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : r+1 ≤ b+1))
  intro j _ h
  simp only [Finset.mem_range] at h
  simp [load, show ¬ j < r by omega, show j ≠ r by omega]

def backupCalls (t : ℕ) : ℝ :=
  let b : ℕ := 2^(clock t).n
  (∑ r ∈ Finset.range b, (load r (clock t).j : ℝ)) / b

lemma backupCalls_mem (t : ℕ) : backupCalls t ∈ Icc (0:ℝ) 2 := by
  unfold backupCalls
  dsimp only
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ _ ∈ Finset.range (2^(clock t).n), (2:ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        unfold load
        split_ifs <;> norm_num
      _ = _ := by simp [mul_comm]

/-- Failure mass at an attempt boundary is the average of the failure
masses obtained by actual iterates on the second register. -/
theorem fresh_trial {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    (a : Box R) {b : ℕ} (hb : 0 < b) :
    (∑ r ∈ Finset.range b, (1 - ‖a.flagged (a.trial r)‖^2)) / b =
      1 - success a.θ b := by
  simp_rw [fun r => (a.trial_success r).2, Finset.sum_sub_distrib]
  rw [sub_div]
  simp [success, hb.ne']

end Paper5.Circuit

namespace Paper5.Circuit
open Real Set Filter Cost MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option maxHeartbeats 1000000

/-- Product-state semantics of the two independent registers. The primary
state v has not yet handed over. Idle is the already transferred mass.
The backup component accounts for all its surviving histories. -/
structure Joint (E : Type*) where
  v : E
  idle : ℝ
  back : ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (G J B : E →L[ℝ] E) (z : E) (m : ℕ) (θ : ℝ)

def mass (s : Joint E) := (‖s.v‖^2 + s.idle) * s.back

def advance (T : ℕ) (s : Joint E) : Joint E :=
  if m+1 ∣ T+1 then
    ⟨s.v, s.idle, s.back * failure θ (backups m T)⟩
  else
    let y := primary G J θ s.v
    let t := grid θ (primaries m T)
    ⟨drift B t (t+θ) y, s.idle + (‖s.v‖^2 - ‖y‖^2), s.back⟩

def live : ℕ → Joint E
  | 0 => ⟨z,0,1⟩
  | T+1 => advance G J B m θ T (live T)

/-- Probability removed by a flag measurement in this slot. -/
def hit (T : ℕ) (s : Joint E) : ℝ :=
  if m+1 ∣ T+1 then mass s * (1-failure θ (backups m T))
  else
    let y := primary G J θ s.v
    let t := grid θ (primaries m T)
    (‖y‖^2 - ‖drift B t (t+θ) y‖^2) * s.back

/-- After hand-over primary slots require no further calls. -/
def calls (m T : ℕ) (s : Joint E) : ℝ :=
  if m+1 ∣ T+1 then backupCalls (backups m T) * mass s
  else 2 * ‖s.v‖^2 * s.back

lemma split_mass (T : ℕ) (s : Joint E) :
    mass (advance G J B m θ T s) + hit G J B m θ T s = mass s := by
  simp only [mass, advance, hit]
  split <;> ring

lemma counts_step (T : ℕ) :
    if m+1 ∣ T+1 then
      backups m (T+1) = backups m T + 1 ∧ primaries m (T+1) = primaries m T
    else
      backups m (T+1) = backups m T ∧ primaries m (T+1) = primaries m T + 1 := by
  unfold primaries backups
  have h := Nat.div_le_self T (m+1)
  split_ifs with hd
  · rw [Nat.succ_div_of_dvd hd]
    omega
  · rw [Nat.succ_div_of_not_dvd hd]
    omega

theorem interleave (T : ℕ) : live G J B z m θ T =
    ⟨run G J B θ z (primaries m T), handed G J B θ z (primaries m T),
      survival θ (backups m T)⟩ := by
  induction T with
  | zero => simp [primaries, backups, run, handed, live, survival]
  | succ T ih =>
    rw [live, ih, advance]
    have hs := counts_step m T
    split_ifs at hs ⊢
    · rw [hs.1, hs.2, survival]
    · rw [hs.1, hs.2, run, handed]

theorem mass_reach (T : ℕ) :
    mass (live G J B z m θ T) = reach G J B z m θ (survival θ) T := by
  rw [interleave]; rfl

def totalCalls := 1 + ∑' T, calls m T (live G J B z m θ T)

variable [CompleteSpace E]
variable {G J B z m θ}

omit [CompleteSpace E] in
lemma live_nonneg (h : Modes G J) (T : ℕ) :
    0 ≤ (live G J B z m θ T).idle ∧ 0 ≤ (live G J B z m θ T).back := by
  induction T with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ T ih =>
    rw [live, advance]
    split
    · exact ⟨ih.1,mul_nonneg ih.2 (failure_range _ _).1⟩
    · exact ⟨add_nonneg ih.1 (transfer_bound h θ _).1,ih.2⟩

omit [CompleteSpace E] in
lemma calls_bound (h : Modes G J) (T : ℕ) :
    0 ≤ calls m T (live G J B z m θ T) ∧
      calls m T (live G J B z m θ T) ≤ 2*mass (live G J B z m θ T) := by
  obtain ⟨hi,hb⟩ := live_nonneg (B := B) (z := z) (m := m) (θ := θ) h T
  have hm : 0 ≤ mass (live G J B z m θ T) :=
    mul_nonneg (add_nonneg (sq_nonneg _) hi) hb
  rw [calls]
  split
  · exact ⟨mul_nonneg (backupCalls_mem _).1 hm,
      mul_le_mul_of_nonneg_right (backupCalls_mem _).2 hm⟩
  · refine ⟨mul_nonneg (by positivity) hb, ?_⟩
    unfold mass
    linarith only [mul_nonneg hi hb]

lemma hit_nonneg (h : Modes G J) (hB : Diss B) (ht : 0 < θ) (T : ℕ) :
    0 ≤ hit G J B m θ T (live G J B z m θ T) := by
  obtain ⟨hi,hb⟩ := live_nonneg (B := B) (z := z) (m := m) (θ := θ) h T
  rw [hit]
  split
  · exact mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) hi) hb)
      (sub_nonneg.mpr (failure_range _ _).2)
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
      (drift_contract hB (grid_pos ht _) (le_add_of_nonneg_right ht.le) _) 2)) hb

omit [CompleteSpace E] in
lemma finite_hits (hz : ‖z‖ = 1) (T : ℕ) :
    ∑ i ∈ Finset.range T, hit G J B m θ i (live G J B z m θ i) =
      1 - mass (live G J B z m θ T) := by
  induction T with
  | zero => simp [live, mass, hz]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, live]
    linarith only [split_mass G J B m θ T (live G J B z m θ T)]

/-- Almost sure termination and the exact query-count upper bound,
including the initial preparation, at every legal angle. -/
theorem terminates (h : Modes G J) (hB : Diss B) (hz : ‖z‖ = 1)
    (ht : θ ∈ Ioo (0:ℝ) (π/4)) (m : ℕ) :
    HasSum (fun T => hit G J B m θ T (live G J B z m θ T)) 1 ∧
    Summable (fun T => calls m T (live G J B z m θ T)) ∧
    totalCalls G J B z m θ ≤ 1 + 2 * ∑' T, reach G J B z m θ (survival θ) T := by
  obtain ⟨_,hs,hq⟩ := finite_slots ht.1 ht.2 (schedule h hB ht.1 hz.le (attempts θ) m)
  have he := fun T => calls_bound (B := B) (z := z) (m := m) (θ := θ) h T
  simp only [mass_reach] at he
  have hc := Summable.of_nonneg_of_le (fun T => (he T).1) (fun T => (he T).2)
    (hs.mul_left 2)
  refine ⟨?_,hc,add_le_add le_rfl ?_⟩
  · apply (hasSum_iff_tendsto_nat_of_nonneg (hit_nonneg h hB ht.1) 1).mpr
    simp_rw [finite_hits hz, mass_reach]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hq
  · rw [← tsum_mul_left]
    exact hc.tsum_le_tsum (fun T => (he T).2) (hs.mul_left 2)


/-- Supremum is taken over any class of boxes parameterised by θ. An
extra restriction on the class can only decrease it. -/
def worst {X : Type*} (angle : X → ℝ) (T : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ (_ : angle x ∈ Ioo (0:ℝ) (π/4) ∧ sin (angle x)^2 = a),
    ENNReal.ofReal (√a * T (angle x))

lemma angle_tendsto : Tendsto (fun a : ℝ => arcsin (√a)) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hc : Continuous (fun a : ℝ => arcsin (√a)) :=
      continuous_arcsin.comp Real.continuous_sqrt
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact arcsin_pos.mpr (Real.sqrt_pos.2 ha)

theorem supremum_limit {X : Type*} (angle : X → ℝ) {T : ℝ → ℝ} {D : ℝ}
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      √(sin t ^ 2) * T t ≤ D + ε) :
    limsup (worst angle T) (𝓝[>] 0) ≤ ENNReal.ofReal D := by
  have hd : Tendsto (fun ε : ℝ => ENNReal.ofReal (D+ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal D)) := by
    have ht' : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := D)).add ht')
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with ε he
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [angle_tendsto.eventually (ht ε he)] with a ha
  refine iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨⟨hl,hu⟩,rfl⟩ := hx
  have hs := sin_pos_of_pos_of_lt_pi hl (hu.trans (by linarith [pi_pos]))
  have eq : arcsin (√(sin (angle x)^2)) = angle x := by
    rw [sqrt_sq hs.le, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [eq] at ha
  exact ha

/-- The fixed-m limsup in the original amplitude variable, with an
explicit supremum and a schedule determined solely by the angle. -/
theorem schedule_limit {X : Type*} (angle : X → ℝ) (hm : 1 ≤ m)
    (h : Modes G J) (hB : Diss B)
    {u v : E} (hu : B u = 0) (hn : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    {w : ℝ → E} (hw : Curve (field ((2:ℝ) • J) B) 0 w) (hw0 : w 0 = u)
    (hW : IntegrableOn (fun x => ‖w x‖^2) (Ioi 0)) :
    limsup (worst angle (fun θ => totalCalls G J B (prep u v θ) m θ)) (𝓝[>] 0) ≤
      ENNReal.ofReal (2 * (1 + 1/(m:ℝ)) * (∫ x in Ioi 0, ‖w x‖^2)) := by
  apply supremum_limit
  intro ε he
  have hc := charged_cost hm h hB hu hn hv ho hw hw0 hW
    (F := survival) (fun θ _ => attempts θ) he
  filter_upwards [hc, Ioo_mem_nhdsGT (by positivity : (0:ℝ) < π/4)] with θ hθ ht
  have hs := terminates h hB (prep_bounds hn hv ho ht.1.le).1 ht m
  exact (mul_le_mul_of_nonneg_left hs.2.2 (Real.sqrt_nonneg _)).trans hθ.le

end Paper5.Circuit


namespace Paper5.Circuit
open Real Stationary WithLp Filter Set MeasureTheory Cost
open scoped RealInnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000

/-- Specialise the full discrete calculation to 13 modes, retaining the
continuum integral and its replayed upper endpoint as explicit inputs. -/
theorem thirteen (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    {g : Fin 13 → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    {S C : Vec (Fin 13) →L[ℝ] Vec (Fin 13)}
    (hs : ∀ x, ⟪x,S x⟫ = 0) (hc : Diss C)
    {u : Vec (Fin 13)} (hn : ‖u‖ = 1) (hsu : S u = 0)
    {w : ℝ → State (Fin 13)}
    (hw : Curve (field ((2:ℝ) • turn (diag g)) (block S C)) 0 w)
    (hw0 : w 0 = toLp 2 (u,0))
    (hW : IntegrableOn (fun x => ‖w x‖^2) (Ioi 0))
    (cert : (∫ x in Ioi 0, ‖w x‖^2) ≤ 1.003059516469448676296105)
    {m : ℕ} (hm : 1 ≤ m) :
    let G := block (diag g) (diag g)
    let J := turn (diag g)
    let B := block S C
    let z := prep (toLp 2 (u,0) : State (Fin 13)) (toLp 2 (0,u))
    let T := fun θ => totalCalls G J B (z θ) m θ
    (∀ a : Box R, a.θ ∈ Ioo (0:ℝ) (π/4) →
      HasSum (fun i => hit G J B m a.θ i (live G J B (z a.θ) m a.θ i)) 1 ∧
      Summable (fun i => calls m i (live G J B (z a.θ) m a.θ i))) ∧
    limsup (worst (Box.θ (R := R)) T) (𝓝[>] 0) ≤
      ENNReal.ofReal (2*(1+1/(m:ℝ)) * (∫ x in Ioi 0, ‖w x‖^2)) ∧
    2 * (∫ x in Ioi 0, ‖w x‖^2) ≤ 2.006119032938897352592210 := by
  let x : State (Fin 13) := toLp 2 (u,0)
  let y : State (Fin 13) := toLp 2 (0,u)
  have hG := modes hg
  have hB := dissipative hs hc
  have hx : ‖x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖u‖^2 + ‖(0:Vec (Fin 13))‖^2 = _
    simp [hn]
  have hy : ‖y‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [prod_norm_sq_eq_of_L2]
    change ‖(0:Vec (Fin 13))‖^2 + ‖u‖^2 = _
    simp [hn]
  have ho : ⟪x,y⟫ = 0 := by
    change ⟪u,(0:Vec (Fin 13))⟫ + ⟪(0:Vec (Fin 13)),u⟫ = 0
    simp
  have h0 : block S C x = 0 := by
    apply WithLp.ofLp_injective
    change (S u, C 0) = (0,0)
    rw [hsu, map_zero]
  refine ⟨fun a ha => ?_,schedule_limit _ hm hG hB h0 hx hy ho hw hw0 hW,
    decimal_bound cert⟩
  have h := terminates hG hB (prep_bounds hx hy ho ha.1.le).1 ha m
  exact ⟨h.1,h.2.1⟩

end Paper5.Circuit


end
end

/-! ## Library dependency from the known-a module

Verbatim one-call and register declarations, lines 26-270 of the module
QueryComplexityLean.Paper5.KnownA, where they are in namespace Paper5.KnownA.
Here they are in namespace Paper5, as in the original separate development.
This section includes only the library needed for the reduction. -/
section OneCallDependency
set_option maxRecDepth 3000

noncomputable section
open NormedSpace InnerProductSpace Real
open scoped InnerProductSpace ComplexConjugate
namespace Paper5

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable {H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def rot (J : Op H) (t : ℝ) : Op H :=
  1 + sin t • J + (1 - cos t) • (J ^ 2)

structure Generator (J : Op H) : Prop where
  skew : star J = -J
  cubic : J ^ 3 = -J

def plane (s w : R) : Op R := rankOne ℂ w s - rankOne ℂ s w

omit [CompleteSpace R] in
lemma plane_s {s w : R} (hs : ‖s‖ = 1) (h : ⟪s, w⟫_ℂ = 0) : plane s w s = w := by
  simp [plane, inner_self_eq_norm_sq_to_K, hs, inner_eq_zero_symm.mp h]

omit [CompleteSpace R] in
lemma plane_w {s w : R} (hw : ‖w‖ = 1) (h : ⟪s, w⟫_ℂ = 0) : plane s w w = -s := by
  simp [plane, inner_self_eq_norm_sq_to_K, hw, h]

lemma plane_generator {s w : R} (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (h : ⟪s, w⟫_ℂ = 0) :
    Generator (plane s w) := by
  refine ⟨by simp [plane, star_sub, ContinuousLinearMap.star_eq_adjoint], ?_⟩
  ext x
  change plane s w (plane s w (plane s w x)) = -(plane s w x)
  have act : plane s w x = ⟪s, x⟫_ℂ • w - ⟪w, x⟫_ℂ • s := rfl
  simp only [act, map_sub, map_smul, plane_s hs h, plane_w hw h, map_neg, smul_neg]
  abel

omit [CompleteSpace R] in
lemma rot_plane_s {s w : R} (hs : ‖s‖ = 1) (hw : ‖w‖ = 1) (h : ⟪s, w⟫_ℂ = 0) (t : ℝ) :
    rot (plane s w) t s = cos t • s + sin t • w := by
  simp only [rot, sq, add_apply, one_apply_eq_self,
    smul_apply, mul_apply_eq_comp, plane_s hs h, plane_w hw h]
  module

variable {J : Op H}

lemma Generator.exp_eq (h : Generator J) (t : ℝ) : NormedSpace.exp (t • J) = rot J t := by
  let _ : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
  have hd (u : ℝ) : HasDerivAt (rot J) (J * rot J u) u := by
    have e : J * rot J u = cos u • J + sin u • (J ^ 2) := by
      have hc : J * J ^ 2 = -J := by rw [← pow_succ', h.cubic]
      rw [rot, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, hc, ← sq]
      module
    rw [e]
    simpa only [neg_neg] using! (((Real.hasDerivAt_sin u).smul_const J).const_add (1 : Op H)).add
      (((Real.hasDerivAt_cos u).const_sub (1 : ℝ)).smul_const (J ^ 2))
  let g (u : ℝ) := NormedSpace.exp (u • (-J)) * rot J u
  have dg (u : ℝ) : HasDerivAt g 0 u := by
    simpa only [mul_neg, neg_mul, mul_assoc, neg_add_cancel, g] using!
      (hasDerivAt_exp_smul_const (-J) u).mul (hd u)
  have eq : g t = g 0 := is_const_of_deriv_eq_zero
    (fun u => (dg u).differentiableAt) (fun u => (dg u).deriv) _ _
  have eg : NormedSpace.exp (-(t • J)) * rot J t = 1 := by
    simpa [g, rot] using eq
  calc
    _ = NormedSpace.exp (t • J) * (NormedSpace.exp (-(t • J)) * rot J t) := by rw [eg, mul_one]
    _ = _ := by
      rw [← mul_assoc, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
        NormedSpace.exp_zero, one_mul]

lemma Generator.unitary_rot (h : Generator J) (t : ℝ) : rot J t ∈ unitary (Op H) := by
  let _ : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
  rw [← h.exp_eq]
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, h.skew, smul_neg]

lemma Generator.norm_le (h : Generator J) : ‖J‖ ≤ 1 := by
  have idp : star (star J * J) * (star J * J) = star J * J := by
    have jj : star J * J = -(J * J) := by rw [h.skew, neg_mul]
    rw [star_mul, star_star, jj, neg_mul_neg,
      ← mul_assoc, ← sq, ← pow_succ, h.cubic, neg_mul, sq]
  have e := congrArg norm idp
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at e
  nlinarith [sq_nonneg (‖J‖ * ‖J‖ - 1)]

open Polynomial in
lemma Generator.spectrum_le (h : Generator J) : spectrum ℂ J ⊆ {0, Complex.I, -Complex.I} := by
  nontriviality Op H
  apply Set.image_subset_iff.mp (spectrum.subset_polynomial_aeval J (X ^ 3 + X)) |>.trans
  intro z hz
  have p : z ^ 3 + z = 0 := by simpa [h.cubic] using hz
  have q : z * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination p - z * Complex.I_sq
  simpa [mul_eq_zero, sub_eq_zero, or_assoc, eq_neg_iff_add_eq_zero.symm] using q

omit [CompleteSpace H] in
lemma self_re (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

lemma unitary_norm {U : Op H} (hu : U ∈ unitary (Op H)) (v : H) : ‖U v‖ = ‖v‖ := by
  have e : ⟪U v, U v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
      (Unitary.mem_iff.mp hu).1, one_apply_eq_self]
  nlinarith [self_re (U v), self_re v, congrArg Complex.re e, norm_nonneg (U v), norm_nonneg v]

lemma Generator.overlap (h : Generator J) (t : ℝ) (v : H) :
    cos t * ‖v‖ ^ 2 ≤ (⟪v, rot J t v⟫_ℂ).re := by
  have skew (x : H) : ⟪J v, x⟫_ℂ = -⟪v, J x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      h.skew, neg_apply, inner_neg_right]
  have z : (⟪v, J v⟫_ℂ).re = 0 := by
    have e := congrArg Complex.re (skew v)
    rw [← inner_conj_symm, Complex.conj_re, Complex.neg_re] at e
    linarith
  have e : (⟪v, J (J v)⟫_ℂ).re = -‖J v‖ ^ 2 := by
    rw [← self_re, skew (J v), Complex.neg_re, neg_neg]
  have n : ‖J v‖ ≤ ‖v‖ := (J.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.norm_le)
  simp only [rot, sq, add_apply, one_apply_eq_self,
    smul_apply, mul_apply_eq_comp, inner_add_right,
    inner_smul_right_eq_smul, Complex.add_re, Complex.smul_re, smul_eq_mul, z, self_re, e]
  nlinarith [mul_nonneg (sub_nonneg.mpr (cos_le_one t))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) n 2))]

inductive Dir | fwd | inv | idle

def useBox (A : Op R) : Dir → Op R
  | .fwd => A
  | .inv => star A
  | .idle => 1

def signed (K : Op R) : Dir → Op R
  | .fwd => K
  | .inv => -K
  | .idle => 0

lemma Generator.signed_gen {K : Op R} (h : Generator K) (b : Dir) : Generator (signed K b) := by
  cases b with
  | fwd => exact h
  | inv => exact ⟨by simp [signed, h.skew], by rw [signed, pow_succ, neg_sq, mul_neg, ← pow_succ, h.cubic]⟩
  | idle => exact ⟨by simp [signed], by simp [signed]⟩

lemma Generator.use_rot {K : Op R} (h : Generator K) (b : Dir) (t : ℝ) :
    useBox (rot K t) b = rot (signed K b) t := by
  cases b <;> simp [useBox, signed, rot, star_smul, star_pow, h.skew]

/-- Matrix coefficient of a degree-at-most-one trigonometric polynomial. -/
def DegreeOne (f : ℝ → ℂ) : Prop :=
  ∃ a b c : ℂ, ∀ t : ℝ, f t = a + (sin t : ℂ) * b + (cos t : ℂ) * c

structure CallSpec (U : ℝ → Op H) (J : Op H) : Prop where
  generator : Generator J
  norm_le : ‖J‖ ≤ 1
  spectrum_le : spectrum ℂ J ⊆ {0, Complex.I, -Complex.I}
  exponential : ∀ t, U t = NormedSpace.exp (t • J)
  formula : ∀ t, U t = 1 + sin t • J + (1 - cos t) • (J ^ 2)
  isUnitary : ∀ t, U t ∈ unitary (Op H)
  overlap : ∀ t v, cos t * ‖v‖ ^ 2 ≤ (⟪v, U t v⟫_ℂ).re
  entries : ∀ v w, DegreeOne (fun t => ⟪v, U t w⟫_ℂ)

/-- A single coherent query, or a direct sum using different planes on different blocks. -/
theorem one_call {ι : Type*} (π₀ : (ι → Op R) →⋆ₐ[ℂ] Op H) (b : ι → Dir)
    (K : ι → Op R) (hk : ∀ i, Generator (K i)) :
    CallSpec (fun t => π₀ (fun i => useBox (rot (K i) t) (b i)))
      (π₀ (fun i => signed (K i) (b i))) := by
  let D : ι → Op R := fun i => signed (K i) (b i)
  have sk : star D = -D := funext fun i => ((hk i).signed_gen (b i)).skew
  have cu : D ^ 3 = -D := by
    ext i : 1
    simpa only [Pi.pow_apply, Pi.neg_apply] using ((hk i).signed_gen (b i)).cubic
  have h : Generator (π₀ D) :=
    ⟨by rw [← map_star, sk, map_neg], by rw [← map_pow, cu, map_neg]⟩
  have hf (t : ℝ) : π₀ (fun i => useBox (rot (K i) t) (b i)) = rot (π₀ D) t := by
    have f : (fun i => useBox (rot (K i) t) (b i)) = 1 + sin t • D + (1 - cos t) • (D ^ 2) := by
      funext i
      simpa only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.pow_apply, D, rot] using
        (hk i).use_rot (b i) t
    have lin (r : ℝ) (y : ι → Op R) : π₀ (r • y) = r • π₀ y :=
      map_smul (π₀.toAlgHom.toLinearMap.restrictScalars ℝ) r y
    rw [f, map_add, map_add, map_one, lin, lin, map_pow]
    rfl
  refine ⟨h, h.norm_le, h.spectrum_le, fun t => (hf t).trans (h.exp_eq t).symm, hf,
    fun t => by rw [hf]; exact h.unitary_rot t,
    fun t v => by rw [hf]; exact h.overlap t v, ?_⟩
  intro v w
  let a := ⟪v, (π₀ D ^ 2) w⟫_ℂ
  refine ⟨⟪v, w⟫_ℂ + a, ⟪v, π₀ D w⟫_ℂ, -a, fun t => ?_⟩
  dsimp only
  rw [hf]
  simp only [rot, add_apply, one_apply_eq_self,
    smul_apply, inner_add_right, inner_smul_right_eq_smul,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, a]
  ring

end Paper5
end

/-! The flag register, legal inputs and countably branching algorithms of Definition 1.
Paths are written with the newest edge first. We pad absent children by zero. -/
noncomputable section
open Real InnerProductSpace
open scoped InnerProductSpace ENNReal
namespace Paper5

abbrev Reg (d : ℕ) := EuclideanSpace ℂ (Bool × Fin d)

variable {d : ℕ} [NeZero d]

def start (d : ℕ) [NeZero d] : Reg d := EuclideanSpace.single (false, 0) 1
def target (j : Fin d) : Reg d := EuclideanSpace.single (true, j) 1

@[simp] lemma start_norm : ‖start d‖ = 1 := by simp [start, PiLp.norm_single]
omit [NeZero d] in
@[simp] lemma target_norm (j : Fin d) : ‖target j‖ = 1 := by simp [target, PiLp.norm_single]

@[simp] lemma start_target (j : Fin d) : ⟪start d, target j⟫_ℂ = 0 := by
  simp [start, target, EuclideanSpace.inner_single_left]

omit [NeZero d] in
lemma targets_orth {i j : Fin d} (h : i ≠ j) : ⟪target i, target j⟫_ℂ = 0 := by
  simp [target, EuclideanSpace.inner_single_left, h]

def amplitude (t : ℝ) := sin t ^ 2
def angle (a : ℝ) := arcsin (√a)

/-- The angle is fixed externally. Only A or star A is accessible to a call. -/
structure Box (d : ℕ) [NeZero d] (t : ℝ) where
  A : Op (Reg d)
  unit : A ∈ unitary (Op (Reg d))
  bad : Reg d
  good : Reg d
  bad_unit : ‖bad‖ = 1
  good_unit : ‖good‖ = 1
  bad_flag : ∀ j, bad (true, j) = 0
  good_flag : ∀ j, good (false, j) = 0
  prepare : A (start d) = cos t • bad + sin t • good

def hidden (j : Fin d) (t : ℝ) : Box d t where
  A := rot (plane (start d) (target j)) t
  unit := (plane_generator start_norm (target_norm j) (start_target j)).unitary_rot t
  bad := start d
  good := target j
  bad_unit := start_norm
  good_unit := target_norm j
  bad_flag := by simp [start]
  good_flag := by simp [target]
  prepare := rot_plane_s start_norm (target_norm j) (start_target j) t

end Paper5
end

end OneCallDependency

/-! Interface from the complex query and halt model to the countable
tree proof. Group controls by their exponent. A unital star representation
embeds the controlled register algebra in the larger workspace. -/
noncomputable section
open Set Filter Real InnerProductSpace
open scoped InnerProductSpace ENNReal
namespace Paper5.Physical
open Paper5.Tree
attribute [local instance] InnerProductSpace.complexToReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

variable {H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

/-- A countable Kraus family in the paper's norm-squared convention. -/
def operation (M : ℕ → Op H)
    (h : ∀ x, HasSum (fun i => ‖M i x‖^2) (‖x‖^2)) : Node H :=
  .op (bundle (fun i => (M i).restrictScalars ℝ) (fun x => ‖x‖^2) h (fun _ => le_rfl))
    (fun x => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((masses _).unique (h x)))

inductive Instruction (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  | operation (M : ℕ → Op H) (total : ∀ x, HasSum (fun i => ‖M i x‖^2) (‖x‖^2))
  | query
  | halt

def Instruction.node : Instruction H → Node H
  | .operation M h => Physical.operation M h
  | .query => .query
  | .halt => .halt

lemma gate_unit (ρ : (Dir → Op R) →⋆ₐ[ℂ] Op H) {A : Op R} (ha : A ∈ unitary (Op R)) :
    ρ (useBox A) ∈ unitary (Op H) := by
  obtain ⟨h₁,h₂⟩ := Unitary.mem_iff.mp ha
  have h : star (useBox A) * useBox A = 1 ∧ useBox A * star (useBox A) = 1 := by
    constructor <;> funext i <;> cases i <;>
      simp [Pi.star_apply, useBox, h₁, h₂]
  simp only [Unitary.mem_iff, ← map_star, ← map_mul, h.1, h.2, map_one, and_self]

lemma exp_real (J : Op H) (t : ℝ) (z : H) :
    NormedSpace.exp (t • J) z = Interval.rotate (J.restrictScalars ℝ) z t := by
  let _ : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℝ (Op H)
  let _ : NormedAlgebra ℚ (EndR H) := .restrictScalars ℚ ℝ (EndR H)
  let f : Op H →+* EndR H :=
    { toFun := fun T => T.restrictScalars ℝ
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hf : Continuous f := (ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ ℝ).continuous
  exact congrArg (fun T : EndR H => T z) (NormedSpace.map_exp f hf (t • J))

lemma real_skew {J : Op H} (h : Generator J) (x y : H) :
    ⟪x, (J.restrictScalars ℝ) y⟫_ℝ = -⟪J.restrictScalars ℝ x, y⟫_ℝ := by
  have he : ⟪x,J y⟫_ℂ = -⟪J x,y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      h.skew, neg_apply, inner_neg_left]
  simpa only [Complex.neg_re] using! congrArg Complex.re he

def wrong (ρ : Op R →⋆ₐ[ℂ] Op H) (v : R) : EndR H :=
  ((1 : Op H) - ρ (rankOne ℂ v v)).restrictScalars ℝ

lemma wrong_le (ρ : Op R →⋆ₐ[ℂ] Op H) {v : R} (hv : ‖v‖ = 1) (x : H) :
    ‖wrong ρ v x‖ ≤ ‖x‖ := by
  let P := ρ (rankOne ℂ v v)
  have hs : star P * P = P := by
    have hi : rankOne ℂ v v * rankOne ℂ v v = rankOne ℂ v v :=
      isIdempotentElem_rankOne_self hv
    unfold P
    rw [← map_star, ← map_mul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, hi]
  have he : ⟪P x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hs]
  have he' : ⟪x,P x⟫_ℝ = ‖P x‖^2 := (congrArg Complex.re he.symm).trans (self_re _)
  change ‖x - P x‖ ≤ ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, he']
  nlinarith only [sq_nonneg ‖P x‖]

lemma wrong_sep (ρ : Op R →⋆ₐ[ℂ] Op H) {v w : R} (ho : ⟪v,w⟫_ℂ = 0) (x : H)
    (hv : wrong ρ v x = 0) (hw : wrong ρ w x = 0) : x = 0 := by
  have he : rankOne ℂ v v * rankOne ℂ w w = 0 := by
    ext y
    simp [mul_apply_eq_comp, ho]
  have hp : x = ρ (rankOne ℂ v v) x := sub_eq_zero.mp hv
  have hq : x = ρ (rankOne ℂ w w) x := sub_eq_zero.mp hw
  calc
    _ = ρ (rankOne ℂ v v) (ρ (rankOne ℂ w w) x) := hp.trans (congrArg _ hq)
    _ = 0 := by rw [← mul_apply_eq_comp, ← map_mul, he, map_zero,
                    zero_apply]

/-- Only the data at nodes of the corresponding kind are used. Indexing
addresses by (q,d,i) avoids any demand for a uniform bound on free depth.
Unused addresses have zero state. -/
structure Program (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (d : ℕ) where
  init : H
  unit : ‖init‖ = 1
  nodes : ℕ → ℕ → ℕ → Instruction H
  control : ℕ → ℕ → (Dir → Op (Reg d)) →⋆ₐ[ℂ] Op H
  output : ℕ → ℕ → Op (Reg d) →⋆ₐ[ℂ] Op H

namespace Program
variable {d : ℕ} [NeZero d] (P : Program H d)
abbrev Inputs (d : ℕ) [NeZero d] := Σ t : ℝ, Box d t

def model : Tree.Algorithm H (Inputs d) (Fin d) where
  initial := P.init
  unit := P.unit
  node := fun q d i => (P.nodes q d i).node
  gate := fun a q i => (P.control q i (useBox a.2.A)).restrictScalars ℝ
  unitary := fun a q i z => unitary_norm (gate_unit (P.control q i) a.2.unit) z
  wrong := fun j q i => wrong (P.output q i) (target j)
  proj := fun j q i => wrong_le (P.output q i) (target_norm j)
  separate := fun _ _ h q i => wrong_sep (P.output q i) (targets_orth h)

def boxes (j : Fin d) (t : ℝ) : Inputs d := ⟨t, hidden j t⟩

def gen (j : Fin d) (q i : ℕ) : Op H :=
  P.control q i (signed (plane (start d) (target j)))

lemma local_call (j : Fin d) (q i : ℕ) :
    CallSpec (fun t => P.control q i (useBox (hidden j t).A)) (P.gen j q i) :=
  one_call (P.control q i) id (fun _ => plane (start d) (target j))
    (fun _ => plane_generator start_norm (target_norm j) (start_target j))

def hiddenData : P.model.Hidden boxes where
  J := fun j q i => (P.gen j q i).restrictScalars ℝ
  small := fun j q i z => by
    have he := (P.gen j q i).le_of_opNorm_le (P.local_call j q i).norm_le z
    rw [one_mul] at he
    exact he
  skew := fun j q i => real_skew (P.local_call j q i).generator
  action := fun j q i t z => by
    change (P.control q i (useBox (hidden j t).A)) z = _
    rw [(P.local_call j q i).exponential]
    exact exp_real _ _ _
  linear := fun j q i t z => by
    change (P.control q i (useBox (hidden j t).A)) z = _
    simp only [(P.local_call j q i).formula, add_apply, smul_apply, one_apply_eq_self,
      sq, mul_apply_eq_comp]
    rfl

def exactAt (t : ℝ) : Prop := ∀ a : Box d t,
  HasSum (fun q => ‖P.model.halt ⟨t,a⟩ q‖^2) 1 ∧
    ∀ q i, P.output q i (rankOne ℂ a.good a.good) (P.model.halt ⟨t,a⟩ q i) =
      P.model.halt ⟨t,a⟩ q i

lemma exact_hidden {t : ℝ} (he : P.exactAt t) (j : Fin d) :
    P.model.Exact (boxes j t) j := by
  obtain ⟨hh,ho⟩ := he (hidden j t)
  refine ⟨hh,fun q i => ?_⟩
  change P.model.halt ⟨t,hidden j t⟩ q i -
    P.output q i (rankOne ℂ (target j) (target j)) (P.model.halt ⟨t,hidden j t⟩ q i) = 0
  exact sub_eq_zero.mpr (ho q i).symm

theorem interval (hd : 2 ≤ d) {b B θ : ℝ} (hb : 0 < b) (hB : b < B)
    (ht : θ ∈ Icc b B) (he : ∀ t ∈ Icc b B, P.exactAt t) :
    (∀ j, ENNReal.ofReal ((π/4+1/2)/θ) ≤ P.model.cost (boxes j θ)) ∧
    ENNReal.ofReal ((π/4+1/2)/θ) ≤ ⨆ a : Box d θ, P.model.cost ⟨θ,a⟩ := by
  have hl (j : Fin d) : ENNReal.ofReal ((π/4+1/2)/θ) ≤ P.model.cost (boxes j θ) := by
    let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    obtain ⟨k,hk⟩ := exists_ne j
    exact P.hiddenData.pointwise_cost hb hB ht hk.symm
      (fun t h => P.exact_hidden (he t h) j) (fun t h => P.exact_hidden (he t h) k)
  exact ⟨hl,(hl 0).trans (le_iSup (fun a : Box d θ => P.model.cost ⟨θ,a⟩) (hidden 0 θ))⟩

theorem interval_qubits {n : ℕ} (hn : 2 ≤ n) (Q : Program H (2^(n-1)))
    {b B θ : ℝ} (hb : 0 < b) (hB : b < B) (_upper : B < π/4)
    (ht : θ ∈ Icc b B) (he : ∀ t ∈ Icc b B, Q.exactAt t) :
    (∀ j, ENNReal.ofReal ((π/4+1/2)/θ) ≤ Q.model.cost (boxes j θ)) ∧
    ENNReal.ofReal ((π/4+1/2)/θ) ≤ ⨆ a : Box (2^(n-1)) θ, Q.model.cost ⟨θ,a⟩ := by
  have hd : 2 ≤ 2^(n-1) := by
    calc
      2 = (2:ℕ)^1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact Q.interval hd hb hB ht he

end Program
end Paper5.Physical
end

noncomputable section
open Real Set WithLp
open scoped InnerProductSpace
namespace Paper5.Physical
set_option maxHeartbeats 1000000
variable {d : ℕ}

def asReal (U : Op (Reg d)) (h : U ∈ unitary (Op (Reg d))) : Reg d ≃ₗᵢ[ℝ] Reg d where
  toFun := U
  invFun := fun x => (star U) x
  left_inv := fun x => by
    change (star U * U) x = x
    rw [(Unitary.mem_iff.mp h).1, one_apply_eq_self]
  right_inv := fun x => by
    change (U * star U) x = x
    rw [(Unitary.mem_iff.mp h).2, one_apply_eq_self]
  map_add' := map_add U
  map_smul' := fun r x => map_smul (U.restrictScalars ℝ) r x
  norm_map' := unitary_norm h

def flagZ (d : ℕ) : Op (Reg d) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => toLp 2 (fun i => if i.1 then -z i else z i)
    map_add' := by
      intro x y
      ext i
      change (if i.1 then -(x i + y i) else x i + y i) =
        (if i.1 then -x i else x i) + (if i.1 then -y i else y i)
      split <;> simp [add_comm]
    map_smul' := by
      intro r x
      ext i
      change (if i.1 then -(r * x i) else r * x i) = r * (if i.1 then -x i else x i)
      split <;> simp }

variable [NeZero d] {t : ℝ}

lemma flag_orthogonal (a : Box d t) : ⟪a.bad,a.good⟫_ℝ = 0 := by
  have he : ⟪a.bad,a.good⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    rintro ⟨b,j⟩ _
    cases b <;> simp [a.bad_flag, a.good_flag]
  have h := norm_add_sq (𝕜 := ℂ) a.bad a.good
  rw [he, map_zero] at h
  linarith only [h,norm_add_sq_real a.bad a.good]

/-- Every legal complex preparation yields the invariant-plane data used
in Appendix II. The inverse used by controlled is precisely the adjoint.
The Z reflection below depends only on the flag, independently of A. -/
def flagModel (a : Box d t) : Circuit.Box (Reg d) where
  A := asReal a.A a.unit
  s := start d
  bad := a.bad
  good := a.good
  θ := t
  flag := (flagZ d).restrictScalars ℝ
  bad_unit := a.bad_unit
  good_unit := a.good_unit
  orth := flag_orthogonal a
  prepare := a.prepare
  flag_bad := by
    ext ⟨b,j⟩
    change (if b then -a.bad (b,j) else a.bad (b,j)) = a.bad (b,j)
    cases b <;> simp [a.bad_flag]
  flag_good := by
    ext ⟨b,j⟩
    change (if b then -a.good (b,j) else a.good (b,j)) = -a.good (b,j)
    cases b <;> simp [a.good_flag]

theorem backup_output (a : Box d t) (r : ℕ) :
    (flagModel a).flagged ((flagModel a).trial r) = sin ((2*(r:ℝ)+1)*t) • a.good :=
  ((flagModel a).trial_success r).1

end Paper5.Physical
end


/-! The primary instrument is chosen before the oracle or angle. These
slot laws identify the probabilities used in the interleaving proof with
the measured vectors on each legal register. -/
noncomputable section
namespace Paper5.Circuit
open Real Set Cost Stationary WithLp
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]

def tickTime (j : ℕ) : ℝ := log (1 + 1/((j:ℝ)+1))

lemma tickTime_nonneg (j : ℕ) : 0 ≤ tickTime j :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

lemma grid_free (B : State ι →L[ℝ] State ι) {θ : ℝ} (ht : 0 < θ)
    (j : ℕ) (x : State ι) :
    drift B (grid θ j) (grid θ j + θ) x = Interval.rotate B x (tickTime j) := by
  rw [← grid_succ]
  have he := drift_grid B ht (Nat.succ_pos j)
  push_cast at he
  change drift B (grid θ j) (grid θ (j+1)) x = NormedSpace.exp (log (1+1/((j:ℝ)+1)) • B) x
  rw [grid, grid, Nat.cast_add, Nat.cast_one, he]

theorem preparation {θ : ℝ} (a : Paper5.Box d θ) (u : Vec ι) (i : ι) :
    let z := prep (toLp 2 (u,0) : State ι) (toLp 2 (0,u)) θ
    (Physical.flagModel a).state (z.fst i) (z.snd i) = u i • a.A (start d) := by
  change (cos θ * u i + sin θ * 0) • a.bad + (cos θ * 0 + sin θ * u i) • a.good = _
  rw [a.prepare]
  module

theorem primary_slot {g : ι → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    {S C : Vec ι →L[ℝ] Vec ι} (hs : ∀ x, ⟪x,S x⟫ = 0) (hc : Diss C) :
    ∃ D : ℕ → Vec ι →L[ℝ] Vec ι, ∀ {d : ℕ} [NeZero d] {θ : ℝ}
      (a : Paper5.Box d θ), 0 < θ → ∀ m T : ℕ, ¬ (m+1 ∣ T+1) →
      ∀ s : Joint (State ι),
      let r := Physical.flagModel a
      let G := block (diag g) (diag g)
      let J := turn (diag g)
      let B := block S C
      let j := primaries m T
      let y := primary G J θ s.v
      let h := handedVector g θ s.v
      let e := block 0 (D j) y
      let s' := advance G J B m θ T s
      (∀ i, r.primaryGate (g i) (r.state (s.v.fst i) (s.v.snd i)) =
        (r.state (y.fst i) (y.snd i), r.state (h.fst i) (h.snd i))) ∧
      s'.v.fst = Interval.rotate S y.fst (tickTime j) ∧
      s'.v.snd = Interval.rotate C y.snd (tickTime j) ∧
      s'.idle = s.idle + ‖h‖^2 ∧ s'.back = s.back ∧
      hit G J B m θ T s = ‖e‖^2 * s.back ∧
      (∀ i, r.state (e.fst i) (e.snd i) = (e.snd i) • a.good) ∧
      calls m T s = 2*‖s.v‖^2*s.back := by
  choose D hD using fun j => free_step hs hc (tickTime_nonneg j)
  refine ⟨D, ?_⟩
  intro d hd θ a ht m T hT s
  let G := block (diag g) (diag g)
  let J := turn (diag g)
  let y := primary G J θ s.v
  let j := primaries m T
  obtain ⟨hx,hz,he,hn⟩ := hD j y
  refine ⟨fun i => mode_action (Physical.flagModel a) hg s.v i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [advance, ite_eq_right hT, grid_free _ ht]
    exact hx
  · simp only [advance, ite_eq_right hT, grid_free _ ht]
    exact hz
  · simp only [advance, ite_eq_right hT, handover_mass hg]
  · simp only [advance, ite_eq_right hT]
  · simp only [hit, ite_eq_right hT, grid_free _ ht]
    have hmass : ‖y‖^2 - ‖Interval.rotate (block S C) y (tickTime j)‖^2 =
        ‖block 0 (D j) y‖^2 := by linarith only [hn]
    exact congrArg (· * s.back) hmass
  · intro i
    change (Physical.flagModel a).state ((block 0 (D j) y).fst i)
      ((block 0 (D j) y).snd i) = _
    rw [he]
    change (0:ℝ) • a.bad + ((block 0 (D j) y).snd i) • a.good = _
    rw [zero_smul,zero_add]
  · rw [calls, ite_eq_right hT]

/-- On the final slot of an attempt the flag probability is averaged
over the original uniform draw. The call count uses the same draw. -/
def measured {θ : ℝ} (a : Paper5.Box d θ) (t : ℕ) :=
  let p := clock t
  let b : ℕ := 2^p.n
  let r := Physical.flagModel a
  if p.j + 1 = width p.n then
    (∑ i ∈ Finset.range b, ‖r.flagged (r.trial i)‖^2) / b
  else 0

lemma failure_measured {θ : ℝ} (a : Paper5.Box d θ) (t : ℕ) :
    failure θ t = 1 - measured a t := by
  simp only [failure, measured, success, Physical.backup_output, norm_smul, a.good_unit,
    mul_one, Real.norm_eq_abs, sq_abs]
  split <;> simp

theorem backup_slot {θ : ℝ} (a : Paper5.Box d θ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G J B : E →L[ℝ] E) (m T : ℕ) (hT : m+1 ∣ T+1) (s : Joint E) :
    let t := backups m T
    let p := clock t
    let b : ℕ := 2^p.n
    advance G J B m θ T s = ⟨s.v, s.idle, s.back*(1-measured a t)⟩ ∧
    hit G J B m θ T s = mass s * measured a t ∧
    calls m T s = (∑ i ∈ Finset.range b, (load i p.j : ℝ)*mass s) / b := by
  refine ⟨?_,?_,?_⟩
  · rw [advance, ite_eq_left hT, failure_measured a]
  · rw [hit, ite_eq_left hT, failure_measured a, sub_sub_cancel]
  · rw [calls, ite_eq_left hT, backupCalls, ← Finset.sum_mul, div_mul_eq_mul_div]

end Paper5.Circuit
end

noncomputable section
namespace Paper5.Circuit
open Set Real Filter Stationary WithLp MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
set_option maxHeartbeats 1200000

/-- Infimum over the discrete schedules, with the supremum taken only
over the paper's legal complex black boxes. No interchange of limits. -/
theorem family_limit (d : ℕ) [NeZero d]
    {g : Fin 13 → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    {S C : Vec (Fin 13) →L[ℝ] Vec (Fin 13)}
    (hs : ∀ x, ⟪x,S x⟫ = 0) (hc : Diss C)
    {u : Vec (Fin 13)} (hn : ‖u‖ = 1) (hsu : S u = 0)
    {w : ℝ → State (Fin 13)}
    (hw : Curve (field ((2:ℝ) • turn (diag g)) (block S C)) 0 w)
    (hw0 : w 0 = toLp 2 (u,0))
    (hW : IntegrableOn (fun x => ‖w x‖^2) (Ioi 0))
    (cert : (∫ x in Ioi 0, ‖w x‖^2) ≤ 1.003059516469448676296105) :
    let z := prep (toLp 2 (u,0) : State (Fin 13)) (toLp 2 (0,u))
    let T := fun (m : ℕ) (θ : ℝ) =>
      totalCalls (block (diag g) (diag g)) (turn (diag g)) (block S C) (z θ) m θ
    (⨅ n : ℕ, limsup (worst (fun x : Physical.Program.Inputs d => x.1) (T (n+1))) (𝓝[>] 0))
      ≤ ENNReal.ofReal 2.006119032938897352592210 := by
  let A := ∫ x in Ioi 0, ‖w x‖^2
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (2*(1+1/((n:ℝ)+1))*A)) atTop
      (𝓝 (ENNReal.ofReal (2*A))) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    apply ENNReal.tendsto_ofReal
    simpa using! (((h.const_add 1).const_mul 2).mul_const A)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Cost.decimal_bound cert))
  apply ge_of_tendsto' ht
  intro n
  refine iInf_le_of_le n ?_
  have h := (thirteen (Reg d) hg hs hc hn hsu hw hw0 hW cert (Nat.succ_pos n)).2.1
  rw [Nat.cast_succ] at h
  refine le_trans ?_ h
  refine limsup_le_limsup ?_
  refine Eventually.of_forall fun a => iSup_le fun x => iSup_le fun hx => ?_
  exact le_iSup₂_of_le (Physical.flagModel x.2) hx le_rfl

end Paper5.Circuit
end


noncomputable section
namespace Paper5.Physical
open Real InnerProductSpace
open scoped InnerProductSpace
variable {d : ℕ} [NeZero d] {t : ℝ}

/-- On all active inputs the overlap with |0⟩ after A† is real.
Consequently the reflection used in the plane computation agrees with
the physical complex reflection, including arbitrary payload phases. -/
theorem reflection (a : Box d t) (x z : ℝ) :
    let r := flagModel a
    let w := r.A.symm (r.state x z)
    r.zeroFlip w = ((1 : Op (Reg d)) - (2:ℝ) • rankOne ℂ (start d) (start d)) w := by
  let r := flagModel a
  have ho : ⟪a.bad,a.good⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    rintro ⟨b,j⟩ _
    cases b <;> simp [a.bad_flag, a.good_flag]
  have he : ⟪start d, r.A.symm (r.state x z)⟫_ℂ = ((cos t*x + sin t*z : ℝ) : ℂ) := by
    change ⟪start d, star a.A (x • a.bad + z • a.good)⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, a.prepare]
    simp only [inner_add_left, inner_add_right, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      ho, inner_eq_zero_symm.mp ho, inner_self_eq_norm_sq_to_K, a.bad_unit,
      a.good_unit, Complex.real_smul]
    push_cast
    ring
  change r.zeroFlip (r.A.symm (r.state x z)) = _
  rw [Circuit.Box.zeroFlip, r.overlap]
  change r.A.symm (r.state x z) - (2*(cos t*x + sin t*z)) • start d =
    ((1 : Op (Reg d)) - (2:ℝ) • rankOne ℂ (start d) (start d)) (r.A.symm (r.state x z))
  rw [sub_apply, one_apply_eq_self, smul_apply, rankOne_apply, he, Complex.coe_smul, smul_smul]

end Paper5.Physical

namespace Paper5.Circuit
open Real Set Cost Stationary
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000

/-- Multiplicities distinguish branches even if their weights agree. -/
def independent (u v : Multiset ℝ) := u.bind (fun x => v.map (fun y => x*y))

lemma independent_sum (u v : Multiset ℝ) : (independent u v).sum = u.sum * v.sum := by
  have he (x : ℝ) : (v.map (fun y => x*y)).sum = x*v.sum := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons y v ih => simp [ih, mul_add]
  unfold independent
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih => rw [Multiset.cons_bind, Multiset.sum_add, he, ih, Multiset.sum_cons, add_mul]

variable {d : ℕ} [NeZero d] {θ : ℝ} {ι : Type*} [Fintype ι]

/-- All failed branches of the current attempt, including the probability
of the draw. Each element is the mass relative to an entering history. -/
def missed (a : Paper5.Box d θ) (b : ℕ) : Multiset ℝ :=
  let r := Physical.flagModel a
  (Finset.range b).val.map fun i => (1-‖r.flagged (r.trial i)‖^2)/b

lemma missed_sum (a : Paper5.Box d θ) {b : ℕ} (hb : 0 < b) :
    (missed a b).sum = 1 - success θ b := by
  let r := Physical.flagModel a
  change (∑ i ∈ Finset.range b, (1-‖r.flagged (r.trial i)‖^2)/b) = _
  rw [← Finset.sum_div]
  exact fresh_trial r hb

/-- Between measurements the pending uniform draw is marginalized. -/
def backupWeights (a : Paper5.Box d θ) : ℕ → Multiset ℝ
  | 0 => {1}
  | t+1 => if (clock t).j+1 = width (clock t).n then
      independent (backupWeights a t) (missed a (2^(clock t).n)) else backupWeights a t

lemma backup_sum (a : Paper5.Box d θ) (t : ℕ) : (backupWeights a t).sum = survival θ t := by
  induction t with
  | zero => simp [backupWeights, survival]
  | succ t ih =>
    rw [backupWeights, survival, failure]
    split
    · rw [independent_sum, ih, missed_sum a (b := 2^(clock t).n) (by positivity)]
    · rw [ih, mul_one]

def active (g : ι → ℝ) (B : State ι →L[ℝ] State ι) (θ : ℝ) (z : State ι) :=
  run (block (diag g) (diag g)) (turn (diag g)) B θ z

/-- Surviving primary branches that handed over on earlier steps. -/
def idleWeights (g : ι → ℝ) (B : State ι →L[ℝ] State ι) (θ : ℝ) (z : State ι) :
    ℕ → Multiset ℝ
  | 0 => 0
  | j+1 => ‖handedVector g θ (active g B θ z j)‖^2 ::ₘ idleWeights g B θ z j

lemma idle_sum {g : ι → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    (B : State ι →L[ℝ] State ι) (z : State ι) (j : ℕ) :
    (idleWeights g B θ z j).sum =
      handed (block (diag g) (diag g)) (turn (diag g)) B θ z j := by
  induction j with
  | zero => simp [idleWeights, handed]
  | succ j ih =>
    rw [idleWeights, Multiset.sum_cons, ih, handover_mass hg, handed]
    exact add_comm _ _

/-- Factor the sum over all surviving pairs of histories at a slot. -/
theorem branch_reach (a : Paper5.Box d θ) {g : ι → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    (B : State ι →L[ℝ] State ι) (z : State ι) (m T : ℕ) :
    let j := primaries m T
    let t := backups m T
    let u := ‖active g B θ z j‖^2 ::ₘ idleWeights g B θ z j
    (independent u (backupWeights a t)).sum =
      mass (live (block (diag g) (diag g)) (turn (diag g)) B z m θ T) := by
  dsimp only
  rw [independent_sum, Multiset.sum_cons, idle_sum hg, backup_sum, mass_reach]
  rfl

/-- For a backup slot include all surviving primary histories and
the uniform choice of r. For a primary slot exclude transferred branches
and count both calls even when control amplitude is zero. -/
def branchCalls (a : Paper5.Box d θ) (g : ι → ℝ)
    (B : State ι →L[ℝ] State ι) (z : State ι) (m T : ℕ) : Multiset ℝ :=
  let j := primaries m T
  let t := backups m T
  let p := clock t
  let b : ℕ := 2^p.n
  let v := ‖active g B θ z j‖^2
  if m+1 ∣ T+1 then
    independent ((Finset.range b).val.map (fun r => (load r p.j : ℝ)/b))
      (independent (v ::ₘ idleWeights g B θ z j) (backupWeights a t))
  else independent {2*v} (backupWeights a t)

theorem branch_cost (a : Paper5.Box d θ) {g : ι → ℝ} (hg : ∀ i, g i ∈ Icc (0:ℝ) 1)
    (B : State ι →L[ℝ] State ι) (z : State ι) (m : ℕ) :
    (1:ℝ) + ∑' T, (branchCalls a g B z m T).sum =
      totalCalls (block (diag g) (diag g)) (turn (diag g)) B z m θ := by
  unfold totalCalls
  congr 1
  apply tsum_congr
  intro T
  simp only [branchCalls, calls]
  split
  · have hr := branch_reach a hg B z m T
    dsimp only at hr
    rw [independent_sum, hr]
    have h (t : ℕ) :
        (((Finset.range (2^(clock t).n)).val.map
        (fun r => (load r (clock t).j : ℝ) / ((2^(clock t).n : ℕ) : ℝ))).sum) =
          backupCalls t := by
      let b : ℕ := 2^(clock t).n
      change (∑ i ∈ Finset.range b, (load i (clock t).j : ℝ) / b) =
        (∑ i ∈ Finset.range b, (load i (clock t).j : ℝ)) / b
      rw [Finset.sum_div]
    rw [h]
  · rw [independent_sum, Multiset.sum_singleton, backup_sum, interleave]
    rfl

end Paper5.Circuit
end

noncomputable section
namespace Paper5.Certificate
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The second dual constraint controls a Gram loss even in an infinite
dimensional Hilbert space. Only the finite span of lost moments is needed. -/
theorem gram_nonpos (o : ι) (Y : ι → ι → ℝ)
    (sign : ∀ v : ι → ℝ, v o = 0 → (∑ i, ∑ j, Y i j * (v i * v j)) ≤ 0)
    (f : ι → E) (hf : f o = 0) :
    (∑ i, ∑ j, Y i j * ⟪f i,f j⟫) ≤ 0 := by
  let V := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let w : ι → V := fun i => ⟨f i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hw : w o = 0 := Subtype.ext hf
  let b := stdOrthonormalBasis ℝ V
  let c := fun (k : Fin (Module.finrank ℝ V)) (i : ι) => ⟪w i,b k⟫
  have hc (k) : c k o = 0 := by simp [c,hw]
  have he (i j : ι) : ⟪f i,f j⟫ = ∑ k, c k i * c k j := by
    change ⟪w i,w j⟫ = _
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun k _ => congrArg (c k i * ·) (real_inner_comm _ _)
  have hs (i : ι) : (∑ j, ∑ k, Y i j * (c k i * c k j)) =
      ∑ k, ∑ j, Y i j * (c k i * c k j) := Finset.sum_comm
  simp_rw [he, Finset.mul_sum, hs]
  rw [Finset.sum_comm]
  exact Finset.sum_nonpos fun k _ => sign (c k) (hc k)

/-- At a free step the disappearing Gram matrix includes both the
halting and the lost components. The null moment of that part vanishes. -/
theorem jump (o : ι) (Y : ι → ι → ℝ)
    (sign : ∀ v : ι → ℝ, v o = 0 → (∑ i, ∑ j, Y i j * (v i * v j)) ≤ 0)
    (f : ι → E) (hf : f o = 0) (K K' : ι → ι → ℝ)
    (loss : ∀ i j, K' i j = K i j - ⟪f i,f j⟫) :
    (∑ i, ∑ j, Y i j * K i j) ≤ ∑ i, ∑ j, Y i j * K' i j := by
  simp only [loss, mul_sub, Finset.sum_sub_distrib]
  linarith only [gram_nonpos o Y sign f hf]

end Paper5.Certificate
end

#print axioms Paper5.Circuit.Box.controlled_plane
#print axioms Paper5.Circuit.Box.outcomes
#print axioms Paper5.Circuit.Box.trial_state
#print axioms Paper5.Circuit.Box.trial_success
#print axioms Paper5.Tree.level_next
#print axioms Paper5.Tree.finite_depth
#print axioms Paper5.Tree.depth_sum
#print axioms Paper5.Tree.cut_nodes
#print axioms Paper5.Tree.Cut.contract
#print axioms Paper5.Tree.Algorithm.branch
#print axioms Paper5.Tree.Algorithm.full_charge
#print axioms Paper5.Tree.Algorithm.no_loss
#print axioms Paper5.Tree.Algorithm.Hidden.call_action
#print axioms Paper5.Tree.Algorithm.Hidden.degree
#print axioms Paper5.Tree.Algorithm.Hidden.query_degree
#print axioms Paper5.Tree.Algorithm.Hidden.null_data
#print axioms Paper5.Tree.Algorithm.Hidden.pointwise_cost
#print axioms Paper5.Tree.Algorithm.Hidden.interval_and_sup
#print axioms Paper5.Certificate.lift_compression
#print axioms Paper5.Certificate.sectors
#print axioms Paper5.Certificate.window
#print axioms Paper5.Certificate.window_uniform
#print axioms Paper5.Circuit.complement
#print axioms Paper5.Circuit.free_step
#print axioms Paper5.Circuit.mode_action
#print axioms Paper5.Circuit.handover_mass
#print axioms Paper5.Circuit.position_unique
#print axioms Paper5.Circuit.attempts
#print axioms Paper5.Circuit.load_sum
#print axioms Paper5.Circuit.fresh_trial
#print axioms Paper5.Circuit.interleave
#print axioms Paper5.Circuit.mass_reach
#print axioms Paper5.Circuit.terminates
#print axioms Paper5.Circuit.supremum_limit
#print axioms Paper5.Circuit.schedule_limit
#print axioms Paper5.Circuit.thirteen
#print axioms Paper5.one_call
#print axioms Paper5.hidden
#print axioms Paper5.Physical.gate_unit
#print axioms Paper5.Physical.exp_real
#print axioms Paper5.Physical.wrong_sep
#print axioms Paper5.Physical.Program.local_call
#print axioms Paper5.Physical.Program.hiddenData
#print axioms Paper5.Physical.Program.interval
#print axioms Paper5.Physical.Program.interval_qubits
#print axioms Paper5.Physical.flagModel
#print axioms Paper5.Physical.backup_output
#print axioms Paper5.Circuit.preparation
#print axioms Paper5.Circuit.primary_slot
#print axioms Paper5.Circuit.failure_measured
#print axioms Paper5.Circuit.backup_slot
#print axioms Paper5.Circuit.family_limit
#print axioms Paper5.Physical.reflection
#print axioms Paper5.Circuit.independent_sum
#print axioms Paper5.Circuit.missed_sum
#print axioms Paper5.Circuit.backup_sum
#print axioms Paper5.Circuit.idle_sum
#print axioms Paper5.Circuit.branch_reach
#print axioms Paper5.Circuit.branch_cost
#print axioms Paper5.Certificate.gram_nonpos
#print axioms Paper5.Certificate.jump
