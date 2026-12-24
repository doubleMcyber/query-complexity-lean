import QueryComplexityLean.Paper3.Checks
import QueryComplexityLean.Paper4.Limit

/-!
# The relaxed value J_rel of Find-one under |x| ∈ {1,2}, and J_rel ≥ γ

Paper 4, Section "Find one under the promise |x| ∈ {1,2}" (Corollary `cor:onetwo`) and
Definition `def:Jrel` of Section "Several orbits". Here `G = S_N`, the inputs are the
1-subsets and 2-subsets of `[N]`, `m = 1`, and the irreducibles are `λ₀` (trivial) and
`λ₁` (standard), each in both orbits, and `λ₂ = (N-2,2)`, in the 2-subsets only.

* Gram data `Data`: one symmetric block per level, indexed by the orbits containing it
  (`copies = 2, 2, 1`); orbit masses `mass o = r ∑_λ Γ_λ(o,o)` with `r = 2`.
* The block generator `gen` (Proposition `prop:Emult`): for type `i = 0` the single edges
  between levels 0 and 1 in both orbits, of strengths `2√(k-0)`, i.e. `2` in the orbit of
  1-subsets and `2√2` in the orbit of 2-subsets; for type `i = 1` the single edge between
  levels 1 and 2 of strength `2√(2-1) = 2` in the orbit of 2-subsets (the orbit of
  1-subsets has no level 2). Each level has a parked coordinate. The velocity set is the
  existing `Paper.Velocity.vel gen` (Lemma `lem:velocity`, proved in `Paper.Velocity`).
* The limit halting cone `{Γ : Γ_0 = 0}` (positive semidefinite data with zero trivial
  block), the initial data `init` (all mass on the trivial level, rank one, each orbit
  mass 1), relaxed trajectories `Traj` (`Γ = Y - G_c` on `[0,∞)`, `Y` Lipschitz,
  `Y(0) = Γ₀`, `Y' ∈ V(Γ)` almost everywhere, `G_c(0)` and every increment in the cone,
  `Γ ⪰ 0`), the cost `max_o ∫ μ_o`, and `Jrel` (extended-real infimum over finite-cost
  trajectories).

`jrel_ge_gamma` proves `γ = π/8 + 1/4 ≤ J_rel`: the orbit of 1-subsets of a relaxed
trajectory is a trajectory of the Paper 3 continuum Las Vegas problem (`Paper3.Continuum.Flow`)
with empty middle level, so `Paper3.Continuum.lvclosed` bounds its cost below by `target k`
for every `k ≥ 2`, and `target k → γ`.
-/

noncomputable section
namespace Paper.OneTwo.Relaxed
open Real Filter Set MeasureTheory Matrix Paper.Velocity
open scoped Topology RealInnerProductSpace

/-- Number of orbits containing level `λ₀, λ₁, λ₂`. -/
def copies : Fin 3 → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 1

/-- Active coordinates of each level in one copy of the block list:
level 0 in the type-0 block; level 1 in the type-0 and type-1 blocks; level 2 in the
type-1 block. -/
def coords : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

abbrev Cp (l : Fin 3) := Fin (copies l)
abbrev Co (l : Fin 3) := Fin (coords l)
abbrev S := Slots Cp Co
abbrev Data := Blocks Cp

/-- Slots: (level, coordinate, orbit). Orbit index 0 is the orbit of 1-subsets at levels 0
and 1; at level 2 the only copy (index 0) is the orbit of 2-subsets. -/
def s00 : S := ⟨0, some ⟨0, by decide⟩, ⟨0, by decide⟩⟩
def s01 : S := ⟨0, some ⟨0, by decide⟩, ⟨1, by decide⟩⟩
def s10 : S := ⟨1, some ⟨0, by decide⟩, ⟨0, by decide⟩⟩
def s11 : S := ⟨1, some ⟨0, by decide⟩, ⟨1, by decide⟩⟩
def t11 : S := ⟨1, some ⟨1, by decide⟩, ⟨1, by decide⟩⟩
def t2 : S := ⟨2, some ⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- Orbit indices. -/
def o1 : Cp 0 := ⟨0, by decide⟩
def o1' : Cp 1 := ⟨0, by decide⟩

def ind (a b : S) : ℝ := if a = b then 1 else 0

/-- A single skew edge of strength `w` from slot `i` to slot `j`. -/
def edge (w : ℝ) (i j : S) : Mat S :=
  Matrix.of fun a b => w * (ind a i * ind b j - ind a j * ind b i)

/-- The block generator of Proposition `prop:Emult` for this promise. -/
def gen : Mat S := edge 2 s00 s10 + edge (2*√2) s01 s11 + edge 2 t11 t2

lemma ind_none (l : Fin 3) (a : Cp l) (x : S) (hx : x.2.1.isSome) :
    ind ⟨l, (none, a)⟩ x = 0 := by
  unfold ind
  rw [if_neg]
  intro h
  rw [← h] at hx
  simp at hx

theorem gen_parked : parked gen := by
  intro l a i
  simp only [gen, edge, Matrix.add_apply, of_apply]
  rw [ind_none l a s00 rfl, ind_none l a s10 rfl, ind_none l a s01 rfl, ind_none l a s11 rfl,
    ind_none l a t11 rfl, ind_none l a t2 rfl]
  ring

lemma sum_co0 (f : Option (Co 0) → ℝ) : ∑ t, f t = f none + f (some ⟨0, by decide⟩) := by
  rw [Fintype.sum_option]
  congr 1
  rw [Finset.sum_eq_single ⟨0, by decide⟩]
  · intro b _ hb
    exfalso
    apply hb
    ext
    have := b.isLt
    simp [coords] at this
    omega
  · simp

lemma sum_co1 (f : Option (Co 1) → ℝ) :
    ∑ t, f t = f none + (f (some ⟨0, by decide⟩) + f (some ⟨1, by decide⟩)) := by
  rw [Fintype.sum_option]
  congr 1
  change ∑ c : Fin 2, f (some c) = _
  rw [Fin.sum_univ_two]
  rfl

/-- Positive semidefinite Gram data. -/
def Psd (q : Data) : Prop := ∀ l, (q l).PosSemidef

/-- The limit halting cone `{Γ : Γ₀ = 0}`. -/
def Cone (g : Data) : Prop := Psd g ∧ g 0 = 0

/-- Initial Gram data: rank one on the trivial level, orbit masses 1 and 1. -/
def init : Data := fun l => if l = 0 then Matrix.of fun _ _ => (1:ℝ)/2 else 0

/-- Orbit masses `μ_o = 2 ∑_λ Γ_λ(o,o)`. -/
def mass1 (q : Data) : ℝ := 2 * (q 0 o1 o1 + q 1 o1' o1')
def mass2 (q : Data) : ℝ :=
  2 * (q 0 ⟨1, by decide⟩ ⟨1, by decide⟩ + q 1 ⟨1, by decide⟩ ⟨1, by decide⟩ +
    q 2 ⟨0, by decide⟩ ⟨0, by decide⟩)

/-- Relaxed trajectories of Definition `def:Jrel`. -/
structure Traj (Γ Y Gc : ℝ → Data) : Prop where
  initial : Y 0 = init
  lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ l a b, Paper3.Lip (Ici 0) (fun t => Y t l a b) L
  split : ∀ t, 0 ≤ t → Γ t = Y t - Gc t
  psd : ∀ t, 0 ≤ t → Psd (Γ t)
  start : Cone (Gc 0)
  incr : ∀ a b, 0 ≤ a → a ≤ b → Cone (Gc b - Gc a)
  velocity : ∀ᵐ t : ℝ, 0 ≤ t → ∃ v ∈ vel gen (Γ t),
    ∀ l a b, HasDerivAt (fun s => Y s l a b) (v l a b) t

/-- `J_rel`: the infimum of `max_o ∫ μ_o` over relaxed trajectories of finite cost. -/
def Jrel : EReal :=
  sInf {c : EReal | ∃ Γ Y Gc, Traj Γ Y Gc ∧
    IntegrableOn (fun t => mass1 (Γ t)) (Ici 0) ∧ IntegrableOn (fun t => mass2 (Γ t)) (Ici 0) ∧
    c = ((max (∫ t in Ici 0, mass1 (Γ t)) (∫ t in Ici 0, mass2 (Γ t)) : ℝ) : EReal)}

/-! ## The one-mark orbit of a velocity -/

lemma sum_ind (c : S) (f : S → ℝ) : (∑ k, ind k c * f k) = f c := by
  simp [ind]

lemma edge_diag (w : ℝ) (i j x : S) (M : Mat S) (hM : ∀ a b, M a b = M b a) :
    ((edge w i j)ᵀ * M + M * edge w i j) x x =
      2 * w * (ind x j * M i x - ind x i * M j x) := by
  have h1 : ((edge w i j)ᵀ * M) x x = w * ind x j * M i x - w * ind x i * M j x := by
    rw [Matrix.mul_apply]
    calc (∑ k, (edge w i j)ᵀ x k * M k x)
        = ∑ k, ((w * ind x j) * (ind k i * M k x) - (w * ind x i) * (ind k j * M k x)) :=
          Finset.sum_congr rfl fun k _ => by simp only [transpose_apply, edge, of_apply]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_ind, sum_ind]
  have h2 : (M * edge w i j) x x = w * ind x j * M i x - w * ind x i * M j x := by
    rw [Matrix.mul_apply]
    calc (∑ k, M x k * edge w i j k x)
        = ∑ k, ((w * ind x j) * (ind k i * M k x) - (w * ind x i) * (ind k j * M k x)) :=
          Finset.sum_congr rfl fun k _ => by simp only [edge, of_apply]; rw [hM x k]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_ind, sum_ind]
  rw [Matrix.add_apply, h1, h2]
  ring

lemma gen_diag (x : S) (M : Mat S) (hM : ∀ a b, M a b = M b a) :
    (genᵀ * M + M * gen) x x =
      2 * 2 * (ind x s10 * M s00 x - ind x s00 * M s10 x) +
      2 * (2*√2) * (ind x s11 * M s01 x - ind x s01 * M s11 x) +
      2 * 2 * (ind x t2 * M t11 x - ind x t11 * M t2 x) := by
  have e : genᵀ * M + M * gen =
      ((edge 2 s00 s10)ᵀ * M + M * edge 2 s00 s10) +
      ((edge (2*√2) s01 s11)ᵀ * M + M * edge (2*√2) s01 s11) +
      ((edge 2 t11 t2)ᵀ * M + M * edge 2 t11 t2) := by
    simp only [gen, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [e, Matrix.add_apply, Matrix.add_apply, edge_diag _ _ _ _ _ hM, edge_diag _ _ _ _ _ hM,
    edge_diag _ _ _ _ _ hM]

/-- On the orbit of 1-subsets the velocity is a rotation between levels 0 and 1 with
speed at most `2`: in orbit masses `A = 2Γ₀(1,1)`, `B = 2Γ₁(1,1)`, `A' = -4x`, `B' = 4x`
with `|x| ≤ √(AB)`. -/
theorem orbit_one {q v : Data} (hv : v ∈ vel gen q) :
    ∃ x : ℝ, |x| ≤ √((2 * q 0 o1 o1) * (2 * q 1 o1' o1')) ∧
      2 * v 0 o1 o1 = -4 * x ∧ 2 * v 1 o1' o1' = 4 * x := by
  obtain ⟨M, hm, hq, rfl⟩ := hv
  obtain ⟨y, rfl⟩ := factor hm (capacity Cp Co)
  have hM : ∀ a b, gram ℝ y a b = gram ℝ y b a := fun a b => by
    rw [gram_apply, gram_apply, real_inner_comm]
  set M := gram ℝ y with hMdef
  have hv0 : flow gen M 0 o1 o1 = -4 * M s10 s00 := by
    simp only [flow, readout, of_apply]
    rw [sum_co0]
    simp only [gen_diag _ M hM]
    simp (config := { decide := true }) only [ind, if_true, if_false]
    change _ + (2 * 2 * (0 * _ - 1 * M s10 s00) + _ + _) = _
    ring
  have hv1 : flow gen M 1 o1' o1' = 4 * M s00 s10 := by
    simp only [flow, readout, of_apply]
    rw [sum_co1]
    simp only [gen_diag _ M hM]
    simp (config := { decide := true }) only [ind, if_true, if_false]
    change _ + ((2 * 2 * (1 * M s00 s10 - 0 * _) + _ + _) + _) = _
    ring
  have diag (i : S) : M i i = ‖y i‖ ^ 2 := by
    rw [hMdef, gram_apply, real_inner_self_eq_norm_sq]
  have n0 : ‖y s00‖ ^ 2 ≤ q 0 o1 o1 := by
    rw [← hq]
    simp only [readout, of_apply]
    rw [sum_co0]
    have e : M ⟨0, (some ⟨0, by decide⟩, o1)⟩ ⟨0, (some ⟨0, by decide⟩, o1)⟩ = M s00 s00 := rfl
    rw [e, diag, diag]
    nlinarith [sq_nonneg ‖y ⟨0, (none, o1)⟩‖]
  have n1 : ‖y s10‖ ^ 2 ≤ q 1 o1' o1' := by
    rw [← hq]
    simp only [readout, of_apply]
    rw [sum_co1]
    have e : M ⟨1, (some ⟨0, by decide⟩, o1')⟩ ⟨1, (some ⟨0, by decide⟩, o1')⟩ = M s10 s10 := rfl
    rw [e, diag, diag, diag]
    nlinarith [sq_nonneg ‖y ⟨1, (none, o1')⟩‖, sq_nonneg ‖y ⟨1, (some ⟨1, by decide⟩, o1')⟩‖]
  have cs : |M s10 s00| ≤ ‖y s10‖ * ‖y s00‖ := by
    rw [hMdef, gram_apply]
    exact abs_real_inner_le_norm _ _
  refine ⟨2 * M s10 s00, ?_, ?_, ?_⟩
  · apply Real.abs_le_sqrt
    have h2 : (M s10 s00) ^ 2 ≤ (‖y s10‖ * ‖y s00‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) cs 2
    nlinarith [sq_nonneg ‖y s10‖, sq_nonneg ‖y s00‖]
  · rw [hv0]; ring
  · rw [hv1, hM s00 s10]; ring

/-! ## The one-mark orbit as a Paper 3 continuum trajectory -/

variable {Γ Y Gc : ℝ → Data}

lemma psd_diag {q : Data} (h : Psd q) (l : Fin 3) (a : Cp l) : 0 ≤ q l a a :=
  (h l).diag_nonneg

theorem Traj.gc_zero (h : Traj Γ Y Gc) {t : ℝ} (ht : 0 ≤ t) : Gc t 0 = 0 := by
  have h1 := (h.incr 0 t le_rfl ht).2
  have h2 := h.start.2
  have e : Gc t 0 = (Gc t - Gc 0) 0 + Gc 0 0 := by simp [Pi.sub_apply]
  rw [e, h1, h2, add_zero]

theorem Traj.gc_start (h : Traj Γ Y Gc) : Gc 0 1 o1' o1' = 0 := by
  have hp := psd_diag (h.psd 0 le_rfl) 1 o1'
  rw [h.split 0 le_rfl, h.initial] at hp
  have hg := psd_diag h.start.1 1 o1'
  simp [init] at hp
  linarith

/-- Masses of the one-mark orbit as Paper 3 level masses `(A, 0, B)`. -/
def p3 (Γ : ℝ → Data) (t : ℝ) : Paper3.Mass := ![2 * Γ t 0 o1 o1, 0, 2 * Γ t 1 o1' o1']
def y3 (Y : ℝ → Data) (t : ℝ) : Paper3.Mass := ![2 * Y t 0 o1 o1, 0, 2 * Y t 1 o1' o1']
def g3 (Gc : ℝ → Data) (t : ℝ) : Paper3.Mass := ![0, 0, 2 * Gc t 1 o1' o1']

lemma lip_two {f : ℝ → ℝ} {L : ℝ} (h : Paper3.Lip (Ici 0) f L) :
    Paper3.Lip (Ici 0) (fun t => 2 * f t) (2 * L) := by
  intro x hx y hy
  have := h x hx y hy
  rw [← mul_sub, abs_mul, abs_two]
  nlinarith

theorem Traj.flow (h : Traj Γ Y Gc) (s : ℝ) :
    Paper3.Continuum.Flow s (p3 Γ) (y3 Y) (g3 Gc) where
  initial := by
    funext i
    fin_cases i <;> simp [y3, h.initial, init, o1, o1']
  lip := by
    obtain ⟨L, hL, hl⟩ := h.lip
    refine ⟨2 * L, by positivity, fun i => ?_⟩
    fin_cases i
    · exact lip_two (hl 0 o1 o1)
    · intro x _ y _
      simp [Paper3.Continuum.coord, y3]
      positivity
    · exact lip_two (hl 1 o1' o1')
  start := by
    funext i
    fin_cases i <;> simp [g3, h.gc_start]
  halt := by
    intro a b ha hab
    refine ⟨fun i => ?_, by simp [g3]⟩
    fin_cases i
    · simp [g3]
    · simp [g3]
    · have := psd_diag (h.incr a b ha hab).1 1 o1'
      simp only [Pi.sub_apply, Matrix.sub_apply] at this
      simp [g3]
      linarith
  split := by
    intro t ht i
    fin_cases i <;> simp [y3, p3, g3, h.split t ht, h.gc_zero ht] <;> ring
  positive := by
    intro t ht i
    fin_cases i <;> simp [p3]
    · exact psd_diag (h.psd t ht) 0 o1
    · exact psd_diag (h.psd t ht) 1 o1'
  velocity := by
    filter_upwards [h.velocity] with t ht ht0
    obtain ⟨v, hv, hd⟩ := ht ht0
    obtain ⟨x, hx, e0, e1⟩ := orbit_one hv
    have d0 : deriv (Paper3.Continuum.coord (y3 Y) 0) t = 2 * v 0 o1 o1 :=
      ((hd 0 o1 o1).const_mul 2).deriv
    have d1 : deriv (Paper3.Continuum.coord (y3 Y) 1) t = 0 := by
      have : Paper3.Continuum.coord (y3 Y) 1 = fun _ => 0 := by
        funext u; simp [Paper3.Continuum.coord, y3]
      rw [this, deriv_const]
    have d2 : deriv (Paper3.Continuum.coord (y3 Y) 2) t = 2 * v 1 o1' o1' :=
      ((hd 1 o1' o1').const_mul 2).deriv
    rw [d0, d1, d2]
    refine ⟨x, 0, ?_, by simp, e0, by simp, by rw [e1]; ring⟩
    simpa [p3] using hx

/-! ## The limit of the Paper 3 bound -/

theorem target_limit : Tendsto Paper3.Continuum.target atTop (𝓝 (π/8 + 1/4)) := by
  have hinv : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have t1 : Tendsto (fun k : ℝ => (1 - 2*k⁻¹)/(4*√(1 - k⁻¹))) atTop (𝓝 (1/4)) := by
    have a : Tendsto (fun k : ℝ => 1 - 2*k⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hinv.const_mul 2)
    have b : Tendsto (fun k : ℝ => 4*√(1 - k⁻¹)) atTop (𝓝 4) := by
      simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hinv).sqrt).const_mul 4
    exact a.div b (by norm_num)
  have e1 : ∀ᶠ k : ℝ in atTop, (1 - 2*k⁻¹)/(4*√(1 - k⁻¹)) = (k-2)/(4*√(k*(k-1))) := by
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hk0 : 0 < k := by linarith
    have hs : √(k*(k-1)) = k * √(1 - k⁻¹) := by
      rw [show k*(k-1) = k^2 * (1 - k⁻¹) by field_simp, Real.sqrt_mul (sq_nonneg k),
        Real.sqrt_sq hk0.le]
    rw [hs]
    have : 0 < √(1 - k⁻¹) := Real.sqrt_pos.mpr (by
      rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hk)
    field_simp
  have t2 : Tendsto (fun k : ℝ => 1/(4*√(k-1))) atTop (𝓝 0) := by
    have hk : Tendsto (fun k : ℝ => k - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun k hk => by linarith⟩
    have : Tendsto (fun k : ℝ => 4*√(k-1)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_sqrt_atTop.comp hk)
    exact this.inv_tendsto_atTop.congr fun k => (one_div _).symm
  have t3 : Tendsto (fun k : ℝ => arccos (1/√k)/4) atTop (𝓝 (π/8)) := by
    have h0 : Tendsto (fun k : ℝ => 1/√k) atTop (𝓝 0) := by
      exact tendsto_sqrt_atTop.inv_tendsto_atTop.congr fun k => (one_div _).symm
    have := ((Real.continuous_arccos.tendsto 0).comp h0).div_const 4
    rw [Real.arccos_zero, show π/2/4 = π/8 by ring] at this
    exact this
  have := ((t1.congr' e1).add t2).add t3
  rw [show π/8 + 1/4 = 1/4 + 0 + π/8 by ring]
  exact this

/-- The cost of the one-mark orbit of every finite-cost relaxed trajectory is at least γ. -/
theorem orbit_cost (h : Traj Γ Y Gc) (hi : IntegrableOn (fun t => mass1 (Γ t)) (Ici 0)) :
    π/8 + 1/4 ≤ ∫ t in Ici 0, mass1 (Γ t) := by
  have he : Paper3.Continuum.total (p3 Γ) = fun t => mass1 (Γ t) := by
    funext t
    simp [Paper3.Continuum.total, p3, mass1]
    ring
  have hk : ∀ k : ℝ, 2 ≤ k → Paper3.Continuum.target k ≤ ∫ t in Ici 0, mass1 (Γ t) := by
    intro k hk
    have := Paper3.Continuum.lvclosed hk (h.flow (√(k-1))) (by rw [he]; exact hi)
    rwa [he] at this
  exact le_of_tendsto target_limit (eventually_atTop.mpr ⟨2, hk⟩)

/-- Corollary `cor:onetwo`, "Moreover": `J_rel ≥ γ = π/8 + 1/4`. -/
theorem jrel_ge_gamma : ((π/8 + 1/4 : ℝ) : EReal) ≤ Jrel := by
  apply le_sInf
  rintro c ⟨Γ, Y, Gc, h, h1, _, rfl⟩
  exact EReal.coe_le_coe_iff.mpr ((orbit_cost h h1).trans (le_max_left _ _))

end Paper.OneTwo.Relaxed
