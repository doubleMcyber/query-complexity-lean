import QueryComplexityLean.Paper4.Simulation

/-! Passage from the single-slice positive semidefinite controls in (pc-cont)
    to the amplitude equation, including its zero set. -/
noncomputable section
open Matrix Real MeasureTheory Filter Set PC.Finish
open scoped Interval NNReal Topology

namespace PC.Transfer.Sim
set_option maxHeartbeats 1600000
variable {b : ℕ} {T a t : ℝ}

lemma factor_psd {A : PC.Two} (h : A.PosSemidef) :
    let u := √(A 0 0)
    let v := A 0 1 / u
    u^2 = A 0 0 ∧ v^2 ≤ A 1 1 ∧ u*v = A 0 1 := by
  dsimp only
  have hp : 0 ≤ A 0 0 := h.diag_nonneg
  have hsym : A 1 0 = A 0 1 := (isHermitian_iff_isSymm.mp h.isHermitian).apply 0 1
  refine ⟨Real.sq_sqrt hp,?_⟩
  rcases hp.eq_or_lt with e | e
  · have hx : A 0 1 = 0 := hsym.symm.trans (empty_column h 0 e.symm 1)
    simp only [hx,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact ⟨h.diag_nonneg,trivial⟩
  have hn := h.det_nonneg
  rw [Matrix.det_fin_two,hsym] at hn
  refine ⟨?_,mul_div_cancel₀ _ (Real.sqrt_pos.mpr e).ne'⟩
  rw [div_pow,Real.sq_sqrt e.le,div_le_iff₀ e]
  nlinarith

/-- The maximum of √p controls the oscillation of p and cancels in
    the difference of square roots. This argument works at a zero of p. -/
theorem sqrt_ac {p : ℝ → ℝ} {K : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ K)
    (hp : AbsolutelyContinuousOnInterval p 0 T) (hn : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hd : ∀ᵐ t ∂volume, t ∈ Icc 0 T → |deriv p t| ≤ K*√(p t)) :
    AbsolutelyContinuousOnInterval (fun t => √(p t)) 0 T := by
  let x := fun t => √(p t)
  have hc : ContinuousOn x (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact hp.continuousOn.sqrt
  have one (u v : ℝ) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) (he : u ≤ v) :
      |x u - x v| ≤ K*(v-u) := by
    have sub := Icc_subset_Icc hu.1 hv.2
    obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr he) (hc.mono sub)
    have hl (r : ℝ) (hr : r ∈ Icc u v) : x w - x r ≤ K*(v-u) := by
      have hrw : x r ≤ x w := hm hr
      have hrn : 0 ≤ x r := Real.sqrt_nonneg _
      have hwn : 0 ≤ x w := Real.sqrt_nonneg _
      by_cases hz : x w = 0
      · exact (sub_nonpos.mpr (hz.le.trans hrn)).trans (mul_nonneg hk (sub_nonneg.mpr he))
      have hr' := sub hr
      have hq : |p w - p r| ≤ K*x w*|w-r| := by
        have hs : uIcc r w ⊆ Icc u v := uIcc_subset_Icc hr hw
        have hpr : AbsolutelyContinuousOnInterval p r w := hp.mono (by
          rw [uIcc_of_le hT]; exact hs.trans sub)
        rw [← hpr.integral_deriv_eq_sub,← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
        filter_upwards [hd] with z hz' hi
        have hi' := hs (uIoc_subset_uIcc hi)
        rw [Real.norm_eq_abs]
        exact (hz' (sub hi')).trans (mul_le_mul_of_nonneg_left (hm hi') hk)
      have hw' : |w-r| ≤ v-u := abs_le.mpr ⟨by linarith [hw.1,hr.2], by linarith [hw.2,hr.1]⟩
      have h := (le_abs_self _).trans (hq.trans
        (mul_le_mul_of_nonneg_left hw' (mul_nonneg hk hwn)))
      have hsq (z) (h : z ∈ Icc 0 T) : x z ^2 = p z := Real.sq_sqrt (hn z h)
      apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hwn (Ne.symm hz))
      nlinarith only [h,hsq w (sub hw),hsq r hr',mul_nonneg (sub_nonneg.mpr hrw) hrn]
    have l := left_mem_Icc.mpr he
    have r := right_mem_Icc.mpr he
    have hlu : x u ≤ x w := hm l
    have hlv : x v ≤ x w := hm r
    have h₁ : x v - x u ≤ K*(v-u) := (sub_le_sub hlv le_rfl).trans (hl u l)
    have h₂ : x u - x v ≤ K*(v-u) := (sub_le_sub hlu le_rfl).trans (hl v r)
    exact abs_le.mpr ⟨by simpa only [neg_sub] using neg_le_neg h₁,h₂⟩
  suffices LipschitzOnWith (⟨K,hk⟩ : ℝ≥0) x (uIcc 0 T) from
    this.absolutelyContinuousOnInterval
  rw [uIcc_of_le hT]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro u hu v hv
  rw [Real.dist_eq,Real.dist_eq]
  change |x u - x v| ≤ K * |u-v|
  rcases le_total u v with h|h
  · rw [abs_sub_comm u,abs_of_nonneg (sub_nonneg.mpr h)]
    exact one u v hu hv h
  · rw [abs_sub_comm (x u),abs_of_nonneg (sub_nonneg.mpr h)]
    exact one v u hv hu h

/-- State and control functions are extended measurably beyond the time
    interval. Extra levels have no active edges (zero extension suffices). -/
structure MassSchedule (b : ℕ) (T : ℝ) where
  p : ℕ → ℝ → ℝ
  M : ℕ → ℝ → PC.Two
  start : ∀ i, p i 0 = if i = 0 then 1 else 0
  rangeP : ∀ t ∈ Icc 0 T, ∀ i, p i t ∈ Icc (0:ℝ) 1
  reg : ∀ i, AbsolutelyContinuousOnInterval (p i) 0 T
  measP : ∀ i, Measurable (p i)
  measM : ∀ i j k, Measurable (fun t => M i t j k)
  psd : ∀ t ∈ Icc 0 T, ∀ i, (M i t).PosSemidef
  budget : ∀ t ∈ Icc 0 T, ∀ i,
    (if i=0 then 0 else M (i-1) t 1 1) + M i t 0 0 ≤ p i t
  ode : ∀ i, ∀ᵐ t ∂volume, t ∈ Icc 0 T →
    deriv (p i) t = 2*(incoming (speed b) i * M (i-1) t 0 1 - speed b i * M i t 0 1)

namespace MassSchedule
variable (S : MassSchedule b T)
def x (t : ℝ) (i : ℕ) := √(S.p i t)
def out (i : ℕ) (t : ℝ) := √(S.M i t 0 0)
def inp (i : ℕ) (t : ℝ) := if i = 0 then 0 else S.M (i-1) t 0 1 / S.out (i-1) t
def c (i : ℕ) (t : ℝ) := S.inp i t / S.x t i
def s (i : ℕ) (t : ℝ) := S.out i t / S.x t i

lemma square (ht : t ∈ Icc 0 T) (i : ℕ) : S.x t i ^2 = S.p i t :=
  Real.sq_sqrt (S.rangeP t ht i).1

lemma rangeX (ht : t ∈ Icc 0 T) (i : ℕ) : S.x t i ∈ Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _,by nlinarith [S.square ht i,(S.rangeP t ht i).2]⟩

lemma shares (ht : t ∈ Icc 0 T) (i : ℕ) :
    S.c i t ^ 2 + S.s i t ^ 2 ≤ 1 ∧
    S.c i t * S.x t i = S.inp i t ∧ S.s i t * S.x t i = S.out i t := by
  have hin : S.inp i t ^2 ≤ (if i=0 then 0 else S.M (i-1) t 1 1) := by
    unfold inp
    split
    · norm_num
    · exact (factor_psd (S.psd t ht (i-1))).2.1
  have ho : S.out i t ^2 = S.M i t 0 0 := (factor_psd (S.psd t ht i)).1
  have h : S.inp i t ^2 + S.out i t ^2 ≤ S.x t i ^2 := by
    rw [ho,S.square ht i]
    exact (add_le_add_left hin _).trans (S.budget t ht i)
  unfold c s
  by_cases he : S.x t i = 0
  · have hx : S.inp i t = 0 := by nlinarith [sq_nonneg (S.out i t)]
    have hy : S.out i t = 0 := by nlinarith [sq_nonneg (S.inp i t)]
    simp [hx,hy]
  refine ⟨?_,div_mul_cancel₀ _ he,div_mul_cancel₀ _ he⟩
  rw [div_pow,div_pow,← add_div,div_le_one (sq_pos_of_ne_zero he)]
  exact h

lemma flux (ht : t ∈ Icc 0 T) (i : ℕ) :
    S.M i t 0 1 = S.s i t * S.x t i * (S.c (i+1) t * S.x t (i+1)) := by
  rw [(S.shares ht i).2.2,(S.shares ht (i+1)).2.1]
  simp only [inp,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  exact (factor_psd (S.psd t ht i)).2.2.symm


def field (i : ℕ) (t : ℝ) :=
  incoming (speed b) i * (S.s (i-1) t * S.c i t) * S.x t (i-1) -
  speed b i * (S.s i t * S.c (i+1) t) * S.x t (i+1)

lemma rhs (i : ℕ) : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
    deriv (S.p i) t = 2*S.x t i * S.field i t := by
  filter_upwards [S.ode i] with t h ht
  rw [h ht,field]
  cases i with
  | zero =>
    simp only [incoming,ite_true,zero_mul,zero_sub]
    rw [S.flux ht 0]; ring
  | succ i =>
    rw [Nat.add_sub_cancel,S.flux ht i,S.flux ht (i+1)]
    ring

lemma shares_le (ht : t ∈ Icc 0 T) (i : ℕ) : |S.c i t| ≤ 1 ∧ |S.s i t| ≤ 1 := by
  have h := (S.shares ht i).1
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (S.s i t),sq_nonneg (S.c i t)]

lemma field_le (ht : t ∈ Icc 0 T) (i : ℕ) : |S.field i t| ≤ 2*bound b := by
  have hx (j) : |S.x t j| ≤ 1 := by
    rw [abs_of_nonneg (S.rangeX ht j).1]
    exact (S.rangeX ht j).2
  have hc (k l) : |S.s k t*S.c l t| ≤ 1 :=
    abs_scale (S.shares_le ht k).2 (S.shares_le ht l).1
  apply (abs_sub _ _).trans
  exact (add_le_add
    (abs_scale (abs_scale (Schedule.in_le b i) (hc _ _)) (hx _))
    (abs_scale (abs_scale (speed_le b i) (hc _ _)) (hx _))).trans_eq (by ring)

theorem ac (hT : 0 ≤ T) (i : ℕ) :
    AbsolutelyContinuousOnInterval (fun t => S.x t i) 0 T := by
  refine sqrt_ac hT (show 0 ≤ 4*bound b by linarith [bound_ge b]) (S.reg i)
    (fun t ht => (S.rangeP t ht i).1) ?_
  filter_upwards [S.rhs i] with t h ht
  have hn := (S.rangeX ht i).1
  rw [h ht,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)]
  exact (mul_le_mul_of_nonneg_left (S.field_le ht i) (by positivity : 0 ≤ 2*S.x t i)).trans_eq
    (by change _ = 4 * bound b * S.x t i; ring)

/-- At a zero the differentiable nonnegative amplitude has derivative zero.
    Elsewhere differentiate x²=p in an open neighbourhood. -/
theorem deriv_x (hT : 0 ≤ T) (i : ℕ) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv (fun u => S.x u i) t = S.field i t := by
  filter_upwards [S.rhs i,(S.ac hT i).ae_differentiableAt,
    volume.ae_ne (0:ℝ),volume.ae_ne T] with t h hx h₁ h₂ ht
  have hx' := (hx (by rwa [uIcc_of_le hT])).hasDerivAt
  by_cases he : S.x t i = 0
  · have hm : IsLocalMin (fun u => S.x u i) t := by
      exact Eventually.of_forall fun u => he.le.trans (Real.sqrt_nonneg _)
    rw [hm.hasDerivAt_eq_zero hx']
    simp [field,s,c,he]
  have eq : S.p i =ᶠ[𝓝 t] (fun u => S.x u i) * (fun u => S.x u i) := by
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h₁))
        (lt_of_le_of_ne ht.2 h₂)] with u hu
    simpa only [Pi.mul_apply,pow_two] using (S.square (Ioo_subset_Icc_self hu) i).symm
  have e := ((hx'.mul hx').congr_of_eventuallyEq eq).deriv
  rw [h ht] at e
  apply mul_left_cancel₀ (show (2:ℝ)*S.x t i ≠ 0 by positivity)
  linarith

lemma integrable {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ r ∈ Icc 0 T, |f r| ≤ 1)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) : IntervalIntegrable f volume a t := by
  rw [intervalIntegrable_iff,uIoc_of_le hat]
  apply IntegrableOn.of_bound (measure_Ioc_lt_top) hf.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=t))] with r hr
  rw [Real.norm_eq_abs]
  exact h r ⟨ha.trans hr.1.le,hr.2.trans ht⟩


def schedule (hT : 0 ≤ T) : Schedule b T where
  x := S.x
  c := S.c
  s := S.s
  start := by intro i; simp only [x,S.start]; split <;> simp
  rangeX := fun _ h => S.rangeX h
  budget := fun _ h i => (S.shares h i).1
  reg := S.ac hT
  integrable := by
    intro a t ha hat ht i
    have hx (j) : Measurable (fun r => S.x r j) := (S.measP j).sqrt
    have ho (j) : Measurable (S.out j) := (S.measM j 0 0).sqrt
    have hi (j) : Measurable (S.inp j) := by
      unfold inp
      by_cases e : j=0
      · simp only [e,↓reduceIte]; exact measurable_const
      · simp only [e,↓reduceIte]; exact (S.measM _ 0 1).div (ho _)
    have hc (j) : Measurable (S.c j) := (hi j).div (hx j)
    have hs (j) : Measurable (S.s j) := (ho j).div (hx j)
    exact ⟨integrable ((hc i).mul (hc i)) (fun _ h =>
        abs_scale (S.shares_le h i).1 (S.shares_le h i).1) ha hat ht,
      integrable ((hs i).mul (hs i)) (fun _ h =>
        abs_scale (S.shares_le h i).2 (S.shares_le h i).2) ha hat ht,
      integrable ((hs i).mul (hc (i+1))) (fun _ h =>
        abs_scale (S.shares_le h i).2 (S.shares_le h (i+1)).1) ha hat ht⟩
  ode := S.deriv_x hT
end MassSchedule

/-- Part (b), directly from the single-slice mass program. -/
theorem pc_transfer_mass {a L : ℕ} (ha : a < L) (hb : L ≤ b) (hT : 0 ≤ T)
    (S : MassSchedule b T) (hz : ∀ l ≤ a, S.p l T = 0)
    (hm : 1/((b:ℝ)-a) ≤ S.p L T) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, Decides N a b n ∧
      (n:ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ)))) ∧
    limsup (fun N : ℕ => (depth N a b : ℝ)/√(N:ℝ)) atTop ≤ T := by
  apply pc_transfer ha hb hT (S.schedule hT)
  · intro l hl
    change √(S.p l T) = 0
    rw [hz l hl,Real.sqrt_zero]
  · exact hm.trans_eq (S.square ⟨hT,le_rfl⟩ L).symm
end PC.Transfer.Sim
end

noncomputable section
open Real MeasureTheory Filter PC.Finish
open scoped Interval Topology
namespace PC.Transfer.Sim
set_option maxHeartbeats 1300000
variable {b : ℕ} {T : ℝ}

theorem MassSchedule.conserve (S : MassSchedule b T) (hT : 0 ≤ T) :
    ∑ i ∈ Finset.range (b+1), S.p i T = 1 := by
  let f := fun i => deriv (S.p i)
  have h (i) (_ : i ∈ Finset.range (b+1)) : IntervalIntegrable (f i) volume 0 T :=
    (S.reg i).intervalIntegrable_deriv
  have hsum : (∫ t in (0:ℝ)..T, ∑ i ∈ Finset.range (b+1), f i t) = 0 := by
    have hode : ∀ᵐ t ∂volume, ∀ i, t ∈ Set.Icc 0 T →
        deriv (S.p i) t = 2*(incoming (speed b) i * S.M (i-1) t 0 1 -
          speed b i * S.M i t 0 1) := ae_all_iff.mpr S.ode
    calc
      _ = ∫ _t in (0:ℝ)..T, (0:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hode] with t ht hin
        rw [Set.uIoc_of_le hT] at hin
        have ht' : t ∈ Set.Icc 0 T := ⟨hin.1.le,hin.2⟩
        simp only [f,fun i => ht i ht',← Finset.mul_sum,Finset.sum_sub_distrib]
        rw [Finset.sum_range_succ',Finset.sum_range_succ]
        simp [incoming,speed]
      _ = _ := by simp
  rw [intervalIntegral.integral_finsetSum h] at hsum
  have e (i) : (∫ r in (0:ℝ)..T, f i r) = S.p i T - S.p i 0 :=
    (S.reg i).integral_deriv_eq_sub
  simp only [e,Finset.sum_sub_distrib,S.start] at hsum
  simpa using sub_eq_zero.mp hsum

theorem MassSchedule.heavy (S : MassSchedule b T) (hT : 0 ≤ T) {a : ℕ}
    (hab : a < b) (hz : ∀ l ≤ a, S.p l T = 0) :
    ∃ L : ℕ, a < L ∧ L ≤ b ∧ 1/((b:ℝ)-a) ≤ S.p L T := by
  have hm := S.conserve hT
  rw [← Finset.sum_range_add_sum_Ico (fun i => S.p i T) (Nat.succ_le_succ hab.le)] at hm
  have zero : ∑ i ∈ Finset.range (a+1), S.p i T = 0 :=
    Finset.sum_eq_zero fun i hi => hz i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [zero,zero_add] at hm
  have hd : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  by_contra! he
  have h : Finset.Nonempty (Finset.Ico (a+1) (b+1)) :=
    ⟨b,Finset.mem_Ico.mpr ⟨hab,Nat.lt_succ_self _⟩⟩
  have hlt : (∑ i ∈ Finset.Ico (a+1) (b+1), S.p i T) <
      ∑ _i ∈ Finset.Ico (a+1) (b+1), 1/((b:ℝ)-a) := by
    apply Finset.sum_lt_sum_of_nonempty h
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    exact he i h₁ (Nat.le_of_lt_succ h₂)
  rw [hm,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_add_right,
    Nat.cast_sub hab.le,mul_one_div,div_self hd.ne'] at hlt
  exact lt_irrefl _ hlt

/-- All possible transfer durations for measurable single-slice controls. -/
def durations (a b : ℕ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ S : MassSchedule b t, ∀ i ≤ a, S.p i t = 0}

/-- At an attained minimum, the endpoint level, asymptotic finite bound,
    and limiting inequality all follow without extra endpoint hypotheses. -/
theorem pc_transfer_min {a : ℕ} (hab : a < b) (h : IsLeast (durations a b) T) :
    ∃ (S : MassSchedule b T) (L : ℕ), (∀ i ≤ a, S.p i T = 0) ∧ a < L ∧ L ≤ b ∧
      1/((b:ℝ)-a) ≤ S.p L T ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, Decides N a b n ∧
        (n:ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ)))) ∧
      limsup (fun N : ℕ => (depth N a b : ℝ)/√(N:ℝ)) atTop ≤ T := by
  obtain ⟨hT,S,hz⟩ := h.1
  obtain ⟨L,ha,hb,hm⟩ := S.heavy hT hab hz
  exact ⟨S,L,hz,ha,hb,hm,pc_transfer_mass ha hb hT S hz hm⟩
end PC.Transfer.Sim
end

noncomputable section
open Matrix Filter Real
namespace PC
set_option maxHeartbeats 1400000

/-- Apply (a) to an arbitrary invariant Gram given by its state vectors.
    The specified weights absorb the positive slice-size normalization. -/
theorem pc_transfer_measurement {N a b : ℕ} {hab : a ≤ b}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Bridge N a b hab) (u : X N a → E) (v : X N b → E)
    {G : Both N a b} (hi : fixed G) (hp : G.PosSemidef)
    {w : ℝ} (hw : 0 < w)
    (hgram : ∀ x y, G (.inl x) (.inr y) = w * inner ℝ (u x) (v y))
    (hm : ∀ i, (G.toBlocks₂₂ * B.big.p (emb hab i)).trace = 0) :
    ∃ P : E →L[ℝ] E, (∀ x, P (u x) = u x) ∧ (∀ y, P (v y) = 0) ∧
      ∀ z, ‖P z‖^2 + ‖z-P z‖^2 = ‖z‖^2 := by
  obtain ⟨d,rfl⟩ := (B.range_rep G).mp hi
  have h := (pc_transfer_a B d hp (fun i => ((B.gram_traces d).2.1 i).symm.trans (hm i))).2
  apply zero_error_measurement
  intro x y
  have e : (B.rep d) (.inl x) (.inr y) = 0 := congrArg (fun M => M x y) h
  rw [hgram] at e
  exact (mul_eq_zero.mp e).resolve_left hw.ne'

namespace Transfer.Sim
/-- Interface to Proposition pc-program(a). The finite-program rate
    itself is unconditional on any connection to a quantum machine. -/
theorem pc_transfer_query {a b L : ℕ} {T : ℝ} (ha : a < L) (hb : L ≤ b) (hT : 0 ≤ T)
    (S : MassSchedule b T) (hz : ∀ l ≤ a, S.p l T = 0)
    (hm : 1/((b:ℝ)-a) ≤ S.p L T) (Tstar : ℕ → ℕ)
    (program : ∀ N, 2*b+2 ≤ N → IsLeast {m | Decides N a b m} (Tstar N)) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (Tstar N : ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ)))) ∧
    limsup (fun N : ℕ => (Tstar N : ℝ)/√(N:ℝ)) atTop ≤ T := by
  obtain ⟨⟨K,hK,h⟩,hl⟩ := pc_transfer_mass ha hb hT S hz hm
  refine ⟨⟨K,hK,?_⟩,?_⟩
  · filter_upwards [h,eventually_ge_atTop (2*b+2)] with N hn hN
    obtain ⟨m,hdec,hcost⟩ := hn
    exact (Nat.cast_le.mpr ((program N hN).2 hdec)).trans hcost
  · have eq : (fun N : ℕ => (Tstar N : ℝ)/√(N:ℝ)) =ᶠ[atTop]
        (fun N : ℕ => (depth N a b : ℝ)/√(N:ℝ)) := by
      filter_upwards [eventually_ge_atTop (2*b+2)] with N hN
      have he : depth N a b = Tstar N := (program N hN).csInf_eq
      change (Tstar N : ℝ)/√(N:ℝ) = (depth N a b : ℝ)/√(N:ℝ)
      rw [he]
    exact (limsup_congr eq).le.trans hl
end Transfer.Sim
end PC
end

#print axioms PC.Transfer.Sim.factor_psd
#print axioms PC.Transfer.Sim.sqrt_ac
#print axioms PC.Transfer.Sim.MassSchedule.shares
#print axioms PC.Transfer.Sim.MassSchedule.flux
#print axioms PC.Transfer.Sim.MassSchedule.ac
#print axioms PC.Transfer.Sim.MassSchedule.deriv_x
#print axioms PC.Transfer.Sim.MassSchedule.schedule
#print axioms PC.Transfer.Sim.pc_transfer_mass
#print axioms PC.Transfer.Sim.MassSchedule.conserve
#print axioms PC.Transfer.Sim.MassSchedule.heavy
#print axioms PC.Transfer.Sim.pc_transfer_min
#print axioms PC.pc_transfer_measurement
#print axioms PC.Transfer.Sim.pc_transfer_query
