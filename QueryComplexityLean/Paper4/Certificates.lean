import QueryComplexityLean.Paper4.Counting

/-! The halt and early stopping clauses of weak duality, including singular
    removals. We use one matrix on the disjoint union of level labels. -/
noncomputable section
open Matrix MeasureTheory Set
open scoped Interval

namespace PC.Dual
variable {X J I L : Type} [Fintype X] [Fintype J] [Fintype I] [Fintype L]
variable {a b s t : ℝ} {Y F H : ℝ → Sq X}

structure Halts (H : ℝ → Sq X) (a b : ℝ) : Prop where
  diag : ∀ i, MonotoneOn (fun t => H t i i) (Icc a b) ∧ 0 ≤ H a i i
  off : ∀ r ∈ Icc a b, ∀ i j, i ≠ j → H r i j = 0

namespace Model
variable (D : Model X J I L)

omit [Fintype I] in
lemma diag_before (hab : a ≤ b) (hy : AC Y a b) (cert : D.Feasible Y 0 a b)
    (hd : ∀ i, Y b i i ≤ 0) (ht : t ∈ Icc a b) (i : X) : Y t i i ≤ 0 := by
  have hu : uIcc t b ⊆ uIcc a b := by
    rw [uIcc_of_le hab,uIcc_of_le ht.2]
    exact Icc_subset_Icc ht.1 le_rfl
  have h : 0 ≤ ∫ r in t..b, deriv (fun u => Y u i i) r := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict ht.2
    unfold Feasible at cert
    filter_upwards [ae_restrict_of_ae cert,
      ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=t) (b:=b))] with r h hr
    have ha := (h ⟨ht.1.trans hr.1,hr.2⟩).1
    rw [add_zero] at ha
    exact ha.diag_nonneg
  rw [((hy i i).mono hu).integral_deriv_eq_sub] at h
  exact (sub_nonneg.mp h).trans (hd i)

/-- The starting value is taken before the initial removal. -/
lemma before (hab : a ≤ b) (hy : AC Y a b) (hf : AC F a b)
    (flow : D.Flow F H a b) (cert : D.Feasible Y 0 a b)
    (halt : Halts H a b) (hd : ∀ i, Y b i i ≤ 0) :
    ip (Y a) (F a) ≤ ip (Y b) (F b - H b) := by
  have hh : lossOK Y H a b := by
    intro i j
    by_cases e : i = j
    · subst j
      exact ⟨(halt.diag i).1, (halt.diag i).2,
        Or.inr fun _ hr => D.diag_before hab hy cert hd hr i⟩
    · refine ⟨?_, (halt.off a (left_mem_Icc.mpr hab) i j e).ge,
        Or.inl (halt.off b (right_mem_Icc.mpr hab) i j e)⟩
      intro u hu v hv _
      exact le_of_eq ((halt.off u hu i j e).trans (halt.off v hv i j e).symm)
  simpa [cost] using D.integrated hab hy hf hh flow cert

/-- An arbitrary subinterval, after the removals already made at its left end.
    The common offset cancels, without differentiating H. -/
theorem pc_dual_halts (hab : a ≤ b) (hy : AC Y a b) (hf : AC F a b)
    (flow : D.Flow F H a b) (cert : D.Feasible Y 0 a b)
    (halt : Halts H a b) (hd : ∀ i, Y b i i ≤ 0) :
    MonotoneOn (fun t => ip (Y t) (F t-H t)) (Icc a b) ∧
    (∀ t ∈ Icc a b, ip (Y a) (F a) ≤ ip (Y t) (F t-H t)) ∧
    (0 < ip (Y a) (F a) → ∀ t ∈ Icc a b, (F t-H t).PosSemidef →
      ¬ (∀ i j, i ≠ j → (F t-H t) i j = 0)) := by
  have atTime (t) (ht : t ∈ Icc a b) : ∀ i, Y t i i ≤ 0 :=
    D.diag_before hab hy cert hd ht
  have subcert (s t) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      D.Feasible Y 0 s t := by
    unfold Feasible at cert ⊢
    filter_upwards [cert] with r h
    exact fun hr => h (Icc_subset_Icc hs.1 ht.2 hr)
  have lb (t) (ht : t ∈ Icc a b) : ip (Y a) (F a) ≤ ip (Y t) (F t-H t) := by
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hu : uIcc a t ⊆ uIcc a b := by rw [uIcc_of_le ht.1,uIcc_of_le hab]; exact sub
    have h₁ : D.Flow F H a t := by
      unfold Flow at flow ⊢
      filter_upwards [flow] with r h
      exact fun hr => h (sub hr)
    exact D.before ht.1 (fun i j => (hy i j).mono hu) (fun i j => (hf i j).mono hu)
      h₁ (subcert _ _ (left_mem_Icc.mpr hab) ht)
      ⟨fun i => ⟨(halt.diag i).1.mono sub,(halt.diag i).2⟩,fun u h => halt.off u (sub h)⟩
      (atTime t ht)
  refine ⟨?_,lb,?_⟩
  · intro s hs t ht hst
    let P := fun r => F r - H s
    let B := fun r => H r - H s
    have sub := Icc_subset_Icc hs.1 ht.2
    have hu : uIcc s t ⊆ uIcc a b := by rw [uIcc_of_le hst,uIcc_of_le hab]; exact sub
    have hp : AC P s t := by
      intro i j
      have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => H s i j) s t :=
        (LipschitzWith.const (H s i j)).lipschitzOnWith.absolutelyContinuousOnInterval
      exact ((hf i j).mono hu).sub hc
    have hv (r : ℝ) : vel P r = vel F r := by
      ext i j
      simp only [P,vel,Matrix.of_apply,Matrix.sub_apply,deriv_sub_const]
    have he (r) : P r - B r = F r - H r := by unfold P B; abel
    have fl : D.Flow P B s t := by
      unfold Flow at flow ⊢
      filter_upwards [flow] with r h
      intro hr
      rw [he,hv]
      exact h (sub hr)
    have bh : Halts B s t := by
      constructor
      · intro i
        exact ⟨fun u h v g e => sub_le_sub ((halt.diag i).1 (sub h) (sub g) e) le_rfl,
          by simp [B]⟩
      · intro r hr i j e
        simp [B,halt.off r (sub hr) i j e,halt.off s hs i j e]
    have z := D.before hst (fun i j => (hy i j).mono hu) hp fl (subcert s t hs ht) bh (atTime t ht)
    rw [he] at z
    exact z
  · intro hpos t ht hp hz
    have hn : ip (Y t) (F t-H t) ≤ 0 := by
      rw [entries]
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      by_cases e : i = j
      · subst j
        exact mul_nonpos_of_nonpos_of_nonneg (atTime t ht i) hp.diag_nonneg
      · rw [hz i j e,mul_zero]
    exact (not_lt_of_ge hn) (hpos.trans_le (lb t ht))
end Model
end PC.Dual
end


noncomputable section
open Matrix MeasureTheory Set
namespace PC.Dual.Counting
open PC.Dual.Model

abbrev Lab (a b : ℕ) := Fin (a+1) ⊕ Fin (b+1)
abbrev PairLab := Fin 2 × Fin 2
variable {a b : ℕ}

def level : Lab a b → ℕ := Sum.elim Fin.val Fin.val
def large : Lab a b → Bool := Sum.elim (fun _ => false) (fun _ => true)
def slice : Lab a b → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

def place (a b : ℕ) (i : Fin b) (l : Fin (b+1)) : Matrix (Lab a b) PairLab ℝ :=
  Matrix.of fun x u =>
    if slice x = u.1 ∧ level x = l.val ∧ l.val = i.val+u.2.val then 1 else 0

def gen (a b : ℕ) (i : Fin b) : Sq PairLab :=
  Matrix.of fun u v =>
    let k := if u.1 = 0 then a else b
    let w := 2*Real.sqrt ((k:ℝ)-i.val)
    if u.1 = v.1 ∧ i.val < k then
      if u.2 = v.2 then 0 else if u.2 = 1 then w else -w
    else 0

/-- Controls are padded to four labels. Nonexistent columns of every
    placement and both corresponding rows and columns of gen are zero. -/
def model (a b : ℕ) : Model (Lab a b) PairLab (Fin b) (Fin (b+1)) :=
  ⟨place a b, gen a b⟩

def Blocked (G : Sq (Lab a b)) := ∀ x y, level x ≠ level y → G x y = 0
def z (hab : a ≤ b) (G : Sq (Lab a b)) (l : Fin (a+1)) :=
  G (.inl l) (.inr (PC.emb hab l))

lemma diagonal_of_z (hab : a ≤ b) {G : Sq (Lab a b)}
    (hp : G.PosSemidef) (hg : Blocked G) (hz : ∀ l, z hab G l = 0) :
    ∀ i j, i ≠ j → G i j = 0 := by
  have cross (l : Fin (a+1)) (m : Fin (b+1)) : G (.inl l) (.inr m) = 0 := by
    by_cases e : l.val = m.val
    · have h : PC.emb hab l = m := Fin.ext e
      rw [← h]
      exact hz l
    · exact hg _ _ e
  intro i j h
  rcases i with l|l <;> rcases j with m|m
  · exact hg _ _ (fun e => h (congrArg Sum.inl (Fin.ext e)))
  · exact cross l m
  · have e := (isHermitian_iff_isSymm.mp hp.isHermitian).apply (.inl m) (.inr l)
    exact e.trans (cross m l)
  · exact hg _ _ (fun e => h (congrArg Sum.inr (Fin.ext e)))

variable {T : ℝ} {Y F H : ℝ → Sq (Lab a b)}

/-- Both clauses. With halts the initial state in the strict inequality is
    the one before any time-zero halt. Without halts no sign condition is needed
    for monotonicity. -/
theorem pc_dual (hab : a < b) (hT : 0 ≤ T)
    (hy : AC Y 0 T) (hf : AC F 0 T)
    (cert : (model a b).Feasible Y 0 0 T) :
    ((model a b).Flow F 0 0 T → (F T).PosSemidef →
      MonotoneOn (fun t => ip (Y t) (F t)) (Icc 0 T)) ∧
    (∀ H, (model a b).Flow F H 0 T → Halts H 0 T → (∀ i, Y T i i ≤ 0) →
      MonotoneOn (fun t => ip (Y t) (F t-H t)) (Icc 0 T) ∧
      (0 < ip (Y 0) (F 0) → ∀ t ∈ Icc 0 T, (F t-H t).PosSemidef →
        Blocked (F t-H t) → ¬ (∀ l, z hab.le (F t-H t) l = 0))) := by
  refine ⟨fun flow hp => ((model a b).pc_dual hT hy hf flow cert hp).1,?_⟩
  intro B flow halt hd
  obtain ⟨hm,_,he⟩ := (model a b).pc_dual_halts hT hy hf flow cert halt hd
  exact ⟨hm,fun h t ht hp hg hz => he h t ht hp (diagonal_of_z hab.le hp hg hz)⟩

theorem pc_lvdual (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hy : AC Y 0 T) (hf : AC F 0 T) (flow : (model a b).Flow F H 0 T)
    (cert : (model a b).Feasible Y (price large r (1-r)) 0 T)
    (hdiag : ∀ t ∈ Icc 0 T, ∀ i, Y t i i ≤ 0) (halt : Halts H 0 T)
    (ht : (-(Y T)).PosSemidef) (hp : (F T-H T).PosSemidef) :
    let G := fun t => F t - H t
    ip (Y 0) (F 0) ≤ r*expenses large G 0 T false + (1-r)*expenses large G 0 T true ∧
    r*expenses large G 0 T false + (1-r)*expenses large G 0 T true ≤
      max (expenses large G 0 T false) (expenses large G 0 T true) :=
  (model a b).pc_lvdual hT large hr hy hf flow cert hdiag halt.diag halt.off ht hp

end PC.Dual.Counting
end

#print axioms PC.Dual.Model.diag_before
#print axioms PC.Dual.Model.pc_dual_halts
#print axioms PC.Dual.Counting.diagonal_of_z
#print axioms PC.Dual.Counting.pc_dual
#print axioms PC.Dual.Counting.pc_lvdual
