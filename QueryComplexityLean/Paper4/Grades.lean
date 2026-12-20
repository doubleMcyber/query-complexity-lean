import QueryComplexityLean.Paper4.Limit

noncomputable section
open Matrix

namespace Paper.Grades
open Filter
open scoped Topology

/-! Entrywise estimates in the normalized point basis. Parity keeps
second-order terms out of the odd grade differences. A continuous
remainder at zero gives a uniform bound for all sufficiently large N. -/

def eps (N : ℕ) := 1 / √(N:ℝ)

theorem eps_lim : Tendsto eps atTop (𝓝 0) := by
  unfold eps
  simp only [one_div]
  exact
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop

theorem eps_sq : ∀ᶠ N in atTop, (0 < eps N ∧ (N:ℝ)*eps N^2 = 1) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N h
  have hp : 0 < (N:ℝ) := by positivity
  unfold eps
  rw [div_pow, Real.sq_sqrt hp.le,one_pow]
  exact ⟨by positivity,by field_simp⟩

/-- A parity-graded expansion. No condition on the cubic remainder at
nonzero arguments outside a neighborhood of zero is needed. -/
structure Jet (i j : ℕ) (f : ℕ → ℝ) (a b : ℝ) : Prop where
  zeroth : i%2 ≠ j%2 → a = 0
  first : i%2 = j%2 → b = 0
  rem : ∃ u v : ℝ → ℝ, ContinuousAt u 0 ∧ ContinuousAt v 0 ∧
    (i%2 ≠ j%2 → ∀ t, u t = 0) ∧
    ∀ᶠ n in atTop, f n = a + eps n*b + eps n^2*u (eps n) + eps n^3*v (eps n)

namespace Jet
variable {i j k : ℕ} {f g : ℕ → ℝ} {a b c d : ℝ}

theorem const (i j : ℕ) (a : ℝ) (h : i%2 ≠ j%2 → a = 0) :
    Jet i j (fun _ => a) a 0 :=
  ⟨h,fun _ => rfl,fun _ => 0, fun _ => 0,continuousAt_const,continuousAt_const,
    fun _ _ => rfl,Eventually.of_forall (fun _ => by simp)⟩

theorem refl (i : ℕ) (a : ℝ) : Jet i i (fun _ => a) a 0 :=
  const i i a (fun h => (h rfl).elim)

theorem symm (h : Jet i j f a b) : Jet j i f a b := by
  obtain ⟨u,v,hu,hv,hz,he⟩ := h.rem
  exact ⟨fun e => h.zeroth (Ne.symm e),fun e => h.first e.symm,u,v,hu,hv,
    fun e => hz (Ne.symm e),he⟩

theorem replace (h : Jet i j f a b) (e : ∀ᶠ n in atTop, g n = f n) : Jet i j g a b := by
  obtain ⟨u,v,hu,hv,hz,he⟩ := h.rem
  exact ⟨h.zeroth,h.first,u,v,hu,hv,hz,(e.and he).mono (fun _ x => x.1.trans x.2)⟩

theorem add (h : Jet i j f a b) (l : Jet i j g c d) :
    Jet i j (fun n => f n + g n) (a+c) (b+d) := by
  obtain ⟨u,v,hu,hv,hz,he⟩ := h.rem
  obtain ⟨x,y,hx,hy,hw,hk⟩ := l.rem
  refine ⟨fun e => by rw [h.zeroth e,l.zeroth e,zero_add],
    fun e => by rw [h.first e,l.first e,zero_add],
    fun t => u t + x t,fun t => v t + y t,hu.add hx,hv.add hy,?_,?_⟩
  · intro e t
    change u t + x t = 0
    rw [hz e,hw e,zero_add]
  · filter_upwards [he,hk] with n hn hm
    rw [hn,hm]
    ring

theorem neg (h : Jet i j f a b) : Jet i j (fun n => -f n) (-a) (-b) := by
  obtain ⟨u,v,hu,hv,hz,he⟩ := h.rem
  refine ⟨fun e => by rw [h.zeroth e,neg_zero], fun e => by rw [h.first e,neg_zero],
    fun t => -u t,fun t => -v t,hu.neg,hv.neg,fun e t => by change -u t = 0; rw [hz e,neg_zero],?_⟩
  filter_upwards [he] with n hn
  rw [hn]
  ring

theorem sub (h : Jet i j f a b) (l : Jet i j g c d) :
    Jet i j (fun n => f n - g n) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add l.neg

set_option maxHeartbeats 500000 in
theorem mul (h : Jet i j f a b) (l : Jet j k g c d) :
    Jet i k (fun n => f n * g n) (a*c) (a*d+b*c) := by
  obtain ⟨u,v,hu,hv,hz,he⟩ := h.rem
  obtain ⟨x,y,hx,hy,hw,hk⟩ := l.rem
  refine ⟨?_,?_,fun t => a*x t + u t*c + b*d,
    fun t => a*y t + b*x t + u t*d + v t*c +
      t*(b*y t + u t*x t + v t*d) + t^2*(u t*y t + v t*x t) + t^3*(v t*y t),
    by fun_prop, by fun_prop, ?_, ?_⟩
  · intro e
    by_cases p : i%2 = j%2
    · rw [l.zeroth (by omega),mul_zero]
    · rw [h.zeroth p,zero_mul]
  · intro e
    by_cases p : i%2 = j%2
    · rw [h.first p,l.first (by omega)]; ring
    · rw [h.zeroth p,l.zeroth (by omega)]; ring
  · intro e t
    change a*x t + u t*c + b*d = 0
    by_cases p : i%2 = j%2
    · rw [h.first p,hw (by omega),l.zeroth (by omega)]; ring
    · rw [h.zeroth p,hz p,l.first (by omega)]; ring
  · filter_upwards [he,hk] with n hn hm
    rw [hn,hm]
    ring

theorem smul (h : Jet i j f a b) (r : ℝ) :
    Jet i j (fun n => r*f n) (r*a) (r*b) := by
  simpa only [zero_mul,add_zero] using (refl i r).mul h

theorem sum {Y : Type*} {s : Finset Y} {F : Y → ℕ → ℝ} {A B : Y → ℝ}
    (h : ∀ y ∈ s, Jet i j (F y) (A y) (B y)) :
    Jet i j (fun n => ∑ y ∈ s, F y n) (∑ y ∈ s, A y) (∑ y ∈ s, B y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const i j 0 (fun _ => rfl)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun _ hy => h _ (Finset.mem_insert_of_mem hy))

theorem diag_iff : Jet i i f 1 0 ↔ ∃ u : ℝ → ℝ, ContinuousAt u 0 ∧
    ∀ᶠ n in atTop, f n = 1 + eps n^2*u (eps n) := by
  constructor
  · intro h
    obtain ⟨u,v,hu,hv,_,e⟩ := h.rem
    refine ⟨fun t => u t + t*v t,by fun_prop,?_⟩
    filter_upwards [e] with n hn
    rw [hn]; ring
  · rintro ⟨u,hu,e⟩
    refine ⟨fun h => (h rfl).elim,fun _ => rfl,u,fun _ => 0,hu,continuousAt_const,
      fun h => (h rfl).elim,?_⟩
    simpa using e

theorem inv_sqrt (h : Jet i i f 1 0) : Jet i i (fun n => 1/√(f n)) 1 0 := by
  obtain ⟨u,hu,e⟩ := diag_iff.mp h
  let F := fun t : ℝ => 1+t^2*u t
  have hf : ContinuousAt F 0 := by unfold F; fun_prop
  have hf0 : F 0 = 1 := by simp [F]
  refine diag_iff.mpr ⟨fun t => -u t / (√(F t)*(1+√(F t))), ?_, ?_⟩
  · exact hu.neg.div (hf.sqrt.mul (continuousAt_const.add hf.sqrt)) (by rw [hf0]; norm_num)
  · have pos : ∀ᶠ n in atTop, 0 < F (eps n) :=
      (hf.tendsto.comp eps_lim).eventually (Ioi_mem_nhds (by rw [hf0]; norm_num : 0 < F 0))
    filter_upwards [pos,e] with n hn he
    rw [show f n = F (eps n) from he]
    have h0 := Real.sqrt_pos.2 hn
    have h1 : 0 < 1+√(F (eps n)) := by positivity
    field_simp
    nlinarith [Real.sq_sqrt hn.le, show F (eps n) = 1 + eps n^2*u (eps n) from rfl]

end Jet

abbrev Idx (l : ℕ) := Fin (l+1)

variable {l : ℕ}

def delta (i j : Idx l) : ℝ := if i = j then 1 else 0
def up (A : Idx l → ℝ) (i j : Idx l) := if j.val = i.val+1 then A i else 0
def turn (A : Idx l → ℝ) (i j : Idx l) := up A i j - up A j i

/-- Q is the normalized binomial basis, F the orthonormal basis.
These are precisely the subtraction and normalization steps. -/
def coeff (Q F : ℕ → Mat (Idx l)) (i j : Idx l) (N : ℕ) : ℝ :=
  ∑ u, Q N i u * F N j u

def residual (Q F : ℕ → Mat (Idx l)) (i v : Idx l) (N : ℕ) : ℝ :=
  Q N i v - ∑ j ∈ Finset.Iio i, coeff Q F i j N * F N j v

def normSq (Q F : ℕ → Mat (Idx l)) (i : Idx l) (N : ℕ) :=
  ∑ v, residual Q F i v N * residual Q F i v N

def Schmidt (Q F : ℕ → Mat (Idx l)) : Prop :=
  ∀ i v, ∀ᶠ N in atTop, F N i v = residual Q F i v N * (1/√(normSq Q F i N))

variable {A : Idx l → ℝ} {Q F : ℕ → Mat (Idx l)}

theorem coeff_jet (i j : Idx l) (hj : j < i)
    (q : ∀ v : Idx l, Jet i v (fun N => Q N i v) (delta i v) (up A i v))
    (f : ∀ v : Idx l, Jet j v (fun N => F N j v) (delta j v) (turn A j v)) :
    Jet i j (coeff Q F i j) 0 (up A j i) := by
  have h := Jet.sum (s := Finset.univ) (fun v _ => (q v).mul (f v).symm)
  have eq : up A i j = 0 := by
    have ht : j.val < i.val := hj
    simp [up,show j.val ≠ i.val+1 by omega]
  simpa [coeff,Finset.sum_add_distrib,delta,turn,ite_mul,mul_ite,ne_of_gt hj,
    ne_of_lt hj,eq] using! h

theorem residual_jet (i : Idx l)
    (q : ∀ v : Idx l, Jet i v (fun N => Q N i v) (delta i v) (up A i v))
    (ih : ∀ j < i, ∀ v : Idx l, Jet j v (fun N => F N j v) (delta j v) (turn A j v))
    (v : Idx l) :
    Jet i v (residual Q F i v) (delta i v) (turn A i v) := by
  have corr := Jet.sum (s := Finset.Iio i) (fun j hj =>
    (coeff_jet i j (Finset.mem_Iio.mp hj) q (ih j (Finset.mem_Iio.mp hj))).mul
      (ih j (Finset.mem_Iio.mp hj) v))
  have e : (if v < i then up A v i else 0) = up A v i := by
    split
    · rfl
    · rename_i h
      have ht : i.val ≤ v.val := not_lt.mp h
      simp [up,show i.val ≠ v.val+1 by omega]
  simpa [residual,delta,turn,mul_ite,e] using! (q v).sub corr

theorem schmidt_jet
    (q : ∀ i v : Idx l, Jet i v (fun N => Q N i v) (delta i v) (up A i v))
    (hf : Schmidt Q F) :
    ∀ i v : Idx l, Jet i v (fun N => F N i v) (delta i v) (turn A i v) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have r := residual_jet i (q i) ih
    have norm : Jet i i (normSq Q F i) 1 0 := by
      have h := Jet.sum (s := Finset.univ) fun v _ => (r v).mul (r v).symm
      simpa [normSq,delta,turn,Finset.sum_add_distrib,ite_mul,mul_ite] using! h
    intro v
    have h : Jet i v (fun n => residual Q F i v n * (1/√(normSq Q F i n)))
        (delta i v) (turn A i v) := by
      simpa using (norm.inv_sqrt).mul (r v) |>.replace
        (g := fun n => residual Q F i v n * (1/√(normSq Q F i n)))
        (Eventually.of_forall fun _ => mul_comm _ _)
    exact h.replace (hf i v)


/-- A total construction, using only earlier rows. Division by zero
is immaterial: the norms have constant term 1 at infinity. -/
def rows (Q : ℕ → Mat (Idx l)) (i : Idx l) : ℕ → Idx l → ℝ :=
  let P : ℕ → Mat (Idx l) := fun N => Matrix.of fun j v =>
    if _h : j < i then rows Q j N v else 0
  fun N v => residual Q P i v N * (1/√(normSq Q P i N))
termination_by i.val
decreasing_by exact _h

def schmidt (Q : ℕ → Mat (Idx l)) (N : ℕ) : Mat (Idx l) :=
  Matrix.of fun i v => rows Q i N v

theorem constructed_at (Q : ℕ → Mat (Idx l)) (i v : Idx l) (N : ℕ) :
    schmidt Q N i v = residual Q (schmidt Q) i v N * (1/√(normSq Q (schmidt Q) i N)) := by
  let P : ℕ → Mat (Idx l) := fun n => Matrix.of fun j u =>
    if _h : j < i then rows Q j n u else 0
  have h (j : Idx l) (hj : j < i) (u : Idx l) : P N j u = schmidt Q N j u := by
    simp [P,schmidt,hj]
  have hr (u : Idx l) : residual Q P i u N = residual Q (schmidt Q) i u N := by
    unfold residual
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [coeff,h j (Finset.mem_Iio.mp hj)]
  have hn : normSq Q P i N = normSq Q (schmidt Q) i N := by simp only [normSq,hr]
  change rows Q i N v = _
  rw [rows]
  change residual Q P i v N * (1/√(normSq Q P i N)) = _
  rw [hr,hn]

theorem constructed (Q : ℕ → Mat (Idx l)) : Schmidt Q (schmidt Q) :=
  fun i v => Eventually.of_forall (constructed_at Q i v)

theorem eventually_normalized
    (q : ∀ i v : Idx l, Jet i v (fun N => Q N i v) (delta i v) (up A i v))
    (hf : Schmidt Q F) (i : Idx l) :
    ∀ᶠ N in atTop, 0 < normSq Q F i N := by
  have r := residual_jet i (q i) (fun j _ => schmidt_jet q hf j)
  have norm : Jet i i (normSq Q F i) 1 0 := by
    have h := Jet.sum (s := Finset.univ) fun v _ => (r v).mul (r v).symm
    simpa [normSq,delta,turn,Finset.sum_add_distrib,ite_mul,mul_ite] using! h
  obtain ⟨u,hu,h⟩ := Jet.diag_iff.mp norm
  have lim : Tendsto (normSq Q F i) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => 1+t^2*u t) 0 := by fun_prop
    apply Tendsto.congr' (f₁ := fun n => 1+eps n^2*u (eps n)) (h.mono fun _ e => e.symm)
    simpa [Function.comp_def] using hc.tendsto.comp eps_lim
  exact lim.eventually (Ioi_mem_nhds zero_lt_one)

/-! Here M=N-m, with m=s+2b, n=s-2a and K=k-a-b. -/

def w (n m K u N : ℕ) : ℝ := Ladder.weight n (N-m) K u

def rootStep (n K u : ℕ) := √(((n:ℝ)-u)*(K-u)/(u+1))

def strength (n K u : ℕ) := √(((u:ℝ)+1)*(n-u)*(K-u))

theorem ratio_jet {n m K u : ℕ} (h : u < min n K) :
    Jet u (u+1) (fun N => √(w n m K (u+1) N / w n m K u N)) 0 (rootStep n K u) := by
  let c := (m:ℝ)+K-u-1
  have hdiag : Jet (u+1) (u+1) (fun N => 1-c*eps N^2) 1 0 := by
    refine Jet.diag_iff.mpr ⟨fun _ => -c, continuousAt_const,Eventually.of_forall ?_⟩
    intro N
    ring
  have hel : Jet u (u+1) eps 0 1 :=
    ⟨fun _ => rfl,fun h => by omega,fun _ => 0,fun _ => 0,
      continuousAt_const,continuousAt_const,fun _ _ => rfl,
      Eventually.of_forall fun _ => by simp⟩
  have ha := (hel.mul hdiag.inv_sqrt).smul (rootStep n K u)
  simp only [zero_add,mul_zero,mul_one] at ha
  refine ha.replace ?_
  filter_upwards [eps_sq,eventually_ge_atTop (m+K)] with N he hn
  have h1 : (m:ℝ)+K ≤ N := by exact_mod_cast hn
  have h2 : (u:ℝ) ≤ K := by exact_mod_cast (by omega : u ≤ K)
  have h3 : (u:ℝ) ≤ n := by exact_mod_cast (by omega : u ≤ n)
  have hr : (N:ℝ)-m-K+u+1 > 0 := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have hx : 1-c*eps N^2 = ((N:ℝ)-m-K+u+1)*eps N^2 := by
    dsimp only [c]
    linear_combination -he.2
  have e0 := he.1
  unfold w
  rw [Ladder.weight_ratio (by omega : K ≤ N-m) h, Nat.cast_sub (by omega : m ≤ N),hx,
    show (((n:ℝ)-u)*(K-u)/(((u:ℝ)+1)*(N-m-K+u+1))) =
        ((n:ℝ)-u)*(K-u)/(u+1) / (N-m-K+u+1) by field_simp]
  rw [Real.sqrt_div (by exact div_nonneg (mul_nonneg (sub_nonneg.mpr h3)
    (sub_nonneg.mpr h2)) (by positivity)),Real.sqrt_mul hr.le,Real.sqrt_sq e0.le]
  unfold rootStep
  have : 0 < √((N:ℝ)-m-K+u+1) := Real.sqrt_pos.mpr hr
  field_simp

theorem node_jet {n m K i j : ℕ} (hi : i ≤ j) (hj : j ≤ min n K) :
    Jet i j (fun N => √(w n m K j N / w n m K i N))
      (if i = j then 1 else 0) (if j = i+1 then rootStep n K i else 0) := by
  induction j, hi using Nat.le_induction with
  | base =>
    rw [ite_eq_left rfl,ite_eq_right (by omega : i ≠ i+1)]
    refine (Jet.refl i 1).replace ?_
    filter_upwards [eventually_ge_atTop (m+K)] with N hn
    have h : 0 < w n m K i N := by
      unfold w
      exact_mod_cast Ladder.weight_pos (by omega : K ≤ N-m) hj
    rw [div_self h.ne',Real.sqrt_one]
  | succ j h ih =>
    have prod := (ih (by omega)).mul (ratio_jet (m := m) (by omega : j < min n K))
    have hh : (if i = j then (1:ℝ) else 0)*rootStep n K j =
        (if j+1 = i+1 then rootStep n K i else 0) := by
      by_cases e : i = j
      · subst j; simp
      · rw [ite_eq_right e,zero_mul,ite_eq_right (by omega)]
    rw [ite_eq_right (by omega : i ≠ j+1)]
    simp only [mul_zero,hh,add_zero] at prod
    refine prod.replace ?_
    filter_upwards [eventually_ge_atTop (m+K)] with N hn
    have h0 : 0 < w n m K j N := by
      unfold w
      exact_mod_cast Ladder.weight_pos (by omega : K ≤ N-m) (by omega : j ≤ min n K)
    have h1 : 0 < w n m K i N := by
      unfold w
      exact_mod_cast Ladder.weight_pos (by omega : K ≤ N-m) (by omega : i ≤ min n K)
    rw [← Real.sqrt_mul (div_nonneg h0.le h1.le)]
    congr 1
    field_simp

def binomial (n m K : ℕ) (N : ℕ) : Mat (Idx (min n K)) :=
  Matrix.of fun i j => ((j.val.choose i.val : ℕ) : ℝ) * √(w n m K j N / w n m K i N)

theorem binomial_jet (n m K : ℕ) (i j : Idx (min n K)) :
    Jet i j (fun N => binomial n m K N i j) (delta i j)
      (up (fun t => strength n K t) i j) := by
  by_cases h : i.val ≤ j.val
  · have hq := (node_jet (m := m) h (Nat.le_of_lt_succ j.isLt)).smul (j.val.choose i.val)
    have h0 : (j.val.choose i.val : ℝ)*(if i.val = j.val then 1 else 0) = delta i j := by
      by_cases e : i = j
      · subst j; simp [delta]
      · simp [delta,e,show i.val ≠ j.val from fun h => e (Fin.ext h)]
    have h1 : (j.val.choose i.val : ℝ)*(if j.val = i.val+1 then rootStep n K i else 0) =
        up (fun t => strength n K t) i j := by
      unfold up
      split
      next e =>
        rw [e, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
        unfold strength rootStep
        have hn : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
        have hk : (i.val:ℝ) ≤ K := by exact_mod_cast (show i.val ≤ K by omega)
        rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow,
          Real.sq_sqrt (div_nonneg (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hk))
            (by positivity)),
          Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn))
            (sub_nonneg.mpr hk))]
        field_simp
      next => rw [mul_zero]
    rw [h0,h1] at hq
    exact hq
  · have e : i ≠ j := fun he => h (le_of_eq (congrArg Fin.val he))
    have e' : j.val ≠ i.val+1 := by omega
    simpa [binomial,delta,up,e,e',Nat.choose_eq_zero_of_lt (by omega : j.val < i.val)]
      using Jet.const i.val j.val 0 (fun _ => rfl)


/-- The polynomial flags are computed exactly for finite N, before
taking limits. -/
def flag (M : Mat (Idx l)) (s : Set (Idx l)) :=
  Submodule.span ℝ ((fun i => M i) '' s)

def projRow (Q F : ℕ → Mat (Idx l)) (N : ℕ) (i : Idx l) :=
  ∑ j ∈ Finset.Iio i, coeff Q F i j N • F N j

theorem residual_eq (Q F : ℕ → Mat (Idx l)) (N : ℕ) (i : Idx l) :
    (fun u => residual Q F i u N) = Q N i - projRow Q F N i := by
  funext u
  simp [projRow,residual,Finset.sum_apply]

theorem orthogonal_rows (N : ℕ)
    (hQ : LinearIndependent ℝ (fun i => Q N i))
    (recF : ∀ i v, F N i v = residual Q F i v N * (1/√(normSq Q F i N))) :
    (∀ i, 0 < normSq Q F i N) ∧ F N * (F N)ᵀ = 1 ∧
    (∀ i, flag (F N) (Set.Iic i) = flag (Q N) (Set.Iic i)) := by
  let d := fun i => √(normSq Q F i N)
  have form (i : Idx l) : F N i = (1/d i) • (Q N i - projRow Q F N i) := by
    rw [← residual_eq]
    funext u
    rw [recF,Pi.smul_apply,smul_eq_mul,mul_comm]
  have prev (i : Idx l) : F N i ∈ flag (Q N) (Set.Iic i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [form]
      apply Submodule.smul_mem
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨i,by simp,rfl⟩) ?_
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      have hji := Finset.mem_Iio.mp hj
      exact (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hji.le))) (ih j hji)
  have pm (i : Idx l) : projRow Q F N i ∈ flag (Q N) (Set.Iio i) := by
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    exact (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.mpr (Finset.mem_Iio.mp hj))))
      (prev j)
  have pos (i : Idx l) : 0 < normSq Q F i N := by
    have ne : (fun u => residual Q F i u N) ≠ 0 := by
      rw [residual_eq,sub_ne_zero]
      intro he
      exact hQ.notMem_span_image (s := Set.Iio i) (x := i) (by simp) (he.symm ▸ pm i)
    obtain ⟨u,hu⟩ := Function.ne_iff.mp ne
    change residual Q F i u N ≠ 0 at hu
    exact Finset.sum_pos' (fun v _ => mul_self_nonneg _)
      ⟨u,Finset.mem_univ _,mul_self_pos.mpr hu⟩
  have back (i : Idx l) : Q N i ∈ flag (F N) (Set.Iic i) := by
    have hd : d i ≠ 0 := (Real.sqrt_pos.mpr (pos i)).ne'
    have eq : Q N i = d i • F N i + projRow Q F N i := by
      rw [form, one_div, smul_inv_smul₀ hd,sub_add_cancel]
    rw [eq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,by simp,rfl⟩)) ?_
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j,(Finset.mem_Iio.mp hj).le,rfl⟩
  have orth (i : Idx l) : ∀ j ≤ i, (∑ v, F N i v * F N j v) = delta i j := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro j hj
      rcases hj.eq_or_lt with rfl | hj
      · have e (v : Idx l) : F N j v * F N j v =
            residual Q F j v N * residual Q F j v N * (1/√(normSq Q F j N))^2 := by
          rw [recF]; ring
        simp only [e,← Finset.sum_mul,delta,ite_true]
        change normSq Q F j N * _ = 1
        rw [div_pow,Real.sq_sqrt (pos j).le,one_pow]
        have := pos j
        field_simp
      · have hprev (k : Idx l) (hk : k ∈ Finset.Iio i) :
            (∑ v, F N k v * F N j v) = delta k j := by
          rcases le_total j k with h|h
          · exact ih k (Finset.mem_Iio.mp hk) j h
          · simpa [mul_comm,delta,eq_comm] using ih j hj k h
        have hz : (∑ v, residual Q F i v N * F N j v) = 0 := by
          simp only [residual,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Iio i)]
          simp only [mul_assoc,← Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun k hk => congrArg (fun z => coeff Q F i k N * z)
            (hprev k hk))]
          simp [delta,coeff,hj]
        have hform (v : Idx l) : F N i v * F N j v =
            residual Q F i v N * F N j v * (1/√(normSq Q F i N)) := by
          rw [recF i]; ring
        simp only [hform,← Finset.sum_mul,hz,zero_mul,delta,ite_eq_right hj.ne']
  refine ⟨pos,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [transpose_apply,Matrix.one_apply]
    rcases le_total j i with h|h
    · exact orth i j h
    · simpa [delta,eq_comm,mul_comm] using orth j i h
  · intro i
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hj))) (prev j)
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hj))) (back j)

theorem finite_basis {n m K N : ℕ} (hN : m+K ≤ N) :
    let Q := binomial n m K
    let F := schmidt Q
    (∀ i, 0 < normSq Q F i N) ∧ F N * (F N)ᵀ = 1 ∧
    (∀ i, flag (F N) (Set.Iic i) = flag (Q N) (Set.Iic i)) := by
  let Q := binomial n m K
  have tri : (Q N).IsUpperTriangular := by
    intro i j h
    have e : j.val < i.val := h
    simp [Q,binomial,Nat.choose_eq_zero_of_lt e]
  have det : (Q N).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hw : 0 < w n m K i N := by
      unfold w
      exact_mod_cast Ladder.weight_pos (by omega : K ≤ N-m) (Nat.le_of_lt_succ i.isLt)
    simp [Q,binomial,div_self hw.ne']
  exact orthogonal_rows N (Matrix.linearIndependent_rows_of_det_ne_zero det)
    (fun i v => constructed_at Q i v N)


/-- Coordinates in the normalized point basis of the projected incidence
functions in Step 3. The offsets r,s there are c-a and e-b. -/
def incidence (n m K N r s : ℕ) (u : Idx (min n K)) :=
  (u.val.choose r : ℝ) * ((K-u.val).choose s : ℝ) * √(w n m K u N)

def incidenceFlag (n m K N d : ℕ) : Submodule ℝ (Idx (min n K) → ℝ) :=
  Submodule.span ℝ {f | ∃ r s : ℕ, r+s ≤ d ∧ f = incidence n m K N r s}

private theorem choose_rec (u r : ℕ) :
    ((u.choose (r+1)) : ℝ)*(r+1) = u.choose r * ((u:ℝ)-r) := by
  by_cases h : r ≤ u
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq u r
  · rw [Nat.choose_eq_zero_of_lt (by omega : u < r+1),
      Nat.choose_eq_zero_of_lt (by omega : u < r)]
    simp

theorem incidence_rec (n m K N r s : ℕ) :
    incidence n m K N r (s+1) =
      (((s:ℝ)+1)⁻¹) • (((K:ℝ)-r-s) • incidence n m K N r s -
        ((r:ℝ)+1) • incidence n m K N (r+1) s) := by
  funext u
  simp only [incidence,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have hu : u.val ≤ K := (Nat.le_of_lt_succ u.isLt).trans (min_le_right _ _)
  have h := choose_rec (K-u.val) s
  rw [Nat.cast_sub hu] at h
  have hs : (s:ℝ)+1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hs
  rw [mul_inv_cancel_left₀ hs]
  linear_combination ((u.val.choose r : ℝ) * √(w n m K u N))*h +
    (((K-u.val).choose s : ℝ) * √(w n m K u N)) * choose_rec u.val r

theorem incidence_zero {n m K N : ℕ} (hN : m+K ≤ N) (j : Idx (min n K)) :
    incidence n m K N j 0 = √(w n m K j N) • (binomial n m K N j) := by
  have hw : 0 < w n m K j N := by
    unfold w
    exact_mod_cast Ladder.weight_pos (by omega : K ≤ N-m) (Nat.le_of_lt_succ j.isLt)
  funext u
  have hu : 0 ≤ w n m K u N := by unfold w; positivity
  have hp := Real.sqrt_pos.mpr hw
  simp only [incidence,Nat.choose_zero_right,Nat.cast_one,mul_one,binomial,of_apply,
    Pi.smul_apply,smul_eq_mul,Real.sqrt_div hu]
  field_simp

/-- All degree cutoffs, including saturation when d exceeds the ladder. -/
theorem flags {n m K N : ℕ} (hN : m+K ≤ N) (d : ℕ) :
    let t : Idx (min n K) := ⟨min d (min n K), by omega⟩
    incidenceFlag n m K N d = flag (schmidt (binomial n m K) N) (Set.Iic t) := by
  let t : Idx (min n K) := ⟨min d (min n K), by omega⟩
  let V := flag (binomial n m K N) (Set.Iic t)
  change _ = flag _ (Set.Iic t)
  rw [(finite_basis hN).2.2 t]
  have mem (r s : ℕ) (hrs : r+s ≤ d) : incidence n m K N r s ∈ V := by
    induction s generalizing r with
    | zero =>
      by_cases h : r ≤ min n K
      · let j : Idx (min n K) := ⟨r,by omega⟩
        change incidence n m K N j 0 ∈ V
        rw [incidence_zero hN]
        have ht : j ≤ t := show r ≤ min d (min n K) by omega
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,ht,rfl⟩)
      · have eq : incidence n m K N r 0 = 0 := by
          funext u
          have hu : u.val ≤ min n K := Nat.le_of_lt_succ u.isLt
          simp [incidence,Nat.choose_eq_zero_of_lt (by omega : u.val < r)]
        rw [eq]
        exact V.zero_mem
    | succ s ih =>
      rw [incidence_rec]
      exact V.smul_mem _ (V.sub_mem (V.smul_mem _ (ih r (by omega)))
        (V.smul_mem _ (ih (r+1) (by omega))))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,s,h,rfl⟩
    exact mem r s h
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hw : 0 < w n m K j N := by
      unfold w
      exact_mod_cast Ladder.weight_pos (by omega : K ≤ N-m) (Nat.le_of_lt_succ j.isLt)
    have hj' : j.val ≤ min d (min n K) := hj
    have h : incidence n m K N j 0 ∈ incidenceFlag n m K N d :=
      Submodule.subset_span ⟨j.val,0,by omega,rfl⟩
    rw [incidence_zero hN] at h
    simpa only [inv_smul_smul₀ (Real.sqrt_pos.mpr hw).ne'] using!
      (incidenceFlag n m K N d).smul_mem (√(w n m K j N))⁻¹ h

def z (a : ℕ) (i : Idx l) : ℝ := (-1:ℝ)^(a+i.val)

def Z (a l : ℕ) : Mat (Idx l) := Matrix.diagonal (z a)

def parity (a : ℕ) (F : Mat (Idx l)) : Mat (Idx l) := F * Z a l * Fᵀ

def generator (A : Idx l → ℝ) : Mat (Idx l) :=
  Matrix.of fun i j => (-2:ℝ) * turn A i j

theorem zsq (a : ℕ) (i : Idx l) : z a i * z a i = 1 := by
  unfold z
  rw [← mul_pow]
  norm_num

theorem flip (a : ℕ) (i j : Idx l) (h : j.val = i.val+1) : z a j = -z a i := by
  simp [z,h,← add_assoc,pow_succ]

theorem gen_skew (A : Idx l → ℝ) : (generator A)ᵀ = -generator A := by
  ext i j
  simp only [generator,turn,transpose_apply,of_apply,Matrix.neg_apply]
  ring

theorem lower_edge (A : Idx l → ℝ) (i j : Idx l) (h : j.val = i.val+1) :
    generator A j i = 2*A i := by
  simp only [generator,of_apply,turn,up,ite_eq_left h,ite_eq_right (by omega : i.val ≠ j.val+1)]
  ring

theorem gen_far (A : Idx l → ℝ) (i j : Idx l)
    (h : j.val ≠ i.val+1) (k : i.val ≠ j.val+1) : generator A i j = 0 := by
  simp [generator,turn,up,h,k]

theorem parity_symm (a : ℕ) (F : Mat (Idx l)) : (parity a F)ᵀ = parity a F := by
  rw [parity,transpose_mul,transpose_mul,transpose_transpose]
  simp [Z,Matrix.mul_assoc]

theorem signed_jet (a : ℕ)
    (hf : ∀ i v : Idx l, Jet i v (fun N => F N i v) (delta i v) (turn A i v)) (i j : Idx l) :
    Jet i j (fun N => (Z a l * parity a (F N)) i j)
      ((1 : Mat (Idx l)) i j) (generator A i j) := by
  have e (N : ℕ) : (Z a l * parity a (F N)) i j =
      z a i * ∑ v, (z a v * F N i v) * F N j v := by
    unfold parity Z
    rw [diagonal_mul,Matrix.mul_apply]
    simp only [mul_diagonal,transpose_apply]
    simp [mul_comm]
  have h := (Jet.sum (s := Finset.univ) fun v _ =>
    ((hf i v).smul (z a v)).mul (hf j v).symm).smul (z a i)
  have h0 : z a i * (∑ v, z a v * delta i v * delta j v) =
      (1 : Mat (Idx l)) i j := by
    by_cases hij : i = j
    · subst j; simp [delta,mul_ite,zsq]
    · simp [delta,mul_ite,hij]
  have h1 : z a i * (∑ v, (z a v * delta i v * turn A j v +
      z a v * turn A i v * delta j v)) = generator A i j := by
    simp only [Finset.sum_add_distrib,delta,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true, generator, of_apply, turn]
    have rel : turn A j i = -turn A i j := by unfold turn; ring
    have key : z a j * turn A i j = -z a i * turn A i j := by
      by_cases u : j.val = i.val+1
      · rw [flip a i j u]
      by_cases v : i.val = j.val+1
      · rw [flip a j i v, neg_neg]
      simp [turn,up,u,v]
    unfold turn at rel key
    rw [rel,key]
    linear_combination (-2*(up A i j - up A j i)) * zsq a i
  rw [h0,h1] at h
  exact h.replace (Eventually.of_forall e)

open scoped Matrix.Norms.L2Operator

private theorem bound {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (hf : ContinuousAt f 0) :
    ∃ K : ℝ, ∀ᶠ N in atTop, ‖f (eps N)‖ ≤ K := by
  refine ⟨‖f 0‖+1, ?_⟩
  exact ((hf.tendsto.comp eps_lim).norm.eventually
    (Iio_mem_nhds (show ‖f 0‖ < ‖f 0‖+1 by linarith))).mono fun _ h => le_of_lt h

theorem expansion (a : ℕ)
    (hf : ∀ i v : Idx l, Jet i v (fun N => F N i v) (delta i v) (turn A i v)) :
    ∃ K : ℝ, ∀ᶠ N in atTop,
      let S := parity a (F N)
      let R := Z a l * S
      (∀ i, 0 < z a i * S i i) ∧
      (∃ E : Mat (Idx l), R = 1 + eps N • generator A + eps N^2 • E ∧ ‖E‖ ≤ K) ∧
      ‖(1/2 : ℝ) • (R - Rᵀ) - eps N • generator A‖ ≤ K * eps N^3 := by
  choose u v hu hv hz he using fun i j => (signed_jet a hf i j).rem
  let U := fun t => Matrix.of fun i j => u i j t
  let V := fun t => Matrix.of fun i j => v i j t
  have cu : ContinuousAt U 0 := by
    apply continuousAt_pi.mpr
    intro i
    exact continuousAt_pi.mpr (hu i)
  have cv : ContinuousAt V 0 := by
    apply continuousAt_pi.mpr
    intro i
    exact continuousAt_pi.mpr (hv i)
  let E := fun t => U t + t • V t
  let H := fun t => (1/2 : ℝ) • (V t - Z a l * V t * Z a l)
  have ce : ContinuousAt E 0 := cu.add (continuousAt_id.smul cv)
  have ch : ContinuousAt H 0 := by unfold H; fun_prop
  obtain ⟨Ke,hKe⟩ := bound E ce
  obtain ⟨Kh,hKh⟩ := bound H ch
  have diag (i : Idx l) : ∀ᶠ N in atTop, 0 < z a i * parity a (F N) i i := by
    have ht : Jet i i (fun N => (Z a l * parity a (F N)) i i) 1 0 := by
      simpa [generator,turn] using signed_jet a hf i i
    obtain ⟨g,hg,eq⟩ := Jet.diag_iff.mp ht
    have hc : ContinuousAt (fun t : ℝ => 1+t^2*g t) 0 := by fun_prop
    have hlim : Tendsto (fun N => (Z a l * parity a (F N)) i i) atTop (𝓝 1) := by
      apply Tendsto.congr' (f₁ := fun n => 1+eps n^2*g (eps n)) (eq.mono fun _ e => e.symm)
      simpa [Function.comp_def] using hc.tendsto.comp eps_lim
    simpa [Z, diagonal_mul] using hlim.eventually (Ioi_mem_nhds zero_lt_one)
  have huZ (t : ℝ) : Z a l * U t * Z a l = U t := by
    ext i j
    simp only [Z,diagonal_mul,mul_diagonal,U,of_apply]
    by_cases e : i.val%2 = j.val%2
    · have p (r : ℕ) : (-1:ℝ)^r = (-1:ℝ)^(r%2) := by
        conv_lhs => rw [← Nat.mod_add_div r 2,pow_add,pow_mul]
        norm_num
      have eq : z a i = z a j := by
        simp only [z,pow_add]
        rw [p i.val,p j.val,e]
      rw [eq,mul_right_comm,zsq,one_mul]
    · rw [hz i j e,mul_zero,zero_mul]
  have hgZ : Z a l * generator A * Z a l = -generator A := by
    ext i j
    simp only [Z,diagonal_mul,mul_diagonal,Matrix.neg_apply]
    by_cases e : j.val = i.val+1
    · rw [flip a i j e,mul_neg,mul_right_comm,zsq,one_mul]
    by_cases e' : i.val = j.val+1
    · rw [flip a j i e',neg_mul,neg_mul,mul_right_comm,zsq,one_mul]
    rw [gen_far A i j e e',mul_zero,zero_mul,neg_zero]
  have zz : Z a l * Z a l = 1 := by
    ext i j
    by_cases e : i = j
    · subst j; simp [Z,zsq]
    · simp [Z,e]
  refine ⟨max Ke Kh, ?_⟩
  filter_upwards [hKe,hKh,eps_sq,eventually_all.mpr diag,
    eventually_all.mpr (fun i => eventually_all.mpr (he i))] with N bn bh hp pos eq
  let R := Z a l * parity a (F N)
  have hr : R = 1 + eps N • generator A + eps N^2 • U (eps N) + eps N^3 • V (eps N) := by
    ext i j
    simpa only [R,U,V,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,of_apply] using eq i j
  have hrt : Rᵀ = Z a l * R * Z a l := by
    unfold R
    rw [transpose_mul, parity_symm, ← Matrix.mul_assoc, zz,one_mul]
    simp [Z]
  refine ⟨pos, ⟨E (eps N),?_,bn.trans (le_max_left _ _)⟩,?_⟩
  · change R = _
    rw [hr]
    unfold E
    module
  · have skew : (1/2 : ℝ) • (R - Rᵀ) - eps N • generator A = eps N^3 • H (eps N) := by
      rw [hrt,hr]
      simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_one,zz,
        hgZ,huZ,H]
      module
    rw [skew,norm_smul,Real.norm_of_nonneg (pow_nonneg hp.1.le 3),mul_comm]
    exact mul_le_mul_of_nonneg_right (bh.trans (le_max_right _ _)) (pow_nonneg hp.1.le 3)

/-- The entire normalized polynomial block, including arbitrarily long
chains. No asymptotic estimates on Jacobi coefficients are inputs. -/
theorem ladder (n m K a : ℕ) :
    let l := min n K
    let A : Idx l → ℝ := fun t => strength n K t
    let F := schmidt (binomial n m K)
    (generator A)ᵀ = -generator A ∧
    (∀ i j : Idx l, j.val = i.val+1 → generator A j i = 2*strength n K i) ∧
    (∀ i j : Idx l, j.val ≠ i.val+1 → i.val ≠ j.val+1 → generator A i j = 0) ∧
    ∃ B : ℝ, ∀ᶠ N in atTop,
      let S := parity a (F N)
      let R := Z a l * S
      (∀ i, 0 < z a i * S i i) ∧
      (∃ E : Mat (Idx l), R = 1 + eps N • generator A + eps N^2 • E ∧ ‖E‖ ≤ B) ∧
      ‖(1/2 : ℝ) • (R - Rᵀ) - eps N • generator A‖ ≤ B * eps N^3 := by
  exact ⟨gen_skew _,lower_edge _,gen_far _,
    expansion a (schmidt_jet (binomial_jet n m K) (constructed _))⟩


/-- Dimension of one factor, with binomial coefficient at -1 taken to be zero. -/
def mult (n c : ℕ) : ℕ :=
  match c with
  | 0 => 1
  | c+1 => n.choose (c+1) - n.choose c

theorem mult_pos {n c : ℕ} (hc : 2*c ≤ n) : 0 < mult n c := by
  cases c with
  | zero => exact Nat.zero_lt_one
  | succ c =>
    apply Nat.sub_pos_of_lt
    have h : 0 < n.choose c := Nat.choose_pos (by omega)
    have e : n.choose c * (c+1) < n.choose (c+1)*(c+1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) h
    exact lt_of_mul_lt_mul_right e (by omega)

def block (s k a b N : ℕ) :=
  parity a (schmidt (binomial (s-2*a) (s+2*b) (k-a-b)) N)

def chain (s k a b : ℕ) : Mat (Idx (min (s-2*a) (k-a-b))) :=
  generator (fun t => strength (s-2*a) (k-a-b) t)

theorem chain_entry (s k a b : ℕ) (i j : Idx (min (s-2*a) (k-a-b)))
    (h : j.val = i.val+1) :
    chain s k a b j i =
      2 * √(((i.val:ℝ)+1) * ((s:ℝ)-2*a-i.val) * ((k:ℝ)-(a+b+i.val))) := by
  have hi : i.val+1 ≤ min (s-2*a) (k-a-b) := by rw [← h]; exact Nat.le_of_lt_succ j.isLt
  rw [chain,lower_edge _ i j h]
  unfold strength
  rw [Nat.cast_sub (by omega : 2*a ≤ s), Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (by omega : b ≤ k-a), Nat.cast_sub (by omega : a ≤ k)]
  congr 2
  ring

def estimate (s k a b N : ℕ) (B : ℝ) : Prop :=
  let S := block s k a b N
  let R := Z a (min (s-2*a) (k-a-b)) * S
  (∀ i, 0 < z a i * S i i) ∧
    (∃ E, R = 1 + eps N • chain s k a b + eps N^2 • E ∧ ‖E‖ ≤ B) ∧
    ‖(1/2 : ℝ) • (R - Rᵀ) - eps N • chain s k a b‖ ≤ B * eps N^3

theorem estimate_mono {s k a b N : ℕ} {B C : ℝ}
    (h : estimate s k a b N B) (hle : B ≤ C) : estimate s k a b N C := by
  obtain ⟨hz,⟨E,he,hn⟩,hr⟩ := h
  exact ⟨hz,⟨E,he,hn.trans hle⟩,hr.trans (mul_le_mul_of_nonneg_right hle (by unfold eps; positivity))⟩

/-- A common threshold and common operator-norm bounds for all sectors
and admissible (a,b) at fixed k and slot count m. -/
theorem uniform_ladders (k m : ℕ) :
    ∃ N₀ : ℕ, m + 2*k ≤ N₀ ∧ ∃ B : ℝ, ∀ N ≥ N₀, ∀ s ≤ m,
      ∀ a b : ℕ, 2*a ≤ s → a+b ≤ k →
        0 < mult s a * mult (N-s) b ∧ estimate s k a b N B := by
  let I := Fin (m+1) × Fin (m+1) × Fin (k+1)
  have h (i : I) : ∃ B : ℝ, ∀ᶠ N in atTop,
      estimate i.1 k i.2.1 i.2.2 N B :=
    (ladder (i.1.val-2*i.2.1.val) (i.1.val+2*i.2.2.val) (k-i.2.1.val-i.2.2.val)
      i.2.1.val).2.2.2
  choose C hC using h
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_all.mpr hC)
  refine ⟨max n (m+2*k),le_max_right _ _,B,?_⟩
  intro N hN s hs a b ha hb
  let i : I := (⟨s,by omega⟩,⟨a,by omega⟩,⟨b,by omega⟩)
  exact ⟨Nat.mul_pos (mult_pos ha) (mult_pos (by omega)),
    estimate_mono (hn N (by omega) i) (hB (Set.mem_range_self i))⟩

open Finset

theorem sum_mult {n r : ℕ} (h : 2*r ≤ n) :
    ∑ i ∈ range (r+1), mult n i = n.choose r := by
  induction r with
  | zero => simp [mult]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega)]
    have hh := mult_pos (n := n) (c := r+1) h
    simp only [mult] at hh ⊢
    omega

private theorem slice_dim {n j k : ℕ} (h : j ≤ k) :
    (∑ c ∈ range (k+1), if c ≤ j ∧ j+c ≤ n then mult n c else 0) = n.choose j := by
  by_cases hj : j ≤ n
  · have he : (range (k+1)).filter (fun c => c ≤ j ∧ j+c ≤ n) =
        range (min j (n-j)+1) := by
      ext c
      simp only [mem_filter,mem_range]
      omega
    rw [← sum_filter,he,sum_mult (by omega : 2 * min j (n-j) ≤ n)]
    rcases le_total j (n-j) with hx|hx
    · rw [min_eq_left hx]
    · rw [min_eq_right hx,Nat.choose_symm hj]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j)]
    exact sum_eq_zero fun c _ => by split <;> first | rfl | omega

private theorem block_count {s k N a b : ℕ} (hN : s+2*k ≤ N) (x : ℕ) :
    (∑ j ∈ range (k+1), if (a ≤ j ∧ j+a ≤ s) ∧ (b ≤ k-j ∧ k-j+b ≤ N-s)
      then x else 0) =
    if 2*a ≤ s ∧ a+b ≤ k then (min (s-2*a) (k-a-b)+1)*x else 0 := by
  split
  next h =>
    rw [← sum_filter, sum_const,smul_eq_mul]
    congr 1
    let r := min (s-2*a) (k-a-b)
    let S := (range (k+1)).filter fun j => (a ≤ j ∧ j+a ≤ s) ∧ (b ≤ k-j ∧ k-j+b ≤ N-s)
    have e : S = (range (r+1)).image (fun u => a+u) := by
      ext j
      simp only [S,mem_filter,mem_range,mem_image,r]
      constructor
      · intro hj
        exact ⟨j-a,by omega,by omega⟩
      · rintro ⟨u,hu,rfl⟩
        omega
    change S.card = r+1
    rw [e,card_image_of_injective _ (by intro i j hij; exact Nat.add_left_cancel hij),card_range]
  next h =>
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    split <;> first | rfl | omega

/-- The proposed multiplicities account for all k-subsets, including
the ladders of length zero. -/
theorem dimension {s k N : ℕ} (hN : s+2*k ≤ N) :
    (∑ a ∈ range (k+1), ∑ b ∈ range (k+1),
      if 2*a ≤ s ∧ a+b ≤ k then
        (min (s-2*a) (k-a-b)+1)*(mult s a * mult (N-s) b) else 0) = N.choose k := by
  let R := range (k+1)
  let f := fun a b j => if (a ≤ j ∧ j+a ≤ s) ∧ (b ≤ k-j ∧ k-j+b ≤ N-s)
      then mult s a * mult (N-s) b else 0
  have h (j : ℕ) (hj : j ∈ R) :
      (∑ a ∈ R, ∑ b ∈ R, f a b j) = s.choose j * (N-s).choose (k-j) := by
    have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [← slice_dim (n := s) hj',← slice_dim (n := N-s) (by omega : k-j ≤ k)]
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold f
    by_cases ha : a ≤ j ∧ j+a ≤ s <;> by_cases hb : b ≤ k-j ∧ k-j+b ≤ N-s <;> simp [ha,hb]
  have hv := Nat.add_choose_eq s (N-s) k
  rw [Nat.add_sub_of_le (by omega : s ≤ N),Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  calc
    _ = ∑ a ∈ R, ∑ b ∈ R, ∑ j ∈ R, f a b j := by
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        (block_count (a := a) (b := b) hN (mult s a * mult (N-s) b)).symm
    _ = ∑ j ∈ R, ∑ a ∈ R, ∑ b ∈ R, f a b j := by
      simp_rw [show ∀ a, (∑ b ∈ R, ∑ j ∈ R, f a b j) =
        ∑ j ∈ R, ∑ b ∈ R, f a b j from fun a => sum_comm]
      rw [sum_comm]
    _ = _ := (sum_congr rfl h).trans hv.symm


/-- Orthogonal difference of consecutive flags in normalized point
coordinates. Here d is the offset from a+b. -/
def degree (n m K N d : ℕ) (v : Idx (min n K) → ℝ) : Prop :=
  v ∈ incidenceFlag n m K N d ∧
    ∀ e < d, ∀ y ∈ incidenceFlag n m K N e, v ⬝ᵥ y = 0

private theorem orth_line {F : Mat (Idx l)} (hf : F * Fᵀ = 1)
    (i : Idx l) (v : Idx l → ℝ) :
    (v ∈ flag F (Set.Iic i) ∧ ∀ y ∈ flag F (Set.Iio i), v ⬝ᵥ y = 0) ↔
      ∃ c : ℝ, v = c • F i := by
  have inner (a b : Idx l) : F a ⬝ᵥ F b = if a = b then 1 else 0 := by
    have h := congrArg (fun M : Mat (Idx l) => M a b) hf
    simpa [Matrix.mul_apply,Matrix.one_apply,dotProduct] using h
  have lower (y : Idx l → ℝ) (hy : y ∈ flag F (Set.Iio i)) : F i ⬝ᵥ y = 0 := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      have hj' : j < i := hj
      rw [inner,ite_eq_right hj'.ne']
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
    | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
  have split (x : Idx l → ℝ) (hx : x ∈ flag F (Set.Iic i)) :
      ∃ c : ℝ, x - c • F i ∈ flag F (Set.Iio i) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      rcases (show j ≤ i from hj).eq_or_lt with rfl|hj
      · exact ⟨1,by simp⟩
      · exact ⟨0,by rw [zero_smul,sub_zero]; exact Submodule.subset_span ⟨j,hj,rfl⟩⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [add_smul,add_sub_add_comm]; exact Submodule.add_mem _ ha hb⟩
    | smul a x _ hx =>
      obtain ⟨b,hb⟩ := hx
      exact ⟨a*b,by rw [mul_smul,← smul_sub]; exact Submodule.smul_mem _ a hb⟩
  constructor
  · rintro ⟨hv,ho⟩
    obtain ⟨c,hc⟩ := split v hv
    refine ⟨c,sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_)⟩
    rw [sub_dotProduct,ho _ hc,smul_dotProduct,lower _ hc,smul_zero,sub_zero]
  · rintro ⟨c,rfl⟩
    exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,by simp,rfl⟩),
      fun y hy => by rw [smul_dotProduct,lower y hy,smul_zero]⟩

theorem degree_line {n m K N : ℕ} (hN : m+K ≤ N) (i : Idx (min n K))
    (v : Idx (min n K) → ℝ) :
    degree n m K N i.val v ↔ ∃ c : ℝ, v = c • schmidt (binomial n m K) N i := by
  let F := schmidt (binomial n m K) N
  have f (j : Idx (min n K)) : incidenceFlag n m K N j.val = flag F (Set.Iic j) := by
    rw [flags hN]
    have e : (⟨min j.val (min n K), by omega⟩ : Idx (min n K)) = j :=
      Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
    rw [e]
  rw [← orth_line (finite_basis hN).2.1 i v,degree,f i]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      exact h j.val hj _ (by rw [f j]; exact Submodule.subset_span ⟨j,by simp,rfl⟩)
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
    | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
  · intro h e he y hy
    let j : Idx (min n K) := ⟨e,lt_trans he i.isLt⟩
    rw [f j] at hy
    exact h y ((Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.mpr
      (show j < i from he)))) hy)

theorem beyond {n m K N d : ℕ} (hN : m+K ≤ N) (hd : min n K < d)
    (v : Idx (min n K) → ℝ) :
    degree n m K N d v ↔ v = 0 := by
  constructor
  · rintro ⟨h,o⟩
    apply dotProduct_self_eq_zero.mp
    apply o (min n K) hd v
    simpa only [flags hN,min_self,min_eq_right hd.le] using h
  · rintro rfl
    exact ⟨Submodule.zero_mem _,fun _ _ _ _ => zero_dotProduct _⟩

section Lifts
open scoped RealInnerProductSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two single-lattice lift identities needed on a fixed (a,b).
The common vector space V is the multiplicity factor W_ab. -/
def lifts (T : Idx l → V →ₗ[ℝ] H) (w : Idx l → ℝ) : Prop :=
  ∀ i j x y, ⟪T i x,T j y⟫ = if i = j then w i * ⟪x,y⟫ else 0

def embed (T : Idx l → V →ₗ[ℝ] H) : (Idx l → V) →ₗ[ℝ] H where
  toFun x := ∑ i, T i (x i)
  map_add' x y := by simp [map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [map_smul,Finset.smul_sum]

theorem isometry {T : Idx l → V →ₗ[ℝ] H} {w : Idx l → ℝ} (ht : lifts T w)
    (x y : Idx l → V) : ⟪embed T x,embed T y⟫ = ∑ i, w i * ⟪x i,y i⟫ := by
  change ⟪∑ i, T i (x i),∑ j,T j (y j)⟫ = _
  rw [sum_inner]
  unfold lifts at ht
  simp [inner_sum,ht]

theorem onto (T : Idx l → V →ₗ[ℝ] H) :
    LinearMap.range (embed T) = ⨆ i, LinearMap.range (T i) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change (∑ i, T i (x i)) ∈ _
    refine Submodule.sum_mem _ fun i _ => ?_
    exact (le_iSup (fun j => LinearMap.range (T j)) i) (LinearMap.mem_range_self (T i) (x i))
  · refine iSup_le fun i => ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨fun j => if j = i then x else 0,?_⟩
    simp [embed,apply_ite]

theorem sign_action {T : Idx l → V →ₗ[ℝ] H} {S : H →ₗ[ℝ] H} (a : ℕ)
    (hs : ∀ i x, S (T i x) = z a i • T i x) (x : Idx l → V) :
    S (embed T x) = embed T (fun i => z a i • x i) := by
  simp [embed,map_sum,hs,map_smul]

def gradeVector (T : Idx l → V →ₗ[ℝ] H) (w : Idx l → ℝ) (F : Mat (Idx l))
    (i : Idx l) (x : V) : H := embed T fun u => (F i u / √(w u)) • x

theorem parity_matrix {T : Idx l → V →ₗ[ℝ] H} {w : Idx l → ℝ}
    (ht : lifts T w) (hw : ∀ i, 0 < w i)
    {S : H →ₗ[ℝ] H} (a : ℕ) (hs : ∀ i x, S (T i x) = z a i • T i x)
    (F : Mat (Idx l)) (i j : Idx l) (x y : V) :
    ⟪gradeVector T w F i x,S (gradeVector T w F j y)⟫ =
      parity a F i j * ⟪x,y⟫ := by
  unfold gradeVector
  rw [sign_action a hs,isometry ht,parity,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,Z,mul_diagonal,
    transpose_apply]
  have r := Real.sqrt_pos.mpr (hw u)
  field_simp
  rw [Real.sq_sqrt (hw u).le]
  ring

end Lifts

end Paper.Grades

#print axioms Paper.Grades.schmidt_jet
#print axioms Paper.Grades.constructed
#print axioms Paper.Grades.eventually_normalized
#print axioms Paper.Grades.binomial_jet
#print axioms Paper.Grades.finite_basis
#print axioms Paper.Grades.flags
#print axioms Paper.Grades.signed_jet
#print axioms Paper.Grades.expansion
#print axioms Paper.Grades.ladder

#print axioms Paper.Grades.mult_pos
#print axioms Paper.Grades.chain_entry
#print axioms Paper.Grades.uniform_ladders
#print axioms Paper.Grades.dimension

#print axioms Paper.Grades.degree_line
#print axioms Paper.Grades.beyond
#print axioms Paper.Grades.isometry
#print axioms Paper.Grades.onto
#print axioms Paper.Grades.sign_action
#print axioms Paper.Grades.parity_matrix
