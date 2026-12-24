import QueryComplexityLean.Paper4.OneTwoBridge
import QueryComplexityLean.Paper3.OneStepPhysical

/-!
# Find-one under |x| ∈ {1,2}: an explicit zero-error algorithm

This module builds, for every damping schedule `σ : ℕ → [-1,1]`, a bit-query Las Vegas run
in the model `Paper.OneTwo.Model.SetLasVegas` (the model of `findOneOpt`), and reduces its
expected rcost on an input with `k` marks to a recursion of two real numbers.

Round `t+1`: the address register holds real amplitudes `ψ`, the bit register holds the
unit vector `φ(σ_t) = (cos α, sin α)` with `sin 2α = σ_t`. The single query flips the bit on
marked addresses; projecting the bit onto `φ` multiplies marked amplitudes by `σ_t` (so
`σ_t = -1` is the Grover phase oracle), and the orthogonal projection is the halted branch,
which is supported on marked addresses (amplitude `√(1-σ_t²) ψ_j`), so it answers with
certainty. The liveReg branch then gets the Grover diffusion `x ↦ 2 mean(x) - x` and the bit
is reset to `φ(σ_{t+1})`.

* `amp`: the address amplitudes; `pair`: the two-number recursion (unmarked, marked value).
* `amp_eq_pr`: on an input with marked set `S`, `amp` takes the value `(pair _).2` on `S` and
  `(pair _).1` off `S`.
* `rcost`: `k b² + (N-k) a²`, the squared norm of the liveReg register before each query.
* `findOneOpt_le`: if for `k = 1, 2` the costs have sum at most `c`, then `E*_N ≤ c`.
-/

noncomputable section
namespace Paper.OneTwo.Upper
open Real Filter WithLp PartialSearch PartialSearch.Quantum PC.Model Paper.OneTwo.Model
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ}

/-! ## Bit registers with real amplitudes -/

/-- A bit register with real amplitudes. -/
def mk (f : Fin N → Bool → ℝ) : Bits (Fin N) ℂ :=
  toLp 2 fun i => toLp 2 fun b => (f i b : ℂ)

lemma inner_mk (f g : Fin N → Bool → ℝ) :
    ⟪mk f, mk g⟫_ℂ = ((∑ i, ∑ b, f i b * g i b : ℝ) : ℂ) := by
  simp only [mk, PiLp.inner_apply, PiLp.toLp_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  simp [mul_comm]

lemma norm_mk_sq (f : Fin N → Bool → ℝ) : ‖mk f‖ ^ 2 = ∑ i, ∑ b, f i b ^ 2 := by
  have h := inner_mk f f
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖mk f‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ∑ b, f i b * f i b : ℝ) : ℂ) := by
    rw [← h]
    push_cast
    rfl
  rw [Complex.ofReal_injective h2]
  simp [sq]

/-! ## The dynamics -/

/-- Grover diffusion `x ↦ 2 mean(x) - x`. -/
def diffuse (N : ℕ) (x : Fin N → ℝ) : Fin N → ℝ := fun j => 2 * (∑ i, x i) / N - x j

lemma diffuse_inner (hN : 0 < N) (x y : Fin N → ℝ) :
    ∑ j, diffuse N x j * diffuse N y j = ∑ j, x j * y j := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  simp only [diffuse]
  have e : ∀ j, (2 * (∑ i, x i) / N - x j) * (2 * (∑ i, y i) / N - y j) =
      4 * (∑ i, x i) * (∑ i, y i) / N ^ 2 - (2 * (∑ i, x i) / N) * y j -
        (2 * (∑ i, y i) / N) * x j + x j * y j := fun j => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- The query with the bit in state `φ(σ)`, projected back onto `φ(σ)`: marked amplitudes
are multiplied by `σ`. -/
def damp (S : Finset (Fin N)) (σ : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j => (if j ∈ S then σ else 1) * x j

/-- Address amplitudes of the liveReg register before query `t+1`. -/
def amp (N : ℕ) (σ : ℕ → ℝ) (S : Finset (Fin N)) : ℕ → Fin N → ℝ
  | 0 => fun _ => 1 / √(N:ℝ)
  | t+1 => diffuse N (damp S (σ t) (amp N σ S t))

/-- The bit state `φ(σ) = (cos α, sin α)`, `α = arcsin σ / 2`. -/
def phi (σ : ℝ) : Bool → ℝ := fun b => if b then sin (arcsin σ / 2) else cos (arcsin σ / 2)

lemma phi_norm (σ : ℝ) : phi σ false ^ 2 + phi σ true ^ 2 = 1 := by
  simp [phi, add_comm (cos _ ^ 2), sin_sq_add_cos_sq]

lemma phi_cross {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) : 2 * (phi σ false * phi σ true) = σ := by
  have := sin_two_mul (arcsin σ / 2)
  rw [show 2 * (arcsin σ / 2) = arcsin σ by ring, sin_arcsin h1 h2] at this
  simp only [phi, Bool.false_eq_true, if_false, eq_self_iff_true, ↓reduceIte, if_true]
  linarith

/-- The amplitude factor of the halted branch. -/
def kap (σ : ℝ) : ℝ := √(1 - σ ^ 2)

lemma kap_sq {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) : kap σ ^ 2 = 1 - σ ^ 2 := by
  rw [kap, sq_sqrt]
  nlinarith

/-- The bit sum of a query: `∑_b φ(b ⊕ m) φ(b ⊕ m')`. -/
lemma flip_sum {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) (m m' : Prop) [Decidable m] [Decidable m'] :
    ∑ b : Bool, phi σ (if m then !b else b) * phi σ (if m' then !b else b) =
      (if m then σ else 1) * (if m' then σ else 1) +
        (if m then (if m' then kap σ ^ 2 else 0) else 0) := by
  have hn := phi_norm σ
  have hc := phi_cross h1 h2
  have hk := kap_sq h1 h2
  rw [Fintype.sum_bool]
  by_cases hm : m <;> by_cases hm' : m' <;> simp only [hm, hm', eq_self_iff_true, ↓reduceIte, if_true, if_false,
    Bool.not_true, Bool.not_false] <;> nlinarith

/-! ## The run -/

/-- The liveReg register before query `t+1`. -/
def liveReg (σ : ℕ → ℝ) (S : Finset (Fin N)) (t : ℕ) : Bits (Fin N) ℂ :=
  mk fun i b => amp N σ S t i * phi (σ t) b

/-- The halted register after query `t+1`: supported on marked addresses. -/
def halted (σ : ℕ → ℝ) (S : Finset (Fin N)) (t : ℕ) : Bits (Fin N) ℂ :=
  mk fun i b => if b then (if i ∈ S then kap (σ t) * amp N σ S t i else 0) else 0

lemma setCall_live (σ : ℕ → ℝ) (t : ℕ) (z : Input N) :
    setCall (marked N) (fun z => liveReg σ (marked N z) t) z =
      mk fun i b => amp N σ (marked N z) t i *
        phi (σ t) (if i ∈ marked N z then !b else b) := by
  ext i b
  rfl

lemma live_inner (σ : ℕ → ℝ) (S S' : Finset (Fin N)) (t : ℕ) :
    ⟪liveReg σ S t, liveReg σ S' t⟫_ℂ = ((∑ i, amp N σ S t i * amp N σ S' t i : ℝ) : ℂ) := by
  rw [liveReg, liveReg, inner_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn := phi_norm (σ t)
  rw [Fintype.sum_bool]
  linear_combination (amp N σ S t i * amp N σ S' t i) * hn

lemma halted_inner (σ : ℕ → ℝ) (S S' : Finset (Fin N)) (t : ℕ) :
    ⟪halted σ S t, halted σ S' t⟫_ℂ = ((∑ i, (if i ∈ S then (if i ∈ S' then
      kap (σ t) ^ 2 else 0) else 0) * (amp N σ S t i * amp N σ S' t i) : ℝ) : ℂ) := by
  rw [halted, halted, inner_mk]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp [h, h'] <;> ring

/-- The Gram identity of one round: query, split, diffusion. -/
theorem round_gram (hN : 0 < N) {σ : ℕ → ℝ} (hσ : ∀ t, -1 ≤ σ t ∧ σ t ≤ 1) (t : ℕ)
    (z z' : Input N) :
    ⟪setCall (marked N) (fun z => liveReg σ (marked N z) t) z,
      setCall (marked N) (fun z => liveReg σ (marked N z) t) z'⟫_ℂ =
    ⟪liveReg σ (marked N z) (t+1), liveReg σ (marked N z') (t+1)⟫_ℂ +
      ⟪halted σ (marked N z) t, halted σ (marked N z') t⟫_ℂ := by
  rw [setCall_live, setCall_live, inner_mk, live_inner, halted_inner]
  simp only [amp]
  rw [diffuse_inner hN, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ b : Bool, amp N σ (marked N z) t i * phi (σ t) (if i ∈ marked N z then !b else b) *
      (amp N σ (marked N z') t i * phi (σ t) (if i ∈ marked N z' then !b else b)) =
      (amp N σ (marked N z) t i * amp N σ (marked N z') t i) *
        (phi (σ t) (if i ∈ marked N z then !b else b) *
          phi (σ t) (if i ∈ marked N z' then !b else b)) := fun b => by ring
  simp only [e]
  rw [← Finset.mul_sum, flip_sum (hσ t).1 (hσ t).2]
  simp only [damp]
  by_cases h : i ∈ marked N z <;> by_cases h' : i ∈ marked N z' <;> simp [h, h'] <;> ring

/-! ## Reduction to two numbers -/

/-- Unmarked and marked amplitude for an input with `k` marks. -/
def pair (N k : ℕ) (σ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1 / √(N:ℝ), 1 / √(N:ℝ))
  | t+1 =>
    (2 * ((k:ℝ) * σ t * (pair N k σ t).2 + ((N:ℝ) - k) * (pair N k σ t).1) / N - (pair N k σ t).1,
     2 * ((k:ℝ) * σ t * (pair N k σ t).2 + ((N:ℝ) - k) * (pair N k σ t).1) / N -
       σ t * (pair N k σ t).2)

lemma sum_split (S : Finset (Fin N)) (a b : ℝ) :
    ∑ i : Fin N, (if i ∈ S then a else b) = S.card * a + ((N:ℝ) - S.card) * b := by
  have h : ∑ i : Fin N, (if i ∈ S then a else b) =
      ∑ i : Fin N, b + ∑ i : Fin N, (if i ∈ S then a - b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem amp_eq_pr (σ : ℕ → ℝ) (S : Finset (Fin N)) (t : ℕ) (j : Fin N) :
    amp N σ S t j = if j ∈ S then (pair N S.card σ t).2 else (pair N S.card σ t).1 := by
  induction t generalizing j with
  | zero => simp [amp, pair]
  | succ t ih =>
    have hs : ∑ i, damp S (σ t) (amp N σ S t) i =
        S.card * σ t * (pair N S.card σ t).2 + ((N:ℝ) - S.card) * (pair N S.card σ t).1 := by
      have e : ∀ i, damp S (σ t) (amp N σ S t) i =
          if i ∈ S then σ t * (pair N S.card σ t).2 else (pair N S.card σ t).1 := fun i => by
        simp only [damp, ih]
        split_ifs <;> ring
      simp only [e, sum_split]
      ring
    simp only [amp, diffuse]
    rw [hs]
    simp only [damp, ih, pair]
    split_ifs <;> ring

/-- The rcost of a round on an input with `k` marks. -/
def rcost (N k : ℕ) (σ : ℕ → ℝ) (t : ℕ) : ℝ :=
  k * (pair N k σ t).2 ^ 2 + ((N:ℝ) - k) * (pair N k σ t).1 ^ 2

theorem live_norm (σ : ℕ → ℝ) (S : Finset (Fin N)) (t : ℕ) :
    ‖liveReg σ S t‖ ^ 2 = rcost N S.card σ t := by
  rw [liveReg, norm_mk_sq]
  have hn := phi_norm (σ t)
  have e : ∀ i, ∑ b, (amp N σ S t i * phi (σ t) b) ^ 2 =
      if i ∈ S then (pair N S.card σ t).2 ^ 2 else (pair N S.card σ t).1 ^ 2 := fun i => by
    rw [Fintype.sum_bool, amp_eq_pr]
    split_ifs
    · linear_combination ((pair N S.card σ t).2 ^ 2) * hn
    · linear_combination ((pair N S.card σ t).1 ^ 2) * hn
  simp only [e, sum_split, rcost]

/-! ## The run is a zero-error Las Vegas run -/

/-- Masking the address register: the measurement of the answer. -/
def mask (y : Fin N) (v : Bits (Fin N) ℂ) : Bits (Fin N) ℂ :=
  toLp 2 fun j => if j = y then v j else 0

lemma mask_inner (v w : Bits (Fin N) ℂ) :
    ∑ y, ⟪mask y v, mask y w⟫_ℂ = ⟪v, w⟫_ℂ := by
  simp only [mask, PiLp.inner_apply, PiLp.toLp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem answers (hN : 0 < N) (σ : ℕ → ℝ) (t : ℕ) :
    findAnswers (marked N) (fun z => halted σ (marked N z) t) := by
  let y0 : Fin N := ⟨0, hN⟩
  let w : Input N → Bank (Fin N) (Bits (Fin N) ℂ) :=
    fun z => toLp 2 fun y => mask y (halted σ (marked N z) t)
  refine ⟨w, extendChannel (putIso y0) ((free_iff _ _).mpr fun z z' => ?_), fun z y hy => ?_⟩
  · have e : ⟪w z, w z'⟫_ℂ = ∑ y, ⟪mask y (halted σ (marked N z) t),
        mask y (halted σ (marked N z') t)⟫_ℂ := by
      rw [PiLp.inner_apply]
    rw [e, mask_inner]
  · show mask y (halted σ (marked N z) t) = 0
    ext j b
    by_cases hj : j = y
    · subst hj
      simp [mask, halted, mk, hy]
    · simp [mask, hj]

/-- The explicit run. -/
def algo (σ : ℕ → ℝ) (t : ℕ) (z : Input N) : Bits (Fin N) ℂ := liveReg σ (marked N z) t

theorem algo_lv (hN : 0 < N) {σ : ℕ → ℝ} (hσ : ∀ t, -1 ≤ σ t ∧ σ t ≤ 1) {c : ℝ}
    (hc : ∀ k : ℕ, (k = 1 ∨ k = 2) → ∃ a : ℝ, HasSum (rcost N k σ) a ∧ a ≤ c) :
    SetLasVegas (marked N) (algo σ) c := by
  refine ⟨?_, fun t => ?_, fun z => ?_⟩
  · rw [setBitRun]
    refine ⟨fun i k => rfl, fun i => ?_⟩
    rw [algo, liveReg, norm_mk_sq]
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have e : ∀ j : Fin N, ∑ b, (amp N σ (marked N i) 0 j * phi (σ 0) b) ^ 2 = 1 / N := by
      intro j
      rw [Fintype.sum_bool]
      have hn := phi_norm (σ 0)
      simp only [amp, mul_pow, div_pow, one_pow, sq_sqrt hN'.le]
      linear_combination (1 / (N:ℝ)) * hn
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · refine ⟨algo σ t, fun z => halted σ (marked N z) t,
      extendChannel (LinearIsometry.id) ((free_iff _ _).mpr fun _ _ => rfl), ?_, answers hN σ t⟩
    refine extendChannel (putIso (X := Bool) false) ((free_iff _ _).mpr fun z z' => ?_)
    rw [Paper3.LV.Bridge.split_inner]
    exact round_gram hN hσ t z z'
  · have hk : (marked N z).card = 1 ∨ (marked N z).card = 2 := z.2
    obtain ⟨a, ha, hac⟩ := hc _ hk
    refine ⟨a, ?_, hac⟩
    have e : (fun t => ‖algo σ t z‖ ^ 2) = rcost N (marked N z).card σ := by
      funext t
      exact live_norm σ (marked N z) t
    rw [e]
    exact ha

/-- Every damping schedule gives an upper bound on `E*_N`. -/
theorem findOneOpt_le (hN : 0 < N) {σ : ℕ → ℝ} (hσ : ∀ t, -1 ≤ σ t ∧ σ t ≤ 1) {c : ℝ}
    (hc : ∀ k : ℕ, (k = 1 ∨ k = 2) → ∃ a : ℝ, HasSum (rcost N k σ) a ∧ a ≤ c) :
    findOneOpt N ≤ (c : EReal) :=
  sInf_le ⟨c, ℂ, inferInstance, inferInstance, inferInstance,
    inferInstance, algo σ, algo_lv hN hσ hc, rfl⟩

end Paper.OneTwo.Upper
