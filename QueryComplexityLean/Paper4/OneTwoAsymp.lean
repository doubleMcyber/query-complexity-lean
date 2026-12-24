import QueryComplexityLean.Paper4.OneTwoUpper

/-!
# Find-one under |x| ∈ {1,2}: the upper bound `limsup E*_N/√N ≤ γ`

The run of `Paper.OneTwo.Upper` with the schedule `sch N T`: `T = ⌊π√N/8⌋` rounds of plain
Grover search (`σ = -1`), then every round damps the marked amplitude by `s = 1 - 4/√N`
(`σ = -s`). In the coordinates `v = (√(N-k) a, √k b)` of an input with `k` marks a round is
`v ↦ R(2θ_k) diag(1, -σ) v` (`step_v`), with `sin θ_k = √(k/N)`, and the cost of a round is
`|v|²` (`rcost_eq`).

* Phase 1 (`phase1`): `v_t = (cos((2t+1)θ_k), sin((2t+1)θ_k))` for `t ≤ T`, cost 1 per round.
* Phase 2: the quadratic form `Q(v) = p x² + 2q x y + r y²` decreases by at least
  `(c/√N)|v|²` per round (`lyap_step`, `cost_bound`) once the three coefficients `D11, D22, D12`
  of `coeffs` satisfy `D11 ≤ 0, D22 ≤ 0, D12² ≤ D11 D22`. As `N → ∞` they tend to the
  coefficients of the continuum inequality `2 vᵀQLv + c|v|² ≤ 0`, `L = [[0,-2√k],[2√k,-4]]`.
  For `k = 1` we use `Q₁ = [[3/2,-1],[-1,1]]` (exact for the continuum strategy that holds the
  angle at `π/4`, value `1/4` there), for `k = 2` `Q₂ = [[3/5,-9/40],[-9/40,3/10]]`.
* So the cost on an input with `k` marks is at most `T + √N Q_k(v_T)/c`, and
  `Q₁(v_T) → 1/4`, `Q₂(v_T) → Q₂(cos(√2π/4), sin(√2π/4)) < 1/4`.
* `upper_eventually`: for every `δ > 0`, eventually `E*_N ≤ (γ + δ)√N`.
* `findOne_limit`: `E*_N` is eventually finite and `E*_N/√N → γ = π/8 + 1/4`.
-/

noncomputable section
namespace Paper.OneTwo.Upper
open Real Filter Finset Paper.OneTwo.Model
open scoped Topology

variable {N k : ℕ} {σ : ℕ → ℝ}

/-! ## Rotation coordinates -/

def vx (N k : ℕ) (σ : ℕ → ℝ) (t : ℕ) : ℝ := √((N:ℝ) - k) * (pair N k σ t).1
def vy (N k : ℕ) (σ : ℕ → ℝ) (t : ℕ) : ℝ := √(k:ℝ) * (pair N k σ t).2

lemma sub_nonneg_of_le' (hk : k ≤ N) : (0:ℝ) ≤ (N:ℝ) - k := by
  rw [sub_nonneg]
  exact_mod_cast hk

lemma rcost_eq (hk : k ≤ N) (t : ℕ) :
    rcost N k σ t = vx N k σ t ^ 2 + vy N k σ t ^ 2 := by
  simp only [rcost, vx, vy, mul_pow, sq_sqrt (sub_nonneg_of_le' hk),
    sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  ring

/-- `cos 2θ_k` and `sin 2θ_k`. -/
def cC (N k : ℕ) : ℝ := 1 - 2 * k / N
def sS (N k : ℕ) : ℝ := 2 * √(k:ℝ) * √((N:ℝ) - k) / N

lemma step_v (hN : 0 < N) (hk : k ≤ N) (t : ℕ) :
    vx N k σ (t+1) = cC N k * vx N k σ t + sS N k * σ t * vy N k σ t ∧
    vy N k σ (t+1) = sS N k * vx N k σ t - cC N k * σ t * vy N k σ t := by
  have hrk := sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hrn := sq_sqrt (sub_nonneg_of_le' hk)
  have hinv : (N:ℝ) * (N:ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  constructor
  · simp only [vx, vy, pair, cC, sS]
    linear_combination (-2 * √((N:ℝ) - k) * σ t * (pair N k σ t).2 / N) * hrk +
      (2 * √((N:ℝ) - k) * (pair N k σ t).1) * hinv
  · simp only [vx, vy, pair, cC, sS]
    linear_combination (-2 * √(k:ℝ) * (pair N k σ t).1 / N) * hrn

lemma cS_sq (hN : 0 < N) (hk : k ≤ N) : cC N k ^ 2 + sS N k ^ 2 = 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hN0 : (N:ℝ) ≠ 0 := hN'.ne'
  have hrk := sq_sqrt (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hrn := sq_sqrt (sub_nonneg_of_le' hk)
  simp only [cC, sS, div_pow, mul_pow, hrk, hrn]
  field_simp
  ring

/-! ## Phase 1: Grover rotation -/

/-- Half the rotation angle: `θ_k = arcsin √(k/N)`. -/
def th (N k : ℕ) : ℝ := arcsin (√(k:ℝ) / √(N:ℝ))

lemma th_facts (hN : 0 < N) (hk : k ≤ N) :
    sin (th N k) = √(k:ℝ) / √(N:ℝ) ∧ cos (th N k) = √((N:ℝ) - k) / √(N:ℝ) ∧
    cos (2 * th N k) = cC N k ∧ sin (2 * th N k) = sS N k := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr hN'
  have hN0 : (N:ℝ) ≠ 0 := hN'.ne'
  have hsN0 : √(N:ℝ) ≠ 0 := hsN.ne'
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast hk
  have hx0 : 0 ≤ √(k:ℝ) / √(N:ℝ) := div_nonneg (sqrt_nonneg _) hsN.le
  have hx1 : √(k:ℝ) / √(N:ℝ) ≤ 1 := by
    rw [div_le_one hsN]
    exact sqrt_le_sqrt hkN
  have hs : sin (th N k) = √(k:ℝ) / √(N:ℝ) := sin_arcsin (by linarith) hx1
  have hc : cos (th N k) = √((N:ℝ) - k) / √(N:ℝ) := by
    rw [th, cos_arcsin, div_pow, sq_sqrt (Nat.cast_nonneg k), sq_sqrt hN'.le,
      show (1:ℝ) - k / N = (N - k) / N by field_simp, sqrt_div (sub_nonneg_of_le' hk)]
  have hNN : √(N:ℝ) * √(N:ℝ) = N := mul_self_sqrt hN'.le
  refine ⟨hs, hc, ?_, ?_⟩
  · rw [cos_two_mul, hc, div_pow, sq_sqrt (sub_nonneg_of_le' hk), sq_sqrt hN'.le, cC]
    field_simp
    ring
  · rw [sin_two_mul, hs, hc, sS, mul_assoc, div_mul_div_comm, hNN]
    ring

theorem phase1 (hN : 0 < N) (hk : k ≤ N) {T : ℕ} (hσ : ∀ t < T, σ t = -1) :
    ∀ t ≤ T, vx N k σ t = cos ((2 * t + 1) * th N k) ∧
      vy N k σ t = sin ((2 * t + 1) * th N k) := by
  obtain ⟨hs, hc, h2c, h2s⟩ := th_facts hN hk
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hs, hc]
    constructor
    · simp [vx, pair, div_eq_mul_inv]
    · simp [vy, pair, div_eq_mul_inv]
  | succ t ih =>
    intro ht
    obtain ⟨ix, iy⟩ := ih (by omega)
    obtain ⟨sx, sy⟩ := step_v (σ := σ) hN hk t
    have hm : σ t = -1 := hσ t (by omega)
    have harg : (2 * ((t+1 : ℕ) : ℝ) + 1) * th N k = (2 * t + 1) * th N k + 2 * th N k := by
      push_cast
      ring
    rw [harg, cos_add, sin_add, sx, sy, ix, iy, hm, h2c, h2s]
    constructor <;> ring

/-! ## Phase 2: a quadratic Lyapunov form -/

/-- The quadratic form `p x² + 2 q x y + r y²`. -/
def qf (p q r x y : ℝ) : ℝ := p * x ^ 2 + 2 * q * x * y + r * y ^ 2

lemma quad_nonpos {a b c x y : ℝ} (ha : a ≤ 0) (hc : c ≤ 0) (hb : b ^ 2 ≤ a * c) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤ 0 := by
  rcases ha.lt_or_eq with ha | ha
  · have h1 : 0 ≤ a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
      have e : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
      rw [e]
      have : 0 ≤ (a * c - b ^ 2) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
      nlinarith [sq_nonneg (a * x + b * y)]
    by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos ha h
    linarith
  · subst ha
    have hb0 : b = 0 := by
      have : b ^ 2 ≤ 0 := by rw [zero_mul] at hb; exact hb
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg b))
    subst hb0
    nlinarith [sq_nonneg y]

lemma qf_nonneg {p q r : ℝ} (hp : 0 < p) (hd : q ^ 2 ≤ p * r) (x y : ℝ) : 0 ≤ qf p q r x y := by
  have e : p * qf p q r x y = (p * x + q * y) ^ 2 + (p * r - q ^ 2) * y ^ 2 := by
    unfold qf
    ring
  have h1 : 0 ≤ p * qf p q r x y := by
    rw [e]
    have : 0 ≤ (p * r - q ^ 2) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
    nlinarith [sq_nonneg (p * x + q * y)]
  by_contra h
  push_neg at h
  have := mul_neg_of_pos_of_neg hp h
  linarith

/-- One damped round decreases `Q` by `κ |v|²` under the three coefficient conditions. -/
lemma lyap_step {p q r C S s κ x y : ℝ}
    (h11 : p * C ^ 2 + 2 * q * C * S + r * S ^ 2 - p + κ ≤ 0)
    (h22 : s ^ 2 * (p * S ^ 2 - 2 * q * S * C + r * C ^ 2) - r + κ ≤ 0)
    (h12 : (s * ((r - p) * C * S + q * (C ^ 2 - S ^ 2)) - q) ^ 2 ≤
      (p * C ^ 2 + 2 * q * C * S + r * S ^ 2 - p + κ) *
        (s ^ 2 * (p * S ^ 2 - 2 * q * S * C + r * C ^ 2) - r + κ)) :
    qf p q r (C * x - S * s * y) (S * x + C * s * y) ≤ qf p q r x y - κ * (x ^ 2 + y ^ 2) := by
  have key := quad_nonpos (x := x) (y := y) h11 h22 h12
  unfold qf
  linarith [key]

/-- The coefficients of `lyap_step` in the scaled form, with `S = w e`, `κ = c e`. -/
lemma coeffs {p q r c C w e s : ℝ} (hCS : C ^ 2 + (w * e) ^ 2 = 1) (hs : s = 1 - 4 * e) :
    p * C ^ 2 + 2 * q * C * (w * e) + r * (w * e) ^ 2 - p + c * e =
      e * ((r - p) * w ^ 2 * e + 2 * q * C * w + c) ∧
    s ^ 2 * (p * (w * e) ^ 2 - 2 * q * (w * e) * C + r * C ^ 2) - r + c * e =
      e * (s ^ 2 * ((p - r) * w ^ 2 * e - 2 * q * w * C) - 8 * r + 16 * r * e + c) ∧
    s * ((r - p) * C * (w * e) + q * (C ^ 2 - (w * e) ^ 2)) - q =
      e * (s * (r - p) * C * w - 4 * q - 2 * q * s * w ^ 2 * e) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination p * hCS
  · linear_combination s ^ 2 * r * hCS + r * (s + 1 - 4 * e) * hs
  · linear_combination q * s * hCS + q * hs

/-- Scaled coefficients. -/
def D11 (p q r c C w e : ℝ) : ℝ := (r - p) * w ^ 2 * e + 2 * q * C * w + c
def D22 (p q r c C w e s : ℝ) : ℝ := s ^ 2 * ((p - r) * w ^ 2 * e - 2 * q * w * C) - 8 * r + 16 * r * e + c
def D12 (p q r C w e s : ℝ) : ℝ := s * (r - p) * C * w - 4 * q - 2 * q * s * w ^ 2 * e

lemma lyap_scaled {p q r c C w e s x y : ℝ} (he : 0 < e) (hCS : C ^ 2 + (w * e) ^ 2 = 1)
    (hs : s = 1 - 4 * e) (h11 : D11 p q r c C w e ≤ 0) (h22 : D22 p q r c C w e s ≤ 0)
    (h12 : D12 p q r C w e s ^ 2 ≤ D11 p q r c C w e * D22 p q r c C w e s) :
    qf p q r (C * x - (w * e) * s * y) ((w * e) * x + C * s * y) ≤
      qf p q r x y - (c * e) * (x ^ 2 + y ^ 2) := by
  obtain ⟨e1, e2, e3⟩ := coeffs (p := p) (q := q) (r := r) (c := c) hCS hs
  apply lyap_step
  · rw [e1]
    exact mul_nonpos_of_nonneg_of_nonpos he.le h11
  · rw [e2]
    exact mul_nonpos_of_nonneg_of_nonpos he.le h22
  · rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_left h12 (sq_nonneg e)
    simp only [D11, D22, D12] at this
    linarith [this]

/-! ## The schedule and the cost bound at fixed `N` -/

/-- `T` Grover rounds, then damping `s = 1 - 4/√N`. -/
def sch (N T : ℕ) (t : ℕ) : ℝ := if t < T then -1 else -(1 - 4 / √(N:ℝ))

lemma sch_range (hN : 16 ≤ N) (T t : ℕ) : -1 ≤ sch N T t ∧ sch N T t ≤ 1 := by
  have h4 : 4 / √(N:ℝ) ≤ 1 := by
    have h16 : √(16:ℝ) = 4 := by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    have : (4:ℝ) ≤ √(N:ℝ) := by
      calc (4:ℝ) = √16 := h16.symm
        _ ≤ √(N:ℝ) := sqrt_le_sqrt (by exact_mod_cast hN)
    rw [div_le_one (by linarith : (0:ℝ) < √(N:ℝ))]
    exact this
  have h0 : 0 ≤ 4 / √(N:ℝ) := by positivity
  unfold sch
  split_ifs <;> constructor <;> linarith

/-- Telescoping: cost 1 per round before `T`, then `Q` decreases by `κ f`. -/
lemma sum_bound {f Q : ℕ → ℝ} {T : ℕ} {κ : ℝ} (hκ : 0 < κ) (hf : ∀ t < T, f t = 1)
    (hQ : ∀ t, T ≤ t → Q (t+1) ≤ Q t - κ * f t) (hQ0 : ∀ t, 0 ≤ Q t) (hf0 : ∀ t, 0 ≤ f t) :
    ∀ n, ∑ t ∈ range n, f t ≤ T + Q T / κ := by
  have hT : ∑ t ∈ range T, f t = T := by
    rw [Finset.sum_congr rfl fun t ht => hf t (Finset.mem_range.mp ht)]
    simp
  have htel : ∀ m, κ * ∑ i ∈ range m, f (T + i) ≤ Q T - Q (T + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hQ (T + m) (by omega)
      rw [show T + (m + 1) = T + m + 1 by omega]
      linarith
  have hQT : 0 ≤ Q T / κ := div_nonneg (hQ0 T) hκ.le
  intro n
  rcases le_total n T with h | h
  · have : ∑ t ∈ range n, f t ≤ ∑ t ∈ range T, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun i _ _ => hf0 i
    linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Finset.sum_range_add, hT]
    have h1 := htel m
    have h2 := hQ0 (T + m)
    have : ∑ i ∈ range m, f (T + i) ≤ Q T / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith

/-- The cost on an input with `k` marks under the schedule, given the coefficient conditions. -/
theorem cost_bound (hN : 16 ≤ N) (hk : k ≤ N) {T : ℕ} {p q r c : ℝ} (hp : 0 < p)
    (hd : q ^ 2 ≤ p * r) (hc : 0 < c)
    (h11 : D11 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) ≤ 0)
    (h22 : D22 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) (1 - 4 / √(N:ℝ)) ≤ 0)
    (h12 : D12 p q r (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) (1 - 4 / √(N:ℝ)) ^ 2 ≤
      D11 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) *
        D22 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) (1 - 4 / √(N:ℝ))) :
    ∃ a : ℝ, HasSum (rcost N k (sch N T)) a ∧
      a ≤ T + √(N:ℝ) * qf p q r (vx N k (sch N T) T) (vy N k (sch N T) T) / c := by
  have hN0 : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr hN'
  have hsN0 : √(N:ℝ) ≠ 0 := hsN.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have he : 0 < 1 / √(N:ℝ) := by positivity
  have hwe : sS N k * √(N:ℝ) * (1 / √(N:ℝ)) = sS N k := by field_simp
  have hCS : cC N k ^ 2 + (sS N k * √(N:ℝ) * (1 / √(N:ℝ))) ^ 2 = 1 := by
    rw [hwe]
    exact cS_sq hN0 hk
  have hs : 1 - 4 / √(N:ℝ) = 1 - 4 * (1 / √(N:ℝ)) := by ring
  set f := rcost N k (sch N T) with hfdef
  set Q : ℕ → ℝ := fun t => qf p q r (vx N k (sch N T) t) (vy N k (sch N T) t) with hQdef
  have hκ : 0 < c * (1 / √(N:ℝ)) := mul_pos hc he
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    rw [hfdef, rcost_eq hk]
    positivity
  have hf1 : ∀ t < T, f t = 1 := by
    intro t ht
    rw [hfdef, rcost_eq hk]
    obtain ⟨ix, iy⟩ := phase1 hN0 hk (σ := sch N T) (T := T)
      (fun t ht => by simp [sch, ht]) t ht.le
    rw [ix, iy, cos_sq_add_sin_sq]
  have hQ : ∀ t, T ≤ t → Q (t+1) ≤ Q t - c * (1 / √(N:ℝ)) * f t := by
    intro t ht
    obtain ⟨sx, sy⟩ := step_v (σ := sch N T) hN0 hk t
    have hσt : sch N T t = -(1 - 4 / √(N:ℝ)) := by simp [sch, not_lt.mpr ht]
    have := lyap_scaled (p := p) (q := q) (r := r) (c := c)
      (x := vx N k (sch N T) t) (y := vy N k (sch N T) t) he hCS hs h11 h22 h12
    rw [hwe] at this
    simp only [hQdef, hfdef, rcost_eq hk, sx, sy, hσt]
    convert this using 2 <;> ring
  have hbound := sum_bound hκ hf1 hQ (fun t => qf_nonneg hp hd _ _) hf0
  have hsum : Summable f := summable_of_sum_range_le hf0 hbound
  refine ⟨∑' t, f t, hsum.hasSum, ?_⟩
  have := Real.tsum_le_of_sum_range_le hf0 hbound
  have e : Q T / (c * (1 / √(N:ℝ))) = √(N:ℝ) * Q T / c := by
    field_simp
  rw [e] at this
  exact this

/-! ## Limits as `N → ∞` -/

lemma div_mul_sqrt {a x : ℝ} (hx : 0 < x) : a / x * √x = a / √x := by
  have h := mul_self_sqrt hx.le
  have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  calc a / x * √x = a / (√x * √x) * √x := by rw [h]
    _ = a / √x := by field_simp

lemma tendsto_e : Tendsto (fun N : ℕ => 1 / √(N:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop.congr fun N => (one_div _).symm

lemma tendsto_C (k : ℕ) : Tendsto (fun N : ℕ => cC N k) atTop (𝓝 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * (k:ℝ)))
  have := (tendsto_const_nhds (x := (1:ℝ))).sub h
  simp only [sub_zero] at this
  refine this.congr fun N => ?_
  simp [cC, mul_div_assoc]

lemma tendsto_w (k : ℕ) :
    Tendsto (fun N : ℕ => sS N k * √(N:ℝ)) atTop (𝓝 (2 * √(k:ℝ))) := by
  have h1 : Tendsto (fun N : ℕ => (k:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  have h2 : Tendsto (fun N : ℕ => 2 * √(k:ℝ) * √(1 - (k:ℝ) / N)) atTop
      (𝓝 (2 * √(k:ℝ) * √(1 - 0))) :=
    (tendsto_const_nhds.sub h1).sqrt.const_mul _
  rw [sub_zero, sqrt_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with N hk hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hN0 : (N:ℝ) ≠ 0 := hN'.ne'
  rw [show (1:ℝ) - k / N = (N - k) / N by field_simp, sqrt_div (sub_nonneg_of_le' hk), sS,
    div_mul_sqrt hN']
  ring

lemma tendsto_s : Tendsto (fun N : ℕ => 1 - 4 / √(N:ℝ)) atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_e.const_mul 4)
  simp only [mul_zero, sub_zero] at this
  refine this.congr fun N => ?_
  ring

/-- The three scaled coefficients converge to the continuum coefficients. -/
lemma tendsto_D (k : ℕ) (p q r c : ℝ) :
    Tendsto (fun N : ℕ => D11 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ))) atTop
      (𝓝 (4 * q * √(k:ℝ) + c)) ∧
    Tendsto (fun N : ℕ => D22 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ))
      (1 - 4 / √(N:ℝ))) atTop (𝓝 (-4 * q * √(k:ℝ) - 8 * r + c)) ∧
    Tendsto (fun N : ℕ => D12 p q r (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ))
      (1 - 4 / √(N:ℝ))) atTop (𝓝 (2 * √(k:ℝ) * (r - p) - 4 * q)) := by
  have hC := tendsto_C k
  have hw := tendsto_w k
  have he := tendsto_e
  have hs := tendsto_s
  refine ⟨?_, ?_, ?_⟩
  · have := ((((tendsto_const_nhds (x := r - p)).mul (hw.pow 2)).mul he).add
      (((tendsto_const_nhds (x := 2 * q)).mul hC).mul hw)).add (tendsto_const_nhds (x := c))
    convert this using 1
    all_goals first
      | (funext N; simp only [D11]; ring1)
      | ring1
      | (congr 1 <;> ring1)
  · have := (((hs.pow 2).mul ((((tendsto_const_nhds (x := p - r)).mul (hw.pow 2)).mul he).sub
      (((tendsto_const_nhds (x := 2 * q)).mul hw).mul hC))).sub
      (tendsto_const_nhds (x := 8 * r))).add
      (((tendsto_const_nhds (x := 16 * r)).mul he).add (tendsto_const_nhds (x := c)))
    convert this using 1
    all_goals first
      | (funext N; simp only [D22]; ring1)
      | ring1
      | (congr 1 <;> ring1)
  · have := ((((hs.mul (tendsto_const_nhds (x := r - p))).mul hC).mul hw).sub
      (tendsto_const_nhds (x := 4 * q))).sub
      ((((tendsto_const_nhds (x := 2 * q)).mul hs).mul (hw.pow 2)).mul he)
    convert this using 1
    all_goals first
      | (funext N; simp only [D12]; ring1)
      | ring1
      | (congr 1 <;> ring1)

/-- Eventually the coefficient conditions hold, when the continuum ones hold strictly. -/
lemma eventually_conds (k : ℕ) {p q r c : ℝ} (h1 : 4 * q * √(k:ℝ) + c < 0)
    (h2 : -4 * q * √(k:ℝ) - 8 * r + c < 0)
    (h3 : (2 * √(k:ℝ) * (r - p) - 4 * q) ^ 2 <
      (4 * q * √(k:ℝ) + c) * (-4 * q * √(k:ℝ) - 8 * r + c)) :
    ∀ᶠ N : ℕ in atTop,
      D11 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) ≤ 0 ∧
      D22 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) (1 - 4 / √(N:ℝ)) ≤ 0 ∧
      D12 p q r (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) (1 - 4 / √(N:ℝ)) ^ 2 ≤
        D11 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) *
          D22 p q r c (cC N k) (sS N k * √(N:ℝ)) (1 / √(N:ℝ)) (1 - 4 / √(N:ℝ)) := by
  obtain ⟨t1, t2, t3⟩ := tendsto_D k p q r c
  have e1 := t1.eventually (gt_mem_nhds h1)
  have e2 := t2.eventually (gt_mem_nhds h2)
  have t4 := (t1.mul t2).sub (t3.pow 2)
  have e3 := t4.eventually (lt_mem_nhds (sub_pos.mpr h3))
  filter_upwards [e1, e2, e3] with N a1 a2 a3
  exact ⟨a1.le, a2.le, by linarith⟩

/-! ## The angle after phase 1 -/

def T1 (N : ℕ) : ℕ := ⌊π * √(N:ℝ) / 8⌋₊

lemma tendsto_T1 : Tendsto (fun N : ℕ => (2 * (T1 N : ℝ) + 1) / √(N:ℝ)) atTop (𝓝 (π / 4)) := by
  have he := tendsto_e
  have lo : Tendsto (fun N : ℕ => π / 4 - 1 / √(N:ℝ)) atTop (𝓝 (π / 4)) := by
    simpa using (tendsto_const_nhds (x := π / 4)).sub he
  have hi : Tendsto (fun N : ℕ => π / 4 + 1 / √(N:ℝ)) atTop (𝓝 (π / 4)) := by
    simpa using (tendsto_const_nhds (x := π / 4)).add he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr (by exact_mod_cast hN)
    have hsN0 : √(N:ℝ) ≠ 0 := hsN.ne'
    have hf := Nat.lt_floor_add_one (π * √(N:ℝ) / 8)
    rw [T1]
    rw [le_div_iff₀ hsN]
    have : π / 4 * √(N:ℝ) - 1 / √(N:ℝ) * √(N:ℝ) = π * √(N:ℝ) / 4 - 1 := by
      field_simp
    rw [sub_mul, this]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr (by exact_mod_cast hN)
    have hsN0 : √(N:ℝ) ≠ 0 := hsN.ne'
    have hf := Nat.floor_le (show 0 ≤ π * √(N:ℝ) / 8 by positivity)
    rw [T1, div_le_iff₀ hsN]
    have : (π / 4 + 1 / √(N:ℝ)) * √(N:ℝ) = π * √(N:ℝ) / 4 + 1 := by
      field_simp
    rw [this]
    linarith

lemma tendsto_th (k : ℕ) : Tendsto (fun N : ℕ => √(N:ℝ) * th N k) atTop (𝓝 (√(k:ℝ))) := by
  have lo : Tendsto (fun _ : ℕ => √(k:ℝ)) atTop (𝓝 (√(k:ℝ))) := tendsto_const_nhds
  have h1 : Tendsto (fun N : ℕ => (k:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  have hi : Tendsto (fun N : ℕ => √(k:ℝ) / √(1 - (k:ℝ) / N)) atTop
      (𝓝 (√(k:ℝ) / √(1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub h1).sqrt (by simp)
  rw [sub_zero, sqrt_one, div_one] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop k] with N hk
    have hN : 0 < N := by omega
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr hN'
    have hsN0 : √(N:ℝ) ≠ 0 := hsN.ne'
    have hx0 : 0 ≤ √(k:ℝ) / √(N:ℝ) := div_nonneg (sqrt_nonneg _) hsN.le
    have hle : √(k:ℝ) / √(N:ℝ) ≤ th N k := by
      have := sin_le (arcsin_nonneg.mpr hx0)
      rw [(th_facts hN hk.le).1.symm]
      exact this
    calc √(k:ℝ) = √(N:ℝ) * (√(k:ℝ) / √(N:ℝ)) := by field_simp
      _ ≤ √(N:ℝ) * th N k := mul_le_mul_of_nonneg_left hle hsN.le
  · filter_upwards [eventually_gt_atTop k] with N hk
    have hN : 0 < N := by omega
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr hN'
    have hkN : (k:ℝ) < N := by exact_mod_cast hk
    have hx0 : 0 ≤ √(k:ℝ) / √(N:ℝ) := div_nonneg (sqrt_nonneg _) hsN.le
    have hx1 : √(k:ℝ) / √(N:ℝ) < 1 := by
      rw [div_lt_one hsN]
      exact sqrt_lt_sqrt (Nat.cast_nonneg k) hkN
    have hpos : 0 < 1 - (k:ℝ) / N := by
      rw [sub_pos, div_lt_one hN']
      exact hkN
    have htan : th N k ≤ tan (th N k) := by
      apply le_tan (arcsin_nonneg.mpr hx0)
      show arcsin (√(k:ℝ) / √(N:ℝ)) < π / 2
      rw [arcsin_lt_pi_div_two]
      exact hx1
    rw [th, tan_arcsin, div_pow, sq_sqrt (Nat.cast_nonneg k), sq_sqrt hN'.le] at htan
    have hq0 : √(1 - (k:ℝ) / N) ≠ 0 := (sqrt_pos.mpr hpos).ne'
    calc √(N:ℝ) * th N k ≤ √(N:ℝ) * (√(k:ℝ) / √(N:ℝ) / √(1 - (k:ℝ) / N)) :=
          mul_le_mul_of_nonneg_left htan hsN.le
      _ = √(k:ℝ) / √(1 - (k:ℝ) / N) := by field_simp

/-- The phase-1 angle `(2T+1)θ_k` tends to `√k π/4`. -/
lemma tendsto_angle (k : ℕ) :
    Tendsto (fun N : ℕ => (2 * (T1 N : ℕ) + 1 : ℝ) * th N k) atTop (𝓝 (√(k:ℝ) * (π / 4))) := by
  have := (tendsto_T1.mul (tendsto_th k))
  rw [mul_comm (π / 4)] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr (by exact_mod_cast hN)
  have hsN0 : √(N:ℝ) ≠ 0 := hsN.ne'
  field_simp

/-- The value of `Q` at the end of phase 1 converges. -/
lemma tendsto_Q (k : ℕ) (p q r : ℝ) :
    Tendsto (fun N : ℕ => qf p q r (cos ((2 * (T1 N : ℕ) + 1 : ℝ) * th N k))
      (sin ((2 * (T1 N : ℕ) + 1 : ℝ) * th N k))) atTop
      (𝓝 (qf p q r (cos (√(k:ℝ) * (π / 4))) (sin (√(k:ℝ) * (π / 4))))) := by
  have hc := (continuous_cos.tendsto _).comp (tendsto_angle k)
  have hs := (continuous_sin.tendsto _).comp (tendsto_angle k)
  unfold qf
  exact (((tendsto_const_nhds.mul (hc.pow 2)).add
    ((tendsto_const_nhds.mul hc).mul hs)).add (tendsto_const_nhds.mul (hs.pow 2)))

/-! ## The two orbits -/

lemma sqrt2_bounds : (1.414 : ℝ) < √2 ∧ √2 < 1.4143 := by
  constructor
  · rw [lt_sqrt (by norm_num)]
    norm_num
  · rw [sqrt_lt' (by norm_num)]
    norm_num

/-- The one-mark form at the limit angle `π/4` has value `1/4`. -/
lemma Q1_limit : qf (3/2) (-1) 1 (cos (√((1:ℕ):ℝ) * (π / 4))) (sin (√((1:ℕ):ℝ) * (π / 4))) =
    1 / 4 := by
  simp only [Nat.cast_one, sqrt_one, one_mul, cos_pi_div_four, sin_pi_div_four, qf]
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  linear_combination (1/8) * h2

/-- The two-mark form at the limit angle `√2π/4` is below `1/4`. -/
lemma Q2_limit : qf (3/5) (-9/40) (3/10) (cos (√((2:ℕ):ℝ) * (π / 4)))
    (sin (√((2:ℕ):ℝ) * (π / 4))) < 1 / 4 := by
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  have hpi := pi_pos
  have hx2 : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [hx2]
  set x := √2 * (π / 4) with hx
  -- double angle form
  have e : qf (3/5) (-9/40) (3/10) (cos x) (sin x) =
      9/20 + 3/20 * cos (2 * x) - 9/40 * sin (2 * x) := by
    unfold qf
    rw [cos_two_mul, sin_two_mul]
    have := sin_sq_add_cos_sq x
    linear_combination (3/10) * this
  rw [e]
  have hc : cos (2 * x) ≤ -1/2 := by
    have h23 : cos (2 * π / 3) = -1/2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
      norm_num
    rw [← h23]
    apply cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · rw [hx]
      nlinarith
    · rw [hx]
      nlinarith
  have hs : √2 / 2 ≤ sin (2 * x) := by
    rw [← sin_pi_sub, ← sin_pi_div_four]
    apply sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith
    · rw [hx]
      nlinarith
    · rw [hx]
      nlinarith
  nlinarith

/-! ## The upper bound -/

lemma cond1 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    4 * (-1) * √((1:ℕ):ℝ) + c < 0 ∧ -4 * (-1) * √((1:ℕ):ℝ) - 8 * 1 + c < 0 ∧
    (2 * √((1:ℕ):ℝ) * (1 - 3/2) - 4 * (-1)) ^ 2 <
      (4 * (-1) * √((1:ℕ):ℝ) + c) * (-4 * (-1) * √((1:ℕ):ℝ) - 8 * 1 + c) := by
  simp only [Nat.cast_one, sqrt_one]
  refine ⟨by linarith, by linarith, by nlinarith⟩

lemma cond2 {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    4 * (-9/40) * √((2:ℕ):ℝ) + c < 0 ∧ -4 * (-9/40) * √((2:ℕ):ℝ) - 8 * (3/10) + c < 0 ∧
    (2 * √((2:ℕ):ℝ) * (3/10 - 3/5) - 4 * (-9/40)) ^ 2 <
      (4 * (-9/40) * √((2:ℕ):ℝ) + c) * (-4 * (-9/40) * √((2:ℕ):ℝ) - 8 * (3/10) + c) := by
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  have hx2 : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [hx2]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have a1 : 4 * (-9/40) * √2 + c ≤ -0.27 := by nlinarith
  have a2 : -4 * (-9/40) * √2 - 8 * (3/10) + c ≤ -0.12 := by nlinarith
  have a3 : (2 * √2 * (3/10 - 3/5) - 4 * (-9/40)) ^ 2 ≤ 0.003 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  nlinarith

/-- For every `δ > 0`, eventually `E*_N ≤ (γ + δ)√N`. -/
theorem upper_eventually {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, findOneOpt N ≤ (((π/8 + 1/4 + δ) * √(N:ℝ) : ℝ) : EReal) := by
  set c : ℝ := 1 / (1 + δ) with hcdef
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [hcdef, div_lt_one (by linarith : (0:ℝ) < 1 + δ)]
    linarith
  obtain ⟨a1, a2, a3⟩ := cond1 hc0 hc1
  obtain ⟨b1, b2, b3⟩ := cond2 hc0 hc1.le
  have E1 := eventually_conds 1 a1 a2 a3
  have E2 := eventually_conds 2 b1 b2 b3
  have Q1 := (tendsto_Q 1 (3/2) (-1) 1).eventually
    (gt_mem_nhds (show qf (3/2) (-1) 1 (cos (√((1:ℕ):ℝ) * (π / 4)))
      (sin (√((1:ℕ):ℝ) * (π / 4))) < 1/4 + δ/4 by rw [Q1_limit]; linarith))
  have Q2 := (tendsto_Q 2 (3/5) (-9/40) (3/10)).eventually
    (gt_mem_nhds (show qf (3/5) (-9/40) (3/10) (cos (√((2:ℕ):ℝ) * (π / 4)))
      (sin (√((2:ℕ):ℝ) * (π / 4))) < 1/4 + δ/4 by linarith [Q2_limit]))
  filter_upwards [E1, E2, Q1, Q2, eventually_ge_atTop 16] with N e1 e2 q1 q2 hN
  have hN0 : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr hN'
  have hT : (T1 N : ℝ) ≤ π * √(N:ℝ) / 8 := Nat.floor_le (by positivity)
  have hσ1 : ∀ t < T1 N, sch N (T1 N) t = -1 := fun t ht => by simp [sch, ht]
  -- the bound for one orbit
  have key : ∀ k : ℕ, (k = 1 ∨ k = 2) → ∃ a : ℝ, HasSum (rcost N k (sch N (T1 N))) a ∧
      a ≤ (π/8 + 1/4 + δ) * √(N:ℝ) := by
    intro k hk
    have hkN : k ≤ N := by omega
    have hQ : ∀ {p q r : ℝ}, qf p q r (cos ((2 * (T1 N : ℕ) + 1 : ℝ) * th N k))
        (sin ((2 * (T1 N : ℕ) + 1 : ℝ) * th N k)) ≤ 1/4 + δ/4 →
        qf p q r (vx N k (sch N (T1 N)) (T1 N)) (vy N k (sch N (T1 N)) (T1 N)) ≤
          1/4 + δ/4 := by
      intro p q r h
      obtain ⟨ix, iy⟩ := phase1 hN0 hkN hσ1 (T1 N) le_rfl
      rw [ix, iy]
      exact h
    have fin : ∀ {p q r : ℝ}, (∃ a : ℝ, HasSum (rcost N k (sch N (T1 N))) a ∧
        a ≤ T1 N + √(N:ℝ) * qf p q r (vx N k (sch N (T1 N)) (T1 N))
          (vy N k (sch N (T1 N)) (T1 N)) / c) →
        qf p q r (vx N k (sch N (T1 N)) (T1 N)) (vy N k (sch N (T1 N)) (T1 N)) ≤ 1/4 + δ/4 →
        ∃ a : ℝ, HasSum (rcost N k (sch N (T1 N))) a ∧ a ≤ (π/8 + 1/4 + δ) * √(N:ℝ) := by
      intro p q r ⟨a, ha, hab⟩ hq
      refine ⟨a, ha, hab.trans ?_⟩
      have h1 : √(N:ℝ) * qf p q r (vx N k (sch N (T1 N)) (T1 N))
          (vy N k (sch N (T1 N)) (T1 N)) / c ≤ √(N:ℝ) * (1/4 + δ/4) * (1 + δ) := by
        rw [hcdef, div_div_eq_mul_div, div_one]
        have := mul_le_mul_of_nonneg_left hq hsN.le
        exact mul_le_mul_of_nonneg_right this (by linarith)
      have h2 : √(N:ℝ) * (1/4 + δ/4) * (1 + δ) ≤ √(N:ℝ) * (1/4 + δ) := by
        have h3 : (1/4 + δ/4) * (1 + δ) ≤ 1/4 + δ := by nlinarith
        calc √(N:ℝ) * (1/4 + δ/4) * (1 + δ) = √(N:ℝ) * ((1/4 + δ/4) * (1 + δ)) := by ring
          _ ≤ √(N:ℝ) * (1/4 + δ) := mul_le_mul_of_nonneg_left h3 hsN.le
      have h4 : (T1 N : ℝ) ≤ π * √(N:ℝ) / 8 := hT
      linarith
    rcases hk with rfl | rfl
    · exact fin (cost_bound hN hkN (by norm_num) (by norm_num) hc0 e1.1 e1.2.1 e1.2.2)
        (hQ q1.le)
    · exact fin (cost_bound hN hkN (by norm_num) (by norm_num) hc0 e2.1 e2.2.1 e2.2.2)
        (hQ q2.le)
  exact findOneOpt_le hN0 (sch_range hN (T1 N)) key

/-- `E*_N` is eventually finite and `E*_N/√N → γ = π/8 + 1/4`. -/
theorem findOne_limit :
    (∀ᶠ N : ℕ in atTop, findOneOpt N ≠ ⊤) ∧
    Tendsto (fun N : ℕ => (findOneOpt N).toReal / √(N:ℝ)) atTop (𝓝 (π/8 + 1/4)) := by
  constructor
  · filter_upwards [upper_eventually one_pos le_rfl] with N h
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := min (ε / 2) 1 with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp
      (((upper_eventually hδ0 hδ1).and (findOneOpt_eventually hδ0)).and (eventually_gt_atTop 0))
    refine ⟨N0, fun N hN => ?_⟩
    obtain ⟨⟨hu, hl⟩, hpos⟩ := hN0 N hN
    have hsN : 0 < √(N:ℝ) := sqrt_pos.mpr (by exact_mod_cast hpos)
    have hne : findOneOpt N ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hu
    have hnb : findOneOpt N ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hl
    have e := EReal.coe_toReal hne hnb
    rw [← e] at hu hl
    have hu' := EReal.coe_le_coe_iff.mp hu
    have hl' := EReal.coe_le_coe_iff.mp hl
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : π/8 + 1/4 - δ ≤ (findOneOpt N).toReal / √(N:ℝ) := by
        rw [le_div_iff₀ hsN]
        exact hl'
      linarith
    · have : (findOneOpt N).toReal / √(N:ℝ) ≤ π/8 + 1/4 + δ := by
        rw [div_le_iff₀ hsN]
        exact hu'
      linarith

end Paper.OneTwo.Upper
