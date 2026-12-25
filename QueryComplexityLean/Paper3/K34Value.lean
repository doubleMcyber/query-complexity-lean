import QueryComplexityLean.Paper3.Checks

/-!
# thm:k34, rational lower bounds on V_3 and V_4

`V k = tau k (Cstar k)` has the closed form `closedform`. For K = 3 and K = 4 every
arcsin argument is the square root of a rational number, and each arcsin is bounded
below through an upper Taylor bound for `sin` (from `Complex.exp_bound` with twelve
terms). The results are `V3_lower : 0.5907744 ≤ V 3` and `V4_lower : 0.6154796 ≤ V 4`.
-/

open Real Finset

noncomputable section

namespace Paper3.K34

open Paper3 Paper3.Coeff

/-- An upper bound for `sin` on [0,1]: the Taylor polynomial of degree 11 plus the
remainder bound of `Complex.exp_bound` with n = 12. -/
def sinU (x : ℝ) : ℝ :=
  x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^12*(13/(479001600*12))

lemma complex_sin_bound {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800)‖ ≤
      ‖x‖^12 * (13/(479001600*12)) :=
  calc
    ‖Complex.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800)‖ =
        ‖(Complex.exp (-x * Complex.I) - ∑ m ∈ range 12, (-x * Complex.I) ^ m / m.factorial) *
            Complex.I / 2 -
         (Complex.exp (x * Complex.I) - ∑ m ∈ range 12, (x * Complex.I) ^ m / m.factorial) *
            Complex.I / 2‖ := by
      simp [Complex.sin, field, Finset.sum_range_succ, Nat.factorial]
      grind [Complex.I_sq, two_ne_zero]
    _ ≤ ‖Complex.exp (-x * Complex.I) - ∑ m ∈ range 12, (-x * Complex.I) ^ m / m.factorial‖ / 2 +
        ‖Complex.exp (x * Complex.I) - ∑ m ∈ range 12, (x * Complex.I) ^ m / m.factorial‖ / 2 := by
      grw [norm_sub_le]
      simp
    _ ≤ ‖-x * Complex.I‖ ^ 12 * (Nat.succ 12 * (Nat.factorial 12 * (12 : ℕ) : ℝ)⁻¹) / 2 +
        ‖x * Complex.I‖ ^ 12 * (Nat.succ 12 * (Nat.factorial 12 * (12 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [Complex.exp_bound (by simpa) (by simp), Complex.exp_bound (by simpa) (by simp)]
    _ = ‖x‖^12 * (13/(479001600*12)) := by
      rw [show ‖-x * Complex.I‖ = ‖x‖ by simp, show ‖x * Complex.I‖ = ‖x‖ by simp]
      norm_num [Nat.factorial]
      all_goals ring

lemma sin_le_sinU {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : sin x ≤ sinU x := by
  have h : |sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800)| ≤
      |x|^12 * (13/(479001600*12)) := by
    simpa [← Complex.ofReal_sin, ← Real.norm_eq_abs, ← Complex.norm_real] using
      complex_sin_bound (x := (x:ℂ)) (by simpa [abs_of_nonneg h0] using h1)
  rw [abs_of_nonneg h0] at h
  unfold sinU
  linarith [(abs_le.mp h).2]

/-- A lower bound for `arcsin y` from the rational square y² = r. -/
lemma le_arcsin_of {a y r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hy0 : 0 ≤ y) (hy : y^2 = r)
    (hr : r ≤ 1) (hs0 : 0 ≤ sinU a) (hs : sinU a ^ 2 ≤ r) : a ≤ arcsin y := by
  have hy1 : y ≤ 1 := by nlinarith
  have hsy : sinU a ≤ y := by
    by_contra hc
    have hc := not_le.mp hc
    have := mul_self_lt_mul_self hy0 hc
    nlinarith
  rw [le_arcsin_iff_sin_le ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
    ⟨by linarith, hy1⟩]
  exact (sin_le_sinU ha0 ha1).trans hsy

lemma V_closed {k : ℝ} (hk : 2 ≤ k) :
    Coeff.V k = arccos (Cstar k)/2 + 1/(2*√k) *
      (arcsin (Cstar k/√(R k (Cstar k))) + arcsin ((k-2)*Cstar k/(2*√(R k (Cstar k))))) :=
  closedform hk (starData hk).1

theorem V4_lower : (6154796:ℝ)/10^7 ≤ Coeff.V 4 := by
  have hc2 : (Cstar 4)^2 = 2/3 := by rw [(starData (by norm_num)).2]; norm_num [Xstar]
  have hc0 : 0 ≤ Cstar 4 := Real.sqrt_nonneg _
  have hR : R 4 (Cstar 4) = 2 := by simp only [R, hc2]; norm_num
  have hs4 : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [V_closed (by norm_num), arccos_eq_arcsin hc0, hs4, hR]
  have ha : ∀ y : ℝ, 0 ≤ y → y^2 = 1/3 → (6154796:ℝ)/10^7 ≤ arcsin y := fun y h0 h2 =>
    le_arcsin_of (by norm_num) (by norm_num) h0 h2 (by norm_num) (by norm_num [sinU])
      (by norm_num [sinU])
  have h0 := ha (√(1-Cstar 4^2)) (Real.sqrt_nonneg _)
    (by rw [sq_sqrt (by rw [hc2]; norm_num), hc2]; norm_num)
  have h1 := ha (Cstar 4/√2) (by positivity)
    (by rw [div_pow, sq_sqrt (by norm_num), hc2]; norm_num)
  have h2 := ha ((4-2)*Cstar 4/(2*√2)) (by positivity)
    (by rw [div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), hc2]; norm_num)
  linarith

theorem V3_lower : (5907744:ℝ)/10^7 ≤ Coeff.V 3 := by
  have hc2 : (Cstar 3)^2 = 5/6 := by rw [(starData (by norm_num)).2]; norm_num [Xstar]
  have hc0 : 0 ≤ Cstar 3 := Real.sqrt_nonneg _
  have hR : R 3 (Cstar 3) = 4/3 := by simp only [R, hc2]; norm_num
  rw [V_closed (by norm_num), arccos_eq_arcsin hc0, hR]
  have h0 : (42053430:ℝ)/10^8 ≤ arcsin (√(1-Cstar 3^2)) :=
    le_arcsin_of (by norm_num) (by norm_num) (Real.sqrt_nonneg _)
      (by rw [sq_sqrt (by rw [hc2]; norm_num), hc2]; norm_num : √(1-Cstar 3^2)^2 = 1/6)
      (by norm_num) (by norm_num [sinU]) (by norm_num [sinU])
  have h1 : (91173826:ℝ)/10^8 ≤ arcsin (Cstar 3/√(4/3)) :=
    le_arcsin_of (by norm_num) (by norm_num) (by positivity)
      (by rw [div_pow, sq_sqrt (by norm_num), hc2]; norm_num : (Cstar 3/√(4/3))^2 = 5/8)
      (by norm_num) (by norm_num [sinU]) (by norm_num [sinU])
  have h2 : (40637776:ℝ)/10^8 ≤ arcsin ((3-2)*Cstar 3/(2*√(4/3))) :=
    le_arcsin_of (by norm_num) (by norm_num) (by positivity)
      (by rw [div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), hc2]; norm_num :
        ((3-2)*Cstar 3/(2*√(4/3)))^2 = 5/32)
      (by norm_num) (by norm_num [sinU]) (by norm_num [sinU])
  have hs3 : √(3:ℝ) ≤ 17320509/10^7 :=
    calc √(3:ℝ) ≤ √((17320509/10^7)^2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 17320509/10^7 := Real.sqrt_sq (by norm_num)
  have hs3' : 0 < √(3:ℝ) := by positivity
  have hq : 1/(2*(17320509/10^7:ℝ)) ≤ 1/(2*√3) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsum : (0:ℝ) ≤ (91173826:ℝ)/10^8 + 40637776/10^8 := by norm_num
  have := mul_le_mul hq (add_le_add h1 h2) hsum (by positivity)
  nlinarith

end Paper3.K34
