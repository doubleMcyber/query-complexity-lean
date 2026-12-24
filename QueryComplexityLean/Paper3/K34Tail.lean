import QueryComplexityLean.Paper3.K34Assemble
import QueryComplexityLean.Paper3.K34Value

/-!
# thm:k34, the tail N ≥ 10^5: reduction of K = 3 to one inequality on `Coeff.J`

For K = 3 and N ≥ 10^5 the rounded switch `shift 3 u` (u = 1/√N) satisfies the interior
conditions of `Paper3.Coeff.frame_link` with explicit bounds, so the tail for K = 3 follows
from `Gap3`, an inequality on the two-phase cost `Coeff.J` alone. For K = 4 the two-phase
cost exceeds V_4 √N at some N (the paper uses one partial round), so `Gap4` keeps the
depth form. `tail_of_gaps` combines both into `Tail34`.
-/

open Real

noncomputable section

namespace Paper3.K34

open Paper3.Finite Paper3.Coeff

/-- Remaining analytic gap for K = 3: the two-phase cost at the rounded switch is at most
V_3 √N for every N ≥ 10^5 divisible by 3. -/
def Gap3 : Prop := ∀ N : ℕ, 100000 ≤ N → 3 ∣ N →
  J 3 (cos (shift 3 (1/√(N:ℝ)))) (1/√(N:ℝ)) ≤ Coeff.V 3 * √(N:ℝ)

/-- Remaining gap for K = 4: a depth at most ⌈V_4 √N⌉ for every N ≥ 10^5 divisible by 4. -/
def Gap4 : Prop := ∀ N : ℕ, 100000 ≤ N → 4 ∣ N →
  ∃ T ∈ depths (4:ℕ) N, T ≤ ⌈top34 (4:ℕ) N⌉₊

lemma top34_large {k : ℝ} {N : ℕ} (hN : 100000 ≤ N) : top34 k N = Coeff.V k * √(N:ℝ) := by
  unfold top34
  rw [if_neg]
  rintro ⟨-, h⟩
  have : (100000:ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma xstar3_bounds : (42:ℝ)/100 ≤ arccos (Cstar 3) ∧ arccos (Cstar 3) ≤ 43/100 := by
  have hc2 : (Cstar 3)^2 = 5/6 := by rw [(starData (by norm_num)).2]; norm_num [Xstar]
  have hc0 : 0 ≤ Cstar 3 := Real.sqrt_nonneg _
  rw [arccos_eq_arcsin hc0]
  have hy0 : 0 ≤ √(1-Cstar 3^2) := Real.sqrt_nonneg _
  have hy2 : √(1-Cstar 3^2)^2 = 1/6 := by rw [sq_sqrt (by rw [hc2]; norm_num), hc2]; norm_num
  refine ⟨le_arcsin_of (by norm_num) (by norm_num) hy0 hy2 (by norm_num) (by norm_num [sinU])
    (by norm_num [sinU]), ?_⟩
  rw [arcsin_le_iff_le_sin ⟨by nlinarith, by nlinarith⟩
    ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩]
  have hs := sin_ge_sub_cube (show (0:ℝ) ≤ 43/100 by norm_num)
  have : √(1-Cstar 3^2) ≤ 43/100 - (43/100)^3/6 :=
    calc √(1-Cstar 3^2) ≤ √((43/100 - (43/100)^3/6)^2) :=
          Real.sqrt_le_sqrt (by rw [hc2]; norm_num)
      _ = 43/100 - (43/100)^3/6 := Real.sqrt_sq (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
/-- The K = 3 tail from `Gap3`. -/
theorem tail3_of_gap3 (h : Gap3) (N : ℕ) (hN : 100000 ≤ N) (hd : 3 ∣ N) :
    ∃ T ∈ depths (3:ℕ) N, T ≤ ⌈top34 (3:ℕ) N⌉₊ := by
  have hN' : (100000:ℝ) ≤ N := by exact_mod_cast hN
  have hsN : (316:ℝ) ≤ √(N:ℝ) := by
    have : √((316:ℝ)^2) ≤ √(N:ℝ) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  set u : ℝ := 1/√(N:ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1/316 := one_div_le_one_div_of_le (by norm_num) hsN
  set θ := arcsin u with hθdef
  have hθ0 : 0 < θ := arcsin_pos.mpr hu0
  have hθ2 : θ ≤ π/2 := arcsin_le_pi_div_two u
  have hθu : θ ≤ 2*u := by
    have h1 := mul_le_sin hθ0.le hθ2
    rw [sin_arcsin (by linarith) (by linarith)] at h1
    have h3 : θ ≤ u*(π/2) :=
      calc θ = 2/π*θ*(π/2) := by field_simp
        _ ≤ u*(π/2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith [pi_le_four]
  set x := shift 3 u with hxdef
  have hr := rounding 3 hu0
  rw [← hxdef, ← hθdef, abs_le] at hr
  obtain ⟨hx1, hx2⟩ := xstar3_bounds
  have hc2 : (Cstar 3)^2 = 5/6 := by rw [(starData (by norm_num)).2]; norm_num [Xstar]
  have hc0 : 0 ≤ Cstar 3 := Real.sqrt_nonneg _
  have hcl : (9128:ℝ)/10000 ≤ Cstar 3 := by nlinarith only [hc2, hc0]
  have hch : Cstar 3 ≤ (913:ℝ)/1000 := by nlinarith only [hc2, hc0]
  set c := cos x with hcdef
  have hcc : |c - Cstar 3| ≤ θ := by
    have := abs_cos_sub_cos_le x (arccos (Cstar 3))
    rw [cos_arccos (by linarith) (by linarith)] at this
    exact this.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_le] at hcc
  have hcL : (906:ℝ)/1000 ≤ c := by linarith
  have hcH : c ≤ (92:ℝ)/100 := by linarith
  have hs3 : √(3:ℝ) ≤ 2 := by
    rw [show (2:ℝ) = √(2^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hu2 : u^2 ≤ 1/99856 := by
    have := mul_le_mul hu1 hu1 hu0.le (by norm_num)
    nlinarith only [this]
  -- the interior conditions
  set a := √(1-3*u^2) with hadef
  have ha2 : a^2 = 1-3*u^2 := sq_sqrt (by nlinarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha : (99:ℝ)/100 ≤ a := by nlinarith only [ha2, ha0, hu2]
  set b := √(R 3 c - 3*u^2) with hbdef
  have hR : R 3 c - 3*u^2 = 3 - 2*c^2 - 3*u^2 := by unfold R; ring
  have hc2' : c^2 ≤ (8464:ℝ)/10000 := by nlinarith only [hcH, hcL]
  have hRpos : 0 < R 3 c - 3*u^2 := by rw [hR]; nlinarith only [hc2', hu2]
  have hb2 : b^2 = 3 - 2*c^2 - 3*u^2 := by rw [hbdef, sq_sqrt hRpos.le, hR]
  have hb0 : 0 < b := Real.sqrt_pos.mpr hRpos
  have hbH : b ≤ 2 := by nlinarith only [hb2, hb0, hu2, hcL]
  have hbL : (11:ℝ)/10 ≤ b := by nlinarith only [hb2, hb0, hu2, hc2']
  have hint : Interior 3 c u := by
    refine ⟨hu0, by linarith, by nlinarith only [mul_le_mul_of_nonneg_right hs3 hu0.le, hu1], hRpos, ?_, ?_⟩
    · show √3*u ≤ c*√(1-3*u^2)/√(R 3 c-3*u^2)
      rw [← hadef, ← hbdef, le_div_iff₀ hb0]
      nlinarith only [mul_le_mul hs3 hbH hb0.le (by norm_num : (0:ℝ) ≤ 2), hu1, hu0, hcL, ha, ha0,
        hb0]
    · show (3-2)*c/(2*√(R 3 c-3*u^2)) ≤ √(1-3*u^2)
      rw [← hadef, ← hbdef, div_le_iff₀ (by positivity)]
      nlinarith only [hcH, ha, hbL, ha0, hb0]
  have hx0 : 0 ≤ x := by linarith
  have hxπ : x + θ ≤ π/2 := by linarith [pi_gt_three]
  have ht : 2*(index 3 u:ℝ)*θ = x + θ := by rw [hxdef]; unfold shift; ring
  obtain ⟨hv, hJ⟩ := frame_link (k := 3) (by norm_num) hint hx0 hxπ ht
  have hcert : certificate 3 N (top34 3 N) := by
    refine ⟨index 3 u, hv, ?_⟩
    rw [top34_large hN]
    exact (le_of_eq hJ).trans (h N hN hd)
  have h3N : (3:ℝ) < N := by linarith
  obtain ⟨hne, -, hle⟩ := upper_data (by norm_num) h3N (Or.inl hcert)
  have e : ((3:ℕ):ℝ) = 3 := by norm_num
  rw [e]
  exact ⟨_, Nat.sInf_mem hne, hle⟩

/-- The tail hypothesis of `k34_of_tail` from the two remaining gaps. -/
theorem tail_of_gaps (h3 : Gap3) (h4 : Gap4) : Tail34 := by
  intro K n hs hn
  rcases hs with ⟨rfl, -, hd⟩ | ⟨rfl, -, hd⟩
  · exact tail3_of_gap3 h3 n hn hd
  · exact h4 n hn hd

end Paper3.K34
