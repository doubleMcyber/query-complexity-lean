import QueryComplexityLean.Paper3.K34Tail

/-!
# The K = 3 tail inequality `Gap3`

For N ≥ 10^5 (so u = 1/√N ≤ 1/316) the two-phase cost `J 3 (cos x) u` at the rounded
switch x = `shift 3 u` is at most V_3/u. The argument is an explicit second-order bound:

* `Paper3.Coeff.estimate` (explicit constant `remConst`): u·J = mainTime(c,u²) − u²·loss + O(u⁴);
* `T3_quad`: mainTime(c,0) ≤ V_3 + (227/200)(c − c*)² on 0.9115 ≤ c ≤ 0.9143, by the mean
  value theorem, since T3'(y) = 6(y − c*)(y + c*)/(2B(1 + 2AB)) vanishes at c* = √(5/6);
* `phase3_z`: the phase grows by at most z/100 in z = u² (its z-derivative nearly cancels);
* `phase3_lower`: the phase is at least 1.3, so loss ≥ 0.222;
* |cos x − c*| ≤ 0.4115·arcsin u from the rounding of the switch.
-/

open Real Set

noncomputable section

namespace Paper3.K34

open Paper3.Finite Paper3.Coeff

/-- `mainTime 3 (s,0)`, written out. -/
def T3 (s : ℝ) : ℝ :=
  arccos s/2 + (arcsin (s/√(3-2*s^2)) + arcsin (s/(2*√(3-2*s^2))))/(2*√3)

lemma mainTime_zero3 (s : ℝ) : mainTime 3 (s,0) = T3 s := by
  simp only [mainTime, phase, R, T3]
  norm_num

lemma hasDerivAt_quad (a b s : ℝ) : HasDerivAt (fun y : ℝ => a - b*y^2) (-(2*b*s)) s := by
  convert ((hasDerivAt_pow 2 s).const_mul b).const_sub a using 1
  norm_num
  ring

lemma T3_deriv {s : ℝ} (h0 : 0 < s) (h1 : s^2 < 1) :
    HasDerivAt T3 (-1/(2*√(1-s^2)) + 1/(2*√(1-s^2)*(3-2*s^2))
      + 1/(2*√(4-3*s^2)*(3-2*s^2))) s := by
  have hR : 0 < 3-2*s^2 := by linarith
  have hA : 0 < 1-s^2 := by linarith
  have hB : 0 < 4-3*s^2 := by linarith
  have hr0 : 0 < √(3-2*s^2) := Real.sqrt_pos.mpr hR
  have hr2 : √(3-2*s^2)^2 = 3-2*s^2 := Real.sq_sqrt hR.le
  have hA0 : 0 < √(1-s^2) := Real.sqrt_pos.mpr hA
  have hA2 : √(1-s^2)^2 = 1-s^2 := Real.sq_sqrt hA.le
  have hB0 : 0 < √(4-3*s^2) := Real.sqrt_pos.mpr hB
  have hB2 : √(4-3*s^2)^2 = 4-3*s^2 := Real.sq_sqrt hB.le
  have h30 : 0 < √(3:ℝ) := by positivity
  have h32 : √(3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have dr : HasDerivAt (fun y : ℝ => √(3-2*y^2)) (-(2*2*s)/(2*√(3-2*s^2))) s :=
    (hasDerivAt_quad 3 2 s).sqrt hR.ne'
  have df := (hasDerivAt_id' s).div dr hr0.ne'
  have dg := (hasDerivAt_id' s).div (dr.const_mul (2:ℝ)) (by positivity)
  have e1 : 1-(s/√(3-2*s^2))^2 = (√3*√(1-s^2)/√(3-2*s^2))^2 := by
    simp only [div_pow, mul_pow]
    rw [hr2, hA2, h32, eq_div_iff hR.ne', sub_mul, div_mul_cancel₀ _ hR.ne']
    ring
  have e2 : 1-(s/(2*√(3-2*s^2)))^2 = (√3*√(4-3*s^2)/(2*√(3-2*s^2)))^2 := by
    simp only [div_pow, mul_pow]
    rw [hr2, hB2, h32, eq_div_iff (mul_pos (by norm_num) hR).ne', sub_mul,
      div_mul_cancel₀ _ (mul_pos (by norm_num) hR).ne']
    ring
  have p1 : 0 < 1-(s/√(3-2*s^2))^2 := by rw [e1]; positivity
  have p2 : 0 < 1-(s/(2*√(3-2*s^2)))^2 := by rw [e2]; positivity
  have ha := (dAsin p1).comp s df
  have hb := (dAsin p2).comp s dg
  have hc := (Real.hasDerivAt_arccos (x := s) (by linarith)
    (by intro h; rw [h] at h1; norm_num at h1)).div_const 2
  have hT := hc.add ((ha.add hb).div_const (2*√3))
  refine hT.congr_deriv ?_
  rw [e1, e2, Real.sqrt_sq (show (0:ℝ) ≤ √3*√(1-s^2)/√(3-2*s^2) by positivity),
    Real.sqrt_sq (show (0:ℝ) ≤ √3*√(4-3*s^2)/(2*√(3-2*s^2)) by positivity)]
  set r := √(3-2*s^2) with hr
  set A := √(1-s^2) with hAd
  set B := √(4-3*s^2) with hBd
  set t := √(3:ℝ) with ht
  have hr' := hr0.ne'
  have hA' := hA0.ne'
  have hB' := hB0.ne'
  have ht' := h30.ne'
  calc _ = -1/(2*A) + (r^2+2*s^2)/(2*t^2*A*r^2) + (r^2+2*s^2)/(2*t^2*B*r^2) := by
        field_simp
        ring
    _ = _ := by
        rw [h32, hr2]
        field_simp
        ring

/-- The sign of T3' − (227/100)(y − c*) times (y − c*) on the box. -/
lemma T3_sign {y : ℝ} (hl : 9115/10000 ≤ y) (hh : y ≤ 9143/10000) :
    ((-1/(2*√(1-y^2)) + 1/(2*√(1-y^2)*(3-2*y^2)) + 1/(2*√(4-3*y^2)*(3-2*y^2)))
      - 227/100*(y - Cstar 3))*(y - Cstar 3) ≤ 0 := by
  have hc2 : (Cstar 3)^2 = 5/6 := by rw [(starData (by norm_num)).2]; norm_num [Xstar]
  have hc0 : 0 ≤ Cstar 3 := Real.sqrt_nonneg _
  have hcH : Cstar 3 ≤ 91288/100000 := by nlinarith only [hc2, hc0]
  have hy2 : y^2 ≤ (9143/10000)^2 := by nlinarith only [hl, hh]
  have hy2l : (9115/10000)^2 ≤ y^2 := by nlinarith only [hl, hh]
  set A := √(1-y^2) with hAd
  set B := √(4-3*y^2) with hBd
  set D := -1/(2*A) + 1/(2*A*(3-2*y^2)) + 1/(2*B*(3-2*y^2)) with hD
  set cs := Cstar 3 with hcs
  have hA2 : A^2 = 1-y^2 := Real.sq_sqrt (by nlinarith only [hy2])
  have hB2 : B^2 = 4-3*y^2 := Real.sq_sqrt (by nlinarith only [hy2])
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAl : 405/1000 ≤ A := by nlinarith only [hA2, hA0, hy2]
  have hBl : 12215/10000 ≤ B := by nlinarith only [hB2, hB0, hy2]
  have hR : 0 < 3-2*y^2 := by nlinarith only [hy2]
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have h1 : D*(2*A*B*(3-2*y^2)) = -B*(3-2*y^2) + B + A := by
    rw [hD]
    field_simp
  have h2 : A*(D*(2*B*(1+2*A*B)) - (6*y^2-5))*(3-2*y^2) = 0 := by
    linear_combination (1+2*A*B) * h1 + (2*B + 4*A*B^2 - 4*A*(4-3*y^2)) * hA2 - 4*A^3 * hB2
  have hDM : D*(2*B*(1+2*A*B)) = 6*y^2-5 := by
    rcases mul_eq_zero.mp h2 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hApos.ne'
      · linarith
    · exact absurd h hR.ne'
  set M := 2*B*(1+2*A*B) with hM
  have hAB : 405/1000*(12215/10000) ≤ A*B := mul_le_mul hAl hBl (by norm_num) hA0
  have hMl : 2*(12215/10000)*(1+2*(405/1000*(12215/10000))) ≤ M := by
    rw [hM]
    have := mul_le_mul hBl (show 1+2*(405/1000*(12215/10000)) ≤ 1+2*A*B by linarith)
      (by norm_num) hB0
    linarith
  have hMpos : 0 < M := by linarith
  have key : (D - 227/100*(y-cs))*(y-cs)*M = (y-cs)^2*(6*(y+cs) - 227/100*M) := by
    linear_combination (y-cs) * hDM + 6*(y-cs) * hc2
  have hneg : 6*(y+cs) - 227/100*M ≤ 0 := by linarith
  have hprod : (D - 227/100*(y-cs))*(y-cs)*M ≤ 0*M := by
    rw [key, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
  exact le_of_mul_le_mul_right hprod hMpos

lemma T3_quad {c : ℝ} (hl : 9115/10000 ≤ c) (hh : c ≤ 9143/10000) :
    T3 c ≤ T3 (Cstar 3) + 227/200*(c - Cstar 3)^2 := by
  have hc2 : (Cstar 3)^2 = 5/6 := by rw [(starData (by norm_num)).2]; norm_num [Xstar]
  have hc0 : 0 ≤ Cstar 3 := Real.sqrt_nonneg _
  have hcL : 91287/100000 ≤ Cstar 3 := by nlinarith only [hc2, hc0]
  have hcH : Cstar 3 ≤ 91288/100000 := by nlinarith only [hc2, hc0]
  set cs := Cstar 3 with hcs
  have hd : ∀ y : ℝ, 9115/10000 ≤ y → y ≤ 9143/10000 →
      HasDerivAt (fun y => T3 y - 227/200*(y-cs)^2)
        ((-1/(2*√(1-y^2)) + 1/(2*√(1-y^2)*(3-2*y^2)) + 1/(2*√(4-3*y^2)*(3-2*y^2)))
          - 227/100*(y-cs)) y := by
    intro y h1 h2
    have hq := ((hasDerivAt_pow 2 (y-cs)).comp y ((hasDerivAt_id' y).sub_const cs)).const_mul
      (227/200:ℝ)
    refine ((T3_deriv (by linarith) (by nlinarith)).sub hq).congr_deriv ?_
    norm_num
    ring
  rcases lt_trichotomy c cs with hlt | heq | hgt
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun y => T3 y - 227/200*(y-cs)^2)
      (fun y => (-1/(2*√(1-y^2)) + 1/(2*√(1-y^2)*(3-2*y^2)) + 1/(2*√(4-3*y^2)*(3-2*y^2)))
          - 227/100*(y-cs)) hlt
      (fun y hy => (hd y (by linarith [hy.1]) (by linarith [hy.2])).continuousAt.continuousWithinAt)
      (fun y hy => hd y (by linarith [hy.1]) (by linarith [hy.2]))
    have hs := T3_sign (y := ξ) (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [← hcs] at hs
    have hξc : ξ - cs < 0 := by linarith [hξ.2]
    have hF : 0 ≤ (-1/(2*√(1-ξ^2)) + 1/(2*√(1-ξ^2)*(3-2*ξ^2)) + 1/(2*√(4-3*ξ^2)*(3-2*ξ^2)))
          - 227/100*(ξ-cs) := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos_of_neg_of_neg hn hξc]
    rw [hξe, le_div_iff₀ (by linarith)] at hF
    nlinarith
  · rw [heq]; simp
  · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun y => T3 y - 227/200*(y-cs)^2)
      (fun y => (-1/(2*√(1-y^2)) + 1/(2*√(1-y^2)*(3-2*y^2)) + 1/(2*√(4-3*y^2)*(3-2*y^2)))
          - 227/100*(y-cs)) hgt
      (fun y hy => (hd y (by linarith [hy.1]) (by linarith [hy.2])).continuousAt.continuousWithinAt)
      (fun y hy => hd y (by linarith [hy.1]) (by linarith [hy.2]))
    have hs := T3_sign (y := ξ) (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [← hcs] at hs
    have hξc : 0 < ξ - cs := by linarith [hξ.1]
    have hF : (-1/(2*√(1-ξ^2)) + 1/(2*√(1-ξ^2)*(3-2*ξ^2)) + 1/(2*√(4-3*ξ^2)*(3-2*ξ^2)))
          - 227/100*(ξ-cs) ≤ 0 := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos hn hξc]
    rw [hξe, div_le_iff₀ (by linarith)] at hF
    nlinarith

lemma phase3_eq (c z : ℝ) : phase 3 c z =
    arcsin (c*√(1-3*z)/√(3-2*c^2-3*z)) + arcsin (c/(2*√(3-2*c^2-3*z))) := by
  simp only [phase, R]
  norm_num

lemma phase3_deriv {c z : ℝ} (hc0 : 0 < c) (hc : c ≤ 9143/10000) (_hz0 : 0 ≤ z)
    (hz : z ≤ 1/99856) :
    HasDerivAt (fun w => arcsin (c*√(1-3*w)/√(3-2*c^2-3*w)) + arcsin (c/(2*√(3-2*c^2-3*w))))
      (3*c*(c^2-1)/(√3*√(1-c^2)*√(1-z)*√(1-3*z)*(3-2*c^2-3*z))
        + 3*c/(2*√3*√(4-3*c^2-4*z)*(3-2*c^2-3*z))) z := by
  have hc2 : c^2 ≤ (9143/10000)^2 := by nlinarith only [hc0, hc]
  have hP : 0 < 1-3*z := by linarith
  have hQ : 0 < 3-2*c^2-3*z := by nlinarith only [hc2, hz]
  have hA : 0 < 1-c^2 := by nlinarith only [hc2]
  have hW : 0 < 1-z := by linarith
  have hE : 0 < 4-3*c^2-4*z := by nlinarith only [hc2, hz]
  have hP0 : 0 < √(1-3*z) := Real.sqrt_pos.mpr hP
  have hP2 : √(1-3*z)^2 = 1-3*z := Real.sq_sqrt hP.le
  have hQ0 : 0 < √(3-2*c^2-3*z) := Real.sqrt_pos.mpr hQ
  have hQ2 : √(3-2*c^2-3*z)^2 = 3-2*c^2-3*z := Real.sq_sqrt hQ.le
  have hA0 : 0 < √(1-c^2) := Real.sqrt_pos.mpr hA
  have hA2 : √(1-c^2)^2 = 1-c^2 := Real.sq_sqrt hA.le
  have hW0 : 0 < √(1-z) := Real.sqrt_pos.mpr hW
  have hW2 : √(1-z)^2 = 1-z := Real.sq_sqrt hW.le
  have hE0 : 0 < √(4-3*c^2-4*z) := Real.sqrt_pos.mpr hE
  have hE2 : √(4-3*c^2-4*z)^2 = 4-3*c^2-4*z := Real.sq_sqrt hE.le
  have h30 : 0 < √(3:ℝ) := by positivity
  have h32 : √(3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have dP : HasDerivAt (fun w : ℝ => √(1-3*w)) (-(3*1)/(2*√(1-3*z))) z :=
    (((hasDerivAt_id' z).const_mul (3:ℝ)).const_sub (1:ℝ)).sqrt hP.ne'
  have dQ : HasDerivAt (fun w : ℝ => √(3-2*c^2-3*w)) (-(3*1)/(2*√(3-2*c^2-3*z))) z :=
    (((hasDerivAt_id' z).const_mul (3:ℝ)).const_sub (3-2*c^2)).sqrt hQ.ne'
  have da := (dP.const_mul c).div dQ hQ0.ne'
  have db := (hasDerivAt_const z c).div (dQ.const_mul (2:ℝ)) (by positivity)
  have ea : 1-(c*√(1-3*z)/√(3-2*c^2-3*z))^2
      = (√3*√(1-c^2)*√(1-z)/√(3-2*c^2-3*z))^2 := by
    simp only [div_pow, mul_pow]
    rw [hP2, hQ2, hA2, hW2, h32, eq_div_iff hQ.ne', sub_mul, div_mul_cancel₀ _ hQ.ne']
    ring
  have eb : 1-(c/(2*√(3-2*c^2-3*z)))^2 = (√3*√(4-3*c^2-4*z)/(2*√(3-2*c^2-3*z)))^2 := by
    simp only [div_pow, mul_pow]
    rw [hQ2, hE2, h32, eq_div_iff (mul_pos (by norm_num) hQ).ne', sub_mul,
      div_mul_cancel₀ _ (mul_pos (by norm_num) hQ).ne']
    ring
  have pa : 0 < 1-(c*√(1-3*z)/√(3-2*c^2-3*z))^2 := by rw [ea]; positivity
  have pb : 0 < 1-(c/(2*√(3-2*c^2-3*z)))^2 := by rw [eb]; positivity
  have ha := (dAsin pa).comp z da
  have hb := (dAsin pb).comp z db
  refine (ha.add hb).congr_deriv ?_
  rw [ea, eb, Real.sqrt_sq (show (0:ℝ) ≤ √3*√(1-c^2)*√(1-z)/√(3-2*c^2-3*z) by positivity),
    Real.sqrt_sq (show (0:ℝ) ≤ √3*√(4-3*c^2-4*z)/(2*√(3-2*c^2-3*z)) by positivity)]
  set P := √(1-3*z) with hPd
  set Q := √(3-2*c^2-3*z) with hQd
  set A := √(1-c^2) with hAd
  set W := √(1-z) with hWd
  set E := √(4-3*c^2-4*z) with hEd
  set t := √(3:ℝ) with ht
  have hP' := hP0.ne'
  have hQ' := hQ0.ne'
  have hA' := hA0.ne'
  have hW' := hW0.ne'
  have hE' := hE0.ne'
  have ht' := h30.ne'
  calc _ = Q/(t*A*W)*((3*c/2)*(P^2-Q^2)/(P*Q*Q^2)) + 2*Q/(t*E)*(3*c/(4*Q*Q^2)) := by
        field_simp
        ring
    _ = _ := by
        rw [hP2, hQ2]
        field_simp
        ring

lemma phase3_dle {c z : ℝ} (hl : 9115/10000 ≤ c) (hh : c ≤ 9143/10000) (hz0 : 0 ≤ z)
    (hz : z ≤ 1/99856) :
    3*c*(c^2-1)/(√3*√(1-c^2)*√(1-z)*√(1-3*z)*(3-2*c^2-3*z))
      + 3*c/(2*√3*√(4-3*c^2-4*z)*(3-2*c^2-3*z)) ≤ 1/100 := by
  have hc2 : c^2 ≤ (9143/10000)^2 := by nlinarith only [hl, hh]
  have hP : 0 < 1-3*z := by linarith
  have hQ : 1328/1000 ≤ 3-2*c^2-3*z := by nlinarith only [hc2, hz]
  have hA : 0 < 1-c^2 := by nlinarith only [hc2]
  have hW : 0 < 1-z := by linarith
  have hE : 0 < 4-3*c^2-4*z := by nlinarith only [hc2, hz]
  set P := √(1-3*z) with hPd
  set A := √(1-c^2) with hAd
  set W := √(1-z) with hWd
  set E := √(4-3*c^2-4*z) with hEd
  set t := √(3:ℝ) with ht
  have hP0 : 0 < P := Real.sqrt_pos.mpr hP
  have hA0 : 0 < A := Real.sqrt_pos.mpr hA
  have hW0 : 0 < W := Real.sqrt_pos.mpr hW
  have hE0 : 0 < E := Real.sqrt_pos.mpr hE
  have hA2 : A^2 = 1-c^2 := Real.sq_sqrt hA.le
  have hE2 : E^2 = 4-3*c^2-4*z := Real.sq_sqrt hE.le
  have hP1 : P ≤ 1 := by
    rw [hPd, Real.sqrt_le_one]
    linarith
  have hW1 : W ≤ 1 := by
    rw [hWd, Real.sqrt_le_one]
    linarith
  have ht0 : 0 < t := by positivity
  have htl : (1732:ℝ)/1000 ≤ t := by
    rw [ht, show (1732:ℝ)/1000 = √((1732/1000)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hAl : 405/1000 ≤ A := by nlinarith only [hA2, hA0.le, hc2]
  have hEl : 12215/10000 ≤ E := by nlinarith only [hE2, hE0.le, hc2, hz]
  have hsplit : 3*c*(c^2-1)/(t*A*W*P*(3-2*c^2-3*z)) + 3*c/(2*t*E*(3-2*c^2-3*z))
      = (3*c/(t*(3-2*c^2-3*z))) * ((c^2-1)/(A*W*P) + 1/(2*E)) := by
    field_simp
  rw [hsplit]
  have hWP : W*P ≤ 1 := by
    have := mul_le_mul hW1 hP1 hP0.le zero_le_one
    linarith
  have hx1 : (c^2-1)/(A*W*P) ≤ -A := by
    rw [div_le_iff₀ (by positivity)]
    have : c^2-1 = -A^2 := by rw [hA2]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hWP (sq_nonneg A)]
  have hx2 : 1/(2*E) ≤ 409334/1000000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hX : (c^2-1)/(A*W*P) + 1/(2*E) ≤ 44/10000 := by linarith
  have hF0 : 0 ≤ 3*c/(t*(3-2*c^2-3*z)) := by
    apply div_nonneg (by linarith)
    exact mul_nonneg ht0.le (by linarith)
  have hF1 : 3*c/(t*(3-2*c^2-3*z)) ≤ 12/10 := by
    rw [div_le_iff₀ (mul_pos ht0 (by linarith))]
    nlinarith [mul_le_mul htl hQ (by norm_num) ht0.le]
  nlinarith [mul_le_mul_of_nonneg_left hX hF0]

lemma phase3_z {c z : ℝ} (hl : 9115/10000 ≤ c) (hh : c ≤ 9143/10000) (hz0 : 0 ≤ z)
    (hz : z ≤ 1/99856) : phase 3 c z ≤ phase 3 c 0 + z/100 := by
  rw [phase3_eq, phase3_eq]
  rcases hz0.eq_or_lt with h | h
  · subst h
    norm_num
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope
    (fun w => arcsin (c*√(1-3*w)/√(3-2*c^2-3*w)) + arcsin (c/(2*√(3-2*c^2-3*w))))
    (fun w => 3*c*(c^2-1)/(√3*√(1-c^2)*√(1-w)*√(1-3*w)*(3-2*c^2-3*w))
        + 3*c/(2*√3*√(4-3*c^2-4*w)*(3-2*c^2-3*w))) h
    (fun w hw => (phase3_deriv (by linarith) hh hw.1 (by linarith [hw.2])).continuousAt.continuousWithinAt)
    (fun w hw => phase3_deriv (by linarith) hh hw.1.le (by linarith [hw.2]))
  have hb := phase3_dle hl hh hξ.1.le (by linarith [hξ.2])
  rw [hξe, div_le_iff₀ (by linarith)] at hb
  linarith

lemma phase3_lower {c z : ℝ} (hl : 9115/10000 ≤ c) (hh : c ≤ 9143/10000) (hz0 : 0 ≤ z)
    (hz : z ≤ 1/99856) : 13/10 ≤ phase 3 c z := by
  have hc2 : c^2 ≤ (9143/10000)^2 := by nlinarith only [hl, hh]
  have hc2l : (9115/10000)^2 ≤ c^2 := by nlinarith only [hl, hh]
  have hP : 0 < 1-3*z := by linarith
  have hQ : 0 < 3-2*c^2-3*z := by nlinarith only [hc2, hz]
  have hP2 : √(1-3*z)^2 = 1-3*z := Real.sq_sqrt hP.le
  have hQ2 : √(3-2*c^2-3*z)^2 = 3-2*c^2-3*z := Real.sq_sqrt hQ.le
  have hcz : 0 ≤ ((9143/10000)^2 - c^2)*z := mul_nonneg (by linarith) hz0
  rw [phase3_eq]
  have h1 : 9/10 ≤ arcsin (c*√(1-3*z)/√(3-2*c^2-3*z)) := by
    have hy : (618:ℝ)/1000 ≤ (c*√(1-3*z)/√(3-2*c^2-3*z))^2 := by
      rw [div_pow, mul_pow, hP2, hQ2, le_div_iff₀ hQ]
      nlinarith
    have hy1 : (c*√(1-3*z)/√(3-2*c^2-3*z))^2 ≤ 1 := by
      rw [div_pow, mul_pow, hP2, hQ2, div_le_iff₀ hQ]
      nlinarith
    exact le_arcsin_of (by norm_num) (by norm_num)
      (div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) rfl hy1
      (by norm_num [sinU]) (le_trans (by norm_num [sinU]) hy)
  have h2 : 4/10 ≤ arcsin (c/(2*√(3-2*c^2-3*z))) := by
    have hy : (155:ℝ)/1000 ≤ (c/(2*√(3-2*c^2-3*z)))^2 := by
      rw [div_pow, mul_pow, hQ2, le_div_iff₀ (by positivity)]
      nlinarith
    have hy1 : (c/(2*√(3-2*c^2-3*z)))^2 ≤ 1 := by
      rw [div_pow, mul_pow, hQ2, div_le_iff₀ (by positivity)]
      nlinarith
    exact le_arcsin_of (by norm_num) (by norm_num)
      (div_nonneg (by linarith) (by positivity)) rfl hy1
      (by norm_num [sinU]) (le_trans (by norm_num [sinU]) hy)
  linarith

lemma arcsin_le_two_mul {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : arcsin v ≤ 2*v := by
  have hθ0 : 0 < arcsin v := arcsin_pos.mpr h0
  have hθ2 : arcsin v ≤ π/2 := arcsin_le_pi_div_two v
  have h := mul_le_sin hθ0.le hθ2
  rw [sin_arcsin (by linarith) h1] at h
  have h3 : arcsin v ≤ v*(π/2) :=
    calc arcsin v = 2/π*arcsin v*(π/2) := by field_simp
      _ ≤ v*(π/2) := mul_le_mul_of_nonneg_right h (by positivity)
  nlinarith [pi_le_four]

set_option maxHeartbeats 1000000 in
/-- `Gap3` holds: the K = 3 two-phase cost at the rounded switch is at most V_3 √N for every
N ≥ 10^5 (divisibility by 3 is not needed). -/
theorem gap3 : Gap3 := by
  intro N hN _hd
  have hN' : (100000:ℝ) ≤ N := by exact_mod_cast hN
  have hsN : (316:ℝ) ≤ √(N:ℝ) := by
    have : √((316:ℝ)^2) ≤ √(N:ℝ) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hNpos : 0 < √(N:ℝ) := by linarith
  set u : ℝ := 1/√(N:ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1/316 := one_div_le_one_div_of_le (by norm_num) hsN
  have hu2 : u^2 ≤ 1/99856 := by
    have := mul_le_mul hu1 hu1 hu0.le (by norm_num)
    nlinarith only [this]
  have huN : u * √(N:ℝ) = 1 := by rw [hu]; field_simp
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
  have hθ3 : θ ≤ u + 4/3*u^3 := by
    have h := sin_ge_sub_cube hθ0.le
    rw [sin_arcsin (by linarith) (by linarith)] at h
    have : θ^3 ≤ (2*u)^3 := pow_le_pow_left₀ hθ0.le hθu 3
    nlinarith
  have hθ1 : θ ≤ 10001/10000*u := by
    have : u^3 ≤ u * (1/99856) := by
      rw [show u^3 = u*u^2 by ring]
      exact mul_le_mul_of_nonneg_left hu2 hu0.le
    nlinarith
  set x := shift 3 u with hxdef
  have hr := rounding 3 hu0
  rw [← hxdef, ← hθdef, abs_le] at hr
  obtain ⟨hx1, hx2⟩ := xstar3_bounds
  have hc2 : (Cstar 3)^2 = 5/6 := by rw [(starData (by norm_num)).2]; norm_num [Xstar]
  have hc0 : 0 ≤ Cstar 3 := Real.sqrt_nonneg _
  have hcL : (91287:ℝ)/100000 ≤ Cstar 3 := by nlinarith only [hc2, hc0]
  have hcH : Cstar 3 ≤ (91288:ℝ)/100000 := by nlinarith only [hc2, hc0]
  set xs := arccos (Cstar 3) with hxs
  set c := cos x with hcdef
  -- |c - c*| ≤ 0.4115 θ
  have hsx : sin xs ≤ 40825/100000 := by
    rw [hxs, sin_arccos, hc2]
    rw [show (40825:ℝ)/100000 = √((40825/100000)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsx0 : 0 ≤ sin xs := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have hcc : |c - Cstar 3| ≤ 4115/10000*θ := by
    have e := Real.cos_sub_cos x xs
    rw [hxs, cos_arccos (by linarith) (by linarith), ← hxs] at e
    have s1 : |sin ((x - xs)/2)| ≤ θ/2 := by
      refine abs_sin_le_abs.trans ?_
      rw [abs_le]
      constructor <;> linarith [hr.1, hr.2]
    have s2 : |sin ((x + xs)/2)| ≤ 40825/100000 + θ/2 := by
      have h := abs_sin_sub_sin_le ((x + xs)/2) xs
      have hd : |(x + xs)/2 - xs| ≤ θ/2 := by
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2]
      have h' := abs_le.mp (h.trans hd)
      rw [abs_le]
      constructor <;> linarith [h'.1, h'.2]
    rw [hcdef, e, abs_mul, abs_mul, show |(-2:ℝ)| = 2 by norm_num]
    have hm := mul_le_mul s2 s1 (abs_nonneg _) (by positivity)
    have hθs : θ/2 ≤ 325/100000 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hθs hθ0.le]
  have hθb : θ ≤ 10001/10000*(1/316) := le_trans hθ1 (by linarith)
  have hcc' := abs_le.mp hcc
  have hcb1 : 9115/10000 ≤ c := by linarith [hcc'.1]
  have hcb2 : c ≤ 9143/10000 := by linarith [hcc'.2]
  have hx0 : 0 ≤ x := by linarith [hr.1]
  have hxπ : x ≤ π := by linarith [hr.2, pi_gt_three]
  have hac : arccos c = x := by rw [hcdef]; exact arccos_cos hx0 hxπ
  -- the explicit expansion of u·J
  have hs3 : √(3:ℝ) ≤ 2 := by
    rw [show (2:ℝ) = √(2^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs3h : √(3:ℝ) ≤ 17321/10000 := by
    rw [show (17321:ℝ)/10000 = √((17321/10000)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs3l : (1732:ℝ)/1000 ≤ √3 := by
    rw [show (1732:ℝ)/1000 = √((1732/1000)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hv0 : 0 < √3*u := by positivity
  have hv : √3*u ≤ 1 := by nlinarith
  have hb : arcsin (√3*u) ≤ 1 := by
    have := arcsin_le_two_mul hv0 hv
    nlinarith
  have he := (abs_le.mp (estimate (k := 3) (by norm_num) hu0 (by linarith) (by linarith) hv hb c)).2
  have hm : mainTime 3 (c, u^2) = T3 c + (phase 3 c (u^2) - phase 3 c 0)/(2*√3) := by
    rw [← mainTime_zero3]
    simp only [mainTime]
    ring
  have hV : T3 (Cstar 3) = Coeff.V 3 := by
    rw [← mainTime_zero3]
    exact (phase_zero (by norm_num) (starData (by norm_num)).1).symm
  have hT := T3_quad hcb1 hcb2
  have hP := phase3_z hcb1 hcb2 (sq_nonneg u) hu2
  have hph := phase3_lower hcb1 hcb2 (sq_nonneg u) hu2
  have hL : 22/100 ≤ loss 3 c (u^2) := by
    unfold loss
    rw [hac]
    have h3p : 187/1000 ≤ 3*phase 3 c (u^2)/(12*√3) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : (42:ℝ)/100 - 2/316 ≤ x := by linarith [hr.1]
    linarith
  have hdiff : (phase 3 c (u^2) - phase 3 c 0)/(2*√3) ≤ u^2/346 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs3l (sq_nonneg u)]
  have hrem : remConst 3 * u^4 ≤ 160*(31416/10000)*(1/99856)*u^2 := by
    unfold remConst
    have hu4 : u^4 ≤ (1/99856)*u^2 := by
      rw [show u^4 = u^2*u^2 by ring]
      exact mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)
    have hπ := pi_lt_d4
    nlinarith [mul_le_mul_of_nonneg_left hu4 pi_pos.le, sq_nonneg u, pow_nonneg (sq_nonneg u) 2]
  have hsq : (c - Cstar 3)^2 ≤ (4115/10000)^2*((10001/10000)^2*u^2) := by
    have h1 : (c - Cstar 3)^2 ≤ (4115/10000*θ)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcc 2
    have h2 : θ^2 ≤ (10001/10000*u)^2 := pow_le_pow_left₀ hθ0.le hθ1 2
    nlinarith
  have hLu := mul_le_mul_of_nonneg_left hL (sq_nonneg u)
  have hJ : u * J 3 c u ≤ Coeff.V 3 := by
    rw [hm] at he
    nlinarith
  have hJe : J 3 c u = (u * J 3 c u) * √(N:ℝ) := by
    rw [mul_comm u, mul_assoc, huN, mul_one]
  rw [hJe]
  exact mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _)

end Paper3.K34
