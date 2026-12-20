import QueryComplexityLean.Paper3.ZeroError

/-! Proposition Veps. The admissible interval includes both endpoints, where
the integrand or the arccos derivative may be singular. -/
open Set MeasureTheory
noncomputable section
namespace Paper3.Relaxed

variable {k v c a b x y ε : ℝ}

def hi (k v : ℝ) := min 1 (((k-2)*v + 2*√(R k v))/k)
def admissible (k v c : ℝ) := v ≤ c ∧ c ≤ 1 ∧ Q k c v ≤ 1
def opt (k v : ℝ) := ((k-2)*v + √((3*k-4)*R k v/(k-1)))/k
def time (k v c : ℝ) := Real.arccos c / 2 + A k c c - A k c v

def L (k v c : ℝ) := k-2-(k-1)*c*v
def J (k v c : ℝ) := 2*(k-1)*√(1-c^2)*√(1-Q k c v)
def q (k v c : ℝ) := (k-1)*(4*Q k c v-v^2)-(3*k-4)
def slope (k v c : ℝ) := (L k v c-J k v c)/(4*R k c*√(1-Q k c v))

lemma rad (hk : 2 ≤ k) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < R k x := by
  unfold R
  linarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith) (show 0 ≤ k-1 by linarith)]

lemma domain (hk : 2 ≤ k) (hv : 0 ≤ v) (hv' : v < 1) :
    admissible k v c ↔ c ∈ Icc v (hi k v) := by
  have hk0 : 0 < k := by linarith
  have hh := completeSq k v c
  rw [qsym k v c] at hh
  have hs := Real.sq_sqrt (rad hk hv hv'.le).le
  unfold admissible hi
  rw [mem_Icc,le_min_iff,le_div_iff₀ hk0]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  have h0 : 0 ≤ k*c-(k-2)*v := by nlinarith
  have hn := Real.sqrt_nonneg (R k v)
  have hd := sq_le_sq₀ h0 (show 0 ≤ 2*√(R k v) by positivity)
  constructor
  · intro hq
    have h' := hd.mp (by linarith only [hh,hs,mul_nonneg hk0.le (sub_nonneg.mpr hq)])
    linarith only [h']
  · intro hl
    have h' := hd.mpr (by linarith only [hl])
    apply le_of_mul_le_mul_left _ hk0
    linarith only [hh,hs,h']

lemma time_integral (hk : 2 ≤ k) (hv : 0 ≤ v) (h : admissible k v c) :
    time k v c = Real.arccos c/2 + ∫ z in v..c, w k c z := by
  obtain ⟨hvc,hc,hq⟩ := h
  have hr := rad hk (hv.trans hvc) hc
  have hc' : Q k c c ≤ 1 := by rw [qdiag]; nlinarith
  have hcont : ContinuousOn (A k c) (Icc v c) := by
    intro z _
    exact ((contA (y := z) hr).comp (f := fun u : ℝ => (c,u)) (by fun_prop)).continuousWithinAt
  have hd : ∀ z ∈ Ioo v c, HasDerivAt (A k c) (w k c z) z := by
    intro z hz
    apply dAy hk
    have hp := mul_pos (show 0 < k by linarith) (mul_pos (sub_pos.mpr hz.1) (sub_pos.mpr hz.2))
    have hvz := sub_pos.mpr (hz.1.trans hz.2)
    apply lt_of_mul_lt_mul_left _ hvz.le
    have ha := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hz.2.le)
    have hb := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hz.1.le)
    unfold Q at *
    linarith only [ha,hb,mul_pos hvz hp]
  have hi' : IntervalIntegrable (w k c) volume v c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvc]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hd
      (fun z _ => by unfold w W; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvc hcont hd hi']
  unfold time; ring

lemma time_arcsin (k v c : ℝ) :
    time k v c = Real.arccos c / 2 + 1/(2*√k) *
      (Real.arcsin (c/√(R k c)) - Real.arcsin ((k*v-(k-2)*c)/(2*√(R k c)))) := by
  unfold time A
  rw [show Z k c c = c/√(R k c) by unfold Z; ring]
  unfold Z; ring

lemma strictQ (hk : 2 ≤ k) (hv : 0 ≤ v) (ha : v ≤ a) (hab : a < b) :
    Q k a v < Q k b v := by
  have h : 0 < k*(b+a-2*v)+4*v := by
    have : 0 < b+a-2*v := by linarith
    have : 0 < k := by linarith
    positivity
  unfold Q
  linarith only [mul_pos (sub_pos.mpr hab) h]

lemma strictq (hk : 2 ≤ k) (hv : 0 ≤ v) (ha : v ≤ a) (hab : a < b) :
    q k v a < q k v b := by
  unfold q
  linarith only [mul_lt_mul_of_pos_left (strictQ hk hv ha hab) (show 0 < k-1 by linarith)]

lemma slopeTime (hk : 2 ≤ k) (hc : 0 ≤ c) (hc' : c < 1) (hq : Q k c v < 1) :
    HasDerivAt (time k v) (slope k v c) c := by
  have hq' : Q k c c < 1 := by rw [qdiag]; nlinarith
  have hr := rpos hk hq'
  have hd := Real.hasDerivAt_arccos (x := c) (by linarith) hc'.ne
  have da := dA hk (hasDerivAt_id' c) (hasDerivAt_id' c) hq'
  have db := dAx hk hq
  have hs : 0 < 1-c^2 := by nlinarith
  have hp := sub_pos.mpr hq
  convert ((hd.div_const 2).add da).sub db using 1 <;> try rfl
  unfold slope L J B w W
  rw [qdiag]
  field_simp
  unfold R
  ring_nf
  rw [Real.sq_sqrt hs.le]
  ring

lemma mean (hk : 2 ≤ k) (hv : 0 ≤ v) (ha : v ≤ a) (hb : admissible k v b) (hab : a < b) :
    ∃ z ∈ Ioo a b, slope k v z = (time k v b - time k v a)/(b-a) ∧
      z < 1 ∧ Q k z v < 1 := by
  have hc : ContinuousOn (time k v) (Icc a b) := by
    intro z hz
    have hr := rad hk (hv.trans (ha.trans hz.1)) (hz.2.trans hb.2.1)
    have hh := (contA (y := z) hr).comp (x := z) (f := fun d => (d,d)) (by fun_prop)
    have h0 := (contA (y := v) hr).comp (x := z) (f := fun d => (d,v)) (by fun_prop)
    exact (((Real.continuous_arccos.continuousAt.div_const 2).add hh).sub h0).continuousWithinAt
  have hi' (z) (hz : z ∈ Ioo a b) : z < 1 ∧ Q k z v < 1 :=
    ⟨hz.2.trans_le hb.2.1,(strictQ hk hv (ha.trans hz.1.le) hz.2).trans_le hb.2.2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (time k v) (slope k v) hab hc
    (fun z hz => slopeTime hk (hv.trans (ha.trans hz.1.le)) (hi' z hz).1 (hi' z hz).2)
  exact ⟨z,hz,he,hi' z hz⟩

lemma factor (_hk : 2 ≤ k) (hv : 0 ≤ v) (h : admissible k v c) :
    L k v c ^ 2 - J k v c ^ 2 = R k c * q k v c := by
  have hs : 0 ≤ 1-c^2 := by nlinarith [hv.trans h.1,h.2.1]
  unfold J
  rw [mul_pow,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt (sub_nonneg.mpr h.2.2)]
  unfold L R q Q
  ring

lemma opt_eq (hk : 2 ≤ k) (hv : 0 ≤ v) (hv' : v < 1) :
    q k v (opt k v) = 0 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hk2 : 0 < 3*k-4 := by linarith
  have hr := rad hk hv hv'.le
  have hm := Real.sq_sqrt (show 0 ≤ (3*k-4)*R k v/(k-1) by positivity)
  rw [eq_div_iff hk1.ne'] at hm
  have he : (k*(opt k v)-(k-2)*v)^2*(k-1) = (3*k-4)*R k v := by
    unfold opt
    rw [mul_div_cancel₀ _ hk0.ne',add_sub_cancel_left]
    exact hm
  unfold q Q
  unfold R at he
  apply mul_left_cancel₀ hk0.ne'
  linarith only [he]

lemma opt_mem (hk : 2 ≤ k) (hv : 0 ≤ v) (hv' : v < 1) (hm : (k-1)*v ≤ k-2) :
    admissible k v (opt k v) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hroot := opt_eq hk hv hv'
  have hqv : q k v v < 0 := by
    unfold q; rw [qdiag]
    nlinarith only [hm,mul_lt_mul_of_pos_left (show v^2 < 1 from by nlinarith) hk1,
      mul_le_mul_of_nonneg_right hm hv, mul_le_mul_of_nonneg_left hv'.le (sub_nonneg.mpr hk)]
  have hvc : v ≤ opt k v := by
    by_contra! hh
    have htop : 0 ≤ k*opt k v-(k-2)*v := by
      unfold opt
      rw [mul_div_cancel₀ _ hk0.ne',add_sub_cancel_left]
      positivity
    have hs : 0 < k*(v+opt k v-2*v)+4*v := by
      linarith [mul_lt_mul_of_pos_left hh hk0]
    unfold q Q at hroot hqv
    linarith only [hroot,hqv,mul_pos hk1 (mul_pos (sub_pos.mpr hh) hs)]
  have h1 : opt k v ≤ 1 := by
    by_contra! hh
    have hq1 : q k v 1 = (k-2-(k-1)*v)^2 := by unfold q Q; ring
    linarith [strictq hk hv hv'.le hh,sq_nonneg (k-2-(k-1)*v)]
  refine ⟨hvc,h1,?_⟩
  unfold q at hroot
  apply le_of_mul_le_mul_left _ hk1
  linarith only [hroot,mul_le_mul_of_nonneg_left (show v^2 ≤ 1 by nlinarith) hk1.le]

lemma small_error (hk : 2 ≤ k) (hv : 0 ≤ v) (hv' : v < 1) (hm : (k-1)*v ≤ k-2) :
    opt k v ∈ Icc v (hi k v) ∧ ∀ c ∈ Icc v (hi k v), c ≠ opt k v →
      time k v (opt k v) < time k v c := by
  have hs := opt_mem hk hv hv' hm
  have h0 := opt_eq hk hv hv'
  refine ⟨(domain hk hv hv').mp hs,?_⟩
  intro c hc hn
  have hc' := (domain hk hv hv').mpr hc
  have aux (z : ℝ) (hz : v ≤ z) (hz1 : z < 1) (hzq : Q k z v < 1) :
      (z < opt k v → slope k v z < 0) ∧ (opt k v < z → 0 < slope k v z) := by
    have hr := rad hk (hv.trans hz) hz1.le
    have hk1 : 0 < k-1 := by linarith
    have hl : 0 ≤ L k v z := by
      unfold L
      linarith only [hm,mul_le_mul_of_nonneg_right hz1.le (mul_nonneg hk1.le hv)]
    have hj : 0 ≤ J k v z := by unfold J; positivity
    have he := factor hk hv (show admissible k v z from ⟨hz,hz1.le,hzq.le⟩)
    have hq := sub_pos.mpr hzq
    unfold slope
    constructor
    · intro hz'
      apply div_neg_of_neg_of_pos _ (by positivity)
      nlinarith only [he,hl,hj,mul_neg_of_pos_of_neg hr (show q k v z < 0 by
        linarith [strictq hk hv hz hz'])]
    · intro hz'
      apply div_pos _ (by positivity)
      nlinarith only [he,hl,hj,mul_pos hr (show 0 < q k v z by
        linarith [strictq hk hv hs.1 hz'])]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · obtain ⟨z,hz,he,hz1,hzq⟩ := mean hk hv hc'.1 hs hlt
    have hneg := (aux z (hc'.1.trans hz.1.le) hz1 hzq).1 hz.2
    rw [he,div_lt_iff₀ (by linarith)] at hneg
    linarith
  · obtain ⟨z,hz,he,hz1,hzq⟩ := mean hk hv hs.1 hc' hgt
    have hpos := (aux z (hs.1.trans hz.1.le) hz1 hzq).2 hz.1
    rw [he,lt_div_iff₀ (by linarith)] at hpos
    linarith

lemma large_error (hk : 2 ≤ k) (hv : 0 ≤ v) (hv' : v < 1) (hm : k-2 ≤ (k-1)*v) :
    hi k v = 1 ∧ StrictAntiOn (time k v) (Icc v 1) ∧
    time k v 1 = 1/(2*√k) * Real.arccos ((k*v-k+2)/2) := by
  have hk1 : 0 < k-1 := by linarith
  have hc : admissible k v 1 := by
    refine ⟨hv'.le,le_rfl,?_⟩
    unfold Q
    linarith only [mul_nonneg (sub_nonneg.mpr hv'.le) (show 0 ≤ 4-k*(1-v) by linarith)]
  have hh : hi k v = 1 := le_antisymm (min_le_left _ _) ((domain hk hv hv').mp hc).2
  refine ⟨hh,?_,?_⟩
  · intro a ha b hb hab
    have hall (u) (hu : u ∈ Icc v 1) : admissible k v u := by
      rw [domain hk hv hv',hh]; exact hu
    obtain ⟨z,hz,he,hz1,hzq⟩ := mean hk hv ha.1 (hall b hb) hab
    have hvz := ha.1.trans hz.1.le
    have hr := rad hk (hv.trans hvz) hz1.le
    have hsq : 0 < 1-z^2 := by nlinarith [hv.trans hvz]
    have hp := sub_pos.mpr hzq
    have hj : 0 < J k v z := by unfold J; positivity
    have hneg : L k v z < J k v z := by
      rcases le_or_gt (L k v z) 0 with hle|hgt
      · exact hle.trans_lt hj
      have hcont : ContinuousOn (L k v) (Icc z 1) := by unfold L; fun_prop
      obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc' hz1.le hcont
        (show (0:ℝ) ∈ Icc (L k v 1) (L k v z) from
          ⟨by unfold L; linarith,hgt.le⟩)
      have hzw : z < w := lt_of_le_of_ne hw.1 (by intro heq; subst w; linarith)
      have hwv := hvz.trans hw.1
      have hid := factor hk hv (hall w ⟨hwv,hw.2⟩)
      have hqw : q k v w ≤ 0 := by
        apply nonpos_of_mul_nonpos_right _ (rad hk (hv.trans hwv) hw.2)
        rw [← hid,hw0]
        nlinarith
      have hn := mul_neg_of_pos_of_neg hr ((strictq hk hv hvz hzw).trans_le hqw)
      nlinarith only [hn,factor hk hv (hall z ⟨hvz,hz1.le⟩),hj,hgt]
    have hn : slope k v z < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hneg) (by positivity)
    rw [he,div_lt_iff₀ (by linarith)] at hn
    linarith
  · rw [time_arcsin,Real.arccos_one,show R k 1 = 1 by unfold R; ring,Real.sqrt_one,
      div_one,Real.arcsin_one,Real.arccos_eq_pi_div_two_sub_arcsin,
      show k*v-(k-2)*1 = k*v-k+2 by ring]
    ring

lemma zero_error (hk : 2 ≤ k) :
    opt k 0 = Cstar k ∧ time k 0 (opt k 0) = tau k (Cstar k) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hk2 : 0 < 3*k-4 := by linarith
  have hc : opt k 0 = Cstar k := by
    unfold opt Cstar Xstar R
    simp only [mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),sub_zero]
    have hm : (3*k-4)*k/(k-1)/k^2 = 1-(k-2)^2/(k*(k-1)) := by field_simp; ring
    rw [← hm,Real.sqrt_div (show 0 ≤ (3*k-4)*k/(k-1) by positivity),Real.sqrt_sq hk0.le]
  rw [hc,tauEq hk (starData hk).1]
  exact ⟨rfl,rfl⟩

def nu (k ε : ℝ) := √(k*ε/(k-1))

lemma thresholds (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < (k-1)/k) :
    0 ≤ nu k ε ∧ nu k ε < 1 ∧
    (nu k ε ≤ (k-2)/(k-1) ↔ ε ≤ (k-2)^2/(k*(k-1))) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hn : 0 ≤ nu k ε := Real.sqrt_nonneg _
  have hs : (nu k ε)^2 = k*ε/(k-1) := Real.sq_sqrt (by positivity)
  rw [eq_div_iff hk1.ne'] at hs
  rw [lt_div_iff₀ hk0] at he'
  have h1 : (nu k ε)^2 < 1 := by
    apply lt_of_mul_lt_mul_right _ hk1.le; linarith
  refine ⟨hn,by nlinarith,?_⟩
  rw [le_div_iff₀ hk1,le_div_iff₀ (mul_pos hk0 hk1)]
  have hid : (nu k ε*(k-1))^2 = ε*(k*(k-1)) := by
    linear_combination (k-1)*hs
  rw [← hid]
  exact (sq_le_sq₀ (mul_nonneg hn hk1.le) (sub_nonneg.mpr hk)).symm

theorem Veps (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε < (k-1)/k) :
    let v := nu k ε
    (v ≤ (k-2)/(k-1) ↔ ε ≤ (k-2)^2/(k*(k-1))) ∧
    (v ≤ (k-2)/(k-1) → opt k v ∈ Icc v (hi k v) ∧
      ∀ c ∈ Icc v (hi k v), c ≠ opt k v → time k v (opt k v) < time k v c) ∧
    ((k-2)/(k-1) ≤ v → hi k v = 1 ∧ StrictAntiOn (time k v) (Icc v 1) ∧
      time k v 1 = 1/(2*√k) * Real.arccos ((k*v-k+2)/2)) ∧
    opt k 0 = Cstar k ∧ time k 0 (opt k 0) = tau k (Cstar k) := by
  obtain ⟨hv,hv',heq⟩ := thresholds hk he he'
  have hk1 : 0 < k-1 := by linarith
  refine ⟨heq,fun h => small_error hk hv hv' ?_,fun h => large_error hk hv hv' ?_,zero_error hk⟩
  · rw [mul_comm]; exact (le_div_iff₀ hk1).mp h
  · rw [mul_comm]; exact (div_le_iff₀ hk1).mp h

end Paper3.Relaxed
#print axioms Paper3.Relaxed.domain
#print axioms Paper3.Relaxed.time_integral
#print axioms Paper3.Relaxed.time_arcsin
#print axioms Paper3.Relaxed.Veps
