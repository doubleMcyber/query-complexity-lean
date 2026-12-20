import QueryComplexityLean.Paper4.Limit

/-! The normalized halting sets of the reduced star model. The two
distinguished coordinates are the singleton and the unit star sum.
The other coordinates are the star contrasts. -/
noncomputable section
namespace Paper.OneTwo
open Matrix Filter
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

abbrev Two := Fin 2
abbrev Data := Mat Two × Mat Two × ℝ
abbrev Params := (Two → EuclideanSpace ℝ Two) × ℝ

def choices : Set Params :=
  {u | 0 ≤ u.2 ∧ ‖u.1 0‖^2 + ‖u.1 1‖^2 + u.2 ≤ 1}

theorem compact_choices : IsCompact choices := by
  have cl : IsClosed choices :=
    (isClosed_le (continuous_const (y := (0:ℝ))) (show Continuous (fun u : Params => u.2) from continuous_snd)).inter
      (isClosed_le (show Continuous (fun u : Params => ‖u.1 0‖^2 + ‖u.1 1‖^2 + u.2)
        by fun_prop) (continuous_const (y := (1:ℝ))))
  let _ : ProperSpace Params := FiniteDimensional.proper ℝ _
  apply (isCompact_closedBall (0 : Params) 1).of_isClosed_subset cl
  rintro ⟨v,r⟩ ⟨hr,h⟩
  change 0 ≤ r at hr
  change ‖v 0‖^2 + ‖v 1‖^2 + r ≤ 1 at h
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · intro i
    change ‖v i‖ ≤ 1
    fin_cases i <;> simp <;> nlinarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 1‖]
  · change ‖r‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg hr]
    nlinarith [sq_nonneg ‖v 0‖,sq_nonneg ‖v 1‖]

def size (x : Two) : ℝ := (x.val:ℝ)+1
def compress (t z : ℝ) (M : Mat Two) (r : ℝ) : Data :=
  (Matrix.of fun i j => √(size i * t) * M i j * √(size j * t),
   Matrix.of fun i j => √(1-size i * t) * M i j * √(1-size j * t) +
     if i = 1 ∧ j = 1 then z*r else 0,
   (1-z)*r)

def reduced (t z : ℝ) : Set Data :=
  {v | ∃ M : Mat Two, ∃ r : ℝ, M.PosSemidef ∧ 0 ≤ r ∧ M.trace + r ≤ 1 ∧
    v = compress t z M r}

def limitSet : Set Data :=
  {v | v.1 = 0 ∧ v.2.1.PosSemidef ∧ 0 ≤ v.2.2 ∧ v.2.1.trace + v.2.2 ≤ 1}

theorem zero_eq : reduced 0 0 = limitSet := by
  have e (M : Mat Two) (r : ℝ) : compress 0 0 M r = (0,M,r) := by
    ext <;> simp [compress]
  ext v
  constructor
  · rintro ⟨M,r,hM,hr,ht,rfl⟩
    rw [e]
    exact ⟨rfl,hM,hr,ht⟩
  · rintro ⟨h0,hM,hr,ht⟩
    refine ⟨_,_,hM,hr,ht,?_⟩
    rw [e,← h0]

def param (x : ℝ × ℝ) (p : choices) :=
  compress x.1 x.2 (gram ℝ p.val.1) p.val.2

theorem normalized (x : ℝ × ℝ) : reduced x.1 x.2 = Set.range (param x) := by
  have tr (v : Two → EuclideanSpace ℝ Two) :
      (gram ℝ v).trace = ‖v 0‖^2 + ‖v 1‖^2 := by
    simp [trace,Fin.sum_univ_two,gram_apply]
  ext w
  constructor
  · rintro ⟨M,r,hM,hr,ht,rfl⟩
    obtain ⟨v,rfl⟩ := factor hM (show ∃ e : Two → EuclideanSpace ℝ Two, Orthonormal ℝ e from
      ⟨_,(EuclideanSpace.basisFun Two ℝ).orthonormal⟩)
    rw [tr] at ht
    exact ⟨⟨(v,r),hr,ht⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    refine ⟨gram ℝ p.val.1,p.val.2,posSemidef_gram _ _,p.property.1,?_,rfl⟩
    rw [tr]
    exact p.property.2

set_option maxHeartbeats 800000 in
theorem cont_param : Continuous (fun x : (ℝ × ℝ) × choices => param x.1 x.2) := by
  unfold param compress
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · refine continuous_matrix fun i j => ?_
    simp only [of_apply,gram_apply]
    fun_prop
  · refine continuous_matrix fun i j => ?_
    simp only [of_apply,gram_apply]
    split <;> fun_prop
  · fun_prop

theorem halting_limit :
    Tendsto (fun N : ℕ => Metric.hausdorffDist
      (reduced (1/(N:ℝ)) (1/((N:ℝ)-2))) limitSet) atTop (𝓝 0) := by
  let _ : CompactSpace choices := isCompact_iff_compactSpace.mp compact_choices
  let f : C((ℝ × ℝ) × choices, Data) := ⟨_,cont_param⟩
  let F := f.curry
  let x := fun N : ℕ => (1/(N:ℝ),1/((N:ℝ)-2))
  have hx : Tendsto x atTop (𝓝 (0,0)) := by
    have h : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun N : ℕ => (N:ℝ)-2) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [h.eventually (eventually_ge_atTop (b+2))] with N hN
      change b+2 ≤ (N:ℝ) at hN
      linarith
    exact (tendsto_const_nhds.div_atTop h).prodMk_nhds
      (tendsto_const_nhds.div_atTop h')
  have hc : Tendsto (fun N => F (x N)) atTop (𝓝 (F (0,0))) := F.continuous.continuousAt.tendsto.comp hx
  refine squeeze_zero (fun _ => Metric.hausdorffDist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp hc)
  intro N
  rw [← zero_eq]
  change Metric.hausdorffDist (reduced (x N).1 (x N).2) (reduced (0,0).1 (0,0).2) ≤ _
  rw [normalized (x N),normalized (0,0)]
  change Metric.hausdorffDist (Set.range (F (x N))) (Set.range (F (0,0))) ≤ dist (F (x N)) (F (0,0))
  refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
  · rintro _ ⟨p,rfl⟩
    exact ⟨F (0,0) p,⟨p,rfl⟩,ContinuousMap.dist_apply_le_dist p⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨F (x N) p,⟨p,rfl⟩,by rw [dist_comm]; exact ContinuousMap.dist_apply_le_dist p⟩


/-- Allowed support in an orthonormal basis made up of the singleton,
the normalized sum of incident pairs, and D star contrasts. No
cross terms of the positive semidefinite input are ruled out. -/
def supported (D : Type*) [Fintype D] (t z : ℝ) : Set Data :=
  {v | ∃ H : Mat (Two ⊕ D), H.PosSemidef ∧ H.trace ≤ 1 ∧
    v = compress t z (H.submatrix Sum.inl Sum.inl) (H.submatrix Sum.inr Sum.inr).trace}

theorem supported_eq (D : Type*) [Fintype D] [Nonempty D] (t z : ℝ) :
    supported D t z = reduced t z := by
  classical
  have tr (H : Mat (Two ⊕ D)) : H.trace =
      (H.submatrix Sum.inl Sum.inl).trace + (H.submatrix Sum.inr Sum.inr).trace := by
    simp [trace,Fintype.sum_sum_type]
  ext x
  constructor
  · rintro ⟨H,hH,ht,rfl⟩
    rw [tr] at ht
    exact ⟨_,_,hH.submatrix Sum.inl,(hH.submatrix Sum.inr).trace_nonneg,ht,rfl⟩
  · rintro ⟨M,r,hM,hr,ht,rfl⟩
    obtain ⟨v,rfl⟩ := factor hM (show ∃ e : Two → EuclideanSpace ℝ Two, Orthonormal ℝ e from
      ⟨_,(EuclideanSpace.basisFun Two ℝ).orthonormal⟩)
    let e := (EuclideanSpace.basisFun Two ℝ) 0
    have hn : ‖e‖ = 1 := (EuclideanSpace.basisFun Two ℝ).orthonormal.1 0
    let i : D := Classical.arbitrary D
    let w := Sum.elim v (fun d : D => if d = i then √r • e else 0)
    have he : (gram ℝ w).submatrix Sum.inl Sum.inl = gram ℝ v := by
      ext a b; rfl
    have hm : ((gram ℝ w).submatrix Sum.inr Sum.inr).trace = r := by
      rw [trace,Finset.sum_eq_single i]
      · simp [w,gram_apply,norm_smul,hn,Real.sq_sqrt hr]
      · intro j _ hj
        simp [w,gram_apply,hj]
      · simp
    exact ⟨_,posSemidef_gram ℝ w,by rwa [tr,he,hm],by rw [he,hm]⟩

theorem supported_limit :
    Tendsto (fun N : ℕ => Metric.hausdorffDist
      (supported (Fin (N-2)) (1/(N:ℝ)) (1/((N:ℝ)-2))) limitSet) atTop (𝓝 0) := by
  apply halting_limit.congr'
  filter_upwards [eventually_ge_atTop 3] with N hN
  let _ : Nonempty (Fin (N-2)) := ⟨⟨0,by omega⟩⟩
  rw [supported_eq]

/-- Compression preserves total mass on the finite
parameters. The standard block gains precisely z times the contrast mass. -/
theorem mass {N : ℝ} (hN : 3 ≤ N) (M : Mat Two) (r : ℝ) :
    let v := compress (1/N) (1/(N-2)) M r
    v.1.trace + v.2.1.trace + v.2.2 = M.trace + r := by
  have hn : 0 < N := by linarith
  have pos (i : Two) : 0 ≤ size i * (1/N) := by unfold size; positivity
  have le (i : Two) : 0 ≤ 1 - size i * (1/N) := by
    rw [← mul_div_assoc,mul_one,sub_nonneg,div_le_iff₀ hn,one_mul]
    have h : (i.val:ℝ) < 2 := by exact_mod_cast i.isLt
    unfold size
    linarith
  have aux (x y : ℝ) (h : 0 ≤ x) : √x * y * √x = x*y := by
    rw [mul_right_comm,← pow_two,Real.sq_sqrt h]
  simp only [compress,trace,Fin.sum_univ_two,diag_apply,of_apply,aux _ _ (pos _),aux _ _ (le _)]
  norm_num
  ring

theorem positive {N : ℝ} (hN : 3 ≤ N) {M : Mat Two} {r : ℝ}
    (hM : M.PosSemidef) (hr : 0 ≤ r) :
    let v := compress (1/N) (1/(N-2)) M r
    v.1.PosSemidef ∧ v.2.1.PosSemidef ∧ 0 ≤ v.2.2 := by
  have hn : 0 < N-2 := by linarith
  have h0 : 0 ≤ 1/(N-2) := by positivity
  have h1 : 1/(N-2) ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  have aux (d : Two → ℝ) :
      (Matrix.of (fun i j => d i * M i j * d j)).PosSemidef := by
    have he : Matrix.of (fun i j => d i * M i j * d j) =
        diagonal d * M * (diagonal d)ᴴ := by
      ext i j
      simp [mul_diagonal,diagonal_mul]
    rw [he]
    exact hM.mul_mul_conjTranspose_same _
  let d := fun i : Two => √(1-size i * (1/N))
  let z := (1/(N-2))*r
  have hz : 0 ≤ z := mul_nonneg h0 hr
  let w : Two → ℝ := fun i => if i = 1 then z else 0
  have hw : (diagonal w).PosSemidef := posSemidef_diagonal_iff.mpr
    (fun i => by unfold w; split <;> first | exact hz | exact le_rfl)
  have he : (compress (1/N) (1/(N-2)) M r).2.1 =
      Matrix.of (fun i j => d i * M i j * d j) + diagonal w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [compress,d,w,z]
  refine ⟨aux (fun i => √(size i * (1/N))),?_,mul_nonneg (sub_nonneg.mpr h1) hr⟩
  rw [he]
  exact (aux d).add hw

end Paper.OneTwo

namespace Paper.Partial
open Matrix

variable {B X : Type*} [Fintype B] [Fintype X] [DecidableEq B] [DecidableEq X]

def supportedOn (y : B) (H : Mat (B × X)) : Prop :=
  ∀ u v, u.1 ≠ y ∨ v.1 ≠ y → H u v = 0

def inc (X : Type*) [DecidableEq X] (y : B) : Matrix (B × X) X ℝ :=
  Matrix.of fun u i => if u = (y,i) then 1 else 0

def sub (y : B) (M : Mat (B × X)) := M.submatrix (fun i => (y,i)) (fun i => (y,i))

theorem compression (y : B) (P : Mat (B × X)) :
    (inc X y)ᵀ * P * inc X y = sub y P := by
  ext i j
  simp [inc,sub,Matrix.mul_apply]

omit [Fintype B] in
theorem supported_factor (y : B) {H : Mat (B × X)} (h : supportedOn y H) :
    inc X y * sub y H * (inc X y)ᵀ = H := by
  ext ⟨z,i⟩ ⟨w,j⟩
  by_cases hz : z = y <;> by_cases hw : w = y
  · subst z; subst w; simp [inc,sub,Matrix.mul_apply]
  · rw [h _ _ (Or.inr hw)]; simp [inc,Matrix.mul_apply,hw]
  · rw [h _ _ (Or.inl hz)]; simp [inc,Matrix.mul_apply,hz]
  · rw [h _ _ (Or.inl hz)]; simp [inc,Matrix.mul_apply,hz]

theorem support_trace (y : B) {H : Mat (B × X)} (h : supportedOn y H) (P : Mat (B × X)) :
    (P*H).trace = (sub y P * sub y H).trace := by
  calc
    _ = (P * (inc X y * sub y H * (inc X y)ᵀ)).trace := by rw [supported_factor y h]
    _ = _ := by
      rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
        compression]

def globalMean (B X : Type*) [Fintype B] [Fintype X] : Mat (B × X) :=
  Matrix.of fun _ _ => 1 / ((Fintype.card X:ℝ)*Fintype.card B)

def blockMean (B X : Type*) [Fintype X] [DecidableEq B] : Mat (B × X) :=
  Matrix.of fun u v => if u.1 = v.1 then 1 / (Fintype.card X:ℝ) else 0

def read (H : Mat (B × X)) (p q r : ℝ) :=
  p = (globalMean B X * H).trace ∧ q = ((blockMean B X - globalMean B X) * H).trace ∧
  r = (((1 : Mat (B × X)) - blockMean B X) * H).trace

theorem reduce (y : B) {H : Mat (B × X)} (h : supportedOn y H) {p q r : ℝ} :
    read H p q r ↔ halt (Fintype.card B) (sub y H) p q r := by
  have a : sub y (globalMean B X) = Matrix.of (fun _ _ : X => 1 / ((Fintype.card X:ℝ)*Fintype.card B)) := rfl
  have b : sub y (blockMean B X - globalMean B X) =
      Matrix.of (fun _ _ : X => 1 / (Fintype.card X:ℝ)) -
      Matrix.of (fun _ _ : X => 1 / ((Fintype.card X:ℝ)*Fintype.card B)) := by
    ext; simp [sub,blockMean,globalMean]
  have c : sub y ((1 : Mat (B × X)) - blockMean B X) =
      1 - Matrix.of (fun _ _ : X => 1 / (Fintype.card X:ℝ)) := by
    ext; simp [sub,blockMean,one_apply]
  unfold read
  rw [support_trace y h,support_trace y h (blockMean B X - globalMean B X),
    support_trace y h (1 - blockMean B X),a,b,c]
  obtain ⟨h₁,h₂,h₃⟩ := compressed_trace (Fintype.card B) (sub y H)
  rw [h₁] at h₂
  unfold halt
  rw [h₁,h₂,h₃]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

/-- The full item Gram with support on any specified output block. -/
theorem ambient_cone (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X]
    (y : B) (p q r : ℝ) :
    (∃ H : Mat (B × X), H.PosSemidef ∧ supportedOn y H ∧ read H p q r) ↔
      0 ≤ p ∧ q = ((Fintype.card B:ℝ)-1)*p ∧ 0 ≤ r := by
  let _ : Nonempty B := ⟨y⟩
  rw [← halting_cone X (by positivity : (0:ℝ) < Fintype.card B)]
  constructor
  · rintro ⟨H,hH,h,hv⟩
    exact ⟨sub y H,hH.submatrix _,(reduce y h).mp hv⟩
  · rintro ⟨M,hM,hv⟩
    let H := inc X y * M * (inc X y)ᵀ
    have hp : H.PosSemidef := by simpa [H] using hM.mul_mul_conjTranspose_same (inc X y)
    have hs : supportedOn y H := by
      rintro ⟨z,i⟩ ⟨w,j⟩ (h|h)
      · change z ≠ y at h
        simp [H,inc,Matrix.mul_apply,h]
      · change w ≠ y at h
        simp [H,inc,Matrix.mul_apply,h]
    have he : sub y H = M := by
      ext; simp [sub,H,inc,Matrix.mul_apply]
    exact ⟨H,hp,hs,(reduce y hs).mpr (by rwa [he])⟩


open Real

/-- A single active star suffices for the small-time condition (P).
The three displayed coordinate derivatives are exactly the rows of G★. -/
theorem small_time (s h : ℝ) (hs : 0 < s) (hh : 0 < h) :
    ∃ t : ℝ, 0 < t ∧ t < h ∧ ∃ x y z : ℝ → ℝ,
      x 0 = 1 ∧ y 0 = 0 ∧ z 0 = 0 ∧
      (∀ u, HasDerivAt x (-2*z u) u ∧ HasDerivAt y (-2*s*z u) u ∧
        HasDerivAt z (2*x u + 2*s*y u) u) ∧
      (∀ u, x u ^ 2 + y u ^ 2 + z u ^ 2 = 1) ∧
      0 < x t ^ 2 ∧ 0 < y t ^ 2 ∧ 0 < z t ^ 2 := by
  let R := √(1+s^2)
  have hr : 0 < R := by unfold R; positivity
  have he : R^2 = 1+s^2 := Real.sq_sqrt (by positivity)
  let θ := fun u : ℝ => (2*R)*u
  let x := fun u => (s^2+cos (θ u))/R^2
  let y := fun u => s*(cos (θ u)-1)/R^2
  let z := fun u => sin (θ u)/R
  obtain ⟨t,ht,hm⟩ := exists_between
    (show 0 < min h (π/2/(2*R)) by have := Real.pi_pos; positivity)
  obtain ⟨hh',ht'⟩ := lt_min_iff.mp hm
  have hθ : 0 < θ t := by unfold θ; positivity
  have hb : θ t < π/2 := by
    unfold θ
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < 2*R)).mp ht'
  have hp := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hc : 0 < cos (θ t) := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hb⟩
  have hl : cos (θ t) < 1 := by nlinarith [Real.sin_sq_add_cos_sq (θ t)]
  refine ⟨t,ht,hh',x,y,z,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [x,θ,he,add_comm (s^2),div_self (by positivity : (1:ℝ)+s^2 ≠ 0)]
  · simp [y,θ]
  · simp [z,θ]
  · intro u
    have d : HasDerivAt θ (2*R) u := by simpa [θ] using (hasDerivAt_id' u).const_mul (2*R)
    refine ⟨?_,?_,?_⟩
    · convert ((d.cos.const_add (s^2)).div_const (R^2)) using 1
      unfold z
      field_simp
    · convert (((d.cos.sub_const 1).const_mul s).div_const (R^2)) using 1
      unfold z
      field_simp
    · convert (d.sin.div_const R) using 1
      unfold x y
      field_simp
      rw [he]; ring
  · intro u
    unfold x y z
    field_simp
    rw [show R^4 = (1+s^2)^2 by rw [← he]; ring,he]
    linear_combination (1+s^2)*Real.sin_sq_add_cos_sq (θ u)
  · unfold x; positivity
  · exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hs.ne' (sub_ne_zero.mpr hl.ne))
      (pow_ne_zero 2 hr.ne'))
  · unfold z; positivity

end Paper.Partial

#print axioms Paper.OneTwo.compact_choices
#print axioms Paper.OneTwo.zero_eq
#print axioms Paper.OneTwo.normalized
#print axioms Paper.OneTwo.halting_limit
#print axioms Paper.OneTwo.supported_eq
#print axioms Paper.OneTwo.supported_limit
#print axioms Paper.OneTwo.mass
#print axioms Paper.OneTwo.positive
#print axioms Paper.Partial.compression
#print axioms Paper.Partial.supported_factor
#print axioms Paper.Partial.support_trace
#print axioms Paper.Partial.reduce
#print axioms Paper.Partial.ambient_cone
#print axioms Paper.Partial.small_time
