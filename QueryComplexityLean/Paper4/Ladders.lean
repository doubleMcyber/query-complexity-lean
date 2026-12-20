import QueryComplexityLean.Paper4.Coordinates
import QueryComplexityLean.Paper4.Representation

noncomputable section
open Finset Matrix
namespace Paper.Slice.Source
open Grades
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {a b k d : ℕ}

/-- Every function on the k-subsets is in the span of the grade vectors. -/
theorem full (hk : 2*k ≤ Fintype.card Y) (f : SplitVec X Y)
    (h : ∀ x, x.1.card + x.2.card ≠ k → f x = 0) :
    f ∈ initials X Y k k := by
  rw [← filtration hk le_rfl]
  let P := fun z : Finset X × Finset Y => fun w => if w = z then (1:ℝ) else 0
  have e : f = ∑ z, f z • P z := by
    funext x
    simp [P,Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun z _ => ?_
  by_cases hz : z.1.card + z.2.card = k
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨z.1.card,z.2.card,hz.le,P z,?_,?_⟩)
    · intro w hw
      have ne : w ≠ z := by intro he; subst w; simp at hw
      simp [P,ne]
    funext x
    by_cases hx : x.1.card + x.2.card = k
    · have eq : z.1 ⊆ x.1 ∧ z.2 ⊆ x.2 ↔ x = z := by
        constructor
        · rintro ⟨hs,ht⟩
          have := card_le_card hs
          have := card_le_card ht
          exact Prod.ext (eq_of_subset_of_card_le hs (by omega)).symm
            (eq_of_subset_of_card_le ht (by omega)).symm
        · rintro rfl; simp
      change P z x = if x.1.card + x.2.card = k then
        ∑ u ∈ x.1.powerset, ∑ v ∈ x.2.powerset, P z (u,v) else 0
      rw [ite_eq_left hx,← Finset.sum_product]
      simp only [P,Finset.sum_ite_eq',Finset.mem_product,mem_powerset,eq]
    · have ne : x ≠ z := by intro he; subst x; contradiction
      simp [phi,hx,P,ne]
  · rw [h z hz,zero_smul]
    exact Submodule.zero_mem _

theorem graded_in {v : SplitVec X Y} (hv : v ∈ graded X Y k a b d) :
    v ∈ iso X Y k a b ∧ Level k d v := by
  rw [iso_coords]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,i,rfl,rfl⟩ := hx
    exact ⟨Submodule.subset_span ⟨r,i,rfl⟩,r.grade_level i⟩
  | zero => exact ⟨Submodule.zero_mem _,Submodule.zero_mem _,fun _ _ _ _ => zero_dotProduct _⟩
  | add x y _ _ hx hy =>
    exact ⟨Submodule.add_mem _ hx.1 hy.1,Submodule.add_mem _ hx.2.1 hy.2.1,
      fun e he z hz => by rw [add_dotProduct,hx.2.2 e he z hz,hy.2.2 e he z hz,zero_add]⟩
  | smul a x _ hx =>
    exact ⟨Submodule.smul_mem _ _ hx.1,Submodule.smul_mem _ _ hx.2.1,
      fun e he z hz => by rw [smul_dotProduct,hx.2.2 e he z hz,smul_zero]⟩

/-- The precise intersection, including levels outside this ladder. -/
theorem intersection (v : SplitVec X Y) :
    v ∈ iso X Y k a b ∧ Level k d v ↔ v ∈ graded X Y k a b d := by
  refine ⟨?_,graded_in⟩
  rintro ⟨hv,hl⟩
  obtain ⟨p,hp,ho⟩ := Slice.residual (graded X Y k a b d) v
  obtain ⟨hp',hl'⟩ := graded_in hp
  have hw := Submodule.sub_mem _ hv hp'
  have orth (r : Source X Y k a b) (i : Node X k a b) : (v-p) ⬝ᵥ r.grade i = 0 := by
    rcases lt_trichotomy (a+b+i.val) d with h|h|h
    · rw [sub_dotProduct,hl.2 _ h _ (r.grade_level i).1,hl'.2 _ h _ (r.grade_level i).1,sub_zero]
    · exact ho _ (Submodule.subset_span ⟨r,i,h,rfl⟩)
    · rw [dotProduct_comm,dotProduct_sub,(r.grade_level i).2 d h _ hl.1,
        (r.grade_level i).2 d h _ hl'.1,sub_zero]
  have all (y : SplitVec X Y) (hy : y ∈ iso X Y k a b) : (v-p) ⬝ᵥ y = 0 := by
    rw [iso_coords] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨r,i,rfl⟩ := hx; exact orth r i
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
    | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
  rwa [sub_eq_zero.mp (dotProduct_self_eq_zero.mp (all _ hw))]

end Paper.Slice.Source

namespace Paper.Slice
open Grades Source

variable {X Y I J : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {a b k : ℕ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem reproduce {p : I → Vec X} (h : Frame a p) (v : Vec X) (hv : primitive a v) :
    (∑ i, (p i ⬝ᵥ v) • p i) = v := by
  have hm := h.span v hv
  clear hv
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    simp [h.ortho,ite_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [dotProduct_add,add_smul,sum_add_distrib,hx,hy]
  | smul r x _ hx =>
    simp only [dotProduct_smul,smul_eq_mul,← smul_smul,← Finset.smul_sum,hx]

theorem product_reproduce {p : I → Vec X} {q : J → Vec Y}
    (hp : Frame a p) (hq : Frame b q) (v : SplitVec X Y) (hv : both a b v) :
    (∑ i : I × J, (pair (p i.1) (q i.2) ⬝ᵥ v) • pair (p i.1) (q i.2)) = v := by
  have hz (z : Finset X × Finset Y) : v z =
      ∑ x : Finset X, ∑ y : Finset Y, ∑ i : I, ∑ j : J,
        p i x * q j y * v (x,y) * (p i z.1 * q j z.2) := by
    have he := congrFun (reproduce hp _ (hv.1 z.2)) z.1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct,sum_mul] at he
    rw [← he,sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := (univ : Finset (Finset Y))) (t := (univ : Finset I))]
    refine sum_congr rfl fun i _ => ?_
    have he' := congrFun (reproduce hq _ (hv.2 x)) z.2
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct,sum_mul] at he'
    rw [← he',sum_comm (s := (univ : Finset J))]
    simp only [Finset.mul_sum,sum_mul]
    exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring
  funext z
  rw [hz z]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct,sum_mul]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,pair]

theorem pair_both {p : Vec X} {q : Vec Y} (hp : primitive a p) (hq : primitive b q) :
    both a b (pair p q) := by
  constructor
  · intro y
    refine ⟨fun z hz => by simp [pair,hp.1 z hz],?_⟩
    funext x
    simp only [lower,pair,← sum_mul]
    change lower p x * q y = 0
    rw [hp.2,Pi.zero_apply,zero_mul]
  · intro x
    refine ⟨fun z hz => by simp [pair,hq.1 z hz],?_⟩
    funext y
    simp only [lower,pair,← Finset.mul_sum]
    change p x * lower q y = 0
    rw [hq.2,Pi.zero_apply,mul_zero]

def row (ha : 2*a ≤ Fintype.card X) (hb : a+b ≤ k) (hk : 2*k ≤ Fintype.card Y)
    {p : I → Vec X} {q : J → Vec Y} (hp : Frame a p) (hq : Frame b q)
    (i : I × J) : Source X Y k a b :=
  ⟨ha,hb,hk,p i.1,q i.2,hp.mem _,hq.mem _⟩

def proj (j h : ℕ) : SplitVec X Y →ₗ[ℝ] SplitVec X Y where
  toFun f := project f j h
  map_add' := by intros; funext x; simp [project,sum_add_distrib]; split <;> simp
  map_smul' := by intros; funext x; simp [project,Finset.mul_sum]

/-- Joint primitive coordinates for every point of one ladder. -/
theorem T_expand {p : I → Vec X} {q : J → Vec Y} (hp : Frame a p) (hq : Frame b q)
    (s : Source X Y k a b) (u : Node X k a b) :
    s.T u = ∑ i : I × J, (pair (p i.1) (q i.2) ⬝ᵥ pair s.p s.q) •
      (row s.ha s.hb s.large hp hq i).T u := by
  let A : SplitVec X Y →ₗ[ℝ] SplitVec X Y := proj (a+u.val) (b+(k-a-b-u.val))
  have eq := congrArg A (product_reproduce hp hq _ (pair_both s.hp s.hq))
  rw [map_sum] at eq
  simp only [map_smul] at eq
  simp only [A,proj,LinearMap.coe_mk,AddHom.coe_mk,project_pair] at eq
  exact eq.symm

theorem grade_expand {p : I → Vec X} {q : J → Vec Y} (hp : Frame a p) (hq : Frame b q)
    (s : Source X Y k a b) (j : Node X k a b) :
    s.grade j = ∑ i : I × J, (pair (p i.1) (q i.2) ⬝ᵥ pair s.p s.q) •
      (row s.ha s.hb s.large hp hq i).grade j := by
  simp only [Source.grade,Source.embed,LinearMap.coe_mk,AddHom.coe_mk,Finset.smul_sum]
  rw [sum_comm (s := (univ : Finset (I × J)))]
  refine sum_congr rfl fun u _ => ?_
  rw [T_expand hp hq s u,Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

def orthoblocks (R : I × J → Source X Y k a b) :=
  (∀ i j u v, (R i).grade u ⬝ᵥ (R j).grade v =
    if i = j ∧ u = v then 1 else 0) ∧
  (iso X Y k a b = Submodule.span ℝ {z : SplitVec X Y |
    ∃ i : I × J, ∃ u, z = (R i).grade u}) ∧
  (∀ u : Node X k a b, graded X Y k a b (a+b+u.val) =
    Submodule.span ℝ (Set.range (fun i => (R i).grade u)))

theorem blocks (ha : 2*a ≤ Fintype.card X) (hb : a+b ≤ k) (hk : 2*k ≤ Fintype.card Y) :
    ∃ R : Fin (mult (Fintype.card X) a) × Fin (mult (Fintype.card Y) b) →
      Source X Y k a b, orthoblocks R := by
  obtain ⟨p,hp⟩ := frame ha
  obtain ⟨q,hq⟩ := frame (by omega : 2*b ≤ Fintype.card Y)
  let R := row ha hb hk hp hq
  refine ⟨R,?_,?_,?_⟩
  · intro i j u v
    rw [grade_inner]
    simp only [R,row,hp.ortho,hq.ortho,Prod.ext_iff]
    split_ifs <;> simp_all only [mul_one,mul_zero] <;> tauto
  · rw [iso_coords]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨s,j,rfl⟩
      rw [grade_expand hp hq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i,j,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,j,rfl⟩
      exact Submodule.subset_span ⟨R i,j,rfl⟩
  · intro u
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨s,j,hj,rfl⟩
      have he : j = u := Fin.ext (by omega)
      subst j
      rw [grade_expand hp hq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨R i,u,rfl,rfl⟩

/-- Tensor product in the matrix realization. -/
def W (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (a b : ℕ) : Submodule ℝ (SplitVec X Y) :=
  Submodule.span ℝ {v | ∃ (p : Vec X) (q : Vec Y), primitive a p ∧ primitive b q ∧ v = pair p q}

theorem mem_W (ha : 2*a ≤ Fintype.card X) (hb : 2*b ≤ Fintype.card Y)
    {v : SplitVec X Y} : v ∈ W X Y a b ↔ both a b v := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨p,q,hp,hq,rfl⟩ := hx; exact pair_both hp hq
    | zero => exact ⟨fun _ => (prim X a).zero_mem,fun _ => (prim Y b).zero_mem⟩
    | add x y _ _ hx hy =>
      exact ⟨fun z => (prim X a).add_mem (hx.1 z) (hy.1 z),
        fun z => (prim Y b).add_mem (hx.2 z) (hy.2 z)⟩
    | smul c x _ hx =>
      exact ⟨fun z => (prim X a).smul_mem c (hx.1 z),
        fun z => (prim Y b).smul_mem c (hx.2 z)⟩
  · intro h
    obtain ⟨p,hp⟩ := frame ha
    obtain ⟨q,hq⟩ := frame hb
    rw [← product_reproduce hp hq _ h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_,_,hp.mem i.1,hq.mem i.2,rfl⟩)

def Tmap (Y : Type*) (u : Node X k a b) :
    SplitVec X Y →ₗ[ℝ] SplitVec X Y := proj (a+u.val) (b+(k-a-b-u.val))

theorem Tmap_pair (s : Source X Y k a b) (u : Node X k a b) :
    Tmap Y u (pair s.p s.q) = s.T u := project_pair _ _ _ _

theorem tensor_inner (ha : 2*a ≤ Fintype.card X) (hb : a+b ≤ k) (hk : 2*k ≤ Fintype.card Y)
    (u v : Node X k a b) {f g : SplitVec X Y}
    (hf : f ∈ W X Y a b) (hg : g ∈ W X Y a b) :
    Tmap Y u f ⬝ᵥ Tmap Y v g = (if u = v then weight X Y k a b u else 0) * (f ⬝ᵥ g) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    let r : Source X Y k a b := ⟨ha,hb,hk,p,q,hp,hq⟩
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨p',q',hp',hq',rfl⟩ := hg
      let s : Source X Y k a b := ⟨ha,hb,hk,p',q',hp',hq'⟩
      change Tmap Y u (pair r.p r.q) ⬝ᵥ Tmap Y v (pair s.p s.q) = _
      rw [Tmap_pair r,Tmap_pair s,r.inner,pair_inner,ite_mul,zero_mul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,dotProduct_add,dotProduct_add,hx,hy,mul_add]
    | smul a x _ hx => rw [map_smul,dotProduct_smul,dotProduct_smul,hx,smul_eq_mul,smul_eq_mul]; ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,add_dotProduct,add_dotProduct,hx,hy,mul_add]
  | smul a x _ hx => rw [map_smul,smul_dotProduct,smul_dotProduct,hx,smul_eq_mul,smul_eq_mul]; ring

def pack (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (k a b : ℕ) : (Node X k a b → W X Y a b) →ₗ[ℝ] SplitVec X Y where
  toFun f := ∑ u, Tmap Y u (f u).val
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum]

theorem weighted_isometry (ha : 2*a ≤ Fintype.card X) (hb : a+b ≤ k) (hk : 2*k ≤ Fintype.card Y)
    (f g : Node X k a b → W X Y a b) :
    pack X Y k a b f ⬝ᵥ pack X Y k a b g =
      ∑ u, weight X Y k a b u * ((f u).val ⬝ᵥ (g u).val) := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,sum_dotProduct,dotProduct_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single u]
  · rw [tensor_inner ha hb hk u u (f u).property (g u).property,ite_eq_left rfl]
  · intro v _ hv
    rw [tensor_inner ha hb hk v u (f v).property (g u).property,ite_eq_right hv,zero_mul]
  · simp

theorem range_pack (ha : 2*a ≤ Fintype.card X) (hb : a+b ≤ k) (hk : 2*k ≤ Fintype.card Y) :
    LinearMap.range (pack X Y k a b) = iso X Y k a b := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    simp only [pack,LinearMap.coe_mk,AddHom.coe_mk]
    refine Submodule.sum_mem _ fun u _ => ?_
    have aux (v : SplitVec X Y) (hv : v ∈ W X Y a b) : Tmap Y u v ∈ iso X Y k a b := by
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p,q,hp,hq,rfl⟩ := hx
        let s : Source X Y k a b := ⟨ha,hb,hk,p,q,hp,hq⟩
        unfold iso
        exact Submodule.subset_span ⟨s,u,Tmap_pair s u⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
    exact aux _ (f u).property
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,u,rfl⟩
    let v : W X Y a b := ⟨pair s.p s.q,Submodule.subset_span ⟨_,_,s.hp,s.hq,rfl⟩⟩
    refine ⟨fun i => if i = u then v else 0,?_⟩
    simp only [pack,LinearMap.coe_mk,AddHom.coe_mk]
    rw [sum_eq_single u]
    · rw [ite_eq_left rfl]
      exact Tmap_pair _ _
    · intro i _ hi
      simp [hi]
    · simp

theorem pack_sign (f : Node X k a b → W X Y a b) :
    sign (pack X Y k a b f) = pack X Y k a b (fun i => z a i • f i) := by
  funext x
  simp only [sign,pack,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Finset.mul_sum,
    Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x.1.card = a+i.val
  · rw [h]; rfl
  · simp [Tmap,proj,project,h]

theorem pack_equivariant (ha : 2*a ≤ Fintype.card X) (hb : 2*b ≤ Fintype.card Y)
    (f : Node X k a b → W X Y a b) (g : GroupXY X Y) :
    act g (pack X Y k a b f) = pack X Y k a b
      (fun i => ⟨act g (f i).val,(mem_W ha hb).mpr (act_both ((mem_W ha hb).mp (f i).property) g)⟩) := by
  funext x
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Tmap,proj,project_comm]
  simp only [act,Finset.sum_apply]


theorem dim_W (ha : 2*a ≤ Fintype.card X) (hb : 2*b ≤ Fintype.card Y) :
    Module.finrank ℝ (W X Y a b) = mult (Fintype.card X) a * mult (Fintype.card Y) b := by
  obtain ⟨p,hp⟩ := frame ha
  obtain ⟨q,hq⟩ := frame hb
  let D := Fin (mult (Fintype.card X) a) × Fin (mult (Fintype.card Y) b)
  let B : D → SplitVec X Y := fun i => pair (p i.1) (q i.2)
  have eq : W X Y a b = Submodule.span ℝ (Set.range B) := by
    apply le_antisymm
    · intro v hv
      have he := product_reproduce hp hq v ((mem_W ha hb).mp hv)
      rw [← he]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      unfold W
      exact Submodule.subset_span ⟨_,_,hp.mem i.1,hq.mem i.2,rfl⟩
  have orth (i j : D) : B i ⬝ᵥ B j = if i = j then 1 else 0 := by
    have e : i = j ↔ i.1 = j.1 ∧ i.2 = j.2 := ⟨by rintro rfl; simp,fun h => Prod.ext h.1 h.2⟩
    simp only [B,pair_inner,hp.ortho,hq.ortho,e]
    split_ifs <;> simp_all only [mul_one,mul_zero] ; tauto
  have lin : LinearIndependent ℝ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have e := congrArg (fun v : SplitVec X Y => v ⬝ᵥ B i) hc
    simpa [sum_dotProduct,smul_dotProduct,orth] using e
  rw [eq,finrank_span_eq_card lin]
  simp [D]

theorem iso_orth {c d : ℕ} (ne : a ≠ c ∨ b ≠ d) {v w : SplitVec X Y}
    (hv : v ∈ iso X Y k a b) (hw : w ∈ iso X Y k c d) : v ⬝ᵥ w = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,i,rfl⟩ := hx
    induction hw using Submodule.span_induction with
    | mem y hy => obtain ⟨s,j,rfl⟩ := hy; exact r.orth s ne i j
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
    | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,zero_add]
  | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]

end Paper.Slice

namespace Paper.Grades
open scoped Matrix.Norms.L2Operator
open Filter

/-- The spectral formula for cos(πT) when the j-th column of F is
the eigenvector of multiplication by u for eigenvalue j. -/
def spectral {l : ℕ} (F : Mat (Idx l)) (f : ℝ → ℝ) :=
  F * diagonal (fun j => f j.val) * Fᵀ

theorem spectral_cos {l : ℕ} (F : Mat (Idx l)) (a : ℕ) :
    parity a F = (-1:ℝ)^a • spectral F (fun u => Real.cos (u * Real.pi)) := by
  ext i j
  simp only [parity,spectral,Matrix.smul_apply,smul_eq_mul,Z,Matrix.mul_apply,
    diagonal_apply,z,Real.cos_nat_mul_pi,pow_add,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split <;> ring

theorem polar_diagonal {l : ℕ} {S : Mat (Idx l)} {a : ℕ}
    (h : ∀ i, 0 < z a i * S i i) :
    Z a l * Z a l = 1 ∧ (Z a l)ᵀ = Z a l ∧
    ∀ i, S i i ≠ 0 ∧ z a i = S i i / |S i i| := by
  refine ⟨?_,by simp [Z],?_⟩
  · ext i j
    rw [Z,diagonal_mul,diagonal_apply,one_apply]
    split
    · exact zsq _ _
    · rw [mul_zero]
  intro i
  have hs := h i
  have hn : S i i ≠ 0 := by intro e; rw [e,mul_zero] at hs; exact lt_irrefl _ hs
  refine ⟨hn,(eq_div_iff (abs_ne_zero.mpr hn)).mpr ?_⟩
  have h1 := zsq a i
  have e : z a i = 1 ∨ z a i = -1 := by
    have ez : (z a i - 1)*(z a i + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp ez with e|e
    · left; linarith
    · right; linarith
  rcases e with e|e
  · rw [e,one_mul] at hs
    rw [e,one_mul,abs_of_pos hs]
  · rw [e,neg_one_mul] at hs
    rw [e,neg_one_mul,abs_of_neg (by linarith : S i i < 0),neg_neg]

theorem trivial {l : ℕ} (F : Mat (Idx l)) (a : ℕ) (h : F*Fᵀ = 1) (hl : l = 0) :
    Z a l * parity a F = 1 := by
  subst l
  have same (i j : Idx 0) : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have one (i : Idx 0) (f : Idx 0 → ℝ) : ∑ j, f j = f i :=
    sum_eq_single i (fun j _ ne => (ne (same j i)).elim) (by simp)
  ext i j
  rw [same j i,Z,diagonal_mul,parity,Matrix.mul_apply,one i,Z,
    mul_diagonal,transpose_apply,one_apply,ite_eq_left rfl]
  have hi := congrArg (fun M : Mat (Idx 0) => M i i) h
  change (F*Fᵀ) i i = (1 : Mat (Idx 0)) i i at hi
  rw [Matrix.mul_apply,one i,transpose_apply,one_apply,ite_eq_left rfl] at hi
  calc
    _ = (z a i * z a i) * (F i i * F i i) := by ring
    _ = _ := by rw [hi,zsq,one_mul]

/-- A uniform Euclidean operator bound survives direct sums of arbitrary
finite multiplicities. The family of block sizes may be dependent. -/
theorem direct_bound {B : Type*} [Fintype B] {D : B → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (E : ∀ i, Mat (D i)) (x : ∀ i, EuclideanSpace ℝ (D i)) (C : ℝ)
    (h : ∀ i, ‖E i‖ ≤ C) :
    ∑ i, ‖(EuclideanSpace.equiv (D i) ℝ).symm (E i *ᵥ (x i))‖^2 ≤
      C^2 * ∑ i, ‖x i‖^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Matrix.l2_opNorm_mulVec (E i) (x i)).trans
    (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))) _


variable {l : ℕ}

def timesU : (Idx l → ℝ) →ₗ[ℝ] (Idx l → ℝ) where
  toFun v u := (u.val:ℝ)*v u
  map_add' := by intros; funext u; simp [mul_add]
  map_smul' := by intros; funext u; simp [mul_left_comm]

theorem times_incidence (n m K N i : ℕ) :
    timesU (incidence n m K N i 0) = ((i:ℝ)+1) • incidence n m K N (i+1) 0 +
      (i:ℝ) • incidence n m K N i 0 := by
  funext u
  simp only [incidence,Nat.choose_zero_right,Nat.cast_one,mul_one,Pi.add_apply,
    timesU,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
  have h : ((u.val.choose (i+1)):ℝ)*(i+1) = u.val.choose i * ((u.val:ℝ)-i) := by
    by_cases he : i ≤ u.val
    · rw [← Nat.cast_sub he]
      exact_mod_cast Nat.choose_succ_right_eq u.val i
    rw [Nat.choose_eq_zero_of_lt (by omega : u.val < i+1),
      Nat.choose_eq_zero_of_lt (by omega : u.val < i)]
    simp
  linear_combination -√(w n m K u N)*h

def jacobi (F : Mat (Idx l)) := spectral F id

theorem jacobi_entry (F : Mat (Idx l)) (i j : Idx l) :
    jacobi F i j = F i ⬝ᵥ timesU (F j) := by
  rw [jacobi,spectral,Matrix.mul_apply,dotProduct]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_diagonal,transpose_apply]
  exact mul_assoc _ _ _

theorem jacobi_symm (F : Mat (Idx l)) : (jacobi F)ᵀ = jacobi F := by
  simp [jacobi,spectral,Matrix.transpose_mul,Matrix.mul_assoc]

/-- Positive leading terms of the orthonormal polynomials in the
unnormalized binomial basis. The remaining terms have lower grade. -/
theorem triangular {n m K N : ℕ} (hN : m+K ≤ N) (i : Idx (min n K)) :
    let F := schmidt (binomial n m K) N
    ∃ a : ℝ, 0 < a ∧ ∃ v ∈ flag F (Set.Iio i),
      incidence n m K N i 0 = a • F i + v := by
  let Q := binomial n m K
  let G := schmidt Q
  let d := √(normSq Q G i N)
  have hd : 0 < d := Real.sqrt_pos.mpr ((finite_basis hN).1 i)
  have hw : 0 < w n m K i N := by
    unfold w
    exact_mod_cast Ladder.weight_pos (by omega : K ≤ N-m) (Nat.le_of_lt_succ i.isLt)
  let c := √(w n m K i N)
  have hc : 0 < c := Real.sqrt_pos.mpr hw
  refine ⟨c*d,mul_pos hc hd,c • projRow Q G N i,?_,?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,Finset.mem_Iio.mp hj,rfl⟩))
  · have hg : Q N i = d • G N i + projRow Q G N i := by
      rw [← sub_eq_iff_eq_add,← residual_eq]
      funext u
      change residual Q G i u N = d * schmidt Q N i u
      rw [constructed_at]
      change _ = d * (residual Q G i u N * (1/d))
      field_simp
    rw [incidence_zero hN]
    change c • Q N i = (c*d) • G N i + c • projRow Q G N i
    rw [hg,smul_add,smul_smul]

/-- Multiplication by u has no entries more than one diagonal away
and has strictly positive first off-diagonal. -/
theorem jacobi_edges {n m K N : ℕ} (hN : m+K ≤ N) :
    let F := schmidt (binomial n m K) N
    ∀ i j : Idx (min n K), j < i →
      (j.val+1 < i.val → jacobi F i j = 0) ∧
      (j.val+1 = i.val → 0 < jacobi F i j) := by
  intro F
  have orth (i j : Idx (min n K)) : F i ⬝ᵥ F j = if i = j then 1 else 0 := by
    have hh : F * Fᵀ = 1 := (finite_basis hN).2.1
    have hh' := congrArg (fun M : Mat (Idx (min n K)) => M i j) hh
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,dotProduct] using hh'
  have orth_low (i j : Idx (min n K)) (le : j ≤ i) (v : Idx (min n K) → ℝ)
      (hv : v ∈ flag F (Set.Iio j)) : F i ⬝ᵥ v = 0 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,hu,rfl⟩ := hx
      have h : u < i := lt_of_lt_of_le (show u < j from hu) le
      rw [orth,ite_eq_right h.ne']
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
    | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
  intro i j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hji
    have hlt : j.val < i.val := hji
    let u : Idx (min n K) := ⟨j.val+1,by have := i.isLt; omega⟩
    have le : u ≤ i := hlt
    obtain ⟨a,ha,v,hv,ev⟩ := triangular hN j
    obtain ⟨b,hb,w,hw,ew⟩ := triangular hN u
    have low (x : Idx (min n K) → ℝ) (hx : x ∈ flag F (Set.Iio j)) :
        F i ⬝ᵥ timesU x = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t,ht,rfl⟩ := hx
        have ht' : t < j := ht
        rw [← jacobi_entry]
        exact (ih t ht' (lt_trans ht' hji)).1 (by have : t.val < j.val := ht'; omega)
      | zero => rw [map_zero,dotProduct_zero]
      | add x y _ _ hx hy => rw [map_add,dotProduct_add,hx,hy,zero_add]
      | smul a x _ hx => rw [map_smul,dotProduct_smul,hx,smul_zero]
    have e := times_incidence n m K N j
    change timesU (incidence n m K N j 0) = ((j.val:ℝ)+1) • incidence n m K N u 0 + (j.val:ℝ) • incidence n m K N j 0 at e
    rw [ev,ew,map_add,map_smul] at e
    have he := congrArg (fun x => F i ⬝ᵥ x) e
    change F i ⬝ᵥ (a • timesU (F j) + timesU v) =
      F i ⬝ᵥ (((j.val:ℝ)+1) • (b • F u+w) + (j.val:ℝ) • (a • F j+v)) at he
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,low _ hv,
      orth_low _ _ le _ hw,orth_low _ _ hji.le _ hv,orth,ite_eq_right hji.ne',
      mul_zero,add_zero] at he
    change (j.val+1 < i.val → jacobi F i j = 0) ∧ (j.val+1 = i.val → 0 < jacobi F i j)
    rw [jacobi_entry]
    constructor
    · intro h
      have ne : i ≠ u := fun e => h.ne' (congrArg Fin.val e)
      rw [ite_eq_right ne,mul_zero,mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left ha.ne'
    · intro h
      have eq : i = u := Fin.ext h.symm
      rw [ite_eq_left eq,mul_one] at he
      exact pos_of_mul_pos_right (he.symm ▸ (by positivity : 0 < ((j.val:ℝ)+1)*b)) ha.le

end Paper.Grades

namespace Paper.Slice.Source

open Finset
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {k d : ℕ}

def splitLinear (X Y : Type*) : Vec (X ⊕ Y) →ₗ[ℝ] SplitVec X Y where
  toFun p z := p (sumEquiv.symm z)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def incLayer (X Y : Type*) (k : ℕ) :=
  (phi X Y k).comp (splitLinear X Y)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem incLayer_eq (p : Vec (X ⊕ Y)) :
    incLayer X Y k p = splitLinear X Y (lift p k) := by
  funext x
  have he : (∑ z ∈ x.1.powerset, ∑ w ∈ x.2.powerset, p (sumEquiv.symm (z,w))) =
      ∑ u ∈ (sumEquiv.symm x).powerset, p u := by
    let g := fun w : Finset X × Finset Y => p (sumEquiv.symm w)
    change (∑ z ∈ x.1.powerset, ∑ w ∈ x.2.powerset, g (z,w)) = _
    rw [← Finset.sum_product]
    refine sum_bij (fun z _ => sumEquiv.symm z) ?_ ?_ ?_ ?_
    · intro z hz
      simpa [disjSum_subset] using hz
    · intro z _ w _ h
      exact sumEquiv.symm.injective h
    · intro u hu
      refine ⟨sumEquiv u,?_,sumEquiv.symm_apply_apply _⟩
      have h : sumEquiv u ≤ x := sumEquiv.le_symm_apply.mp (mem_powerset.mp hu)
      exact mem_product.mpr ⟨mem_powerset.mpr h.1,mem_powerset.mpr h.2⟩
    · intros; rfl
  simp only [incLayer,LinearMap.comp_apply,splitLinear,phi,LinearMap.coe_mk,AddHom.coe_mk,lift]
  rw [he,show (sumEquiv.symm x).card = x.1.card + x.2.card from card_disjSum x.1 x.2]

omit [DecidableEq X] [DecidableEq Y] in
theorem incLayer_dot (p q : Vec (X ⊕ Y)) :
    incLayer X Y k p ⬝ᵥ incLayer X Y k q = lift p k ⬝ᵥ lift q k := by
  rw [incLayer_eq,incLayer_eq]
  exact Equiv.sum_comp sumEquiv.symm.toEquiv (fun z => lift p k z * lift q k z)

theorem incLayer_mem {c : ℕ} {p : Vec (X ⊕ Y)} (hp : onLayer c p) (hc : c ≤ d) :
    incLayer X Y k p ∈ Filt X Y k d := by
  let P := fun z : Finset X × Finset Y => fun w => if w = z then (1:ℝ) else 0
  have eq : splitLinear X Y p = ∑ z, p (sumEquiv.symm z) • P z := by
    funext z
    simp [splitLinear,P,Finset.sum_apply]
  rw [incLayer,LinearMap.comp_apply,eq,map_sum]
  refine Submodule.sum_mem _ fun z _ => ?_
  by_cases h : z.1.card + z.2.card = c
  · rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,h.le.trans hc,P z,?_,rfl⟩)
    intro w hw
    have hn : w ≠ z := by intro he; subst w; simp at hw
    simp [P,hn]
  · rw [hp _ (by simpa using h),zero_smul,map_zero]
    exact Submodule.zero_mem _

def cumulative (X Y : Type*) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (k d : ℕ) :=
  Submodule.span ℝ {v : SplitVec X Y | ∃ c ≤ d, ∃ p : Vec (X ⊕ Y),
    primitive c p ∧ v = incLayer X Y k p}

theorem ambient_flag (hd : d ≤ k) (hk : 2*k ≤ Fintype.card (X ⊕ Y)) :
    Filt X Y k d = cumulative X Y k d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,h,hj,f,hf,rfl⟩
    let p : Vec (X ⊕ Y) := fun z => f (sumEquiv z)
    have hp : p ∈ spanAt (X ⊕ Y) (j+h) := by
      rw [decomposition _ (by omega)]
      change onLayer (j+h) p
      intro z hz
      refine hf _ ?_
      have e := z.card_toLeft_add_card_toRight
      simp only [sumEquiv_apply_fst,sumEquiv_apply_snd]
      omega
    have he : f = splitLinear X Y p := by
      funext z
      change f z = f (sumEquiv (sumEquiv.symm z))
      rw [OrderIso.apply_symm_apply]
    rw [he]
    change incLayer X Y k p ∈ cumulative X Y k d
    clear he
    clear_value p
    induction hp using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨c,hc,q,hq,rfl⟩ := hz
      have hs : incLayer X Y k (lift q (j+h)) =
          (((k-c).choose (j+h-c)):ℝ) • incLayer X Y k q := by
        rw [incLayer_eq,incLayer_eq,composition hq.1 (by omega) (by omega),map_smul]
      rw [hs]
      refine Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨c,by omega,q,hq,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨c,hc,p,hp,rfl⟩
    exact incLayer_mem hp.1 hc

/-- Incidence levels are exactly the lifts of primitives on the *whole*
ground set. This is the Johnson realization used for the global Pᵢ. -/
theorem johnson (hd : d ≤ k) (hk : 2*k ≤ Fintype.card (X ⊕ Y)) (v : SplitVec X Y) :
    Level k d v ↔ ∃ p : Vec (X ⊕ Y), primitive d p ∧ v = splitLinear X Y (lift p k) := by
  have forward {p : Vec (X ⊕ Y)} (hp : primitive d p) : Level k d (incLayer X Y k p) := by
    refine ⟨incLayer_mem hp.1 le_rfl,fun e he y hy => ?_⟩
    rw [ambient_flag (by omega) hk] at hy
    induction hy using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨c,hc,q,hq,rfl⟩ := hu
      rw [incLayer_dot,dotProduct_comm,orthogonal hq hp (by omega) hd]
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
    | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
  constructor
  · rintro ⟨hv,orth⟩
    let U := (prim (X ⊕ Y) d).map (incLayer X Y k)
    obtain ⟨w,hw,ho⟩ := Slice.residual U v
    obtain ⟨p,hp,rfl⟩ := hw
    have ht := forward hp
    have hr := Submodule.sub_mem _ hv ht.1
    have all (y : SplitVec X Y) (hy : y ∈ Filt X Y k d) :
        (v - incLayer X Y k p) ⬝ᵥ y = 0 := by
      rw [ambient_flag hd hk] at hy
      induction hy using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨c,hc,q,hq,rfl⟩ := hu
        rcases hc.eq_or_lt with h|h
        · subst c
          exact ho _ ⟨q,hq,rfl⟩
        · have hm := incLayer_mem (k := k) hq.1 le_rfl
          rw [sub_dotProduct,orth c h _ hm,ht.2 c h _ hm,sub_zero]
      | zero => exact dotProduct_zero _
      | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
      | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
    exact ⟨p,hp,(sub_eq_zero.mp (dotProduct_self_eq_zero.mp (all _ hr))).trans (incLayer_eq _)⟩
  · rintro ⟨p,hp,rfl⟩
    rw [← incLayer_eq]
    exact forward hp

theorem johnson_intersection {a b : ℕ} (hd : d ≤ k) (hk : 2*k ≤ Fintype.card Y)
    (v : SplitVec X Y) :
    (v ∈ iso X Y k a b ∧
      ∃ p : Vec (X ⊕ Y), primitive d p ∧ v = splitLinear X Y (lift p k)) ↔
        v ∈ graded X Y k a b d := by
  rw [← johnson hd (by rw [Fintype.card_sum]; omega),intersection]

end Paper.Slice.Source

#print axioms Paper.Slice.Source.full
#print axioms Paper.Slice.Source.intersection
#print axioms Paper.Slice.product_reproduce
#print axioms Paper.Slice.T_expand
#print axioms Paper.Slice.grade_expand
#print axioms Paper.Slice.blocks
#print axioms Paper.Slice.mem_W
#print axioms Paper.Slice.tensor_inner
#print axioms Paper.Slice.weighted_isometry
#print axioms Paper.Slice.range_pack
#print axioms Paper.Slice.pack_sign
#print axioms Paper.Slice.pack_equivariant
#print axioms Paper.Grades.spectral_cos
#print axioms Paper.Grades.polar_diagonal
#print axioms Paper.Grades.trivial
#print axioms Paper.Grades.direct_bound
#print axioms Paper.Slice.dim_W
#print axioms Paper.Slice.iso_orth
#print axioms Paper.Grades.jacobi_entry
#print axioms Paper.Grades.jacobi_symm
#print axioms Paper.Grades.triangular
#print axioms Paper.Grades.jacobi_edges
#print axioms Paper.Slice.Source.incLayer_eq
#print axioms Paper.Slice.Source.ambient_flag
#print axioms Paper.Slice.Source.johnson
#print axioms Paper.Slice.Source.johnson_intersection
