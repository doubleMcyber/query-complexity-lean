import QueryComplexityLean.Paper4.Grades
import QueryComplexityLean.Paper4.Slice

/-! Orthonormal coordinates on the primitive spaces and their images
under the lift maps. The base sets are the two sides of the sector. -/
noncomputable section
open Finset Module Matrix
open scoped RealInnerProductSpace
namespace Paper.Slice

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def prim (X : Type*) [DecidableEq X] [Fintype X] (c : ℕ) : Submodule ℝ (Vec X) where
  carrier := {p | primitive c p}
  zero_mem' := by
    exact ⟨fun _ _ => rfl, by funext x; simp [lower]⟩
  add_mem' := by
    intro p q hp hq
    change primitive c p at hp
    change primitive c q at hq
    refine ⟨fun x hx => by simp [hp.1 x hx,hq.1 x hx],?_⟩
    funext x
    simp only [lower,Pi.add_apply,sum_add_distrib]
    change lower p x + lower q x = 0
    rw [hp.2,hq.2,Pi.zero_apply,zero_add]
  smul_mem' := by
    intro r p hp
    change primitive c p at hp
    refine ⟨fun x hx => by simp [hp.1 x hx],?_⟩
    rw [lower_smul,hp.2,smul_zero]

theorem dim_prim {c : ℕ} (hc : 2*c ≤ Fintype.card X) :
    finrank ℝ (prim X c) = Grades.mult (Fintype.card X) c := by
  cases c with
  | zero =>
    have eq : prim X 0 = layer X 0 := by
      ext p
      change primitive 0 p ↔ onLayer 0 p
      refine ⟨And.left,fun h => ⟨h,?_⟩⟩
      funext x
      refine sum_eq_zero fun a ha => h _ ?_
      rw [card_insert_of_notMem (mem_sdiff.mp ha).2]
      omega
    rw [eq,dim_layer]
    simp [Grades.mult]
  | succ j =>
    have eq : prim X (j+1) = (LinearMap.ker (L X j)).map (layer X (j+1)).subtype := by
      ext p
      constructor
      · intro hp
        change primitive (j+1) p at hp
        exact ⟨⟨p,hp.1⟩,LinearMap.mem_ker.mpr (Subtype.ext hp.2),rfl⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v.property,congrArg Subtype.val (LinearMap.mem_ker.mp hv)⟩
    rw [eq,Submodule.finrank_map_subtype_eq,dim_primitive hc]
    rfl

structure Frame {I : Type*} [DecidableEq I] (c : ℕ) (p : I → Vec X) : Prop where
  mem : ∀ i, primitive c (p i)
  ortho : ∀ i j, p i ⬝ᵥ p j = if i = j then 1 else 0
  span : ∀ v, primitive c v → v ∈ Submodule.span ℝ (Set.range p)

theorem frame {c : ℕ} (hc : 2*c ≤ Fintype.card X) :
    ∃ p : Fin (Grades.mult (Fintype.card X) c) → Vec X, Frame c p := by
  let e : Vec X ≃ₗ[ℝ] EuclideanSpace ℝ (Finset X) := (WithLp.linearEquiv 2 ℝ _).symm
  let U := (prim X c).map e.toLinearMap
  have dim : finrank ℝ U = Grades.mult (Fintype.card X) c :=
    (e.finrank_map_eq (prim X c)).trans (dim_prim hc)
  let B := (stdOrthonormalBasis ℝ U).reindex (finCongr dim)
  let F := e.symm.toLinearMap.comp U.subtype
  refine ⟨fun i => F (B i),?_⟩
  constructor
  · intro i
    obtain ⟨v,hv,he⟩ := (B i).property
    change e v = (B i).val at he
    change primitive c (e.symm (B i).val)
    rwa [← he,e.symm_apply_apply]
  · intro i j
    have h := orthonormal_iff_ite.mp B.orthonormal j i
    change ⟪(B j).val,(B i).val⟫ = _ at h
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [F,e,eq_comm] using h
  · intro v hv
    let y : U := ⟨e v,⟨v,hv,rfl⟩⟩
    have he : F y = v := e.symm_apply_apply v
    have hy : y ∈ Submodule.span ℝ (Set.range B) := by
      change y ∈ Submodule.span ℝ (Set.range B.toBasis)
      rw [B.toBasis.span_eq]
      exact Submodule.mem_top
    rw [← he]
    clear he
    clear_value y
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u z _ _ hu hz => rw [map_add]; exact Submodule.add_mem _ hu hz
    | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ a hz

open Grades

/-- A choice of a non-normalized vector in each of the two primitive spaces. -/
structure Source (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (k a b : ℕ) where
  ha : 2*a ≤ Fintype.card X
  hb : a+b ≤ k
  large : 2*k ≤ Fintype.card Y
  p : Vec X
  q : Vec Y
  hp : primitive a p
  hq : primitive b q

namespace Source
variable {k a b c d : ℕ}
abbrev Node (X : Type*) [Fintype X] (k a b : ℕ) :=
  Idx (min (Fintype.card X-2*a) (k-a-b))

variable (r : Source X Y k a b)
def T (u : Node X k a b) : SplitVec X Y := arm r.p r.q a b (k-a-b) u

def weight (X Y : Type*) [Fintype X] [Fintype Y] (k a b : ℕ) (u : Node X k a b) :=
  w (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b) u (Fintype.card X+Fintype.card Y)

theorem inner (s : Source X Y k a b) (u v : Node X k a b) :
    r.T u ⬝ᵥ s.T v = if u = v then weight X Y k a b u * ((r.p ⬝ᵥ s.p)*(r.q ⬝ᵥ s.q)) else 0 := by
  have := r.large
  have := r.hb
  unfold T
  rw [arm_inner r.hp s.hp r.hq s.hq r.ha (by omega)]
  simp only [weight,w,Ladder.weight, Nat.cast_mul, Nat.add_sub_add_left, Fin.val_inj]

theorem separate {c d j h : ℕ} {p p' : Vec X} (hp : primitive c p) (hp' : primitive d p')
    (hj : c ≤ j) (hh : d ≤ h) (ne : c ≠ d) :
    lift p j ⬝ᵥ lift p' h = 0 := by
  by_cases e : j = h
  · subst h
    rcases lt_or_gt_of_ne ne with hl|hl
    · exact orthogonal hp hp' hl hh
    · rw [dotProduct_comm]; exact orthogonal hp' hp hl hj
  exact disjoint_layers e (lift_support _ _) (lift_support _ _)

theorem orth (s : Source X Y k c d) (ne : a ≠ c ∨ b ≠ d)
    (u : Node X k a b) (v : Node X k c d) : r.T u ⬝ᵥ s.T v = 0 := by
  unfold T arm
  rw [pair_inner]
  rcases ne with h|h
  · rw [separate r.hp s.hp (by omega) (by omega) h,zero_mul]
  · rw [separate r.hq s.hq (by omega) (by omega) h,mul_zero]

include r in
theorem enough : Fintype.card X+2*b+(k-a-b) ≤ Fintype.card X+Fintype.card Y := by
  have := r.large
  have := r.hb
  omega

include r in
theorem positive (u : Node X k a b) : 0 < weight X Y k a b u := by
  have h := r.enough
  unfold weight w
  exact_mod_cast Ladder.weight_pos (by omega : k-a-b ≤
    Fintype.card X+Fintype.card Y-(Fintype.card X+2*b)) (Nat.le_of_lt_succ u.isLt)

def embed : (Node X k a b → ℝ) →ₗ[ℝ] SplitVec X Y where
  toFun f := ∑ u, (f u / √(weight X Y k a b u)) • r.T u
  map_add' := by intros; simp [add_div,add_smul,sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,smul_smul,mul_div_assoc]

theorem embed_inner (s : Source X Y k a b) (f g : Node X k a b → ℝ) :
    r.embed f ⬝ᵥ s.embed g = (f ⬝ᵥ g) * ((r.p ⬝ᵥ s.p)*(r.q ⬝ᵥ s.q)) := by
  simp only [embed,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_dotProduct,show f ⬝ᵥ g = ∑ i, f i*g i from rfl,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [dotProduct_sum,sum_eq_single u]
  · rw [smul_dotProduct,dotProduct_smul,r.inner,ite_eq_left rfl,smul_eq_mul,smul_eq_mul]
    have hp := r.positive u
    have he := Real.sq_sqrt hp.le
    have hn := (Real.sqrt_pos.mpr hp).ne'
    field_simp
    rw [he]
    ring
  · intro v _ hv
    rw [smul_dotProduct,dotProduct_smul,r.inner,ite_eq_right hv.symm,smul_zero,smul_zero]
  · simp

theorem embed_orth (s : Source X Y k c d) (ne : a ≠ c ∨ b ≠ d)
    (f : Node X k a b → ℝ) (g : Node X k c d → ℝ) :
    r.embed f ⬝ᵥ s.embed g = 0 := by
  simp only [embed,LinearMap.coe_mk,AddHom.coe_mk,sum_dotProduct,dotProduct_sum,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,orth r s ne,mul_zero,sum_const_zero]


/-- The full inclusion map to the k-layer in split coordinates. -/
def phi (X Y : Type*) (k : ℕ) : SplitVec X Y →ₗ[ℝ] SplitVec X Y where
  toFun f := fun x => if x.1.card + x.2.card = k then
    ∑ z ∈ x.1.powerset, ∑ w ∈ x.2.powerset, f (z,w) else 0
  map_add' := by intros; funext x; simp [sum_add_distrib]; split <;> simp
  map_smul' := by intros; funext x; simp [Finset.mul_sum]

def supp (j h : ℕ) (f : SplitVec X Y) :=
  ∀ x, x.1.card ≠ j ∨ x.2.card ≠ h → f x = 0

def Filt (X Y : Type*) (k d : ℕ) :=
  Submodule.span ℝ {v : SplitVec X Y | ∃ j h : ℕ, j+h ≤ d ∧
    ∃ f : SplitVec X Y, supp j h f ∧ v = phi X Y k f}

def Level (k d : ℕ) (v : SplitVec X Y) :=
  v ∈ Filt X Y k d ∧ ∀ e < d, ∀ w ∈ Filt X Y k e, v ⬝ᵥ w = 0

omit [Fintype X] [DecidableEq X] in
theorem lift_short {j c : ℕ} {p : Vec X} (h : onLayer c p) (hj : j < c) :
    lift p j = 0 := by
  funext x
  by_cases hx : x.card = j
  · rw [lift,ite_eq_left hx]
    refine sum_eq_zero fun y hy => h _ ?_
    have := card_le_card (mem_powerset.mp hy)
    omega
  exact lift_support _ _ _ hx

theorem T_supp (u : Node X k a b) : supp (a+u.val) (b+(k-a-b-u.val)) (r.T u) := by
  intro x h
  rcases h with hl|hr
  · simp [T,arm,pair,lift_support r.p _ _ hl]
  · simp [T,arm,pair,lift_support r.q _ _ hr]

theorem phi_inc (i j : ℕ) :
    phi X Y k (pair (lift r.p (a+i)) (lift r.q (b+j))) =
    r.embed (incidence (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b)
      (Fintype.card X+Fintype.card Y) i j) := by
  let P := lift r.p (a+i)
  let Q := lift r.q (b+j)
  let f := pair P Q
  let g := incidence (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b)
      (Fintype.card X+Fintype.card Y) i j
  have hk := r.hb
  have ha := r.ha
  funext x
  change phi X Y k f x = (∑ u, (g u / √(weight X Y k a b u)) • r.T u) x
  rw [Finset.sum_apply]
  have val (h : x.1.card + x.2.card = k) :
      phi X Y k f x = project f x.1.card x.2.card x := by simp [project,phi,h]
  by_cases ex : ∃ u : Node X k a b, x.1.card = a+u.val ∧ x.2.card = b+(k-a-b-u.val)
  · obtain ⟨u,hu,hv⟩ := ex
    have hlt := u.isLt
    rw [sum_eq_single u,val (by omega),hu,hv]
    · have he := congrFun (incidence_pair r.hp.1 r.hq.1 (k-a-b) u i j) x
      refine he.trans ?_
      have hn := (Real.sqrt_pos.mpr (r.positive u)).ne'
      change _ = (((u.val.choose i : ℝ)*((k-a-b-u.val).choose j : ℝ) *
        √(weight X Y k a b u) / √(weight X Y k a b u)) • r.T u) x
      rw [mul_div_cancel_right₀ _ hn]
      rfl
    · intro v _ ne
      have hv' : x.1.card ≠ a+v.val := fun e => ne (Fin.ext (by omega))
      rw [Pi.smul_apply,r.T_supp v x (Or.inl hv'),smul_zero]
    · simp
  · rw [sum_eq_zero (fun u _ => by
        rw [Pi.smul_apply,r.T_supp u x (not_and_or.mp (fun he => ex ⟨u,he⟩)),smul_zero])]
    by_cases h : x.1.card + x.2.card = k
    · rw [val h,show f = pair P Q from rfl,project_pair,pair]
      by_cases hx : x.1.card < a
      · rw [lift_short (lift_support _ _) (by omega : x.1.card < a+i),Pi.zero_apply,zero_mul]
      by_cases hy : x.2.card < b
      · rw [lift_short (lift_support _ _) (by omega : x.2.card < b+j),Pi.zero_apply,mul_zero]
      have hout : Fintype.card X < x.1.card+a := by
        by_contra hn
        exact ex ⟨⟨x.1.card-a,by omega⟩,by simp; omega,by simp; omega⟩
      unfold P
      rw [composition_all r.hp.1 (by omega) (by omega), beyond_top r.hp ha hout,
        smul_zero,Pi.zero_apply,zero_mul]
    · simp [phi,h]

def rowsF (X Y : Type*) [Fintype X] [Fintype Y] (k a b : ℕ) :=
  schmidt (binomial (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b))
    (Fintype.card X+Fintype.card Y)

def grade (i : Node X k a b) := r.embed (rowsF X Y k a b i)

theorem grade_inner (s : Source X Y k a b) (i j : Node X k a b) :
    r.grade i ⬝ᵥ s.grade j = if i = j then (r.p ⬝ᵥ s.p)*(r.q ⬝ᵥ s.q) else 0 := by
  have he : rowsF X Y k a b * (rowsF X Y k a b)ᵀ = 1 :=
    (finite_basis r.enough).2.1
  have hij := congrArg (fun M : Mat (Node X k a b) => M i j) he
  unfold grade
  rw [embed_inner]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at hij
  rw [dotProduct,hij]
  split <;> simp

theorem grade_orth (s : Source X Y k c d) (ne : a ≠ c ∨ b ≠ d)
    (i : Node X k a b) (j : Node X k c d) : r.grade i ⬝ᵥ s.grade j = 0 :=
  r.embed_orth s ne _ _

def initials (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (k d : ℕ) :=
  Submodule.span ℝ {v : SplitVec X Y | ∃ a b : ℕ, ∃ r : Source X Y k a b,
    ∃ i : Node X k a b, a+b+i.val ≤ d ∧ v = r.grade i}

theorem in_filt (i : Node X k a b) (hd : a+b+i.val ≤ d) : r.grade i ∈ Filt X Y k d := by
  have hv : degree (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b)
      (Fintype.card X+Fintype.card Y) i.val (rowsF X Y k a b i) :=
    (degree_line r.enough i _).mpr ⟨1,by rw [one_smul]; rfl⟩
  have h := hv.1
  unfold grade
  generalize rowsF X Y k a b i = v at h ⊢
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u,v,h,rfl⟩ := hf
    rw [← phi_inc]
    refine Submodule.subset_span ⟨a+u,b+v,by omega,_,?_,rfl⟩
    intro x hx
    rcases hx with hl|hr
    · simp [pair,lift_support r.p _ _ hl]
    · simp [pair,lift_support r.q _ _ hr]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem inc_initials (i j : ℕ) (hd : a+b+(i+j) ≤ d) :
    phi X Y k (pair (lift r.p (a+i)) (lift r.q (b+j))) ∈ initials X Y k d := by
  rw [r.phi_inc]
  have h : incidence (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b)
      (Fintype.card X+Fintype.card Y) i j ∈
      incidenceFlag (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b)
      (Fintype.card X+Fintype.card Y) (i+j) :=
    Submodule.subset_span ⟨i,j,le_rfl,rfl⟩
  rw [flags r.enough] at h
  generalize incidence (Fintype.card X-2*a) (Fintype.card X+2*b) (k-a-b)
    (Fintype.card X+Fintype.card Y) i j = v at h ⊢
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u,hu,rfl⟩ := hf
    have le : u.val ≤ min (i+j) (min (Fintype.card X-2*a) (k-a-b)) := hu
    exact Submodule.subset_span ⟨a,b,r,u,by omega,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem filtration (hk : 2*k ≤ Fintype.card Y) (hd : d ≤ k) :
    Filt X Y k d = initials X Y k d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j,h,hjh,f,hf,rfl⟩
    have hm := split_complete f (j := j) (h := h) hf
    clear hf
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a,ha,b,hb,p,q,hp,hq,rfl⟩ := hg
      let r : Source X Y k a b := ⟨by omega,by omega,hk,p,q,hp,hq⟩
      have hi := r.inc_initials (j-a) (h-b) (d := d) (by omega)
      rwa [show a+(j-a) = j by omega,show b+(h-b) = h by omega] at hi
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  · apply Submodule.span_le.mpr
    rintro v ⟨a,b,r,i,hi,rfl⟩
    exact r.in_filt _ hi

theorem grade_level (i : Node X k a b) :
    Level k (a+b+i.val) (r.grade i) := by
  refine ⟨r.in_filt i le_rfl,fun e he w hw => ?_⟩
  have hk := r.hb
  have hi := i.isLt
  rw [filtration r.large (by omega)] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,d,s,j,hj,rfl⟩ := hx
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl,rfl⟩ := h
      rw [grade_inner,ite_eq_right (by intro h; subst j; omega)]
    · exact r.grade_orth s (not_and_or.mp h) _ _
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
  | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]


theorem sign_embed (f : Node X k a b → ℝ) :
    sign (r.embed f) = r.embed (fun u => z a u * f u) := by
  funext x
  simp only [sign,embed,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : x.1.card = a+u.val
  · rw [h,z]
    ring
  · rw [r.T_supp u x (Or.inl h),mul_zero,mul_zero,mul_zero]

include r in
theorem rows_ortho : (rowsF X Y k a b)ᵀ * rowsF X Y k a b = 1 :=
  mul_eq_one_comm.mp (finite_basis r.enough).2.1

theorem expansion (f : Node X k a b → ℝ) :
    r.embed f = ∑ j, (rowsF X Y k a b j ⬝ᵥ f) • r.grade j := by
  let F := rowsF X Y k a b
  have h : (∑ j, (F j ⬝ᵥ f) • F j) = f := by
    funext u
    have e := congrFun (show Fᵀ *ᵥ F *ᵥ f = f by
      rw [Matrix.mulVec_mulVec,show Fᵀ * F = 1 from r.rows_ortho,Matrix.one_mulVec]) u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct] at e
    simpa only [dotProduct,mul_comm] using e
  unfold grade
  simp only [← map_smul,← map_sum]
  exact congrArg r.embed h.symm

theorem parity_act (i : Node X k a b) :
    sign (r.grade i) = ∑ j, block (Fintype.card X) k a b (Fintype.card X+Fintype.card Y)
      j i • r.grade j := by
  change sign (r.embed _) = _
  rw [r.sign_embed,r.expansion]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  unfold block parity
  rw [Matrix.mul_apply,dotProduct]
  refine sum_congr rfl fun u _ => ?_
  rw [Z,Matrix.mul_diagonal,Matrix.transpose_apply]
  unfold rowsF
  ring

def iso (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (k a b : ℕ) := Submodule.span ℝ {v : SplitVec X Y |
      ∃ r : Source X Y k a b, ∃ u : Node X k a b, v = r.T u}

def graded (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (k a b d : ℕ) := Submodule.span ℝ {v : SplitVec X Y |
      ∃ r : Source X Y k a b, ∃ i : Node X k a b, a+b+i.val = d ∧ v = r.grade i}

theorem iso_coords :
    iso X Y k a b = Submodule.span ℝ {v : SplitVec X Y |
      ∃ r : Source X Y k a b, ∃ i : Node X k a b, v = r.grade i} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,u,rfl⟩
    let f := fun i : Node X k a b => if i = u then √(weight X Y k a b u) else 0
    have e : s.embed f = s.T u := by
      change (∑ i, (f i / √(weight X Y k a b i)) • s.T i) = _
      rw [sum_eq_single u]
      · simp [f,div_self (Real.sqrt_pos.mpr (s.positive u)).ne']
      · intro i _ hi
        simp [f,hi]
      · simp
    rw [← e,s.expansion]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨s,i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,i,rfl⟩
    simp only [grade,embed,LinearMap.coe_mk,AddHom.coe_mk,iso]
    refine Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨s,u,rfl⟩

theorem outside (h : d < a+b ∨ a+b+min (Fintype.card X-2*a) (k-a-b) < d) :
    graded X Y k a b d = ⊥ := by
  rw [eq_bot_iff]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,i,hi,rfl⟩
  have := i.isLt
  omega

end Source
end Paper.Slice

#print axioms Paper.Slice.dim_prim
#print axioms Paper.Slice.frame
#print axioms Paper.Slice.Source.inner
#print axioms Paper.Slice.Source.orth
#print axioms Paper.Slice.Source.embed_inner
#print axioms Paper.Slice.Source.embed_orth
#print axioms Paper.Slice.Source.phi_inc
#print axioms Paper.Slice.Source.grade_inner
#print axioms Paper.Slice.Source.grade_orth
#print axioms Paper.Slice.Source.filtration
#print axioms Paper.Slice.Source.grade_level
#print axioms Paper.Slice.Source.sign_embed
#print axioms Paper.Slice.Source.parity_act
#print axioms Paper.Slice.Source.iso_coords
#print axioms Paper.Slice.Source.outside
