import QueryComplexityLean.Paper4.Slice

/-! Real irreducibility in the two-row primitive model. The point
stabilizer of a c-set fixes at most a line of primitive vectors.
The proof below uses only the down equation and permutations. -/
noncomputable section
open Finset
namespace Paper.Slice

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def stab (x : Finset X) : Subgroup (Equiv.Perm X) where
  carrier := {σ | σ.finsetCongr x = x}
  one_mem' := by change (Equiv.refl X).finsetCongr x = x; simp
  mul_mem' := by
    intro a b ha hb
    change a.finsetCongr x = x at ha
    change b.finsetCongr x = x at hb
    change (b.trans a).finsetCongr x = x
    rw [← Equiv.finsetCongr_trans,Equiv.trans_apply,hb,ha]
  inv_mem' := by
    intro a ha
    change a.finsetCongr x = x at ha
    change a.finsetCongr.symm x = x
    exact a.finsetCongr.symm_apply_eq.mpr ha.symm

theorem align {x y : Finset X} (h : x.card = y.card) :
    ∃ σ : Equiv.Perm X, σ.finsetCongr x = y := by
  let e : {i // i ∈ x} ≃ {i // i ∈ y} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype,?_⟩
  ext i
  obtain ⟨a,rfl⟩ := e.extendSubtype.surjective i
  rw [Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply]
  exact ⟨e.extendSubtype_mem a, fun ha => by
    by_contra hn
    exact e.extendSubtype_not_mem a hn ha⟩

def rotate (σ : Equiv.Perm X) (p : Vec X) : Vec X := fun x => p (σ.finsetCongr x)

theorem perm_primitive {c : ℕ} {p : Vec X} (h : primitive c p) (σ : Equiv.Perm X) :
    primitive c (rotate σ p) := by
  constructor
  · intro x hx
    exact h.1 _ (by simpa using hx)
  · funext x
    have eq := congrFun h.2 (σ.finsetCongr x)
    refine Eq.trans ?_ eq
    unfold lower rotate
    refine sum_bij (fun a _ => σ a) ?_ ?_ ?_ ?_
    · intro a ha
      simpa [mem_map_equiv] using ha
    · intro a _ b _ he
      exact σ.injective he
    · intro b hb
      exact ⟨σ.symm b,by simpa [mem_map_equiv] using hb,σ.apply_symm_apply b⟩
    · intro a _
      simp [map_insert]

theorem primitive_sum {I : Type*} [Fintype I] {p : I → Vec X} {c : ℕ}
    (h : ∀ i, primitive c (p i)) : primitive c (fun x => ∑ i, p i x) := by
  constructor
  · intro x hx
    exact sum_eq_zero fun i _ => (h i).1 x hx
  · funext x
    unfold lower
    rw [sum_comm]
    exact sum_eq_zero fun i _ => congrFun (h i).2 x

theorem primitive_sub_mul {p q : Vec X} {c : ℕ} (hp : primitive c p) (hq : primitive c q)
    (a b : ℝ) : primitive c (fun x => a*p x-b*q x) := by
  constructor
  · intro x hx
    simp only [hp.1 _ hx,hq.1 _ hx,mul_zero,mul_zero,sub_zero]
  · funext x
    simp only [lower,sum_sub_distrib,← Finset.mul_sum]
    change a*lower p x - b*lower q x = 0
    rw [hp.2,hq.2,Pi.zero_apply,mul_zero,mul_zero,sub_zero]

/-- A primitive vector invariant under the stabilizer is determined by
its value at the fixed subset. -/
theorem fixed_line {c : ℕ} {p : Vec X} (hp : primitive c p) (x : Finset X)
    (hx : x.card ≤ c) (fix : ∀ σ : stab x, rotate σ.val p = p) (h0 : p x = 0) :
    p = 0 := by
  have aux (n : ℕ) (y : Finset X) (hy : y.card = c) (hn : (y \ x).card = n) : p y = 0 := by
    induction n generalizing y with
    | zero =>
      have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
      rw [eq_of_subset_of_card_le sub (by omega)]
      exact h0
    | succ n ih =>
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (y \ x).card by omega)
      obtain ⟨hby,hbx⟩ := mem_sdiff.mp hb
      let w := y.erase b
      have hpos := card_pos.mpr (show y.Nonempty from ⟨b,hby⟩)
      have hw : w.card + 1 = c := by rw [show w.card = y.card-1 from card_erase_of_mem hby]; omega
      have hw' : (w \ x).card = n := by
        have he : w \ x = (y \ x).erase b := by ext; simp [w]; tauto
        rw [he,card_erase_of_mem hb,hn]
        omega
      have hbw : b ∉ w := notMem_erase _ _
      have eq (a : X) (ha : a ∈ univ \ w) :
          p (insert a w) = if a ∉ x then p y else 0 := by
        have haw := (mem_sdiff.mp ha).2
        by_cases hax : a ∈ x
        · rw [ite_eq_right (by simp [hax] : ¬a ∉ x)]
          refine ih (insert a w) (by rw [card_insert_of_notMem haw,hw]) ?_
          rw [show insert a w \ x = w \ x by ext; simp; grind]
          exact hw'
        · rw [ite_eq_left hax]
          let σ := Equiv.swap b a
          have same (s : Finset X) (hb : b ∉ s) (ha : a ∉ s) : σ.finsetCongr s = s := by
            ext i
            rw [Equiv.finsetCongr_apply,mem_map_equiv]
            by_cases e : i = b
            · simp [σ,e,hb,ha]
            by_cases f : i = a
            · simp [σ,f,hb,ha]
            simp [σ,Equiv.swap_apply_of_ne_of_ne e f]
          have hm : σ ∈ stab x := same x hbx hax
          have eh : σ.finsetCongr y = insert a w := by
            have eqw : insert b w = y := insert_erase hby
            calc
              _ = σ.finsetCongr (insert b w) := by rw [eqw]
              _ = insert (σ b) (σ.finsetCongr w) := by simp [map_insert]
              _ = _ := by rw [same w hbw haw]; simp [σ]
          rw [← eh]
          exact congrFun (fix ⟨σ,hm⟩) y
      have sum : (∑ a ∈ univ \ w, p (insert a w)) = 0 := congrFun hp.2 w
      rw [sum_congr rfl eq,← sum_filter,sum_const,nsmul_eq_mul] at sum
      have ne : ((univ \ w).filter (fun a => a ∉ x)).Nonempty := ⟨b,by simp [hbw,hbx]⟩
      exact (mul_eq_zero.mp sum).resolve_left (by exact_mod_cast (card_pos.mpr ne).ne')
  funext y
  by_cases h : y.card = c
  · exact aux _ y h rfl
  · exact hp.1 y h

def both (a b : ℕ) (p : SplitVec X Y) : Prop :=
  (∀ y, primitive a (fun x => p (x,y))) ∧ ∀ x, primitive b (fun y => p (x,y))

abbrev GroupXY (X Y : Type*) := Equiv.Perm X × Equiv.Perm Y

def act (g : GroupXY X Y) (f : SplitVec X Y) : SplitVec X Y :=
  fun z => f (g.1.finsetCongr z.1,g.2.finsetCongr z.2)

theorem act_both {a b : ℕ} {f : SplitVec X Y} (h : both a b f) (g : GroupXY X Y) :
    both a b (act g f) :=
  ⟨fun y => perm_primitive (h.1 (g.2.finsetCongr y)) g.1,
    fun x => perm_primitive (h.2 (g.1.finsetCongr x)) g.2⟩

def incl {x : Finset X} {y : Finset Y} (g : stab x × stab y) : GroupXY X Y :=
  (g.1.val,g.2.val)

private theorem unit {A : Type*} (z : Finset A) :
    (1 : Equiv.Perm A).finsetCongr z = z := by
  change (Equiv.refl A).finsetCongr z = z
  simp

theorem fixed_pair {a b : ℕ} {f : SplitVec X Y} (h : both a b f)
    (x : Finset X) (y : Finset Y) (hx : x.card = a) (hy : y.card = b)
    (fix : ∀ g : stab x × stab y, act (incl g) f = f) (hz : f (x,y) = 0) :
    f = 0 := by
  have v : (fun w => f (w,y)) = 0 := by
    refine fixed_line (h.1 y) x hx.le ?_ hz
    intro σ
    funext w
    simpa only [act,incl,rotate,Subgroup.coe_one,unit] using congrFun (fix (σ,1)) (w,y)
  funext z
  suffices (fun w => f (z.1,w)) = 0 from congrFun this z.2
  refine fixed_line (h.2 z.1) y hy.le ?_ (congrFun v z.1)
  intro σ
  funext w
  simpa only [act,incl,rotate,Subgroup.coe_one,unit] using congrFun (fix (1,σ)) (z.1,w)

open scoped Classical

def avg (x : Finset X) (y : Finset Y) (f : SplitVec X Y) :=
  ∑ g : stab x × stab y, act (incl g) f

theorem avg_both {a b : ℕ} {f : SplitVec X Y} (h : both a b f)
    (x : Finset X) (y : Finset Y) : both a b (avg x y f) := by
  simp only [both,avg,Finset.sum_apply]
  exact ⟨fun w => primitive_sum (fun g : stab x × stab y => (act_both h (incl g)).1 w),
    fun w => primitive_sum (fun g : stab x × stab y => (act_both h (incl g)).2 w)⟩

theorem avg_ne {x : Finset X} {y : Finset Y} {f : SplitVec X Y} (h : f (x,y) ≠ 0) :
    avg x y f (x,y) ≠ 0 := by
  have e (g : stab x × stab y) : act (incl g) f (x,y) = f (x,y) := by
    change f (g.1.val.finsetCongr x,g.2.val.finsetCongr y) = _
    rw [show g.1.val.finsetCongr x = x from g.1.property,
      show g.2.val.finsetCongr y = y from g.2.property]
  simp only [avg,Finset.sum_apply,e,sum_const,nsmul_eq_mul,card_univ]
  exact mul_ne_zero (by positivity) h

theorem avg_fix {x : Finset X} {y : Finset Y} (f : SplitVec X Y) (g : stab x × stab y) :
    act (incl g) (avg x y f) = avg x y f := by
  funext z
  have e := Equiv.sum_comp (Equiv.mulRight g)
    (fun h : stab x × stab y => act (incl h) f z)
  simp only [act,avg,Finset.sum_apply]
  refine Eq.trans ?_ e
  refine sum_congr rfl fun h _ => ?_
  change f (h.1.val.finsetCongr (g.1.val.finsetCongr z.1),h.2.val.finsetCongr
    (g.2.val.finsetCongr z.2)) = f ((g.1.val.trans h.1.val).finsetCongr z.1,
    (g.2.val.trans h.2.val).finsetCongr z.2)
  rw [← Equiv.finsetCongr_trans,← Equiv.finsetCongr_trans]
  rfl


/-- In a finite real coordinate space the dot product realizes every linear
functional on a subspace. This gives an orthogonal residual without any
choice of a basis adapted to the group action. -/
theorem residual {I : Type*} [Fintype I] (U : Submodule ℝ (I → ℝ)) (q : I → ℝ) :
    ∃ p ∈ U, ∀ u ∈ U, (q-p) ⬝ᵥ u = 0 := by
  let T : (I → ℝ) →ₗ[ℝ] (U →ₗ[ℝ] ℝ) :=
    { toFun := fun f =>
        { toFun := fun u => f ⬝ᵥ u.val
          map_add' := by intros; exact dotProduct_add _ _ _
          map_smul' := by intros; exact dotProduct_smul _ _ _ }
      map_add' := by intros; ext; exact add_dotProduct _ _ _
      map_smul' := by intros; ext; exact smul_dotProduct _ _ _ }
  have sur : Function.Surjective (T.comp U.subtype) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_linearMap_self (R := ℝ) (S := ℝ) (M := U)).symm).mp
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro p hp
    apply Subtype.ext
    have e := LinearMap.congr_fun (LinearMap.mem_ker.mp hp) p
    exact dotProduct_self_eq_zero.mp (show p.val ⬝ᵥ p.val = 0 from e)
  obtain ⟨p,hp⟩ := sur (T q)
  refine ⟨p.val,p.property,fun u hu => ?_⟩
  rw [sub_dotProduct,sub_eq_zero]
  exact (LinearMap.congr_fun hp ⟨u,hu⟩).symm

def stable (U : Submodule ℝ (SplitVec X Y)) :=
  ∀ p ∈ U, ∀ g : GroupXY X Y, act g p ∈ U

theorem in_avg {U : Submodule ℝ (SplitVec X Y)} (h : stable U) {p : SplitVec X Y}
    (hp : p ∈ U) (x : Finset X) (y : Finset Y) : avg x y p ∈ U :=
  U.sum_mem (fun g _ => h p hp (incl g))

omit [DecidableEq X] [DecidableEq Y] in
theorem act_dot (p q : SplitVec X Y) (g : GroupXY X Y) :
    act g p ⬝ᵥ q = p ⬝ᵥ act g⁻¹ q := by
  let e := Equiv.prodCongr g.1.finsetCongr g.2.finsetCongr
  have h := Equiv.sum_comp e (fun z => p z * q (e.symm z))
  simp only [Equiv.symm_apply_apply] at h
  exact h

theorem avg_orth {U : Submodule ℝ (SplitVec X Y)} (h : stable U) {p : SplitVec X Y}
    (hp : ∀ u ∈ U, p ⬝ᵥ u = 0) (x : Finset X) (y : Finset Y)
    (z : SplitVec X Y) (hz : z ∈ U) : avg x y p ⬝ᵥ z = 0 := by
  unfold avg
  rw [sum_dotProduct]
  exact sum_eq_zero fun g _ => (act_dot _ _ _).trans (hp _ (h z hz _))

theorem witness {a b : ℕ} {p : SplitVec X Y} (hp : both a b p) (hn : p ≠ 0) :
    ∃ x : Finset X, ∃ y : Finset Y, x.card = a ∧ y.card = b ∧ p (x,y) ≠ 0 := by
  obtain ⟨⟨x,y⟩,hx⟩ := Function.ne_iff.mp hn
  exact ⟨x,y,Classical.byContradiction (fun h => hx ((hp.1 y).1 x h)),
    Classical.byContradiction (fun h => hx ((hp.2 x).1 y h)),hx⟩

/-- Any nonzero stable subspace of the two primitive factors contains
every vector in the two primitive factors. -/
theorem irreducible {a b : ℕ} {U : Submodule ℝ (SplitVec X Y)} (hU : stable U)
    (sub : ∀ p ∈ U, both a b p) {p : SplitVec X Y} (hp : p ∈ U) (hn : p ≠ 0)
    (q : SplitVec X Y) (hq : both a b q) : q ∈ U := by
  obtain ⟨r,hr,orth⟩ := residual U q
  have h : both a b (q-r) := by
    constructor
    · intro y
      simpa using primitive_sub_mul (hq.1 y) ((sub r hr).1 y) 1 1
    · intro x
      simpa using primitive_sub_mul (hq.2 x) ((sub r hr).2 x) 1 1
  by_contra he
  obtain ⟨x,y,hx,hy,hz⟩ := witness h (sub_ne_zero.mpr (by intro e; rw [e] at he; contradiction))
  obtain ⟨x',y',hx',hy',hz'⟩ := witness (sub p hp) hn
  obtain ⟨σ,hσ⟩ := align (hx.trans hx'.symm)
  obtain ⟨τ,hτ⟩ := align (hy.trans hy'.symm)
  let t := act (σ,τ) p
  have ht : t ∈ U := hU p hp _
  have ht' : t (x,y) ≠ 0 := by simpa [t,act,hσ,hτ] using hz'
  let v := avg x y t
  let w := avg x y (q-r)
  have hv : both a b v := avg_both (sub _ ht) _ _
  have hw : both a b w := avg_both h _ _
  have hvw : both a b (w (x,y) • v - v (x,y) • w) :=
    ⟨fun z => primitive_sub_mul (hv.1 z) (hw.1 z) _ _,
      fun z => primitive_sub_mul (hv.2 z) (hw.2 z) _ _⟩
  have zero := fixed_pair hvw x y hx hy (by
    intro g
    funext z
    change w (x,y) * act (incl g) v z - v (x,y) * act (incl g) w z =
      w (x,y) * v z - v (x,y) * w z
    rw [show act (incl g) v = v from avg_fix _ _,show act (incl g) w = w from avg_fix _ _])
    (by simp [mul_comm])
  have heq := congrArg (fun f : SplitVec X Y => f ⬝ᵥ v) zero
  have ho : w ⬝ᵥ v = 0 := avg_orth hU orth x y v (in_avg hU ht x y)
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,ho,mul_zero,sub_zero,
    zero_dotProduct] at heq
  have hv0 := dotProduct_self_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (avg_ne hz))
  exact avg_ne ht' (congrFun hv0 (x,y))


theorem two_small {a b : ℕ} {f : SplitVec X Y} (h : both a b f)
    (x : Finset X) (y : Finset Y) (lt : x.card < a ∨ y.card < b)
    (fix : ∀ g : stab x × stab y, act (incl g) f = f) : f = 0 := by
  funext z
  rcases lt with hx|hy
  · suffices (fun w => f (w,z.2)) = 0 from congrFun this z.1
    refine fixed_line (h.1 z.2) x hx.le ?_ ((h.1 z.2).1 x hx.ne)
    intro σ
    funext w
    simpa only [act,incl,rotate,Subgroup.coe_one,unit] using congrFun (fix (σ,1)) (w,z.2)
  · suffices (fun w => f (z.1,w)) = 0 from congrFun this z.2
    refine fixed_line (h.2 z.1) y hy.le ?_ ((h.2 z.1).1 y hy.ne)
    intro σ
    funext w
    simpa only [act,incl,rotate,Subgroup.coe_one,unit] using congrFun (fix (1,σ)) (z.1,w)

/-- Stabilizer fixed-vector dimensions distinguish all the types.
An equivariant injection in this direction forces both index inequalities.
Applying this also to the inverse distinguishes the isomorphism classes. -/
theorem distinguish {a b c d : ℕ} {p : SplitVec X Y} (hp : both a b p) (hn : p ≠ 0)
    (T : SplitVec X Y → SplitVec X Y)
    (into : ∀ v, both a b v → both c d (T v))
    (inj : ∀ v, both a b v → v ≠ 0 → T v ≠ 0)
    (equiv : ∀ v, both a b v → ∀ g, T (act g v) = act g (T v)) :
    c ≤ a ∧ d ≤ b := by
  obtain ⟨x,y,hx,hy,hz⟩ := witness hp hn
  have hv := avg_both hp x y
  have ne : avg x y p ≠ 0 := fun e => avg_ne hz (congrFun e (x,y))
  by_contra hf
  exact inj _ hv ne (two_small (into _ hv) x y (by omega) (by
    intro g
    rw [← equiv _ hv,avg_fix]))

private theorem aux {A : Type*} (σ : Equiv.Perm A) (z : Finset A) (r : Finset A → ℝ) :
      (∑ u ∈ z.powerset, r (σ.finsetCongr u)) =
      ∑ u ∈ (σ.finsetCongr z).powerset, r u := by
    refine sum_bij (fun u _ => σ.finsetCongr u) ?_ ?_ ?_ ?_
    · intro u hu
      simpa using hu
    · intro u _ v _ e
      exact σ.finsetCongr.injective e
    · intro v hv
      refine ⟨σ.finsetCongr.symm v,?_,σ.finsetCongr.apply_symm_apply _⟩
      have hh : σ.finsetCongr (σ.finsetCongr.symm v) ∈ (σ.finsetCongr z).powerset := by
        rwa [Equiv.apply_symm_apply]
      simpa only [mem_powerset,Equiv.finsetCongr_apply,map_subset_map] using hh
    · intros; rfl

/- The incidence operator is equivariant on the full product,
also when the source is a primitive tensor. -/
omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem project_comm (f : SplitVec X Y) (j h : ℕ) (g : GroupXY X Y) :
    project (act g f) j h = act g (project f j h) := by
  funext x
  simp only [project,act]
  rw [show (g.1.finsetCongr x.1).card = x.1.card by simp,
    show (g.2.finsetCongr x.2).card = x.2.card by simp]
  split
  · rw [← aux g.1]
    refine sum_congr rfl fun u _ => ?_
    exact aux _ _ (fun v => f (g.1.finsetCongr u,v))
  · rfl

end Paper.Slice
#print axioms Paper.Slice.fixed_line
#print axioms Paper.Slice.fixed_pair
#print axioms Paper.Slice.irreducible
#print axioms Paper.Slice.distinguish
#print axioms Paper.Slice.project_comm
