import Mathlib

/-! Appendix Step 1 on an actual finite Boolean lattice. Vectors on a
layer are extended by zero. All dot products therefore use the same
finite ambient space. -/

noncomputable section
open Finset
namespace Paper.Slice

variable {X : Type*} [DecidableEq X] [Fintype X]

abbrev Vec (X : Type*) := Finset X → ℝ

def onLayer (c : ℕ) (f : Vec X) := ∀ x, x.card ≠ c → f x = 0

def raise (f : Vec X) (x : Finset X) := ∑ a ∈ x, f (x.erase a)
def lower (f : Vec X) (x : Finset X) := ∑ a ∈ univ \ x, f (insert a x)

def primitive (c : ℕ) (p : Vec X) := onLayer c p ∧ lower p = 0

theorem inner_raise (f g : Vec X) : raise f ⬝ᵥ g = f ⬝ᵥ lower g := by
  have step (a : X) :
      (∑ x : Finset X, if a ∈ x then f (x.erase a)*g x else 0) =
      ∑ x : Finset X, if a ∉ x then f x*g (insert a x) else 0 := by
    rw [← sum_filter,← sum_filter]
    refine sum_bij (fun x _ => x.erase a) ?_ ?_ ?_ ?_
    · intro x _
      simp
    · intro x hx y hy e
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      simpa [insert_erase hx',insert_erase hy'] using congrArg (insert a) e
    · intro y hy
      exact ⟨insert a y,by simp,erase_insert ((mem_filter.mp hy).2)⟩
    · intro x hx
      rw [insert_erase ((mem_filter.mp hx).2)]
  have r (x : Finset X) :
      raise f x * g x = ∑ a, if a ∈ x then f (x.erase a)*g x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,raise,sum_mul]
  have l (x : Finset X) :
      f x * lower g x = ∑ a, if a ∉ x then f x * g (insert a x) else 0 := by
    rw [← sum_filter,show univ.filter (fun a => a ∉ x) = univ \ x by ext; simp,lower,mul_sum]
  simp only [dotProduct,r,l]
  rw [sum_comm]
  simp_rw [step]
  rw [sum_comm]

theorem commutator (f : Vec X) (x : Finset X) :
    lower (raise f) x - raise (lower f) x =
      ((Fintype.card X:ℝ) - 2*x.card) * f x := by
  have up (a : X) (ha : a ∈ univ \ x) :
      raise f (insert a x) = f x + ∑ b ∈ x, f (insert a (x.erase b)) := by
    have h := (mem_sdiff.mp ha).2
    rw [raise,sum_insert h,erase_insert h]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    have hba : b ≠ a := by rintro rfl; contradiction
    rw [erase_insert_of_ne (Ne.symm hba)]
  have down (b : X) (hb : b ∈ x) :
      lower f (x.erase b) = f x + ∑ a ∈ univ \ x, f (insert a (x.erase b)) := by
    have e : univ \ x.erase b = insert b (univ \ x) := by
      ext a
      simp
      tauto
    rw [lower,e,sum_insert (by simp [hb]),insert_erase hb]
  unfold lower raise
  change (∑ a ∈ univ \ x, raise f (insert a x)) - (∑ b ∈ x, lower f (x.erase b)) = _
  rw [sum_congr rfl up,sum_congr rfl down,sum_add_distrib,sum_add_distrib,
    sum_comm (s := univ \ x) (t := x),add_sub_add_right_eq_sub]
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),
    card_univ,Nat.cast_sub (card_le_univ x)]
  ring

/-- Sum over c-subsets of x, without a factorial. -/
def lift (p : Vec X) (j : ℕ) (x : Finset X) : ℝ :=
  if x.card = j then ∑ y ∈ x.powerset, p y else 0

omit [DecidableEq X] [Fintype X] in
theorem lift_support (p : Vec X) (j : ℕ) : onLayer j (lift p j) := by
  intro x hx
  simp [lift,hx]

omit [DecidableEq X] [Fintype X] in
theorem lift_start {c : ℕ} {p : Vec X} (h : onLayer c p) : lift p c = p := by
  funext x
  by_cases hx : x.card = c
  · rw [lift,ite_eq_left hx,sum_eq_single x]
    · intro y hy ne
      exact h _ (by rw [← hx]; exact (card_lt_card ⟨mem_powerset.mp hy,
        fun e => ne (Subset.antisymm (mem_powerset.mp hy) e)⟩).ne)
    · simp
  · simp [lift,hx,h x hx]

omit [Fintype X] in
theorem raise_lift {c : ℕ} {p : Vec X} (h : onLayer c p) (r : ℕ) :
    raise (lift p (c+r)) = ((r:ℝ)+1) • lift p (c+(r+1)) := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hc : x.card = c+(r+1)
  · have e (a : X) (ha : a ∈ x) :
        lift p (c+r) (x.erase a) =
        ∑ y ∈ x.powerset, if a ∉ y then p y else 0 := by
      have eq : (x.erase a).powerset = x.powerset.filter (fun y => a ∉ y) := by
        ext y
        simp only [mem_filter,mem_powerset]
        constructor
        · intro hy
          exact ⟨hy.trans (erase_subset _ _),fun m => notMem_erase _ _ (hy m)⟩
        · rintro ⟨hs,hn⟩ b hb
          exact mem_erase.mpr ⟨fun e => hn (e ▸ hb),hs hb⟩
      rw [lift,ite_eq_left (by rw [card_erase_of_mem ha]; omega),eq,sum_filter]
    rw [raise,sum_congr rfl e,sum_comm,lift,ite_eq_left hc,mul_sum]
    refine sum_congr rfl fun y hy => ?_
    by_cases ht : y.card = c
    · rw [← sum_filter,show x.filter (fun a => a ∉ y) = x \ y by ext; simp,
        sum_const,nsmul_eq_mul,card_sdiff_of_subset (mem_powerset.mp hy),
        show x.card-y.card = r+1 by omega,Nat.cast_add,Nat.cast_one]
    · simp [h y ht]
  · rw [lift_support p _ _ hc,mul_zero]
    refine sum_eq_zero fun a ha => lift_support _ _ _ ?_
    have hp := card_pos.mpr (show x.Nonempty from ⟨a,ha⟩)
    rw [card_erase_of_mem ha]
    omega

theorem lower_smul (a : ℝ) (f : Vec X) : lower (a • f) = a • lower f := by
  funext x
  simp only [lower,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

omit [Fintype X] in
theorem raise_smul (a : ℝ) (f : Vec X) : raise (a • f) = a • raise f := by
  funext x
  simp [raise,Finset.mul_sum]

theorem lower_lift {c : ℕ} {p : Vec X} (h : primitive c p) (r : ℕ) :
    lower (lift p (c+(r+1))) = ((Fintype.card X:ℝ) - 2*c-r) • lift p (c+r) := by
  induction r with
  | zero =>
    have e := raise_lift h.1 0
    simp only [Nat.cast_zero,zero_add,one_smul,Nat.add_zero,lift_start h.1] at e
    simp only [Nat.add_zero,Nat.zero_add,lift_start h.1,← e]
    funext x
    have t := commutator p x
    rw [h.2,show raise (0 : Vec X) x = 0 by simp [raise],sub_zero] at t
    rw [t,Pi.smul_apply,smul_eq_mul,Nat.cast_zero,sub_zero]
    by_cases hx : x.card = c
    · rw [hx]
    · rw [h.1 _ hx,mul_zero,mul_zero]
  | succ r ih =>
    apply smul_right_injective (Vec X) (by positivity : (r.succ:ℝ)+1 ≠ 0)
    change ((r.succ:ℝ)+1) • lower (lift p (c+(r.succ+1))) = ((r.succ:ℝ)+1) • _
    rw [← lower_smul,← raise_lift h.1]
    funext x
    have e := commutator (lift p (c+(r+1))) x
    rw [ih,raise_smul,raise_lift h.1 r] at e
    simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_succ] at e ⊢
    by_cases hx : x.card = c+(r+1)
    · rw [hx,Nat.cast_add,Nat.cast_add,Nat.cast_one] at e
      linarith
    · rw [lift_support p _ x hx] at e ⊢
      linarith

/-- The full polarized form of (lad-norm), including zero beyond
the top of the chain. -/
theorem lift_inner {c : ℕ} {p q : Vec X} (hp : primitive c p) (hq : primitive c q)
    (hc : 2*c ≤ Fintype.card X) (r : ℕ) :
    lift p (c+r) ⬝ᵥ lift q (c+r) =
      ((Fintype.card X-2*c).choose r : ℝ) * (p ⬝ᵥ q) := by
  induction r with
  | zero => simp [lift_start hp.1,lift_start hq.1]
  | succ r ih =>
    have h := inner_raise (lift p (c+r)) (lift q (c+(r+1)))
    rw [raise_lift hp.1,lower_lift hq,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,ih] at h
    have e : (((Fintype.card X-2*c).choose (r+1)):ℝ)*(r+1) =
        ((Fintype.card X-2*c).choose r : ℝ)*((Fintype.card X:ℝ)-2*c-r) := by
      by_cases he : r ≤ Fintype.card X-2*c
      · have key := Nat.choose_succ_right_eq (Fintype.card X-2*c) r
        have key' := congrArg (fun x : ℕ => (x:ℝ)) key
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub he,
          Nat.cast_sub hc,Nat.cast_ofNat] using key'
      · rw [Nat.choose_eq_zero_of_lt (by omega : Fintype.card X-2*c < r+1),
          Nat.choose_eq_zero_of_lt (by omega : Fintype.card X-2*c < r)]
        simp
    apply mul_left_cancel₀ (by positivity : (r:ℝ)+1 ≠ 0)
    linear_combination h - (p ⬝ᵥ q)*e


theorem orthogonal {c d j : ℕ} {p q : Vec X} (hp : primitive c p) (hq : primitive d q)
    (h : c < d) (hj : d ≤ j) : lift p j ⬝ᵥ lift q j = 0 := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨r,hr⟩ : ∃ r, d = c+(r+1) := ⟨d-c-1,by omega⟩
    have eq := inner_raise (lift p (c+r)) q
    rw [raise_lift hp.1,← hr,hq.2,dotProduct_zero,smul_dotProduct,smul_eq_mul] at eq
    rw [lift_start hq.1]
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  | succ j h' ih =>
    have eq := inner_raise (lift p j) (lift q (j+1))
    have rp : raise (lift p j) = (((j-c:ℕ):ℝ)+1) • lift p (j+1) := by
      simpa only [show c+(j-c) = j by omega,show c+(j-c+1) = j+1 by omega] using
        raise_lift hp.1 (j-c)
    have lq : lower (lift q (j+1)) =
        ((Fintype.card X:ℝ)-2*d-((j-d:ℕ):ℝ)) • lift q j := by
      simpa only [show d+(j-d) = j by omega,show d+(j-d+1) = j+1 by omega] using
        lower_lift hq (j-d)
    rw [rp,lq,smul_dotProduct,dotProduct_smul,ih,smul_zero,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)

omit [DecidableEq X] in
theorem disjoint_layers {c d : ℕ} {p q : Vec X} (h : c ≠ d)
    (hp : onLayer c p) (hq : onLayer d q) : p ⬝ᵥ q = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases he : i.card = c
  · rw [hq _ (by rw [he]; exact h : i.card ≠ d),mul_zero]
  · rw [hp _ he,zero_mul]

omit [Fintype X] in
/-- The counting identity for two successive sum lifts. -/
theorem composition {c e j : ℕ} {p : Vec X} (hp : onLayer c p)
    (hc : c ≤ e) (_he : e ≤ j) :
    lift (lift p e) j = ((j-c).choose (e-c) : ℝ) • lift p j := by
  funext x
  by_cases hx : x.card = j
  · have key (y : Finset X) (hy : y ∈ x.powerset) :
        lift p e y = ∑ z ∈ x.powerset, if y.card = e ∧ z ⊆ y then p z else 0 := by
      by_cases h : y.card = e
      · have eq : x.powerset.filter (fun z => z ⊆ y) = y.powerset := by
          ext z
          rw [mem_filter,mem_powerset,mem_powerset]
          exact ⟨And.right,fun a => ⟨a.trans (mem_powerset.mp hy),a⟩⟩
        simp only [lift,h,ite_true,true_and,← sum_filter,eq]
      · simp [lift,h]
    rw [lift,ite_eq_left hx,sum_congr rfl key,sum_comm,Pi.smul_apply,smul_eq_mul,
      lift,ite_eq_left hx,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    by_cases h : z.card = c
    · rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hz' := mem_powerset.mp hz
      have eq : x.powerset.filter (fun y => y.card = e ∧ z ⊆ y) =
          (x.powersetCard e).filter (z ⊆ ·) := by
        ext y
        simp only [mem_filter,mem_powerset,mem_powersetCard,and_assoc]
      rw [eq,card_filter_powersetCard_subset z x e hz' (by omega),hx,h]
    · simp [hp _ h]
  · simp [lift,hx]

open Module

def layer (X : Type*) (j : ℕ) : Submodule ℝ (Vec X) where
  carrier := {p | onLayer j p}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro p q hp hq x hx
    simp only [Pi.add_apply,hp x hx,hq x hx,add_zero]
  smul_mem' := by
    intro a p hp x hx
    simp only [Pi.smul_apply,hp x hx,smul_zero]

abbrev Sets (X : Type*) (j : ℕ) := {x : Finset X // x.card = j}

def restrictLayer (X : Type*) (j : ℕ) : layer X j ≃ₗ[ℝ] (Sets X j → ℝ) where
  toFun p x := p.val x.val
  invFun f := ⟨fun x => if h : x.card = j then f ⟨x,h⟩ else 0,fun x hx => by simp [hx]⟩
  left_inv p := by
    apply Subtype.ext
    funext x
    by_cases hx : x.card = j
    · simp [hx]
    · simp [hx,show p.val x = 0 from p.property x hx]
  right_inv f := by
    funext x
    simp [x.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_layer (X : Type*) [Fintype X] [DecidableEq X] (j : ℕ) :
    finrank ℝ (layer X j) = (Fintype.card X).choose j := by
  rw [(restrictLayer X j).finrank_eq,Module.finrank_pi]
  have e : univ.filter (fun x : Finset X => x.card = j) = univ.powersetCard j := by
    ext x
    simp
  rw [Fintype.card_subtype,e,card_powersetCard,card_univ]

def R (X : Type*) [DecidableEq X] (j : ℕ) : layer X j →ₗ[ℝ] layer X (j+1) where
  toFun p := ⟨raise p.val,by
    intro x hx
    refine sum_eq_zero fun a ha => p.property _ ?_
    have hp := card_pos.mpr (show x.Nonempty from ⟨a,ha⟩)
    rw [card_erase_of_mem ha]
    omega⟩
  map_add' p q := by
    apply Subtype.ext
    funext x
    change raise (p.val + q.val) x = raise p.val x + raise q.val x
    simp [raise,sum_add_distrib]
  map_smul' c p := Subtype.ext (raise_smul c p.val)

def L (X : Type*) [Fintype X] [DecidableEq X] (j : ℕ) :
    layer X (j+1) →ₗ[ℝ] layer X j where
  toFun p := ⟨lower p.val,by
    intro x hx
    refine sum_eq_zero fun a ha => p.property _ ?_
    rw [card_insert_of_notMem ((mem_sdiff.mp ha).2)]
    omega⟩
  map_add' p q := by
    apply Subtype.ext
    funext x
    change lower (p.val + q.val) x = lower p.val x + lower q.val x
    simp [lower,sum_add_distrib]
  map_smul' c p := Subtype.ext (lower_smul c p.val)

theorem energy {p : Vec X} {j : ℕ} (hp : onLayer j p) :
    raise p ⬝ᵥ raise p - lower p ⬝ᵥ lower p =
      ((Fintype.card X : ℝ) - 2*j)*(p ⬝ᵥ p) := by
  have eq : lower (raise p) - raise (lower p) =
      ((Fintype.card X : ℝ) - 2*j) • p := by
    funext x
    rw [Pi.sub_apply,commutator,Pi.smul_apply,smul_eq_mul]
    by_cases h : x.card = j
    · rw [h]
    · rw [hp x h,mul_zero,mul_zero]
  have e := inner_raise (lower p) p
  rw [inner_raise,← e,dotProduct_comm (raise _),← dotProduct_sub,eq,dotProduct_smul,smul_eq_mul]

omit [DecidableEq X] in
private theorem energy_pos {p : Vec X} (hp : p ≠ 0) : 0 < p ⬝ᵥ p :=
  lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hp))

theorem LR_surjective {j : ℕ} (h : 2*j < Fintype.card X) :
    Function.Surjective ((L X j).comp (R X j)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro p hp
  change p = 0
  have hz : lower (raise p.val) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
  apply Subtype.ext
  change p.val = 0
  by_contra hn
  have e := energy (show onLayer j p.val from p.property)
  rw [inner_raise,hz,dotProduct_zero] at e
  have h' : (0:ℝ) < (Fintype.card X:ℝ)-2*j := sub_pos.mpr (by exact_mod_cast h)
  have hl : 0 ≤ lower p.val ⬝ᵥ lower p.val := sum_nonneg fun _ _ => mul_self_nonneg _
  linarith [mul_pos h' (energy_pos hn)]

theorem RL_surjective {j : ℕ} (h : Fintype.card X < 2*(j+1)) :
    Function.Surjective ((R X j).comp (L X j)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro p hp
  change p = 0
  have hz : raise (lower p.val) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
  apply Subtype.ext
  change p.val = 0
  by_contra hn
  have e := energy (show onLayer (j+1) p.val from p.property)
  rw [← inner_raise (lower p.val),hz,zero_dotProduct] at e
  have h' : (Fintype.card X:ℝ)-2*((j+1:ℕ):ℝ) < 0 := sub_neg.mpr (by exact_mod_cast h)
  have hl : 0 ≤ raise p.val ⬝ᵥ raise p.val := sum_nonneg fun _ _ => mul_self_nonneg _
  linarith [mul_neg_of_neg_of_pos h' (energy_pos hn)]

theorem dim_primitive {j : ℕ} (hj : 2*(j+1) ≤ Fintype.card X) :
    finrank ℝ (LinearMap.ker (L X j)) =
      (Fintype.card X).choose (j+1) - (Fintype.card X).choose j := by
  have sur : Function.Surjective (L X j) := by
    intro y
    obtain ⟨x,hx⟩ := LR_surjective (by omega : 2*j < Fintype.card X) y
    exact ⟨R X j x,hx⟩
  have e := (L X j).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,dim_layer,dim_layer] at e
  omega

theorem split_layer (j : ℕ) (p : layer X (j+1)) :
    ∃ (x : layer X j) (y : layer X (j+1)), p = R X j x + y ∧
      primitive (j+1) y.val ∧ (Fintype.card X < 2*(j+1) → y = 0) := by
  rcases lt_or_ge (Fintype.card X) (2*(j+1)) with h|h
  · obtain ⟨x,hx⟩ := RL_surjective h p
    exact ⟨L X j x,0,by rw [add_zero]; exact hx.symm,⟨(0 : layer X (j+1)).property,
      by change lower (0 : Vec X) = 0; funext i; simp [lower]⟩,fun _ => rfl⟩
  · obtain ⟨x,hx⟩ := LR_surjective (by omega : 2*j < Fintype.card X) (L X j p)
    let y := p - R X j x
    have hz : L X j y = 0 := by unfold y; rw [map_sub,sub_eq_zero]; exact hx.symm
    exact ⟨x,y,by unfold y; abel,⟨y.property,congrArg Subtype.val hz⟩,fun h' => by omega⟩

theorem beyond_top {c j : ℕ} {p : Vec X} (hp : primitive c p)
    (hc : 2*c ≤ Fintype.card X) (hj : Fintype.card X < j+c) : lift p j = 0 := by
  have h := lift_inner hp hp hc (j-c)
  rw [show c+(j-c) = j by omega, Nat.choose_eq_zero_of_lt (by omega :
    Fintype.card X - 2*c < j-c),Nat.cast_zero,zero_mul] at h
  exact dotProduct_self_eq_zero.mp h

def spanAt (X : Type*) [Fintype X] [DecidableEq X] (j : ℕ) : Submodule ℝ (Vec X) :=
  Submodule.span ℝ {v | ∃ c ≤ min j (Fintype.card X-j),
    ∃ p : Vec X, primitive c p ∧ v = lift p j}

theorem decomposition (j : ℕ) (hj : j ≤ Fintype.card X) :
    spanAt X j = layer X j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨c,_,p,_,rfl⟩
    exact lift_support p j
  · induction j with
    | zero =>
      intro p hp
      have h0 : lower p = 0 := by
        funext x
        refine sum_eq_zero fun a ha => hp _ ?_
        rw [card_insert_of_notMem (mem_sdiff.mp ha).2]
        omega
      exact Submodule.subset_span ⟨0,by omega,p,⟨hp,h0⟩,(lift_start hp).symm⟩
    | succ j ih =>
      intro p hp
      obtain ⟨x,y,e,hy,hzero⟩ := split_layer j (⟨p,hp⟩ : layer X (j+1))
      have ep : p = raise x.val + y.val := congrArg Subtype.val e
      rw [ep]
      apply Submodule.add_mem
      · suffices ∀ f ∈ spanAt X j, raise f ∈ spanAt X (j+1) from
          this x.val (ih (by omega) x.property)
        intro f hf
        induction hf using Submodule.span_induction with
        | mem f hf =>
          obtain ⟨c,hc,g,hg,rfl⟩ := hf
          have he : raise (lift g j) =
              (((j-c:ℕ):ℝ)+1) • lift g (j+1) := by
            simpa only [show c+(j-c) = j by omega,show c+(j-c+1) = j+1 by omega] using
              raise_lift hg.1 (j-c)
          rw [he]
          apply Submodule.smul_mem
          by_cases h : c ≤ Fintype.card X-(j+1)
          · exact Submodule.subset_span ⟨c,by omega,g,hg,rfl⟩
          · rw [beyond_top hg (by omega) (by omega)]
            exact Submodule.zero_mem _
        | zero => simp [show raise (0 : Vec X) = 0 by funext a; simp [raise]]
        | add f g _ _ hf hg =>
          rw [show raise (f+g) = raise f + raise g by funext a; simp [raise,sum_add_distrib]]
          exact Submodule.add_mem _ hf hg
        | smul a f _ hf => rw [raise_smul]; exact Submodule.smul_mem _ _ hf
      · by_cases h : Fintype.card X < 2*(j+1)
        · rw [hzero h]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨j+1,by omega,y.val,hy,(lift_start hy.1).symm⟩


/-! A k-subset in split coordinates consists of an X-part and a Y-part.
X is the marked sector and Y its complement. -/
variable {Y : Type*} [DecidableEq Y] [Fintype Y]

abbrev SplitVec (X Y : Type*) := Finset X × Finset Y → ℝ

def pair (p : Vec X) (q : Vec Y) : SplitVec X Y := fun x => p x.1 * q x.2

omit [DecidableEq X] [DecidableEq Y] in
theorem pair_inner (p p' : Vec X) (q q' : Vec Y) :
    pair p q ⬝ᵥ pair p' q' = (p ⬝ᵥ p') * (q ⬝ᵥ q') := by
  rw [dotProduct,Fintype.sum_prod_type,dotProduct,dotProduct,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold pair
  ring

def arm (p : Vec X) (q : Vec Y) (a b K u : ℕ) :=
  pair (lift p (a+u)) (lift q (b+(K-u)))

def sign (v : SplitVec X Y) : SplitVec X Y := fun x => (-1:ℝ)^x.1.card * v x

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem sign_arm (p : Vec X) (q : Vec Y) (a b K u : ℕ) :
    sign (arm p q a b K u) = (-1:ℝ)^(a+u) • arm p q a b K u := by
  funext x
  by_cases h : x.1.card = a+u
  · simp [sign,h]
  · simp [sign,arm,pair,lift_support p _ _ h]

theorem arm_inner {a b : ℕ} {p p' : Vec X} {q q' : Vec Y}
    (hp : primitive a p) (hp' : primitive a p') (hq : primitive b q) (hq' : primitive b q')
    (ha : 2*a ≤ Fintype.card X) (hb : 2*b ≤ Fintype.card Y) (K u v : ℕ) :
    arm p q a b K u ⬝ᵥ arm p' q' a b K v =
    if u = v then
      (((Fintype.card X-2*a).choose u : ℝ) * ((Fintype.card Y-2*b).choose (K-u) : ℝ)) *
      ((p ⬝ᵥ p') * (q ⬝ᵥ q')) else 0 := by
  unfold arm
  rw [pair_inner]
  split
  next h =>
    subst v
    rw [lift_inner hp hp' ha, lift_inner hq hq' hb]
    ring
  next h =>
    rw [disjoint_layers (by omega : a+u ≠ a+v) (lift_support _ _) (lift_support _ _),zero_mul]

omit [Fintype X] in
theorem composition_all {c e j : ℕ} {p : Vec X} (hp : onLayer c p)
    (hc : c ≤ e) (hj : c ≤ j) :
    lift (lift p e) j = ((j-c).choose (e-c) : ℝ) • lift p j := by
  rcases le_or_gt e j with h|h
  · exact composition hp hc h
  rw [Nat.choose_eq_zero_of_lt (by omega : j-c < e-c),Nat.cast_zero,zero_smul]
  funext x
  by_cases hx : x.card = j
  · rw [lift,ite_eq_left hx]
    refine sum_eq_zero fun y hy => lift_support _ _ _ ?_
    have := card_le_card (mem_powerset.mp hy)
    omega
  · exact lift_support _ j x hx

/-- Incidence from degree c+e, evaluated on the j-th slice. -/
def project (f : SplitVec X Y) (j h : ℕ) : SplitVec X Y := fun x =>
  if x.1.card = j ∧ x.2.card = h then
    ∑ z ∈ x.1.powerset, ∑ w ∈ x.2.powerset, f (z,w) else 0

omit [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y] in
theorem project_pair (p : Vec X) (q : Vec Y) (j h : ℕ) :
    project (pair p q) j h = pair (lift p j) (lift q h) := by
  funext x
  by_cases hj : x.1.card = j <;> by_cases hh : x.2.card = h <;>
    simp [project,pair,lift,hj,hh,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

/-- Equation (lad-g) in each target slice, on simple tensors. -/
theorem incidence_pair {a b : ℕ} {p : Vec X} {q : Vec Y}
    (hp : onLayer a p) (hq : onLayer b q) (K u r s : ℕ) :
    project (pair (lift p (a+r)) (lift q (b+s))) (a+u) (b+(K-u)) =
      ((u.choose r : ℝ) * ((K-u).choose s : ℝ)) • arm p q a b K u := by
  rw [project_pair,composition_all hp (by omega) (by omega),
    composition_all hq (by omega) (by omega)]
  funext x
  simp only [arm,pair,Pi.smul_apply,smul_eq_mul,Nat.add_sub_cancel_left]
  ring

/-- No components are missing on a fixed intersection-size slice.
The span ranges over simple tensors of the two primitive spaces. -/
def splitSpan (X Y : Type*) [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    (j h : ℕ) : Submodule ℝ (SplitVec X Y) :=
  Submodule.span ℝ {v | ∃ a ≤ min j (Fintype.card X-j),
    ∃ b ≤ min h (Fintype.card Y-h), ∃ (p : Vec X) (q : Vec Y),
      primitive a p ∧ primitive b q ∧ v = pair (lift p j) (lift q h)}

theorem tensors {j h : ℕ} (hj : j ≤ Fintype.card X) (hh : h ≤ Fintype.card Y)
    {p : Vec X} {q : Vec Y} (hp : onLayer j p) (hq : onLayer h q) :
    pair p q ∈ splitSpan X Y j h := by
  have hx : p ∈ spanAt X j := by rw [decomposition j hj]; exact hp
  have hy : q ∈ spanAt Y h := by rw [decomposition h hh]; exact hq
  clear hp hq
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,r,hp,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,hb,s,hq,rfl⟩ := hy
      exact Submodule.subset_span ⟨a,ha,b,hb,r,s,hp,hq,rfl⟩
    | zero =>
      rw [show pair (lift r j) (0 : Vec Y) = 0 by funext x; simp [pair]]
      exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [show pair (lift r j) (u+v) = pair (lift r j) u + pair (lift r j) v by
        funext x; simp [pair,mul_add]]
      exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      rw [show pair (lift r j) (c • u) = c • pair (lift r j) u by
        funext x; simp [pair,mul_left_comm]]
      exact Submodule.smul_mem _ c hu
  | zero =>
    rw [show pair (0 : Vec X) q = 0 by funext x; simp [pair]]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [show pair (u+v) q = pair u q + pair v q by funext x; simp [pair,add_mul]]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rw [show pair (c • u) q = c • pair u q by funext x; simp [pair,mul_assoc]]
    exact Submodule.smul_mem _ c hu

theorem split_complete {j h : ℕ} (f : SplitVec X Y)
    (supp : ∀ x, x.1.card ≠ j ∨ x.2.card ≠ h → f x = 0) :
    f ∈ splitSpan X Y j h := by
  let P : Finset X → Vec X := fun x y => if y = x then 1 else 0
  let Q : Finset Y → Vec Y := fun x y => if y = x then 1 else 0
  have he : f = ∑ x : Finset X, ∑ y : Finset Y, f (x,y) • pair (P x) (Q y) := by
    funext z
    simp [Finset.sum_apply,pair,P,Q,mul_ite]
  rw [he]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  by_cases hc : x.card = j ∧ y.card = h
  · refine Submodule.smul_mem _ _ (tensors (hc.1 ▸ card_le_univ x) (hc.2 ▸ card_le_univ y) ?_ ?_)
    · intro z hz
      have ne : z ≠ x := fun e => hz (e ▸ hc.1)
      simp [P,ne]
    · intro z hz
      have ne : z ≠ y := fun e => hz (e ▸ hc.2)
      simp [Q,ne]
  · rw [supp (x,y) (not_and_or.mp hc),zero_smul]
    exact Submodule.zero_mem _

end Paper.Slice

#print axioms Paper.Slice.inner_raise
#print axioms Paper.Slice.commutator
#print axioms Paper.Slice.raise_lift
#print axioms Paper.Slice.lower_lift
#print axioms Paper.Slice.lift_inner

#print axioms Paper.Slice.orthogonal
#print axioms Paper.Slice.composition
#print axioms Paper.Slice.dim_layer
#print axioms Paper.Slice.dim_primitive
#print axioms Paper.Slice.beyond_top
#print axioms Paper.Slice.decomposition

#print axioms Paper.Slice.sign_arm
#print axioms Paper.Slice.arm_inner
#print axioms Paper.Slice.incidence_pair
#print axioms Paper.Slice.split_complete
