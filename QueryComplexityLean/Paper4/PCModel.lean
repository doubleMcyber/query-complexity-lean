import QueryComplexityLean.Paper3.PartialSearch

/-!
# Query algorithms for a set-membership oracle

Inputs `z : I` name subsets `S z` of a finite address set `A`. The bit oracle maps
`|j, β⟩` to `|j, β xor [j ∈ S z]⟩`; the signed-sector oracle multiplies the address
sector `j` by `-1` when `j ∈ S z` and leaves an idle sector unchanged. Runs start from
one unit state shared by all inputs and alternate instruments (`Channel`, on the whole
workspace) with oracle calls; deciding a two-class problem means a final instrument
with zero probability of the wrong label.

This file mirrors the bit-query model of `PartialSearch.Quantum` (Paper 3), with the
oracle `x ↦ (address = x)` replaced by membership in `S z`. The main result,
`setExact_of_gram`, realises every Gram history of the form
`G₀ + ∑ⱼ Hⱼ ↦ G₀ + ∑ⱼ Pⱼ Hⱼ Pⱼ` (with `G₀, Hⱼ` positive semidefinite) by an actual
bit-query algorithm.
-/

noncomputable section
namespace PC.Model
open Matrix WithLp PartialSearch PartialSearch.Quantum
open scoped InnerProductSpace

variable {I A E : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Signed-sector oracle for set-valued inputs. -/
def setOracle (S : I → Finset A) (u : I → Reg A E) (z : I) : Reg A E :=
  toLp 2 (fun s => Option.elim s (u z none)
    (fun j => if j ∈ S z then -(u z (some j)) else u z (some j)))

/-- The bit oracle for set-valued inputs. -/
def setCall (S : I → Finset A) (v : I → Bits A E) (z : I) : Bits A E :=
  toLp 2 fun i => toLp 2 fun b => v z i (if i ∈ S z then !b else b)

/-- The sign pattern of address `j` on the inputs. -/
def phaseSet (S : I → Finset A) (j : A) : Gram I :=
  diagonal (fun z => if j ∈ S z then -1 else 1)

lemma regInner' (u v : Reg A E) :
    ⟪u, v⟫_ℂ = ⟪u none,v none⟫_ℂ + ∑ j, ⟪u (some j),v (some j)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_option]

lemma setOracleInner (S : I → Finset A) (u : I → Reg A E) (i k : I) :
    ⟪setOracle S u i, setOracle S u k⟫_ℂ = ⟪u i none,u k none⟫_ℂ +
      ∑ j, (if j ∈ S i then (-1:ℂ) else 1) * ⟪u i (some j),u k (some j)⟫_ℂ *
        (if j ∈ S k then (-1:ℂ) else 1) := by
  rw [regInner']
  refine congrArg₂ (· + ·) (by simp [setOracle]) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases hi : j ∈ S i <;> by_cases hk : j ∈ S k <;> simp [setOracle, hi, hk]

lemma makeSetRound (S : I → Finset A) (G₀ : Gram I) (H : A → Gram I)
    (h₀ : G₀.PosSemidef) (hh : ∀ j, (H j).PosSemidef) :
    ∃ u : I → Reg A (EuclideanSpace ℂ I),
      matchesGram u (G₀ + ∑ j, H j) ∧
      matchesGram (setOracle S u) (G₀ + ∑ j, phaseSet S j * H j * phaseSet S j) := by
  obtain ⟨a,hA⟩ := vectors h₀
  choose v hv using fun j => vectors (hh j)
  let u : I → Reg A (EuclideanSpace ℂ I) :=
    fun i => toLp 2 (fun s => Option.elim s (a i) (fun j => v j i))
  refine ⟨u,fun i k => ?_,fun i k => ?_⟩
  · rw [regInner']
    simp [u, hA, hv, Matrix.sum_apply]
  · rw [setOracleInner]
    simp only [u, Option.elim_none, Option.elim_some, hA, hv,
      Matrix.add_apply, Matrix.sum_apply, Complex.ofReal_add, Complex.ofReal_sum,
      phaseSet, mul_diagonal, diagonal_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp

lemma setCall_pack (S : I → Finset A) (j : A) (u : I → Reg A E) (z : I) :
    setCall S (fun y => pack j (u y)) z = pack j (setOracle S u z) := by
  ext i b
  cases b <;> by_cases he : i ∈ S z <;>
    simp [setCall,pack,setOracle,he,plus,minus,sub_eq_add_neg]

/-- Signed-sector runs, with free operations on input spans. -/
def setRun (S : I → Finset A) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → Set (I → Reg A E)
  | 0 => {u | (∀ i k, u i = u k) ∧ ∀ i, ‖u i‖^2 = 1}
  | t+1 => {v | ∃ u ∈ setRun S E t, ∃ w : I → Reg A E, Free u w ∧ setOracle S w = v}

/-- Bit-query runs, with instruments on the whole workspace between calls. -/
def setBitRun (S : I → Finset A) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → Set (I → Bits A E)
  | 0 => {u | (∀ i k, u i = u k) ∧ ∀ i, ‖u i‖^2 = 1}
  | t+1 => {v | ∃ u ∈ setBitRun S E t, ∃ w : I → Bits A E, Channel u w ∧ setCall S w = v}

/-- Zero-error two-outcome measurement: the instrument records the label `c z`. -/
def decideBool {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (c : I → Bool) (u : I → F) : Prop :=
  ∃ w : I → Bank Bool F, Channel u w ∧ ∀ z β, β ≠ c z → w z β = 0

/-- A bit-query algorithm with `t` calls decides the label `c` with zero error. -/
def SetExact (S : I → Finset A) (c : I → Bool) (t : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E),
    ∃ u ∈ setBitRun S E t, decideBool c u

/-- The all-ones Gram matrix of the common start state. -/
def ones : Gram I := Matrix.of fun _ _ => 1

lemma ones_psd : (ones : Gram I).PosSemidef := by
  have h : (ones : Gram I) = (Matrix.of fun (_ : Unit) (_ : I) => (1:ℝ))ᴴ *
      Matrix.of fun (_ : Unit) (_ : I) => (1:ℝ) := by
    ext i k
    simp [ones, Matrix.mul_apply]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- Gram histories reachable by queries of the set oracle. -/
def gramReach (S : I → Finset A) : ℕ → Set (Gram I)
  | 0 => {ones}
  | t+1 => {G | ∃ (G₀ : Gram I) (H : A → Gram I), G₀.PosSemidef ∧ (∀ j, (H j).PosSemidef) ∧
      G₀ + ∑ j, H j ∈ gramReach S t ∧ G = G₀ + ∑ j, phaseSet S j * H j * phaseSet S j}

lemma setRunOfGram (S : I → Finset A) {t : ℕ} {G : Gram I} (h : G ∈ gramReach S t) :
    ∃ u ∈ setRun S (EuclideanSpace ℂ I) t, matchesGram u G := by
  induction t generalizing G with
  | zero =>
    rw [gramReach, Set.mem_singleton_iff] at h
    subst G
    obtain ⟨u,hg',_⟩ := makeSetRound S ones (fun _ => 0) ones_psd (fun _ => PosSemidef.zero)
    simp only [Finset.sum_const_zero, add_zero] at hg'
    refine ⟨u,?_,hg'⟩
    rw [setRun]
    refine ⟨fun i k => ?_, fun i => ?_⟩
    · rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ, inner_sub_left, inner_sub_right,
        inner_sub_right, hg', hg', hg', hg']
      simp [ones]
    · have hi := congrArg Complex.re (hg' i i)
      rw [Complex.ofReal_re] at hi
      have h1 : (ones : Gram I) i i = 1 := rfl
      rw [h1] at hi
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (u i)).symm.trans hi
  | succ t ih =>
    rw [gramReach] at h
    obtain ⟨G₀,H,h₀,hh,hpre,rfl⟩ := h
    obtain ⟨u,hu,hug⟩ := ih hpre
    obtain ⟨w,hw,hw'⟩ := makeSetRound S G₀ H h₀ hh
    rw [setRun]
    refine ⟨setOracle S w, ⟨u,hu,w,?_,rfl⟩,hw'⟩
    exact (free_iff _ _).mpr (fun i j => (hug i j).trans (hw i j).symm)

lemma setPackRun (S : I → Finset A) [FiniteDimensional ℂ E] (j : A) {t : ℕ}
    {u : I → Reg A E} (hu : u ∈ setRun S E t) : ∃ v ∈ setBitRun S E t, Free v u := by
  induction t generalizing u with
  | zero =>
    rw [setRun] at hu
    have h : Free u (fun x => pack j (u x)) :=
      (free_iff _ _).mpr fun _ _ => (packInner _ _ _).symm
    rw [setBitRun]
    exact ⟨_, ⟨fun i l => congrArg (pack j) (hu.1 i l),
      fun i => by rw [← h.normEq i]; exact hu.2 i⟩, h.rev⟩
  | succ t ih =>
    rw [setRun] at hu
    obtain ⟨z,hz,w,hzw,rfl⟩ := hu
    obtain ⟨v,hv,hv'⟩ := ih hz
    have hpre : Free w (fun x => pack j (w x)) :=
      (free_iff _ _).mpr fun _ _ => (packInner _ _ _).symm
    have hpost : Free (setCall S (fun x => pack j (w x))) (setOracle S w) :=
      (free_iff _ _).mpr fun i l => by rw [setCall_pack, setCall_pack, packInner]
    have hc := extendChannel (LinearIsometry.id) ((hv'.seq hzw).seq hpre)
    rw [setBitRun]
    exact ⟨_,⟨v,hv,_,hc,rfl⟩,hpost⟩

lemma decide_of_orth {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (c : I → Bool) (u : I → F)
    (h : ∀ z z', c z ≠ c z' → ⟪u z,u z'⟫_ℂ = 0) : decideBool c u := by
  let w : I → Bank Bool F := fun z => put (c z) (u z)
  have hw : Free u w := by
    apply (free_iff _ _).mpr
    intro z z'
    rw [PiLp.inner_apply, Fintype.sum_bool]
    by_cases hz : c z = c z'
    · cases hc : c z <;> rw [hc] at hz <;> simp [w, put, hc, ← hz]
    · rw [h z z' hz]
      cases hc : c z <;> cases hc' : c z' <;> simp_all [w, put]
  refine ⟨w, extendChannel (putIso false) hw, fun z β hβ => ?_⟩
  simp [w, put, hβ]

/-- Realization: a reachable Gram history whose final Gram matrix vanishes between
inputs with different labels gives a zero-error bit-query algorithm. -/
theorem setExact_of_gram (j : A) (S : I → Finset A) (c : I → Bool) {t : ℕ}
    {G : Gram I} (h : G ∈ gramReach S t) (hc : ∀ z z', c z ≠ c z' → G z z' = 0) :
    SetExact S c t := by
  obtain ⟨u,hu,he⟩ := setRunOfGram S h
  obtain ⟨v,hv,hvu⟩ := setPackRun S j hu
  refine ⟨EuclideanSpace ℂ I, inferInstance, inferInstance, inferInstance,
    inferInstance, v, hv, decide_of_orth c v fun z z' hz => ?_⟩
  rw [(free_iff _ _).mp hvu, he, hc z z' hz, Complex.ofReal_zero]

end PC.Model
