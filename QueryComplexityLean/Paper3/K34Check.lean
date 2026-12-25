import QueryComplexityLean.Paper3.Checks

/-!
# thm:k34, an exact integer checker for the upper bounds

`Paper3.Finite.rank` advances the amplitudes (x, y, w) of a pure reduced state by one
round. With x = X/N^i, y = √(K-1)·Y/N^i and w = √(N-K)·W/N^i for integers X, Y, W,
one round is the integer map `stepI`, and a local round first negates Y. The readout
(K-1)p₀ ≤ p₁ becomes |X| ≤ |Y|. So a run of m global rounds followed by local rounds
is checked in exact integer arithmetic, with no trigonometry. The only real-number
input is a rational lower bound p/q ≤ V_K (module `K34Value`).

`checkN_sound` turns a successful check at N into a depth in `depths K N` that is at
most ⌈top34 K N⌉. `checkRange` runs the check over an arithmetic progression of N.
-/

open Real

namespace Paper3.K34

open Paper3.Finite Paper3.Coeff

/-- One reflection round on scaled integer amplitudes. -/
def stepI (K N : ℤ) (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let D := s.1 + (K-1)*s.2.1 + (N-K)*s.2.2
  (N*s.1 - 2*D, -N*s.2.1 + 2*D, -N*s.2.2 + 2*D)

/-- Negate the second amplitude (a local round). -/
def flipY (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (s.1, -s.2.1, s.2.2)

/-- `m` global rounds from the start state. -/
def globI (K N : ℤ) : ℕ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, s => s
  | n+1, s => globI K N n (stepI K N s)

/-- Local rounds until the readout holds; returns the total round count. -/
def locLoop (K N : ℤ) : ℕ → ℕ → ℤ × ℤ × ℤ → Option ℕ
  | 0, _, _ => none
  | f+1, t, s =>
    let s' := stepI K N (flipY s)
    if s'.1.natAbs ≤ s'.2.1.natAbs then some (t+1) else locLoop K N f (t+1) s'

/-- The bound test for `top34 3 N = V √N` (also used for K = 4 when N ≥ 10^5):
(T-1)·q < p·√N. -/
def bound3 (p q N T : ℕ) : Bool := decide (((T-1)*q)^2 < p^2*N)

/-- The bound test for `top34 4 N = V √N + 0.1134/√N` when N < 10^5. -/
def bound4 (p q N T : ℕ) : Bool :=
  decide (((T-1)*q*10000)^2*N < (10000*p*N+1134*q)^2)

def checkN (K N m p q : ℕ) (four : Bool) : Bool :=
  match locLoop K N N m (globI K N m (1,0,0)) with
  | none => false
  | some T => if four then bound4 p q N T else bound3 p q N T

/-- The check over `cnt` values N, N+K, ...; `bps` lists the N at which the number of
global rounds increases by one. -/
def checkRange (K p q : ℕ) (four : Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | cnt+1, N, m, bps =>
    let mb : ℕ × List ℕ := match bps with
      | b :: bs => if b ≤ N then (m+1, bs) else (m, bps)
      | [] => (m, [])
    checkN K N mb.1 p q four && checkRange K p q four cnt (N+K) mb.1 mb.2

end Paper3.K34

noncomputable section

namespace Paper3.K34

open Paper3.Finite Paper3.Coeff

/-! ## Soundness -/

/-- The masses of the scaled integer state at round i. -/
def massOf (k n : ℝ) (i : ℕ) (s : ℤ × ℤ × ℤ) : Mass :=
  sq3 ((s.1:ℝ)/n^i) (√(k-1)*(s.2.1:ℝ)/n^i) (√(n-k)*(s.2.2:ℝ)/n^i)

variable {K N : ℕ}

lemma massOf_flip (k n : ℝ) (i : ℕ) (s : ℤ × ℤ × ℤ) :
    massOf k n i (flipY s) = massOf k n i s := by
  simp only [massOf, flipY, sq3, Int.cast_neg, mul_neg, neg_div, neg_sq]

lemma amp {a b c n k X Y W P : ℝ} (ha : 0 < a) (hP : 0 < P) (han : a*a = n)
    (hb : b*b = k-1) (hc : c*c = n-k) :
    X/P - 2*(1/a)*((1/a)*(X/P) + b*(1/a)*(b*Y/P) + (c/a)*(c*W/P)) =
      (n*X - 2*(X + (k-1)*Y + (n-k)*W))/(P*n) ∧
    -(b*Y/P) + 2*(b*(1/a))*((1/a)*(X/P) + b*(1/a)*(b*Y/P) + (c/a)*(c*W/P)) =
      b*(-n*Y + 2*(X + (k-1)*Y + (n-k)*W))/(P*n) ∧
    -(c*W/P) + 2*(c/a)*((1/a)*(X/P) + b*(1/a)*(b*Y/P) + (c/a)*(c*W/P)) =
      c*(-n*W + 2*(X + (k-1)*Y + (n-k)*W))/(P*n) := by
  have ha' := ha.ne'
  have hP' := hP.ne'
  have hd : (1/a)*(X/P) + b*(1/a)*(b*Y/P) + (c/a)*(c*W/P) =
      (X + b*b*Y + c*c*W)/(a*P) := by
    field_simp
    all_goals ring
  rw [hd, hb, hc, ← han]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

lemma reach_step (hk : 2 ≤ (K:ℝ)) (hn : (K:ℝ) < N) {i : ℕ} {s : ℤ × ℤ × ℤ}
    (h : Reach K N i (massOf K N i s)) :
    Reach K N (i+1) (massOf K N (i+1) (stepI K N s)) := by
  have hn0 : (0:ℝ) < N := by linarith
  have hsn : √(N:ℝ)*√(N:ℝ) = N := mul_self_sqrt hn0.le
  have hsk : √((K:ℝ)-1)*√((K:ℝ)-1) = K-1 := mul_self_sqrt (by linarith)
  have hsz : √((N:ℝ)-K)*√((N:ℝ)-K) = N-K := mul_self_sqrt (by linarith)
  have hq : 0 < √(N:ℝ) := sqrt_pos.mpr hn0
  have hp : (0:ℝ) < (N:ℝ)^i := by positivity
  obtain ⟨X,Y,W⟩ := s
  have hr := rank hk hn h (d := (1/√(N:ℝ))*((X:ℝ)/(N:ℝ)^i) +
      √((K:ℝ)-1)*(1/√(N:ℝ))*(√((K:ℝ)-1)*(Y:ℝ)/(N:ℝ)^i) +
      (√((N:ℝ)-K)/√(N:ℝ))*(√((N:ℝ)-K)*(W:ℝ)/(N:ℝ)^i)) rfl
  obtain ⟨e1,e2,e3⟩ := amp (X := (X:ℝ)) (Y := (Y:ℝ)) (W := (W:ℝ)) hq hp hsn hsk hsz
  rw [e1,e2,e3] at hr
  convert hr using 1
  unfold massOf stepI
  simp only
  push_cast
  rw [pow_succ]
  all_goals (congr 1 <;> ring)

lemma reach_zero (K N : ℝ) : Reach K N 0 (massOf K N 0 (1,0,0)) := by
  refine ⟨fun _ => massOf K N 0 (1,0,0), ?_, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩
  simp [massOf, sq3]

lemma reach_glob (hk : 2 ≤ (K:ℝ)) (hn : (K:ℝ) < N) (j : ℕ) :
    ∀ (i : ℕ) (s : ℤ × ℤ × ℤ), Reach K N i (massOf K N i s) →
      Reach K N (i+j) (massOf K N (i+j) (globI K N j s)) := by
  induction j with
  | zero => intro i s h; simpa [globI] using h
  | succ j ih =>
    intro i s h
    have h2 := ih (i+1) (stepI K N s) (reach_step hk hn h)
    rw [show i+1+j = i+(j+1) by omega] at h2
    simpa [globI] using h2

lemma readout {k n : ℝ} {i : ℕ} {s : ℤ × ℤ × ℤ} (hk : 1 ≤ k)
    (h : s.1.natAbs ≤ s.2.1.natAbs) :
    (k-1)*massOf k n i s 0 ≤ massOf k n i s 1 := by
  have h2 : s.1^2 ≤ s.2.1^2 := Int.natAbs_le_iff_sq_le.mp h
  have h3 : (s.1:ℝ)^2 ≤ (s.2.1:ℝ)^2 := by exact_mod_cast h2
  have hk1 : 0 ≤ k-1 := by linarith
  simp only [massOf, sq3, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, mul_pow, sq_sqrt hk1, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity)) hk1

lemma depth_of_reach {k n : ℝ} {T : ℕ} {p : Mass} (h : Reach k n T p)
    (hf : (k-1)*p 0 ≤ p 1) : T ∈ depths k n := by
  obtain ⟨m,h0,hs,he⟩ := h
  exact ⟨m,⟨h0,hs,by rw [he]; exact hf⟩⟩

lemma loc_sound (hk : 2 ≤ (K:ℝ)) (hn : (K:ℝ) < N) (f : ℕ) :
    ∀ (t : ℕ) (s : ℤ × ℤ × ℤ) (T : ℕ), Reach K N t (massOf K N t s) →
      locLoop K N f t s = some T → T ∈ depths K N ∧ t < T := by
  induction f with
  | zero => intro t s T _ h; simp [locLoop] at h
  | succ f ih =>
    intro t s T hr h
    have hr' := reach_step hk hn (s := flipY s) (by rwa [massOf_flip])
    simp only [locLoop] at h
    split_ifs at h with hle
    · cases h
      exact ⟨depth_of_reach hr' (readout (by linarith) hle), by omega⟩
    · obtain ⟨h1,h2⟩ := ih (t+1) _ T hr' h
      exact ⟨h1, by omega⟩

lemma checkN_depth (hk : 2 ≤ K) (hn : K < N) {m p q : ℕ} {four : Bool}
    (h : checkN K N m p q four = true) :
    ∃ T ∈ depths K N, 1 ≤ T ∧ (if four then bound4 p q N T else bound3 p q N T) = true := by
  have hk' : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  have hn' : (K:ℝ) < N := by exact_mod_cast hn
  unfold checkN at h
  split at h
  · cases h
  · rename_i T hT
    have hg := reach_glob hk' hn' m 0 (1,0,0) (reach_zero K N)
    rw [Nat.zero_add] at hg
    obtain ⟨h1,h2⟩ := loc_sound hk' hn' N m _ T hg hT
    exact ⟨T,h1,by omega,h⟩

lemma checkRange_sound {K p q : ℕ} {four : Bool} (cnt : ℕ) :
    ∀ (N m : ℕ) (bps : List ℕ), checkRange K p q four cnt N m bps = true →
      ∀ j < cnt, ∃ m', checkN K (N + K*j) m' p q four = true := by
  induction cnt with
  | zero => intro N m bps _ j hj; omega
  | succ cnt ih =>
    intro N m bps h j hj
    simp only [checkRange, Bool.and_eq_true] at h
    rcases j with _|j
    · exact ⟨_, by simpa using h.1⟩
    · obtain ⟨m',hm⟩ := ih _ _ _ h.2 j (by omega)
      exact ⟨m', by rw [show N + K*(j+1) = N + K + K*j by ring]; exact hm⟩

/-- Every N in [lo, hi) with N ≡ lo (mod K) passes the check for some number of global
rounds. -/
def Cov (K p q : ℕ) (four : Bool) (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → n % K = lo % K → ∃ m, checkN K n m p q four = true

lemma cov_of_check {K p q cnt N m : ℕ} {four : Bool} {bps : List ℕ} (hK : 0 < K)
    (h : checkRange K p q four cnt N m bps = true) : Cov K p q four N (N + K*cnt) := by
  intro n h1 h2 h3
  have hd : K ∣ n - N := (Nat.modEq_iff_dvd' h1).mp (show N ≡ n [MOD K] from h3.symm)
  obtain ⟨j, hj⟩ := hd
  have hn : n = N + K*j := by rw [← hj]; omega
  have hjc : j < cnt := by
    by_contra hc
    have hc := not_lt.mp hc
    have := Nat.mul_le_mul_left K hc
    omega
  rw [hn]
  exact checkRange_sound cnt N m bps h j hjc

lemma cov_trans {K p q lo mid hi : ℕ} {four : Bool} (h1 : Cov K p q four lo mid)
    (h2 : Cov K p q four mid hi) (hm : mid % K = lo % K) (_hl : lo ≤ mid) :
    Cov K p q four lo hi := by
  intro n a b c
  by_cases hn : n < mid
  · exact h1 n a hn c
  · exact h2 n (by omega) b (by rw [c, hm])

lemma cov_mono {K p q lo hi hi' : ℕ} {four : Bool} (h : Cov K p q four lo hi) (hh : hi' ≤ hi) :
    Cov K p q four lo hi' := fun n a b c => h n a (by omega) c

end Paper3.K34
