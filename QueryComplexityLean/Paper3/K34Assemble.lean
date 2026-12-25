import QueryComplexityLean.Paper3.K34Value
import QueryComplexityLean.Paper3.K34Check

/-!
# thm:k34: assembly from the range facts `Cov` (module `K34Small` supplies them)

`k34_small`: for K = 3 (6 ≤ N, 3 ∣ N) and K = 4 (20 ≤ N, 4 ∣ N) with N < 10^5, the
conclusion of `Paper3.Finite.k34_conditional` holds with no hypothesis. The upper
bound comes from the kernel-checked integer runs of `K34Data3`, `K34Data4` (two-phase
schedules), the lower bound from `Paper3.Finite.lbN`.

`k34_of_tail`: the whole row follows from the remaining gap `Tail34`, which asks only
for admissible N ≥ 10^5 (where `top34 K N = V_K √N` for both K).
-/

open Real

noncomputable section

namespace Paper3.K34

open Paper3.Finite Paper3.Coeff

/-- The conclusion of `Paper3.Finite.k34_conditional`. -/
def K34Concl (K n : ℕ) : Prop :=
  (depths K n).Nonempty ∧
    ⌈Coeff.V K*√((n:ℝ)-K)⌉₊ ≤ sInf (depths K n) ∧ sInf (depths K n) ≤ ⌈top34 K n⌉₊

/-- The admissible pairs of thm:k34. -/
def Admissible (K n : ℕ) : Prop := (K = 3 ∧ 6 ≤ n ∧ 3 ∣ n) ∨ (K = 4 ∧ 20 ≤ n ∧ 4 ∣ n)

lemma concl_of_depth {K n T : ℕ} (hk : 2 ≤ K) (hn : K < n) (hT : T ∈ depths K n)
    (hB : T ≤ ⌈top34 K n⌉₊) : K34Concl K n := by
  have hk' : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hn' : (K:ℝ) < n := by exact_mod_cast hn
  have hne : (depths K n).Nonempty := ⟨T,hT⟩
  obtain ⟨p,hp⟩ := Nat.sInf_mem hne
  exact ⟨hne, Nat.ceil_le.mpr (lbN hk' hn' hp).1, (Nat.sInf_le hT).trans hB⟩

/-- From (T-1)·q < p·√N in squared form and p/q ≤ V to T - 1 < V √N. -/
lemma sub_one_lt {T p q N : ℕ} {V : ℝ} (hq : 0 < q) (hV : (p:ℝ)/q ≤ V)
    (h : ((T-1)*q)^2 < p^2*N) : (((T-1:ℕ)):ℝ) < V*√(N:ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr : ((((T-1:ℕ)):ℝ)*q)^2 < ((p:ℝ)*√(N:ℝ))^2 := by
    rw [mul_pow (p:ℝ), sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast h
  have hy : 0 ≤ (p:ℝ)*√(N:ℝ) := by positivity
  have hx : (((T-1:ℕ)):ℝ)*q < (p:ℝ)*√(N:ℝ) := by
    by_contra hc
    have hc := not_lt.mp hc
    have := mul_self_le_mul_self hy hc
    nlinarith
  have hv : (p:ℝ)*√(N:ℝ)/q ≤ V*√(N:ℝ) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hV (sqrt_nonneg _)
  calc (((T-1:ℕ)):ℝ) = (((T-1:ℕ)):ℝ)*q/q := by field_simp
    _ < (p:ℝ)*√(N:ℝ)/q := div_lt_div_of_pos_right hx hq'
    _ ≤ V*√(N:ℝ) := hv

/-- The same for the K = 4 bound with the 0.1134/√N term. -/
lemma sub_one_lt4 {T p q N : ℕ} {V : ℝ} (hq : 0 < q) (hN : 0 < N) (hV : (p:ℝ)/q ≤ V)
    (h : ((T-1)*q*10000)^2*N < (10000*p*N+1134*q)^2) :
    (((T-1:ℕ)):ℝ) < V*√(N:ℝ) + 0.1134/√(N:ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < √(N:ℝ) := sqrt_pos.mpr hN'
  have hss : √(N:ℝ)^2 = N := sq_sqrt hN'.le
  set t : ℝ := (((T-1:ℕ)):ℝ)
  have hr : (t*q*10000*√(N:ℝ))^2 < (10000*p*N+1134*q)^2 := by
    have h' := (Nat.cast_lt (α := ℝ)).mpr h
    push_cast at h'
    calc (t*q*10000*√(N:ℝ))^2 = (t*q*10000)^2*√(N:ℝ)^2 := by ring
      _ = (t*q*10000)^2*N := by rw [hss]
      _ < _ := h'
  have hy : (0:ℝ) ≤ 10000*p*N+1134*q := by positivity
  have hx : t*q*10000*√(N:ℝ) < 10000*p*N+1134*q := by
    by_contra hc
    have hc := not_lt.mp hc
    have := mul_self_le_mul_self hy hc
    nlinarith
  have hpos : 0 < (q:ℝ)*10000*√(N:ℝ) := by positivity
  have ht : t < (10000*p*N+1134*q)/((q:ℝ)*10000*√(N:ℝ)) := by
    rw [lt_div_iff₀ hpos]; linarith
  have he : (10000*(p:ℝ)*N+1134*q)/((q:ℝ)*10000*√(N:ℝ)) = (p/q)*√(N:ℝ) + 0.1134/√(N:ℝ) := by
    field_simp
    rw [hss]
    norm_num
    ring
  rw [he] at ht
  have := mul_le_mul_of_nonneg_right hV (sqrt_nonneg (N:ℝ))
  linarith

theorem good3 {n m : ℕ} (hn : 3 < n) (h : checkN 3 n m 5907744 10000000 false = true) :
    K34Concl 3 n := by
  obtain ⟨T,hT,h1,hb⟩ := checkN_depth (by norm_num) hn h
  simp only [Bool.false_eq_true, ite_false, bound3, decide_eq_true_eq] at hb
  refine concl_of_depth (by norm_num) hn hT ?_
  have hl := sub_one_lt (by norm_num) (by exact_mod_cast V3_lower) hb
  have ht : top34 (3:ℕ) n = Coeff.V 3 * √(n:ℝ) := by
    unfold top34; rw [if_neg (by norm_num)]; norm_num
  rw [ht]
  have := Nat.lt_ceil.mpr hl
  omega

theorem good4 {n m : ℕ} (hn : 4 < n) (hN : n < 100000)
    (h : checkN 4 n m 6154796 10000000 true = true) : K34Concl 4 n := by
  obtain ⟨T,hT,h1,hb⟩ := checkN_depth (by norm_num) hn h
  simp only [ite_true, bound4, decide_eq_true_eq] at hb
  refine concl_of_depth (by norm_num) hn hT ?_
  have hl := sub_one_lt4 (by norm_num) (by omega) (by exact_mod_cast V4_lower) hb
  have ht : top34 (4:ℕ) n = Coeff.V 4 * √(n:ℝ) + 0.1134/√(n:ℝ) := by
    unfold top34
    rw [if_pos ⟨by norm_num, by exact_mod_cast hN⟩]
    norm_num
  rw [ht]
  have := Nat.lt_ceil.mpr hl
  omega

/-- thm:k34 at every admissible N < 10^5, given the two range facts. -/
theorem k34_small_of (cov3 : Cov 3 5907744 10000000 false 6 100000)
    (cov4 : Cov 4 6154796 10000000 true 20 100000)
    {K n : ℕ} (hs : Admissible K n) (hlt : n < 100000) : K34Concl K n := by
  rcases hs with ⟨rfl,h6,hd⟩|⟨rfl,h20,hd⟩
  · obtain ⟨m,hm⟩ := cov3 n h6 hlt (by omega)
    exact good3 (by omega) hm
  · obtain ⟨m,hm⟩ := cov4 n h20 hlt (by omega)
    exact good4 (by omega) hlt hm

/-- The remaining gap of thm:k34: an upper-bound witness at every admissible N ≥ 10^5.
For such N, `top34 K N = V_K √N` for both K. -/
def Tail34 : Prop :=
  ∀ K n : ℕ, Admissible K n → 100000 ≤ n → ∃ T ∈ depths K n, T ≤ ⌈top34 K n⌉₊

/-- The witness form of `Paper3.Finite.k34_conditional` implies `Tail34`. -/
lemma tail_of_witness
    (h : ∀ K n : ℕ, Admissible K n → 100000 ≤ n →
      certificate K n (top34 K n) ∨ partialData K n (top34 K n)) : Tail34 := by
  intro K n hs hn
  have hk : (2:ℝ) ≤ K := by rcases hs with ⟨rfl,-⟩|⟨rfl,-⟩ <;> norm_num
  have hkn : (K:ℝ) < n := by
    rcases hs with ⟨rfl,h,-⟩|⟨rfl,h,-⟩ <;> exact_mod_cast (show _ < n by omega)
  obtain ⟨hne,-,hle⟩ := upper_data hk hkn (h K n hs hn)
  exact ⟨_, Nat.sInf_mem hne, hle⟩

/-- thm:k34 for every admissible N, given the range facts and the tail. -/
theorem k34_of_tail_of (cov3 : Cov 3 5907744 10000000 false 6 100000)
    (cov4 : Cov 4 6154796 10000000 true 20 100000)
    (ht : Tail34) {K n : ℕ} (hs : Admissible K n) : K34Concl K n := by
  by_cases hlt : n < 100000
  · exact k34_small_of cov3 cov4 hs hlt
  · obtain ⟨T,hT,hB⟩ := ht K n hs (by omega)
    have hk : 2 ≤ K := by rcases hs with ⟨rfl,-⟩|⟨rfl,-⟩ <;> norm_num
    have hkn : K < n := by rcases hs with ⟨rfl,h,-⟩|⟨rfl,h,-⟩ <;> omega
    exact concl_of_depth hk hkn hT hB

end Paper3.K34
