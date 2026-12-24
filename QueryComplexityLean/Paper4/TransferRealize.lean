import QueryComplexityLean.Paper4.Mass

/-!
# Paper 4, the transfer bound for T* from the realization half of pc-program(a)

`PC.Transfer.Sim.pc_transfer_query` assumes that `Tstar N` is the least deciding depth
of the finite program, which is both halves of Proposition `prop:pc-program`(a). The
conclusions of `prop:pc-transfer` about T* are upper bounds, so only the realization
half is needed: every deciding path of the finite program is realized by an algorithm.

`pc_transfer_realize` takes any predicate `Alg N m` ("some algorithm in the model
decides the promise problem on `N` items with `m` queries") with the realization
property for `2b+2 ≤ N`, and proves both conclusions of `pc_transfer_query` for
`sInf {m | Alg N m}`. No lower-bound half and no identification `T* = depth` is assumed.
-/

noncomputable section
open Real Filter
open scoped Topology
namespace PC.Transfer.Sim

/-- Proposition `prop:pc-transfer`(b) for the optimum of any model in which every deciding
path of the finite program is realized. -/
theorem pc_transfer_realize {a b L : ℕ} {T : ℝ} (ha : a < L) (hb : L ≤ b) (hT : 0 ≤ T)
    (S : MassSchedule b T) (hz : ∀ l ≤ a, S.p l T = 0)
    (hm : 1/((b:ℝ)-a) ≤ S.p L T) (Alg : ℕ → ℕ → Prop)
    (realize : ∀ N m, 2*b+2 ≤ N → Decides N a b m → Alg N m) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ((sInf {m | Alg N m} : ℕ) : ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ)))) ∧
    limsup (fun N : ℕ => ((sInf {m | Alg N m} : ℕ) : ℝ)/√(N:ℝ)) atTop ≤ T := by
  obtain ⟨⟨K, hK, h⟩, _⟩ := pc_transfer_mass ha hb hT S hz hm
  have hev : ∀ᶠ N : ℕ in atTop,
      ((sInf {m | Alg N m} : ℕ) : ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ))) := by
    filter_upwards [h, eventually_ge_atTop (2*b+2)] with N hn hN
    obtain ⟨m, hdec, hcost⟩ := hn
    exact (Nat.cast_le.mpr (Nat.sInf_le (realize N m hN hdec))).trans hcost
  refine ⟨⟨K, hK, hev⟩, ?_⟩
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlim : Tendsto (fun N : ℕ => T + K * (N:ℝ) ^ (-(1/(2*(L:ℝ))))) atTop (𝓝 T) := by
    have h1 : Tendsto (fun N : ℕ => (N:ℝ) ^ (-(1/(2*(L:ℝ))))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    simpa using (h1.const_mul K).const_add T
  have hle : ∀ᶠ N : ℕ in atTop,
      ((sInf {m | Alg N m} : ℕ) : ℝ)/√(N:ℝ) ≤ T + K * (N:ℝ) ^ (-(1/(2*(L:ℝ)))) := by
    filter_upwards [hev, eventually_ge_atTop 1] with N hN h1
    have hN0 : (0:ℝ) < N := by exact_mod_cast h1
    have hs : 0 < √(N:ℝ) := Real.sqrt_pos.mpr hN0
    rw [div_le_iff₀ hs]
    have he : (N:ℝ) ^ (-(1/(2*(L:ℝ)))) * √(N:ℝ) = (N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN0]
      congr 1
      ring
    calc _ ≤ _ := hN
      _ = (T + K * (N:ℝ) ^ (-(1/(2*(L:ℝ))))) * √(N:ℝ) := by
        rw [add_mul, mul_assoc, he]
  calc limsup (fun N : ℕ => ((sInf {m | Alg N m} : ℕ) : ℝ)/√(N:ℝ)) atTop
      ≤ limsup (fun N : ℕ => T + K * (N:ℝ) ^ (-(1/(2*(L:ℝ))))) atTop :=
        limsup_le_limsup hle
          (isCoboundedUnder_le_of_le atTop (fun N => by positivity))
          hlim.isBoundedUnder_le
    _ = T := hlim.limsup_eq

end PC.Transfer.Sim
