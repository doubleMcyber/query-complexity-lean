# query-complexity-lean

This repository holds Lean 4 proofs of results from three papers by Marlon Moenius on quantum query complexity. Each Lean file is a proof script that was compiled and kernel-checked while the papers were prepared. Here they are gathered in one Lake project against a single pinned Mathlib. The tables below map each paper result to its Lean declarations and say whether the Lean statement covers the whole result (PROVED) or only part of it (PARTIAL).

Only the results listed in the tables are formalised. Every other result in the three papers is proved only in the paper text, its appendices or its supplementary material. Where a result rests on a numerical certificate (an interval-arithmetic or exact rational replay), the Lean proof takes the certified numerical value as a hypothesis. Those values are checked by the Python replays in each paper's Zenodo code archive, not in Lean.

## Papers

| Paper | Title | Zenodo DOI (all versions) | Code archive cited in the paper |
|---|---|---|---|
| Paper 3 | Optimal query complexity of partial search with a fixed number of blocks | [10.5281/zenodo.25436454](https://doi.org/10.5281/zenodo.25436454) | [10.5281/zenodo.25436455](https://doi.org/10.5281/zenodo.25436455) |
| Paper 4 | Symmetric promise problems in parallel quantum query complexity: an exact finite program, scaling limits, and zero-error promise counting | [10.5281/zenodo.25436460](https://doi.org/10.5281/zenodo.25436460) | [10.5281/zenodo.25436461](https://doi.org/10.5281/zenodo.25436461) |
| Paper 5 | Zero-error amplitude amplification with a black-box state preparation: leading constants in calls to A and A† | [10.5281/zenodo.25445452](https://doi.org/10.5281/zenodo.25445452) | [10.5281/zenodo.25445453](https://doi.org/10.5281/zenodo.25445453) (directory `anc/`) |

Each code archive DOI is a version of the same Zenodo record as the paper; the first DOI resolves to the latest version.

Labels such as `thm:ktwo` are the LaTeX labels in each paper's source, so they do not depend on the theorem numbering of a particular compiled version.

## Tallies

Each paper label is counted once, by its full statement.

| Paper | Labels formalised | PROVED | PARTIAL |
|---|---|---|---|
| Paper 3 | 24 | 22 | 2 |
| Paper 4 | 13 | 10 | 3 |
| Paper 5 | 10 | 8 | 2 |
| Total | 47 | 40 | 7 |

PROVED means that Lean proves the paper's statement, or a stronger one, inside the model conventions given below and in the row. Where the paper states a result for all algorithms and Lean states it for a program or a Gram model, the row is PROVED only if the reduction from algorithms to that model is also PROVED here. PARTIAL means that some clause is missing, that Lean takes part of the argument as a hypothesis, or that the reduction from algorithms is not formalised; the last column of each table says which.

## Building

The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`). Mathlib is pinned in `lakefile.toml` and `lake-manifest.json` at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, which is the Mathlib tag `v4.35.0`. With [elan](https://github.com/leanprover/elan) installed:

```sh
git clone https://github.com/doubleMcyber/query-complexity-lean.git
cd query-complexity-lean
lake exe cache get      # downloads the prebuilt Mathlib
lake build              # builds every module
lake env lean scripts/Axioms.lean          # axiom report for the declarations in the tables below
lake env lean scripts/OneStepAxioms.lean   # axiom report for the declarations of the two OneStep modules
```

The kernel can replay each module with `leanchecker`, which ships with the toolchain. Run it on one module at a time:

```sh
lake env leanchecker QueryComplexityLean.Paper3.PartialSearch
```

`leanchecker QueryComplexityLean` selects every module whose name starts with that prefix and replays all of them in parallel, each with its own copy of Mathlib; this needs more than 32 GB of memory.

The package sets `autoImplicit = false` and `maxSynthPendingDepth = 1`, the two options with which the proofs were compiled. Every declaration named in the tables depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, `admit`, `native_decide` or `axiom` declaration. Several modules also end with their own `#print axioms` lines, which appear in the build output.

## Layout

| Module | Paper | Main content |
|---|---|---|
| `QueryComplexityLean.Paper3.PartialSearch` | 3 | Exact reduction to the level program, level basis, one-round expansion, velocity set, exact two-block depth, Las Vegas weak duality (namespace `PartialSearch`) |
| `QueryComplexityLean.Paper3.ZeroError` | 3 | Zero-error continuum lower bound and the finite-round lemmas (namespace `Paper3`) |
| `QueryComplexityLean.Paper3.Checks` | 3 | Block readout, one-mark corollary, finite-N bounds, second-order coefficient, K = 3 and 4, Las Vegas results (namespaces `Readout`, `OneMark`, `Paper3.*`) |
| `QueryComplexityLean.Paper3.Relaxed` | 3 | Closed form of the bounded-error constant (namespace `Paper3.Relaxed`) |
| `QueryComplexityLean.Paper3.OneStep` | 3 | Proof of the single-query reduction `OneStep` at the canonical parameters; unconditional Las Vegas budget equivalence and program (namespaces `Paper3.FrameAlg`, `Paper3.LV`) |
| `QueryComplexityLean.Paper3.OneStepPhysical` | 3 | Bridge from bit-query Las Vegas algorithms (`BitLasVegas`) to the Gram budgets; E* for every K ≥ 2 and the exact two-block cost (namespace `Paper3.LV.Bridge`) |
| `QueryComplexityLean.Paper4.Counting`, `Branching`, `Endpoints`, `Certificates`, `Simulation`, `Mass` | 4 | Zero-error promise counting: commutant, branching, exact finish, dual certificates, transfer bound (namespace `PC`) |
| `QueryComplexityLean.Paper4.Limit`, `Grades`, `Slice`, `Representation`, `Coordinates`, `Ladders`, `Star` | 4 | Finite round, polar sign, ladder blocks, Gram data, velocity set, partial search and Find-Any special cases (namespace `Paper`) |
| `QueryComplexityLean.Paper5.KnownA` | 5 | One call, known-a lower bound, the weak-measurement loop, two hidden labels (namespace `Paper5.KnownA`) |
| `QueryComplexityLean.Paper5.Analytic` | 5 | Regular solution, convergence, backup tail, analytic core of Theorem B, slot-model cost of Theorem D (namespace `Paper5`) |
| `QueryComplexityLean.Paper5.Tree` | 5 | Countable adaptive trees, Theorem B for programs, circuit steps of Theorem D, inequalities of Theorem C (namespaces `Paper5.Tree`, `Paper5.Physical`, `Paper5.Circuit`, `Paper5.Certificate`) |
| `QueryComplexityLean` | | Imports every module |

### Changes from the files compiled during the papers' preparation

Statements and proofs are unchanged. The following changes were made so that all files build together.

* Two modules were added after the release, in December 2026: `Paper3.OneStep` and `Paper3.OneStepPhysical`. They prove the hypothesis `OneStep` that `Paper3.LV.budget_iff`, `Paper3.LV.lvprogram_full` and `Paper3.LV.lvktwo_full` assume, and connect the bit-query Las Vegas model to the reduced program. No existing declaration changed.

* Files were renamed into the module tree above, and `import` lines were changed to the new module names.
* Two files were byte-identical copies of other files (a second copy of `ZeroError` and a second copy of `Analytic`); only one copy of each is included.
* The Paper 5 file for Theorem A used the namespace `Paper5`, as did the files for Theorems B to D. Its namespace is now `Paper5.KnownA`, so its declarations are `Paper5.KnownA.*`.
* `Paper5.Tree` contains a verbatim copy of lines 26 to 270 of `Paper5.KnownA` (the one-call lemma and the register definitions) in the namespace `Paper5`. This copy is kept as it was compiled.
* Comments were edited in two places: the docstrings of `Paper5.KnownA` now use the compiled paper's numbering (Lemma 2 for `lem:call`, Proposition 4 for `prop:d2`), and the comment above the copied section of `Paper5.Tree` names its source module.

## Paper 3: partial search with a fixed number of blocks

Source files: `sections/model.tex`, `ktwo.tex`, `lasvegas.tex`, `zeroerror.tex`, `finiten.tex` and `boundederror.tex` of the paper.

### Model conventions

* Items are pairs in `Fin k × Fin n`; the block coordinate names the correct block. Vectors have the common scale 1/√N, so the initial Gram matrix is J/N and probabilities are N times squared norms.
* `Quantum.bitCall` flips a Boolean marker at the hidden address. `BitExact` quantifies over complex separable Hilbert workspaces. Each `Channel` uses a countable family of input-independent complex linear Kraus maps with squared norms summing to the source squared norm. Exact readout means every wrong output component vanishes. Free operations between calls are grouped into one instrument, and free maps may depend on the stored history.
* `BitLasVegas` splits off a halted register after each query. `bitExpectedOpt` is an extended-real infimum over worst-input expected costs.
* In the analytic bounds K is a real number at least 2, which includes every integer K. `Path` requires Lipschitz estimates only for p and q; p + q + r = 1 determines r. The reduction from a quantum algorithm to the velocity set of `lem:velocity` lies outside the zero-error continuum results.
* In `Paper3.*`, V_K denotes `Coeff.V K = tau K (Cstar K)`, the minimum of τ_K from `prop:closedform`. Its equality with Korepin's V_K = π/4 + (α_K − η_K)/√K is `prop:grk`, which is not formalised; the rows for `prop:Veps`, `thm:lbN`, `prop:aK` and `thm:k34` hold with this V_K.
* In `thm:lbN` and `thm:k34`, `Exact` uses the full three-dimensional PSD constraint and the terminal inequality p₁ ≥ (k−1)p₀. Applying this to algorithms uses `prop:reduction`(a), which is proved in `PartialSearch`. The two modules have separate definitions and no Lean theorem composes them; that `Exact` matches the level program of `PartialSearch` was checked by reading.
* The full input Gram matrices in `Checks` are real and divided by the input count. The identification of the adaptive quantum model with PSD decompositions and one-mark oracle sectors (G1 and G2 in the paper), the real-part reduction and the translation between Hilbert-space instruments and Gram histories are outside these files, except for the Las Vegas results: for those, `Paper3.OneStepPhysical` proves the translation from bit-query Las Vegas algorithms (`BitLasVegas`) to Gram budgets and back.

### Results

| Label | Statement in words | Lean declarations | Status | Assumptions, scope and notes |
|---|---|---|---|---|
| `prop:reduction` | Exact reduction: an exact bit-query algorithm of depth T exists if and only if the level program has nonnegative value; the value is monotone; a dual certificate bounds it | `PartialSearch.Paper.propReduction`, `PartialSearch.Paper.equivalent`, `PartialSearch.maximum` | PROVED | All three clauses for block count and size at least two and every depth. The supremum is attained. The certificate permits either the full PSD test or the relaxed unit-vector test at round zero, keeping nonnegativity of the multiplier λ₀,₀. |
| `lem:levelbasis` | The normalized address triple compresses the item projectors to the stated level matrices, with the listed algebraic properties | `PartialSearch.tripleRestriction`, `PartialSearch.levelParameters`, `PartialSearch.levelBasis`, `PartialSearch.Paper.basisFacts` | PROVED | Orthogonality, rank, identity sum, reflection formula, bijectivity on the PSD cone and both trace formulas. |
| `lem:expansion` | One-round expansion of the level masses with a uniform error bound | `PartialSearch.expansion` | PROVED | Error constant 12(1+s)². Holds for real K ≥ 2 and N ≥ K² without a divisibility hypothesis. |
| `lem:velocity` | The velocity set is the stated box image, compact, convex and Hausdorff-continuous | `PartialSearch.velocityBox`, `PartialSearch.velocitySet` | PROVED | Continuity on the whole nonnegative orthant, hence on the simplex. Any fixed real speed; zero widths included. |
| `thm:ktwo` | Exact depth for two blocks: angle formulas, exact objective, least depth and the bounds with V₂ = π/(4√2) and 1.12 | `PartialSearch.Paper.thmKTwo`, `PartialSearch.Two.ktwo`, `PartialSearch.Paper.fourItems` | PROVED | Every natural n ≥ 2. Exact objective for 2Tβ < π, including T = 0. The least depth is an `IsLeast` statement. `fourItems` specializes to depth one at N = 4. |
| `prop:lvdual` | Las Vegas weak duality: a certificate satisfying R1 to R3 bounds the optimal worst-input expected bit-query cost from below | `PartialSearch.Paper.propLVDual`, `PartialSearch.Quantum.expectedBound`, `PartialSearch.lvBound` | PROVED | Does not assume `prop:lvprogram`. Non-emptiness of the infimum (E* ≤ T*) is not formalised for K ≥ 3 (for K = 2, `Paper3.LV.Bridge.lvktwo_bit_answer` shows that E* is attained and finite); any exact run, halted after its last query, gives a `BitLasVegas` run with c = T. |
| `lem:sqrtlip` | If f ≥ 0 is Lipschitz and \|f′\| ≤ M√f almost everywhere, then √f is Lipschitz with constant M/2 | `Paper3.sqrtlip` | PROVED | Any order-connected subset of ℝ. M ≥ 0 is an explicit hypothesis, which the paper needs. |
| `lem:ampl` | Lipschitz and almost-everywhere differentiability of the amplitude coordinates, with the joint bound 4√p₂ | `Paper3.ampl`, `Paper3.Path.ofVelocity` | PROVED | On any closed time interval, any s > 0, constant 4 for each coordinate. The velocity hypothesis is projected onto its two coordinates; `Path.ofVelocity` derives it from the paper's set. |
| `lem:box` | Gradient box: C¹ extension at every feasible point, both partial derivatives and the absolute bound | `Paper3.box`, `Paper3.Gformula`, `Paper3.dWy` | PROVED | The derivative theorem needs only c ≤ u. `Gformula` identifies the extension with the two paper integrals on the feasible domain. |
| `lem:dini` | Dini bound on the minimal cost along a converging direction | `Paper3.dini` | PROVED | Real liminf for positive steps tending to zero with both components of the direction converging; includes the diagonal and the readout edge. |
| `lem:Vlip` | V₁ is nonnegative, vanishes on the boundary and is ℓ₁-Lipschitz on D_ρ | `Paper3.Vlip`, `Paper3.vmin`, `Paper3.pairBound` | PROVED | All radii 0 ≤ ρ < 1. `V1` is an infimum and `vmin` proves attainment. |
| `prop:closedform` | Closed form of the continuum cost: integral identity, unique root, unique minimizing switch, exact K = 2 value | `Paper3.closedform`, `Paper3.uniqueRoot`, `Paper3.uniqueMin`, `Paper3.twoBlocks` | PROVED | `R k c` is D_c². The bounds on x are written x ≤ 1 and Kx ≤ 4. |
| `thm:continuumlb` | Continuum lower bound: every feasible trajectory needs time at least min τ_K | `Paper3.continuumlb`, `Paper3.continuumMinimum` | PROVED | `continuumMinimum` gives an attaining switch in the paper's interval. The trajectory hypothesis is the two velocity bounds, weaker than p′ ∈ U(p). |
| `lem:discretebox` | Exact discrete box: the three amplitude inequalities and the ℓ₁ consequence for one round | `Paper3.discretebox`, `Paper3.reflect_entry` | PROVED | Real PSD level-basis update. The inequalities hold without unit length of r or normalization of p. |
| `lem:weightround` | Weight integral over one round is at most ε/r₂ | `Paper3.weightround`, `Paper3.inverseMean`, `Paper3.levelUnit` | PROVED | 0 < ρ ≤ 1 under strict Q < 1 on the closed segment; unit r and input mass sum one are explicit. |
| `lem:readout` | Optimal block readout: the best success over PSD decompositions of the invariant Gram matrix equals S(p), with the error formulas | `Readout.readout`, `Readout.attain`, `Readout.upper` | PROVED | Input space indexed by `Fin k × Fin n`, k, n ≥ 2. The upper bound allows a noninvariant sum. Both error formulas hold, including at zero masses. |
| `cor:onemark` | Angle bound for one marked item: success bound after T queries and lower bound on the mean cost | `OneMark.onemark_a`, `OneMark.onemark_b`, `OneMark.equal_parameters`, `OneMark.equal_blocks` | PARTIAL | Both parts are proved in the real sector Gram model of G1 and G2. The translation from algorithms to that model (G1, G2 and the real-part reduction) is not formalised. Output sets of size at most r, overlaps allowed; (b) bounds the uniform mean cost for 2r ≤ N, which is at most the worst-input cost. |
| `prop:Veps` | Closed form of the bounded-error constant: admissible interval, two expressions for the time, unique minimum and strict decrease | `Paper3.Relaxed.Veps`, `Paper3.Relaxed.domain`, `Paper3.Relaxed.time_integral`, `Paper3.Relaxed.time_arcsin` | PROVED | Real k ≥ 2 and 0 ≤ ε < (k−1)/k. V_K is min τ_K (see the model conventions). |
| `thm:lbN` | Lower bound at every N for successful schedules | `Paper3.Finite.lbN`, `Paper3.Finite.lbN_all` | PROVED | Every successful reduced schedule for real N > k ≥ 2. For integers with k dividing N, the minimum-depth version also proves existence. V_K is min τ_K. |
| `prop:aK` | Second-order coefficient: the admissible costs have a minimum U ≤ V√N + A/√N and the stated expansion at the continuum switch | `Paper3.Coeff.aK`, `Paper3.Coeff.frame_link`, `Paper3.Coeff.minimum`, `Paper3.Coeff.aK_upper`, `Paper3.Coeff.aK_exact`, `Paper3.Coeff.aK_aligned` | PROVED | The coefficient is proved by `aK_aligned` for J evaluated at the real switch parameter 2tθ − θ = arccos c_K (t real), with remainder ≤ M/N^{3/2}. `aK_exact` restates it for integer m, which for K > 2 requires an exact coincidence that may not occur at any N; for K = 2 the clause is m₁ = 0 and is not vacuous. The decimal examples are omitted. V_K is min τ_K. |
| `thm:k34` | K = 3 and K = 4 at every N: rounded lower and upper bounds on the exact depth | `Paper3.Finite.k34`, `Paper3.Finite.k34_conditional`, `Paper3.Finite.Geometry.hit`, `Paper3.Finite.upper_data` | PARTIAL | The rounded lower bounds hold unconditionally. The upper bounds, including the improved threshold at 100000, are proved given the numerical witness data as hypotheses (an integer global depth with a valid two-phase switch, or the one-partial-round data). The interval certificates are checked by the Python replays in the code archive, not in Lean. V_K is min τ_K. |
| `prop:lvprogram` | Las Vegas program: worst-input expected costs equal the costs of the Las Vegas mass program | `Paper3.LV.lvprogram`, `Paper3.LV.program_add`, `Paper3.LV.vanishes`, `Paper3.LV.budget_iff`, `Paper3.LV.lvprogram_full`, `Paper3.LV.oneStep_canonical`, `Paper3.LV.budget_iff_canonical`, `Paper3.LV.Bridge.bit_budget`, `Paper3.LV.Bridge.budget_bit`, `Paper3.LV.Bridge.algCosts_eq`, `Paper3.LV.Bridge.lvprogram_bit` | PROVED | Every K ≥ 2 and n ≥ 2 with N = Kn. `oneStep_canonical` proves the hypothesis `OneStep` (every full oracle split projects to a feasible level round, and each level round can be realized between the canonical invariant input Gram matrices) at the paper's parameters ε = N^(−1/2) and r = `Paper3.Finite.dir`. `algCosts_eq` shows that the costs of bit-query Las Vegas algorithms are exactly the Gram budgets, and `lvprogram_bit` states E* = `bitExpectedOpt` as the infimum of the program in the extended reals. |
| `thm:lvktwo` | Exact Las Vegas cost for two blocks: formula, fractional bounds, O(1/N) error and the limit π/(4√2) | `Paper3.LV.lvktwo`, `Paper3.LV.C0_range`, `Paper3.LV.lv_fraction`, `Paper3.LV.lvktwo_N`, `Paper3.LV.lv_asymptotics`, `Paper3.LV.lvktwo_full`, `Paper3.LV.lvktwo_full_unconditional`, `Paper3.LV.Bridge.lvktwo_bit`, `Paper3.LV.Bridge.lvktwo_bit_answer`, `Paper3.LV.Bridge.lvktwo_bit_fraction`, `Paper3.LV.Bridge.lvktwo_bit_asymptotics` | PROVED | The formula, both fractional bounds, the error ≤ 32/N for large N and the limit are proved for the reduced Las Vegas program for every real N ≥ 4. For the bit-query optimum E*(2n,2), `lvktwo_bit_answer` proves that it is attained and equals `answer (2n)`, `lvktwo_bit_fraction` gives the fractional and C₀ clauses, and `lvktwo_bit_asymptotics` the error and limit clauses along N = 2n, which is the paper's domain for K = 2. |
| `thm:lvclosed` | Closed-form Las Vegas lower bound in the continuum model | `Paper3.Continuum.lvclosed`, `Paper3.Continuum.lvclosed_inf`, `Paper3.Continuum.expansion` | PROVED | Every finite-cost trajectory with Lipschitz Y and monotone G (G may jump), real k ≥ 2. The infimum is in the extended reals. Remainder ≤ 4(1/√k)³ for k ≥ 4. A finite-cost trajectory exists (checked in Lean in a separate review; that check is not part of this repository), so the bound is not vacuous. |

## Paper 4: symmetric promise problems

Source files: `sections/counting.tex` and `appendix.tex` (namespace `PC`), and `limit.tex`, `multi.tex` and `special.tex` (namespace `Paper`).

### Model conventions

* Counting (`PC`): one slot, natural weights 0 ≤ a < b and N ≥ 2b + 2 unless stated. All matrices are real. Asymptotic statements keep the weights fixed. `X_k` is the set of k-subsets of `Fin N` with the actual permutation action.
* For `prop:pc-transfer`, the reduction from arbitrary quantum operations to the finite program is `prop:pc-program`, which is not among the formalised results. The theorem `PC.Transfer.Sim.pc_transfer_query` takes `prop:pc-program`(a) as a hypothesis when T* is a separate function; the finite path construction needs no such hypothesis.
* Finite round (`Paper`): `Action.twirl` is the finite average of orthogonal conjugations. `BasisTests` records that the tests are invariant and span all invariant matrices; this commutant presentation is a hypothesis (the paper's own proof input), and projectors are supplied as symmetric idempotents. No equivalence with physical algorithms is proved beyond the stated use of the paper's finite program.

### Results

| Label | Statement in words | Lean declarations | Status | Assumptions, scope and notes |
|---|---|---|---|---|
| `lem:pc-commutant` | Commutant of two slices: the invariant matrices form the stated block algebra; Gram traces and positivity by level | `PC.pc_commutant`, `PC.Bridge.gram_traces`, `PC.Bridge.gram_psd`, `PC.canonical_bridge` | PROVED | Works at N ≥ 2b. The algebra isomorphism is an injective unital linear multiplicative map onto exactly the invariant matrices. `pc_commutant` holds for an arbitrary bridge; `PC.canonical_bridge` supplies one whose frames are spectral, so index l is the level (N−l, l), and every `Bridge` lemma applies to it. Trace-normalized Grams and algebra coefficients are distinguished. |
| `lem:pc-angle` | Branching and the angle: multiplicities, the oracle matrix and the reflection angle μ on each type | `PC.pc_angle`, `PC.branch_blocks`, `PC.specht_copy`, `PC.branch_eigen`, `PC.branch_inner`, `PC.pc_angle_sign`, `PC.pc_angle_top`, `PC.pc_angle_zero` | PROVED | Any address. Marked coordinates come before unmarked ones, columns in the order u, w. Separate statements for multiplicity, the oracle matrix and transport between slices; the top copy and degree zero are proved separately. No branching rule is assumed. |
| `lem:pc-finish` | Exact finish: (i) one round empties a level; (ii) an integer-length path reaches the exact state with the stated length bound | `PC.Finish.pc_finish_one`, `PC.Finish.pc_finish`, `PC.Transfer.pc_finish_available`, `PC.Transfer.pc_finish_paths` | PROVED | The ratio test takes q > 0 and permits q ≤ p_{i+1}. Part (ii) uses nonnegative masses and δ ≤ 1, which follows from normalization. The constant is uniform in the cut and the reservoir level. |
| `lem:pc-dual` | Weak duality for the counting program: monotonicity of the dual objective and exclusion of zero coherence | `PC.Dual.Counting.pc_dual`, `PC.Dual.Model.pc_dual_halts` | PROVED | From any initial state; with halts when the terminal diagonal is nonpositive. Differential conditions hold almost everywhere. State positivity and absence of cross-level entries are hypotheses at the tested endpoint; both hold on every trajectory of the paper's program. |
| `lem:pc-lvdual` | Las Vegas weak duality for the counting program | `PC.Dual.Counting.pc_lvdual`, `PC.Dual.Model.pc_lvdual` | PROVED | Bounds the weighted expenses already on [0,T], which is stronger than the paper's full expenses. Cumulative removals may have jumps or singular parts. |
| `prop:pc-transfer` | Transfer bound: (a) zero low-level mass separates the slices; (b) a continuum transfer schedule gives a deciding depth at most T√N + O(N^{1/2−1/(2L)}) | `PC.pc_transfer_a`, `PC.pc_transfer_measurement`, `PC.Transfer.transfer_a`, `PC.Transfer.Sim.pc_transfer_mass`, `PC.Transfer.Sim.pc_transfer_min`, `PC.Transfer.Sim.pc_transfer_query` | PARTIAL | (a) and (b) are proved in the paper's finite and continuum programs, for all fixed weights including b ≥ 3, and for every measurable schedule (the paper states (b) for schedules that are Lipschitz on each of finitely many pieces). The rate holds for every qualifying transfer duration. The statement about T*, the optimum over quantum algorithms, takes `prop:pc-program`(a) as a hypothesis (`PC.Transfer.Sim.pc_transfer_query`); that reduction is not formalised. |
| `lem:vector` | Vector form of the finite round: reachable mass vectors coincide with those of vector configurations | `Paper.vector`, `Paper.free_vector`, `Paper.reachable`, `Paper.masses_eq` | PROVED | Real Hilbert workspace, columns indexed by inputs, `none` is the idle type. Works for arbitrary sector matrices. Needs an orthonormal family indexed by inputs, which the paper's dimension bound supplies. `BasisTests` hypothesis as above. |
| `lem:polar` | Polar sign: a commuting orthogonal involution with the stated bounds exists when the off-diagonal blocks are small | `Paper.Polar.polar_matrix`, `Paper.Polar.polar` | PROVED | Euclidean operator norm, `card I` levels, same smallness threshold and both constants. The proof constructs the involution without the inverse-square-root formula, so it is not shown to equal D\|D\|⁻¹; the lemma is existential. |
| `lem:ladder` | The ladder block list: grades, parity action, orthonormal blocks and the uniform ladder expansion | `Paper.Slice.irreducible`, `Paper.Slice.distinguish`, `Paper.Slice.Source.filtration`, `Paper.Slice.Source.grade_level`, `Paper.Slice.Source.parity_act`, `Paper.Slice.blocks`, `Paper.Slice.Source.johnson_intersection`, `Paper.Grades.uniform_ladders` | PROVED | Finite real functions with explicit primitive realizations of the two-row types. (E) is given in orthonormal coordinates with each block and its multiplicity separately, not as a single change of basis. No single theorem states that `Source.iso X Y k a b` is the H-isotypic component of type (s−a,a)⊗(N−s−b,b); this follows from `full`, `iso_orth`, `irreducible` and `distinguish` by Schur's lemma, which is not formalised here. |
| `lem:gramdata` | Gram-data vector model: Gram data determine the round, with one isometry per level | `Paper.gramdata`, `Paper.determine_gram`, `Paper.orbit_mass`, `Paper.free_gram`, `Paper.reachable` | PROVED | Real formulation with transpose and orthogonal reorientations. The invariant matrix units and their spanning property are the supplied commutant presentation (`BasisTests`). The orbit projector is the sum of its copy projectors. |
| `lem:velocity` | The velocity set of the multi-orbit model is nonempty, convex, compact, monotone and Hausdorff-continuous | `Paper.Velocity.model`, `Paper.Velocity.derivative`, `Paper.Velocity.fixed_representative`, `Paper.Velocity.velocity` | PROVED | Finite block list with a common copy space, including a parked coordinate at each level. Full PSD domain, singular blocks included. |
| `prop:partial` | Partial search as an instance: (a) velocity box and amplitude bound; (b) halting cone; (c) short-time condition and cost limits | `Paper.Partial.box`, `Paper.Partial.amplitude`, `Paper.Partial.ambient_cone`, `Paper.Partial.halting_cone`, `Paper.Partial.singleton_block`, `Paper.Partial.small_time` | PARTIAL | (a) both directions of the velocity box for any s ≥ 0 and the amplitude bound wherever differentiable. (b) the cone on the full block-by-item space for n ≥ 2, with the n = 1 exception in `singleton_block`. (c) the short-time condition (P) for s > 0. The readout analysis, the completion bound and the three optimal cost limits are not proved. |
| `cor:onetwo` | Find-Any with one or two marks: short positive-definite outputs, a Hausdorff limit and the lower bound π/8 + 1/4 | `Paper.OneTwo.pulses`, `Paper.OneTwo.small_time`, `Paper.OneTwo.supported_limit`, `Paper.OneTwo.lower_bound` | PARTIAL | Short positive-definite outputs for an explicit rotation and swap schedule; Hausdorff convergence to Γ₀ = 0 for a stated compression, whose derivation from the permutation intertwiners is outside the proof. The lower bound follows conditionally from singleton restriction and the two assumed scaled limits. The existence of the mixed limit, its identification with the relaxed value and the B3 hypotheses are not proved. The paper's two numerical determinant tests were not used. |

## Paper 5: zero-error amplitude amplification

Source file: `main.tex` of the paper.

### Model conventions

* `Reg d` is the complex Euclidean space on `Bool × Fin d`, with d = 2^(n−1). `Box d t` packages a unitary A and the two normalized flag components of A applied to the all-zero state.
* A query is a unital complex star representation of the block algebra of the forward, adjoint and idle sectors on the workspace. Every call that a branch reaches costs one, including controlled calls whose control is idle. The identification of a countable control register with this representation (grouping sectors by exponent) is a modelling convention.
* Algorithms are countable adaptive trees with complex Kraus nodes (norm-squared completeness), query nodes and halt nodes with an output embedding. Cost is the sum of the full squared norm at query nodes in the extended nonnegative reals. Zero error means total halt mass one and the output projection fixes every halt vector. `Paper5.KnownA` and `Paper5.Physical.Program` encode this model; there is no finite-depth or finite-cost hypothesis.

### Results

| Label | Statement in words | Lean declarations | Status | Assumptions, scope and notes |
|---|---|---|---|---|
| `lem:call` | One call: the controlled query is exp(θJ) with J skew, ‖J‖ ≤ 1, spectrum in {0, ±i}, the closed formula, the bound Re⟨v,Uv⟩ ≥ cos θ ‖v‖² and degree-one entries | `Paper5.KnownA.one_call`, `Paper5.KnownA.Controls.hidden_query`, `Paper5.KnownA.CallSpec` | PROVED | The general theorem accepts any unital complex star representation of a block algebra and skew generators with K³ = −K. The specialization covers the hidden rotations and the projector sum, with different labels on different blocks. Conversion from explicit projectors uses a finite resolution. |
| `thm:A` | Known a: every algorithm exact on all legal A has worst and hidden-family average cost at least (π/4 + 1/2 − 2^{1−n})/θ | `Paper5.KnownA.known_qubits`, `Paper5.KnownA.known_a`, `Paper5.KnownA.Algorithm.hidden_bound` | PROVED | Countable adaptive tree with full cost for controlled calls. The intermediate result needs exactness only on the hidden boxes. No finite-depth or finite-expected-cost hypothesis. |
| `cor:A` | The constant for known a: lower and strict upper bounds on OPT, the limit π/4 + 1/2 and the additive gap | `Paper5.KnownA.Loop.certified`, `Paper5.KnownA.Loop.cost_formula`, `Paper5.KnownA.Loop.uncontrolled`, `Paper5.KnownA.corollary_a`, `Paper5.KnownA.constant_qubits`, `Paper5.KnownA.additive_gap` | PROVED | The weak-measurement loop is constructed and verified for every legal input, with the exact cost 1 + 2K + 2cos²r/(sin(4Kθ) sin 2θ). OPT is the infimum of worst-case costs; attainment is not asserted. That this loop is Fang and Heunen's Algorithm 1 is a reading of their paper, not a Lean fact. |
| `prop:d2` | Two labels: an algorithm exact on both hidden rotations with exactly N calls on every input, and θN → π/(2√2) | `Paper5.KnownA.Two.proposition_two`, `Paper5.KnownA.Two.calls_limit`, `Paper5.KnownA.Two.distinguish`, `Paper5.KnownA.Two.cost_exact` | PROVED | Labels 0 and 1 stand for the paper's 1 and 2. Every path reaches its halt at depth 2N + 1 after exactly N calls, including paths of zero probability. |
| `lem:reg` | Regular solution: existence and uniqueness, the contraction propagator, ‖w(x) − u‖ ≤ 2x and a nonincreasing squared norm | `Paper5.regular`, `Paper5.propagator`, `Paper5.regular_speed`, `Paper5.Stationary.stationary` | PROVED | Stated for any dissipative A, B with ‖Au‖ ≤ 2 and Bu = 0; `stationary` instantiates A = 2J₀. Mode weights may also be zero. |
| `lem:tail` | Backup tail: the survival probability is at most 169π²/(1 + tθ)², and 169π² < 1700 | `Paper5.attempt_mean`, `Paper5.Attempts.backup`, `Paper5.backup_tail` | PROVED | Every slot count and 0 < θ < π/4. Survival at attempt boundaries under the stated independent uniform trials; any nonnegative nonincreasing survival between boundaries. No sample space or measurement semantics is constructed. |
| `lem:conv` | Convergence on bounded scaled intervals of the discrete run to the continuum solution, for vectors and squared norms | `Paper5.run_step`, `Paper5.splitting`, `Paper5.global_error`, `Paper5.convergence`, `Paper5.Stationary.rotation`, `Paper5.Stationary.stationary` | PROVED | Both starts, uniformly over every eligible grid index, as θ tends to zero from above. Arbitrary finite real mode sets. |
| `thm:B` | Pointwise bound on an interval: every algorithm exact for all angles in [b,B] has cost at least (π/4 + 1/2)/θ at each angle and label | `Paper5.Physical.Program.interval_qubits`, `Paper5.Tree.Algorithm.Hidden.pointwise_cost`, `Paper5.Tree.Algorithm.Hidden.null_data`, `Paper5.Interval.interval_lower`, `Paper5.pointwise`, `Paper5.Energy.call`, `Paper5.Interval.null_norm`, `Paper5.projection` | PROVED | For every n ≥ 2 and θ in the interval, the cost at each hidden label and the supremum over legal boxes. Analyticity, the common null run and zero loss are derived from the program. No exact `Program` is constructed in Lean; the hypothesis is satisfiable by the algorithms of Theorem D, which are not compiled to a `Program` here. |
| `thm:C` | Unknown a, lower bound (computer-assisted): the log-averaged cost over [b,B] is at least 2πy − o(1) for a dual certificate (y,Y); with the certificate b8near this gives c_univ ≥ 2.0061190329 | `Paper5.Certificate.lift_compression`, `Paper5.Certificate.sectors`, `Paper5.Certificate.gram_nonpos`, `Paper5.Certificate.jump`, `Paper5.Certificate.window`, `Paper5.Certificate.window_uniform` | PARTIAL | Only individual inequalities of the proof are checked. The certificate value πy ≥ 1.003059516469448676292638 is a hypothesis; it is checked by the exact rational replay in the paper's archive (`anc/lower`), not in Lean. The moment dynamics, the Plancherel argument, the smoothing estimates and the final inference about algorithms are not formalised. |
| `thm:D` | Unknown a, upper bound: for each m an algorithm R_m with uncontrolled calls has limsup √a·E[T_A] ≤ 2(1 + 1/m)A(r13d), and A(r13d) ≤ 1.003059516469448676296105 | `Paper5.transfer_bound`, `Paper5.Cost.schedule`, `Paper5.Cost.finite_slots`, `Paper5.Cost.slot_cost`, `Paper5.Cost.upper_cost`, `Paper5.Cost.charged_cost`, `Paper5.Cost.cost_identity`, `Paper5.Cost.infimum`, `Paper5.Cost.decimal_bound`, `Paper5.Physical.reflection`, `Paper5.Circuit.primary_slot`, `Paper5.Circuit.backup_slot`, `Paper5.Circuit.branch_cost`, `Paper5.Circuit.terminates`, `Paper5.Circuit.thirteen`, `Paper5.Circuit.family_limit` | PARTIAL | The slot-model cost bound and the slot operations on the invariant plane of every legal complex box are proved. Hypotheses: stationary data, integrability of W, and the upper endpoint ∫W ≤ 1.003059516469448676296105, which is checked by the exact replay of r13d in the paper's archive (`anc/upper`), not in Lean. The compilation of the slot operations into one input-independent tree of Definition 1 and the resource counts are not formalised. `Circuit.branch_cost` measures the backup flag at the end of its reserved block; the slot-model bound also covers the paper's timing. |

## License

Apache License 2.0; see `LICENSE`. Citation metadata is in `CITATION.cff`.
