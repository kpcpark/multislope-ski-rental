# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, parameter, side condition, and headline theorem
of the accompanying manuscript (`paper/Main.tex`) and primary source

> Tylor Meng, *Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast*, [`arXiv:2612.13287v1`](https://arxiv.org/abs/2612.13287) (`[cs.DS]`, 8 Dec 2026, 28 pp., DOI `10.48550/arXiv.2612.13287`)

one-to-one onto the **single proof-free Lean 4.36.0 specification file**
[`MultislopeSki/Statement.lean`](MultislopeSki/Statement.lean) (`633` lines, `31,833` bytes, `sha256: 125e0140203ebe76...`, `5` explicit `Mathlib.*` imports on lines `3–7`, `0` local imports, `0` user theorems/proofs). On this `palomar` branch, the `9` selected universal (`∀ n ≥ 1`) randomized headline theorems are additionally isolated in the concise Mathlib-only [`Challenge.lean`](Challenge.lean) (`298` lines, `18,907` bytes, `sha256: e78f9a98f9120e79...`, `3` explicit `Mathlib.*` imports on lines `3–5`) paired with [`Solution.lean`](Solution.lean) and [`comparator.json`](comparator.json) for Palomar Registry verification (`main` / `v1.0.0` remains untouched; classical `v_2^{rand} = e/(e - 1)`, small-`n` benchmarks, deterministic `OB_n` spectral theorems, and Conjecture 7.1 partial reductions remain in `MultislopeSki/` outside `comparator.json`).

A human referee does **not** need to read the `13,476` lines of downstream proofs across the other 12 modules to trust logical validity: once the definitions and `: Prop` statements in `MultislopeSki/Statement.lean` (or the `9` selected randomized declarations in `Challenge.lean`) are accepted as faithful to `arXiv:2612.13287v1`, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem across all 13 declaration modules from the standard axioms `{propext, Classical.choice, Quot.sound}` alone, while Palomar Comparator (`con-ron` and `NanoDa` replays via `.github/workflows/palomar-preflight.yml` and Palomar Registry) independently checks the `9` declarations selected in `comparator.json`.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 13 acyclic modules and thin root barrel MultislopeSki.lean
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (28 real/spec + 18 choice-free discrete defs),
#    Tier 2 (92 principal theorems across all 12 proof modules), Tier 3 (14-file source guard)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 13 declaration modules; thin barrel excluded)
for mod in Statement Base RandS2 RandUpper RandLower RandChar RandCharExt \
           RandOBLP DetOBSpec DetOBCerts DetStructure NonVacuity Master; do
  lake env leanchecker -v "MultislopeSki.$mod"
done

# 6. Pure-stdlib exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`I = (b_i, r_i)_{i=0}^n,\; \mathrm{OPT}(T)`$ | `MSSRInstance`, `MSSRInstance.Valid`, `optCost` (`L105–L115`) | Non-additive $`(n+1)`$-option MSSR instance ($`0 = b_0 < \dots < b_n`$, $`1 = r_0 > \dots > r_n \ge 0`$) and offline optimum |
| $`\mathrm{ALG}_s(T),\; c_{\mathrm{rand}}^*(I),\; v_{n+1}^{\mathrm{rand}}`$ | `Schedule`, `algCost`, `RandSchedule`, `cRandInst`, `vRand` (`L118–L167`) | Deterministic finite schedule, piecewise-constant finite-sum cost, finite-support randomized ratio, worst-case $`v_{n+1}^{\mathrm{rand}}`$ |
| $`P = (r, \mathrm{trans}),\; \mathrm{pd}_{n+1}^{\mathrm{rand}}`$ | `PowerDownInstance`, `roundTrip`, `pdOptCost`, `pdAlgCost`, `pdRand` (`L172–L221`) | General directed quasi-metric power-down system with round-trip cost $`B_i = \mathrm{trans}(0, i) + \mathrm{trans}(i, 0)`$ |
| $`U = \{d_0 < \dots < d_{n-1}\},\; \mathrm{OB}_n,\; \mathrm{OB}_n^{\mathrm{rand}}`$ | `OBUniverse`, `obBidCost`, `obDet`, `RandOBStrat`, `obRand` (`L226–L281`) | Finite $`n`$-threshold bidding universe, deterministic online bidding ratio $`\mathrm{OB}_n`$, and randomized ratio $`\mathrm{OB}_n^{\mathrm{rand}}`$ |
| $`f(u,v),\; \mathrm{LP}(U),\; \mathrm{Dual}(U)`$ | `IsDAGUnitFlow`, `dagFlowCost`, `obDAGLPVal`, `obDAGDualVal` (`L284–L308`) | $`O(n^2)`$ forward-DAG unit-flow LP on $`\{0, \dots, n\}`$ and Yao / DAG shortest-path dual value |
| $`\mathrm{LBCost}(S, y),\; W^{\mathrm{rand}}(U),\; W_n^{\mathrm{rand}}`$ | `lbStepsValid`, `lbCost`, `RandLBStrat`, `wRandUniv`, `wRand` (`L314–L369`) | Meng Def. 5.1 randomized level-bidding game and worst-case ratio $`W_n^{\mathrm{rand}}`$ |
| $`\mathcal{T}_m,\; q_p(i),\; \mathrm{depth}_p(i)`$ | `IsCatalanTable`, `catalanQ`, `catalanDepth`, `lag1Table`, `constLagTable` (`L375–L405`) | Catalan table $`p \in \mathcal{T}_m`$, successor $`q_p(i) = \min\{j : p(j) > i\}`$, parent-tree depth, lag-1 & constant-lag $`K`$ tables |
| $`B_p,\; C_p,\; M_p^{(B)}(R),\; M_p^{(C)}(R),\; \rho(M)`$ | `bMatrix`, `cMatrix`, `mMatrixB`, `mMatrixC`, `spectralRadius` (`L415–L464`) | OB matrix $`B_p`$ ($`m \times m`$), MSSR matrix $`C_p`$ ($`(2m-1)\times(2m-1)`$), unsigned 3-term elimination matrices, Collatz–Wielandt radius |
| $`c_1, c_2,\; U_{\mathrm{geom}}, U_{\mathrm{ng}},\; p_7, w_7`$ | `c1Rand`, `c2Rand`, `univGeom3`, `univNonGeom3`, `tableWitness7`, `cwVec7` (`L469–L518`) | Explicit constants $`1/10000, 60`$, 3-point witnesses $`\{1,2,4\}`$ vs $`\{1, \frac{12}{5}, \frac{102}{25}\}`$, and $`n = 7`$ integer CW witness |

---

## 3. Three-Column Boundary Sheet (`arXiv:2612.13287v1` ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Source Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| Non-additive MSSR & general schedules (`Def. 2.1`, pp. 5–6) | `MSSRInstance.Valid`, `Schedule.Valid`, `algCost`, `cRandInst`, `vRand` (`Statement.lean:110–167`) | $`0 = b_0 < \dots < b_n`$, $`1 = r_0 > \dots > r_n \ge 0`$; arbitrary nondecreasing finite schedules (allowing $`t = 0`$, simultaneous, and out-of-order buys); piecewise-constant finite-sum `algCost` (0 `MeasureTheory`) |
| Randomized upper vs. Yao-minimax lower model | `RandSchedule`, `RandOBStrat`, `MainTheorem1Spec` (`Statement.lean:142–159, 526–544`) | Upper bounds exhibit constructive finite-support distributions (valid in any measure-theoretic model); lower bounds are stated in Yao-minimax form for **every** deterministic schedule / bid sequence (ruling out arbitrary Borel probability spaces) |
| **Main Thm 1** (§7 Randomized Rate, p. 25) | `MainTheorem1Spec` (`Statement.lean:526`; `RandUpper.lean:1075,1112,1291`; `RandLower.lean:821,1003,1027,1059`; `Master.lean:57`) | `∀ n ≥ 1` with explicit $`c_1 = 1/10000, c_2 = 60`$: finite-support $`v_{n+1}^{\mathrm{rand}} \le e - c_1 n^{-2/3}`$ (Strategy 1 rounded `M=1000` `PhaseExp` alone for `1 ≤ n ≤ 9`; 50/50 mixture of Strategy 1 `M = ⌈1000 L²⌉` and Strategy 2 linear-`η` Abel renewal for `n ≥ 10`), $`\mathrm{OB}_n^{\mathrm{rand}} \le v_{n+1}^{\mathrm{rand}}`$, and Yao-minimax lower bounds $`e - c_2 n^{-2/3} \le \mathrm{OB}_n^{\mathrm{rand}} \le v_{n+1}^{\mathrm{rand}}`$ (1-point Dirac adversary for `1 ≤ n ≤ 200` where `e - 60 n^{-2/3} ≤ 1`; quartic dual $`h(t)=t^2(L-t)^2`$ giving `e - 41 n^{-2/3}` for OB and `≥ e - 60 n^{-2/3}` for MSSR via scale-separated embedding for `n ≥ 201`) |
| **Main Thm 2** (§7 Level-Bidding, AIS Power-Down & DAG LP, pp. 12, 16–18, 25) | `MainTheorem2Spec` (`Statement.lean:551`; `RandChar.lean:1743`; `RandCharExt.lean:473,778`; `RandOBLP.lean:1083,1250,1327`; `Master.lean:69`) | `∀ n ≥ 1`: $`v_{n+1}^{\mathrm{rand}} = W_n^{\mathrm{rand}} = \mathrm{pd}_{n+1}^{\mathrm{rand}}`$; $`v_2^{\mathrm{rand}} = W_1^{\mathrm{rand}} = e/(e-1)`$; `∀ U valid`: $`\mathrm{OB}^{\mathrm{rand}}(U) = \mathrm{obDAGLPVal}(U) = \mathrm{obDAGDualVal}(U)`$; $`\mathrm{OB}_1^{\mathrm{rand}} = 1`$, $`\mathrm{OB}^{\mathrm{rand}}(\{d_0, d_1\}) = \frac{a^2}{a^2-a+1}`$ ($`a = d_1/d_0`$), $`\mathrm{OB}_2^{\mathrm{rand}} = 4/3`$; $`\mathrm{OB}^{\mathrm{rand}}(\{1,2,4\}) = 3/2`$ vs $`\mathrm{OB}^{\mathrm{rand}}(\{1, \frac{12}{5}, \frac{102}{25}\}) = \frac{102}{67} = \frac{3}{2} + \frac{3}{134} \le \mathrm{OB}_3^{\mathrm{rand}}`$ |
| **Main Thm 3** (§7 Unproved Det. `OB_n` Spectral Theorem, p. 25) | `MainTheorem3Spec` (`Statement.lean:573`; `DetOBSpec.lean:947,1474`; `DetOBCerts.lean:471,536,542`; `Master.lean:86`) | `∀ n ≥ 1`: $`\mathrm{OB}_n = \max_{p \in \mathcal{T}_n} \rho(B_p)`$, $`\mathrm{OB}_n < \mathrm{OB}_{n+1}`$, and $`\rho(B_{\mathrm{lag\text{-}1}, m}) = 1 + 2\cos(\frac{2\pi}{m+3})`$; `∀ 1 ≤ n ≤ 6`: $`\mathrm{OB}_n = 1 + 2\cos(\frac{2\pi}{n+3})`$ (59 integer CW upper certs + 6th-order Taylor); `∀ n ≥ 7`: $`\mathrm{OB}_n > 1 + 2\cos(\frac{2\pi}{n+3})`$ and $`\mathrm{OB}_{13} > 3`$ (7 integer CW lower certs) |
| **Main Thm 4** (Universal Spectral Structure toward Conj. 7.1, pp. 21, 25) | `MainTheorem4Spec` (`Statement.lean:592`; `DetStructure.lean:306,411,1020,1084,1316`; `Master.lean:92`) | `∀ m ≥ 1, p ∈ T_m` ($`L = \mathrm{depth}_p(m-1)`$): $`\rho(B_p) \le 4\cos^2(\frac{\pi}{L+3})`$, $`1 + \rho(C_p) \le 4\cos^2(\frac{\pi}{L+4})`$; `∀ m ≥ 2, R > 1`: unsigned nonnegative 3-term $`M_p^{(B)}(R), M_p^{(C)}(R)`$ with positive monotone Perron vectors $`x`$ (and $`w`$ for $`C_p`$) satisfying $`x \le M_p x`$ and $`1 \le \rho(M_p)`$; `∀ m, K ≥ 1`: $`4 - \rho(B_{p_{m,K}}) \ge \frac{1}{2} m^{-2/3}`$ |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean:618`; `NonVacuity.lean:34–149`; `Master.lean:96`) | Concrete kernel witnesses for `classicalSkiInst` ($`1 < v_2^{\mathrm{rand}} < 2`$), `univ12` ($`4/3 > 1`$), `univNonGeom3` ($`102/67`$), `tableWitness7`/`cwVec7` ($`21/8 < \rho(B_{p_7})`$), and `constLagTable 3 3` ($`\mathrm{depth}=1, \rho \le 2`$) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every claim below is machine-checked in `MultislopeSki/Master.lean` (`nonVacuitySpec`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (run in `verify.yml` CI on `main`).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Invalid inputs & trap counterexamples rejected (`scripts/specification_checks.lean` §1):** non-increasing MSSR buy cost `b 1 = 0` fails `MSSRInstance.Valid` (`invalid_mssr_non_monotone_b`); out-of-order purchase times `[(2, 1), (1, 1)]` fail `Schedule.Valid` (`invalid_schedule_decreasing_times`); zero threshold `d 0 = 0` fails `OBUniverse.Valid` (`invalid_ob_universe_non_pos`); incomplete bid list `[1]` on `{1, 2}` fails `ValidOBBids` (`invalid_ob_bids_missing_top`); empty level-bidding list `[]` fails `lbStepsValid` (`invalid_lb_empty_steps`); `p 1 = 1` for `m = 2` fails `IsCatalanTable 2` (`invalid_catalan_table_ge_j`); and triangle-inequality violation `trans 0 2 = 5 > 1 + 1` fails `PowerDownInstance.Valid` (`invalid_powerdown_triangle`).
- **Worked examples & concrete reproductions (`scripts/specification_checks.lean` §2):** `obRandUniv {1, 3} = 9/7 < 4/3 = obRand 2` (`worked_example_ob2_suboptimal_13`); `obRandUniv {1, 12/5, 102/25} - obRandUniv {1, 2, 4} = 3/134` (`worked_example_ob3_strict_gap`); exact deterministic values `obDet 1 = 1` and `obDet 3 = 2` (`worked_example_det_ob_exact_small`); `21/8 < ρ(B_{p_7})`, `3 < obDet 13`, and `constLagTable 3 3` depth `1` with `ρ ≤ 2` (`worked_example_det_ob_thresholds`).

### 4.2 Dual-Definition & Derived Equivalences
- **Three-way online bidding equality:** For every valid $`n`$-point universe $`U`$, `obRandUniv U = obDAGLPVal U = obDAGDualVal U` bridges finite-support randomized bid lists, $`O(n^2)`$ forward-DAG unit flows, and Yao shortest-path adversary distributions without any duality gap.
- **Three-way competitive ratio equality:** `vRand n = wRand n` and `pdRand n = vRand n` equate non-additive MSSR, Meng Def. 5.1 randomized level-bidding, and Augustine–Irani–Swamy directed quasi-metric power-down for every $`n \ge 1`$.
- **Integer-to-real CW soundness:** Every `by decide` certificate in `DetOBCerts.lean` passes through proved bridge theorems `bRowNat_eq`, `spectralRadius_le_of_checkCWUpperNat`, `lt_spectralRadius_of_checkCWLowerNat`, and `toTableList_mem_enumCatalan` (exhaustiveness of `enumCatalan m`), ensuring zero gap between `ℕ` computation and real `spectralRadius (bMatrix m p)`.

### 4.3 Primary-Source Reproductions (`arXiv:2612.13287v1`)
- **Classical 2-option ski rental (KMMO 1994 / Meng §1.3):** `vRand 1 = wRand 1 = Real.exp 1 / (Real.exp 1 - 1)` proved in `RandCharExt.lean:473–486`.
- **Meng §7 (p. 25) `n = 7` witness:** `tableWitness7 = (0, 0, 1, 1, 2, 3, 5, 7)` (matching Meng's `p = (0, 1, 1, 2, 3, 5)` on `1..6`) certified to satisfy `21/8 < ρ(B_{p_7})` via the 7-entry positive integer CW vector `cwVec7` (`NV4`).
- **Meng §7 (p. 25) `n ≤ 6` exactness:** All 65 Catalan tables across `1 ≤ m ≤ 6` (6 lag-1 + 59 non-lag-1) certified in `DetOBCerts.lean:471`.

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `1 ≤ n` in Main Thms 1–3 (`n = 0`) | `n = 0` corresponds to `k = 1` option (`v_1^{rand} = 1`) or empty bidding universe (`OBUniverse 0`), where `n^{-2/3}` is undefined (`0^{-2/3}`) and `IsCatalanTable 0` is false |
| Replace `L = max(10n/K, 20)` by `max(|\widetilde{H}|, 20)` in Thm 1 upper bound | On sparse instances with one `K`-cluster (`n = 200`, `nH = 0`), `|\widetilde{H}| = 0` would collapse `L` to `20`, inflating Strategy 2's light overshoot `β²/4` past Strategy 1's light saving |
| Replace `e^{Δ-1} ≥ Δ + (1/3)(Δ-1)²` by `Δ + (1/2)(Δ-1)²` in Thm 1 lower bound | Fails for `Δ ∈ (0, 1)` since `e^{-1} ≈ 0.3679 < 0.5`; `1/3` holds globally for all `Δ ≥ 0` (`exp_sub_one_ge_quad`) |
| Drop triangle inequality in `PowerDownInstance.Valid` | Direct transition `0 → j` can be strictly more expensive than routing through an intermediate state (`invalid_powerdown_triangle`), breaking round-trip equivalence `pdRand n = vRand n` |
| Drop `2 ≤ m` in Main Thm 4 `M_p^{(B)} / M_p^{(C)}` | For `m = 1`, `ρ(B_p) = 1` and `ρ(C_p) = 1`, so `R = 1` makes `Λ = R - 1 = 0` singular in `mMatrixC` (and `1 < R` is needed for division by `Λ` and `γ = 1/Λ`) |
| Drop `ValidOBBids` coverage in `MainTheorem1Spec` | An empty bid list `[]` has `obBidCost [] u = 0` for all `u`, trivially breaking any positive lower bound (`invalid_ob_bids_missing_top`) |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Indexing convention (`n = k - 1` vs. 0-indexed `Fin n`):** `MSSRInstance n` has `k = n + 1` options `Fin (n + 1)` (matching `v_{n+1}^{rand}` in Meng), while `OBUniverse n` is 0-indexed `Fin n` (`0 < d 0 < ... < d (n - 1)`). Catalan tables `IsCatalanTable m p` encode `p : ℕ → ℕ` on `{0, ..., m}` with `p 0 = 0`, `p m = m`, and `0 ≤ p j < j` for `1 ≤ j < m`.
2. **Zero-`MeasureTheory` randomized model:** `RandSchedule`, `RandOBStrat`, and `RandLBStrat` are finite-support probability distributions (`Fin m`, nonnegative weights summing to `1`), and `algCost` is an exact finite piecewise-constant sum over purchase intervals. Lower bounds hold in Yao-minimax form against every valid deterministic strategy, hence extend automatically to arbitrary Borel probability spaces by linearity/Tonelli.
3. **Collatz–Wielandt spectral radius:** `spectralRadius M` is defined as `sInf { R > 0 | ∃ w > 0, M w ≤ R w }`, avoiding complex eigenvalue libraries while agreeing with the Perron–Frobenius spectral radius for all primitive nonnegative matrices (`bMatrix_primitive`, `cMatrix_primitive`, `bMatrix_perron_exists`, `cMatrix_perron_exists`).
4. **Pure-`ℕ` `decide` vs. `native_decide`:** All 59 upper and 7 lower CW certificates in `DetOBCerts.lean` are kernel-checked by `decide` (zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
5. **Minor linter notice:** `lake build` produces `0` errors across all 16 files (`RandOBLP.lean` emits 11 benign unused-tactic linter notices on `<;>` / `norm_num` in `L1275–L1350`; no mathematical or kernel impact).

---

## 5. Strict Lean-vs-Prose & Transparency Boundaries

| Topic | Checked in Lean 4.36.0 Kernel | Scope / Prose Boundary (`Main.tex`) |
| :--- | :--- | :--- |
| **Classical prior art** | `vRand 1 = wRand 1 = e / (e - 1)` is re-proved self-contained in `RandCharExt.lean` (`wRand_one`, `vRand_one`) | Explicitly attributed to Karlin–Manasse–McGeoch–Owicki (1994); limits `e` and `4` attributed to Chrobak–Kenyon–Noga–Young (2008), Lotker–Patt-Shamir–Rawitz (2008/2012), Azar–Cohen–Roytman (2017), Augustine–Irani–Swamy (2008), and Meng (2026) |
| **Big-`Θ` / `Ω` summaries** | Explicit non-asymptotic rational constants `c₁ = 1/10000`, `c₂ = 60` (`41` for `n ≥ 201`), and `1/2` for constant-lag tables proved for all `n ≥ 1` / `m, K ≥ 1` | Prose summarizes these explicit inequalities in standard `Θ(n^{-2/3})` / `Ω(m^{-2/3})` notation |
| **Preliminary exploratory diagnostics** | **Not used** as proof evidence | Preliminary hypothesis discovery used `scipy.optimize.linprog`, `numpy`, and `sympy` to locate rational duals and integer CW vectors; all theorems are proved in Lean 4.36.0 and cross-checked in 100% pure-stdlib `verify/verify_multislope_ski.py` (`max_abs_error = 0`) |
| **Four preserved open boundaries** | Explicitly documented in `MultislopeSki/Statement.lean:84–90` | (1) Full Conjecture 7.1 & deterministic OB conjecture over arbitrary unbounded-lag Catalan tables; (2) sharp limiting constants of `n^{2/3}(e - v_{n+1}^{rand})` and `n^{2/3}(e - OB_n^{rand})`; (3) exact algebraic values for `k, n ≥ 3` beyond `OB_3^{rand} ≥ 102/67`; (4) Dynamic Capital Investment (p. 26) in `[4, 4 + 2√2]` |

---

## 6. Axiom, Isolation & Compiler-Override Guard (`scripts/check_axioms.lean`)

- **Tier 0 (`MultislopeSki.Statement` `.olean` isolation):** Loads `MultislopeSki.Statement` independently via `Lean.importModules` (`trustLevel := 0, loadExts := false`), confirming:
  - `7` direct header imports (`5` explicit `Mathlib.*` lines `L3–L7` plus Lean 4's `2` implicit `Init` entries), **every one** starting with `Init`, `Std`, or `Mathlib`;
  - `3,732` transitive external/toolchain module entries and **0** other `MultislopeSki.*` modules;
  - **`0` non-internal user theorems**, `23` Lean 4 compiler-auxiliary internal theorems (filtered by `isCompilerAuxName`), `0` custom axioms, `146` non-internal declarations, `220` total declarations.
- **Tier 1a (`28` computable real/specification `def`s, standard `{propext, Classical.choice, Quot.sound}`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` across all `27` computable real/specification predicates and witness definitions in `Statement.lean` plus `listToVec` in `DetOBCerts.lean`.
- **Tier 1b (`18` choice-free discrete `def`s, strictly `{propext, Quot.sound}` — zero `Classical.choice`):** Asserts `!Lean.isNoncomputable && !info.isUnsafe` across all `8` pure `ℕ` Catalan/tree-depth definitions in `Statement.lean` (`IsCatalanTable`, `catalanQScan`, `catalanQ`, `catalanDepthAux`, `catalanDepth`, `lag1Table`, `constLagTable`, `tableWitness7`) and all `10` pure `ℕ`/`List`/`Bool` Collatz–Wielandt & Catalan enumeration definitions in `DetOBCerts.lean` (`listToTable`, `toTableList`, `bAncSumNat`, `bRowNat`, `checkCWUpperNat`, `checkCWLowerNat`, `checkIsCatalanNat`, `enumCatalanAux`, `enumCatalan`, `checkAllNonLag1`).
- **Tier 2 (`92` principal theorems across all 12 proof modules):** Strictly inside `{propext, Classical.choice, Quot.sound}` and `!info.isUnsafe`, covering all `7` headline theorems in `MultislopeSki/Master.lean` plus `85` principal theorems across `Base` through `NonVacuity`.
- **Tier 3 (`14`-file compiler-override & `unsafe` source guard):** Strips comments, strings, raw strings, and char literals across all `13` modules + thin barrel `MultislopeSki.lean`, rejecting `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp`.

---

## 7. 13-Module Acyclic Dependency DAG & Synchronized Checksums

All 13 declaration modules are strictly acyclic and stay at or below `1,763` lines each (`MultislopeSki.lean` is a `26`-line / `973`-byte zero-declaration root barrel excluded from `leanchecker`; `Challenge.lean` is `298` lines / `18,907` bytes / `sha256[:16] = e78f9a98f9120e79` and `Solution.lean` is `10` lines / `296` bytes / `sha256[:16] = 4cd86e5478a9d3f7`).

| # | Module (`MultislopeSki/`) | Direct Local Imports | Lines | Bytes | `src_thm` | `kernel_thm` | `sha256[:16]` |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 0 | `Statement.lean` | *(none — 5 `Mathlib.*` only)* | `633` | `31,833` | `0` | `0` | `125e0140203ebe76` |
| 1 | `Base.lean` | `Statement` | `1,712` | `82,410` | `60` | `79` | `d421fe23343f928a` |
| 2 | `RandS2.lean` | `Base` | `1,425` | `83,191` | `34` | `35` | `13ea63ce25546798` |
| 3 | `RandUpper.lean` | `RandS2` | `1,364` | `77,101` | `13` | `14` | `f64e6b98d229aeba` |
| 4 | `RandLower.lean` | `RandUpper` | `1,191` | `71,017` | `22` | `23` | `1fbb32b4ab8cdf40` |
| 5 | `RandChar.lean` | `RandUpper` | `1,763` | `86,988` | `40` | `44` | `f9cf27962d365282` |
| 6 | `RandCharExt.lean` | `RandChar` | `801` | `44,344` | `20` | `21` | `143699c1d84f69ba` |
| 7 | `RandOBLP.lean` | `RandUpper` | `1,393` | `76,074` | `23` | `25` | `61a3686d028bd94a` |
| 8 | `DetOBSpec.lean` | `RandOBLP` | `1,533` | `82,127` | `39` | `41` | `11dd9e739ca95546` |
| 9 | `DetOBCerts.lean` | `DetOBSpec` | `583` | `29,667` | `32` | `33` | `333a68df1b047b6f` |
| 10 | `DetStructure.lean` | `DetOBSpec` | `1,439` | `79,001` | `36` | `38` | `254a88083a190422` |
| 11 | `NonVacuity.lean` | `DetStructure`, `DetOBCerts`, `RandCharExt` | `153` | `7,528` | `7` | `7` | `bd3038db4b938edf` |
| 12 | `Master.lean` | all 12 preceding modules | `119` | `6,039` | `7` | `7` | `c38b6f37f51bedc4` |
| — | **Total (13 declaration modules)** | — | **`14,109`** | **`757,320`** | **`333`** | **`367`** | — |
| — | `MultislopeSki.lean` (thin barrel) | all 13 modules | `26` | `973` | `0` | `0` | `b7f8da7bddf6e0d3` |
| — | **Total (14 exported `.lean` files)** | — | **`14,135`** | **`758,293`** | **`333`** | **`367`** | — |

*(Across all 13 declaration modules, total kernel declarations are `2,041` = `600` non-internal + `1,288` internal compiler-auxiliary theorems + `153` internal non-theorem auxiliaries.)*
