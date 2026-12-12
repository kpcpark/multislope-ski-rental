# Multislope Ski Rental and Finite-Universe Online Bidding: Randomized Convergence Rate, Level-Bidding Characterization, and Spectral Structure

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Palomar Challenge: 298 lines (Mathlib-only)](https://img.shields.io/badge/Palomar%20Challenge-298%20lines%20(Mathlib--only)-blueviolet)](Challenge.lean)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25092176.svg)](https://doi.org/10.5281/zenodo.25092176)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Multislope Ski Rental and Finite-Universe Online Bidding: Randomized Convergence Rate, Level-Bidding Characterization, and Spectral Structure**
> Yoon-Jong Lee (2026) — Resolving the randomized and deterministic Section 7 open problems of Tylor Meng, *Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast*, [`arXiv:2612.13287v1`](https://arxiv.org/abs/2612.13287) (`[cs.DS]`, 8 Dec 2026).

- **Palomar Entry Surface (`palomar` branch):** [`Challenge.lean`](Challenge.lean) (`298` lines, `3` explicit Mathlib-only imports, `9` selected universal `∀ n ≥ 1` compared theorems) · [`Solution.lean`](Solution.lean) · [`comparator.json`](comparator.json) · [`formalization.yaml`](formalization.yaml)
- **Full Repository Development:** `13` acyclic Lean 4.36.0 `module` files in [`MultislopeSki/`](MultislopeSki/) (`14,109` lines + `26`-line zero-declaration thin root barrel `MultislopeSki.lean` = `14,135` lines; `333` source / `367` kernel theorems; `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats`), fail-closed audit scripts (`scripts/check_axioms.lean`, `scripts/specification_checks.lean`), pure-stdlib exact Python verification suite (`verify/`), and full manuscript ([`paper/Main.tex`](paper/Main.tex) / [`paper/Main.pdf`](paper/Main.pdf)).
- **Archival Release (`main` / `v1.0.0`, preserved immutable):** Zenodo Concept DOI [`10.5281/zenodo.25092176`](https://doi.org/10.5281/zenodo.25092176) · Version DOI `v1.0.0` [`10.5281/zenodo.25092177`](https://doi.org/10.5281/zenodo.25092177).

---

## 1. Research Motivation, Literature Context & Audience

Non-additive **Multislope Ski Rental (MSSR)** with $k = n + 1$ options generalizes classical 2-option ski rental (Karlin–Manasse–McGeoch–Owicki 1994, randomized ratio $e/(e - 1)$) and models general directed (quasi-metric) **power-down systems** (Augustine–Irani–Swamy 2008; Lotker–Patt-Shamir–Rawitz 2008/2012; Fujiwara et al. 2016; Azar–Cohen–Roytman 2017) as well as **finite-universe online bidding** (Chrobak–Kenyon–Noga–Young 2008). In *Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast* (`arXiv:2612.13287v1`), Tylor Meng introduced the non-additive MSSR, level-bidding, and Catalan-table frameworks, proved that deterministic ratios tend to $4$ with explicit bounds, and explicitly posed in **Section 7** the open problems of:

1. **Randomized convergence rate to $e$:** determining how fast $v_{n+1}^{\mathrm{rand}}$ (and $\mathrm{OB}_n^{\mathrm{rand}}$) approach $e$ as the number of options $n + 1$ grows;
2. **Randomized level-bidding characterization:** establishing whether $v_{n+1}^{\mathrm{rand}}$ equals the randomized level-bidding value $W_n^{\mathrm{rand}}$ and transfers to general power-down / polynomial-size LP formulations;
3. **Deterministic $\mathrm{OB}_n$ spectral characterization & Conjecture 7.1:** proving the unproved Section 7 formula $\mathrm{OB}_n = \max_{p \in \mathcal{T}_n} \rho(B_p)$, understanding its $n \le 6$ vs. $n \ge 7$ behavior, and advancing toward Conjecture 7.1.

These results are directly relevant to researchers in **online algorithms and data structures (`cs.DS`)**, **discrete optimization and LP duality (`90C05`)**, **combinatorics (`math.CO`)**, and **formal verification of competitive analysis**.

---

## 2. Palomar Compared Theorems (`Challenge.lean` & `comparator.json`)

To keep the trusted human-audit surface concise (`298` lines, `18,907` bytes, `3` explicit Mathlib-only imports), [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) expose **9 selected universal (`∀ n ≥ 1`) randomized theorems** developed in the accompanying work across two focused result groups, proved verbatim by [`Solution.lean`](Solution.lean) (classical baselines such as `v_2^{rand} = e/(e - 1)` remain outside `comparator.json`):

| # | Compared Declaration (`MultislopeSki.*`) | Exact Statement (`∀ n ≥ 1`) | Proving Module |
| :-: | :--- | :--- | :--- |
| 1 | `mainThm1_upper_pointwise` | For every valid `(n+1)`-option `I`, `∃ μ : RandSchedule n` achieving ratio `≤ e - (1/10000) n^{-2/3}` | `MultislopeSki.RandUpper` |
| 2 | `vRand_le_upper` | `vRand n ≤ e - (1/10000) n^{-2/3}` (`v_{n+1}^{rand}` worst-case upper bound) | `MultislopeSki.RandUpper` |
| 3 | `obRand_le_vRand` | `obRand n ≤ vRand n` (finite-universe OB bounded above by MSSR) | `MultislopeSki.RandUpper` |
| 4 | `mainThm1_lower_ob_yao` | `∃ U` valid `n`-threshold universe and probability simplex `p` forcing `≥ e - 60 n^{-2/3}` against every valid deterministic bid list | `MultislopeSki.RandLower` |
| 5 | `mainThm1_lower_mssr_yao` | `∃ I` valid `(n+1)`-option MSSR, simplex `p`, and `T > 0` forcing `≥ e - 60 n^{-2/3}` against every valid deterministic schedule | `MultislopeSki.RandLower` |
| 6 | `obRand_ge_lower` | `e - 60 n^{-2/3} ≤ obRand n` (`OB_n^{rand}` worst-case lower bound) | `MultislopeSki.RandLower` |
| 7 | `vRand_eq_wRand` | `vRand n = wRand n` (`v_{n+1}^{rand} = W_n^{rand}`, randomized level-bidding equality) | `MultislopeSki.RandChar` |
| 8 | `pdRand_eq_vRand` | `pdRand n = vRand n` (`pd_{n+1}^{rand} = v_{n+1}^{rand}`, directed quasi-metric power-down transfer) | `MultislopeSki.RandCharExt` |
| 9 | `obRandUniv_eq_dagLP_and_dual` | For every valid `n`-threshold universe `U`, `obRandUniv U = obDAGLPVal U ∧ obDAGLPVal U = obDAGDualVal U` | `MultislopeSki.RandOBLP` |

### Exact Proof Account (Including Small-`n` vs. Large-`n` Branches)

- **Indexing & randomized model:** `MSSRInstance n` and `PowerDownInstance n` index `k = n + 1` options by `Fin (n + 1)` (so `vRand n` denotes `v_{n+1}^{rand}` and `pdRand n` denotes `pd_{n+1}^{rand}`), while `OBUniverse n` indexes `n` positive thresholds by `Fin n` (so `obRand n` denotes `OB_n^{rand}` and `wRand n` denotes `W_n^{rand}`). Upper bounds construct explicit finite-support distributions (`RandSchedule`, `RandOBStrat`, `RandLBStrat`, zero `MeasureTheory`), hence hold in any measure-theoretic model; lower bounds are proved in Yao-minimax form against **every** valid deterministic bid list or purchase schedule, hence apply to arbitrary Borel probability spaces.
- **Main Theorem 1 upper bound (`mainThm1_upper_pointwise`, `RandUpper.lean`):**
  - **`1 ≤ n ≤ 9` (`mainThm1_upper_small_n`):** Proved using **Strategy 1 alone** (discrete `M = 1000`-phase rounded `PhaseExp` distribution on the essential hull `H`), where `localCount H y ≤ n ≤ 9` provides a direct saving `1 / (2 (localCount H y + 1)) ≥ 1/20` overcoming `11/1000 + (1/10000) n^{-2/3}`.
  - **`n ≥ 10` (`mainThm1_upper_large_n`):** Proved via the **50/50 convex mixture** (`mixHalfSchedule`) of **Strategy 1** (discrete `M`-phase rounded `PhaseExp` with `M = ⌈1000 L²⌉`) and **Strategy 2** (heavy-block cover + linear-`η` Abel-summation renewal with `K = ⌈n^{2/3}⌉`, `L = max(10 n / K, 20)`, `β = 1/(2L)`): on light windows (`localCount H y ≤ K`) Strategy 1's `≥ (1/3) n^{-2/3}` saving absorbs Strategy 2's `(1/4) β²` overshoot; on heavy windows (`localCount H y > K`) Strategy 2's `(1/5) β²` saving absorbs Strategy 1's `11/M ≤ (11/250) β²` discretization error.
- **Main Theorem 1 lower bound (`mainThm1_lower_ob_yao`, `mainThm1_lower_mssr_yao`, `RandLower.lean`):**
  - **`1 ≤ n ≤ 200` (`exp_sub_c2_le_one_small_n`):** Since `e - 60 n^{-2/3} ≤ 1` for all `1 ≤ n ≤ 200`, the lower bound is closed directly by a **1-point Dirac Yao adversary** at `i = 0` (on `U.d i = i + 1` for OB and `canonicalMSSRInst n` with `T ≡ 1` for MSSR), because every valid deterministic strategy has competitive ratio `≥ 1`.
  - **`n ≥ 201` (`mainThm1_lower_ob_large_n`):** Uses a geometric-grid threshold universe paired with the **quartic polynomial dual `h(t) = t²(L - t)²`** to establish the tighter OB Yao lower bound `e - 41 n^{-2/3} ≥ e - 60 n^{-2/3}`, and transfers it to MSSR via the scale-separated embedding `scaleSepInst U λ` (`λ = n^{-2/3} / M`), whose `(1 + n^{-2/3})^{-1}` distortion preserves `≥ e - 60 n^{-2/3}`.
- **Main Theorem 2 characterizations (`RandChar.lean`, `RandCharExt.lean`, `RandOBLP.lean`):**
  - `vRand_eq_wRand` pairs essential-hull level-bidding simulation (`cRandInst I ≤ wRandUniv U`) and universe-extension monotonicity (`wRand m ≤ wRand n`) with a scale-separated MSSR embedding (`wRandUniv U - ε ≤ cRandInst I`).
  - `pdRand_eq_vRand` reduces directed quasi-metric power-down instances to non-additive MSSR via round-trip buy costs `B_i = trans 0 i + trans i 0` and the triangle inequality `trans i k ≤ trans i j + trans j k`, and embeds any valid MSSR instance back as a directed power-down system.
  - `obRandUniv_eq_dagLP_and_dual` equates finite-support randomized bid lists with `O(n²)` forward-DAG unit flows via canonical path flows (`obDAGLPVal_le_obRandUniv`) and Markov random-walk path realization (`obRandUniv_le_obDAGLPVal`), and proves zero-gap strong duality `obDAGLPVal U = obDAGDualVal U` via `geometric_hahn_banach_closed_compact`.

- **Literature & priority qualification:** The randomized `Θ(n^{-2/3})` convergence-rate and randomized level-bidding (`v_{n+1}^{rand} = W_n^{rand}`) questions were explicitly posed as open problems in Section 7 of Tylor Meng (`arXiv:2612.13287v1`, Dec 2026), and our comparisons separate those results from the named classical anchors (Karlin–Manasse–McGeoch–Owicki 1994; Chrobak–Kenyon–Noga–Young 2008; Augustine–Irani–Swamy 2008; Lotker–Patt-Shamir–Rawitz 2008/2012; Fujiwara et al. 2016; Azar–Cohen–Roytman 2017). No exhaustive literature search across the broader online-algorithms, power-down, or linear-programming / network-flow literature was conducted to rule out earlier equivalent formulations—in particular for the directed quasi-metric power-down equality (`pdRand_eq_vRand`) and the finite-universe forward-DAG unit-flow LP and duality theorem (`obRandUniv_eq_dagLP_and_dual`). Accordingly, all nine compared results are presented as developed and proved in the accompanying work, and comprehensive priority relative to the wider literature outside the checked anchors is not claimed and remains unknown.

---

## 3. Full Repository Results Outside `comparator.json`

Beyond the 9 compared declarations in `Challenge.lean`, the full 13-module repository (`MultislopeSki/Statement.lean` + `MultislopeSki/Master.lean`) also formally proves (with zero `sorry` and standard axioms only):

- **Classical calibration & small-`n` randomized OB benchmarks (`RandCharExt.lean`, `RandOBLP.lean`):** `vRand 1 = wRand 1 = e / (e - 1)` (Karlin–Manasse–McGeoch–Owicki 1994), `obRand 1 = 1`, `obRand 2 = 4/3` (exact formula `a² / (a² - a + 1)`), `obRandUniv {1, 2, 4} = 3/2`, and strict non-geometric separation `obRand 3 ≥ obRandUniv {1, 12/5, 102/25} = 102/67 = 3/2 + 3/134 > 3/2`.
- **Main Theorem 3 — Deterministic `OB_n` spectral theorem & dichotomy (`DetOBSpec.lean`, `DetOBCerts.lean`):** `obDet n = max_{p ∈ T_n} ρ(B_p)`, strict monotonicity `obDet n < obDet (n + 1)`, lag-1 eigenvalue `ρ(B_{lag-1, m}) = 1 + 2 cos(2π / (m + 3))`, exact equality for all `1 ≤ n ≤ 6` (59 pure-`ℕ` `decide` Collatz–Wielandt certificates + 6th-order Taylor), and strict failure for all `n ≥ 7` with `obDet 13 > 3` (7 uniform lag-2 middle integer CW certificates).
- **Main Theorem 4 — Universal Catalan tree-depth & 3-term elimination structure (`DetStructure.lean`):** `ρ(B_p) ≤ 4 cos²(π / (L + 3))`, `1 + ρ(C_p) ≤ 4 cos²(π / (L + 4))`, unsigned nonnegative 3-term matrices `M_p^{(B)}(R)` and `M_p^{(C)}(R)` with Perron eigenvector binding `x ≤ M_p x` and `1 ≤ ρ(M_p)`, and uniform spectral gap `4 - ρ(B_{p_{m,K}}) ≥ (1/2) m^{-2/3}` for constant-lag `K` tables.
- **Non-Vacuity (`NonVacuity.lean`):** Concrete kernel witnesses `NV1–NV5` across all model components.

---

## 4. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_multislope_ski.py`](verify/verify_multislope_ski.py) (`verify/test_verify.py`, `7` pytest tests) uses **100% Python 3.10+ standard library only** (`pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)). It achieves exact zero error (`max_abs_error = "0"`) across all exact `fractions.Fraction` and integer certificate checks (Main Theorem 1 rational bounds, Main Theorem 2 DAG unit-flow / shortest-path duality, all 59 upper and 7 lower integer Collatz–Wielandt certificates, Main Theorem 4 exact `M_p` nonnegativity, NV1–NV5, and SHA-256 checksums), supplemented by auxiliary pure-stdlib `math` float diagnostics on 19 adversarial mixtures and 626 Catalan-table power-iteration checks (all formal mathematical soundness rests solely on the Lean 4.36.0 kernel).

- **Exploratory solver disclosure:** Preliminary hypothesis discovery (not shipped as proof evidence) used `scipy.optimize.linprog`, `numpy`, and `sympy` solely to locate candidate rational DAG duals and integer Collatz–Wielandt vectors prior to formalization.

---

## 5. Open Boundaries Preserved

The following four problems from `arXiv:2612.13287v1` remain **open** and are not claimed:

1. **Full Conjecture 7.1 & deterministic online bidding conjecture:** Proving $`4 - v_{n+1} \ge c n^{-2/3}`$ and $`4 - \mathrm{OB}_n \ge c n^{-2/3}`$ over all arbitrary unbounded-lag Catalan tables $`p \in \mathcal{T}_m`$.
2. **Sharp asymptotic limiting constants of the randomized rate:** Determining $`\lim_{n \to \infty} n^{2/3}(e - v_{n+1}^{\mathrm{rand}})`$ and $`\lim_{n \to \infty} n^{2/3}(e - \mathrm{OB}_n^{\mathrm{rand}})`$ beyond our explicit constants $`c_1 = 1/10000`$ and $`c_2 = 60`$.
3. **Exact algebraic values for small $`k, n \ge 3`$:** Determining exact closed-form values of $`v_k^{\mathrm{rand}}`$ ($`k \ge 3`$) and $`\mathrm{OB}_n^{\mathrm{rand}}`$ ($`n \ge 3`$) beyond $`\mathrm{OB}_1^{\mathrm{rand}} = 1`$, $`\mathrm{OB}_2^{\mathrm{rand}} = 4/3`$, $`v_2^{\mathrm{rand}} = e/(e - 1)`$, and $`\mathrm{OB}_3^{\mathrm{rand}} \ge 102/67 > 3/2`$.
4. **Dynamic capital investment (`arXiv:2612.13287v1` §7, p. 26):** Closing the competitive ratio gap in $`[4, 4 + 2\sqrt{2}]`$.

---

## 6. Repository Layout (`palomar` Branch)

```text
multislope-ski-rental/
├── Challenge.lean                          # Palomar Mathlib-only Challenge (298L, 9 compared thms)
├── Solution.lean                           # Palomar Solution re-exporting MultislopeSki (10L)
├── comparator.json                         # Comparator config (9 selected randomized theorems, enable_nanoda)
├── MultislopeSki.lean                      # Thin 0-declaration root barrel (26L)
├── MultislopeSki/                          # 13 acyclic Lean 4.36.0 module files (14,109L total)
│   ├── Statement.lean                      # Proof-free Mathlib-only full spec (633L, 0 user thms)
│   ├── Base.lean                           # Essential hull, scale-sep embedding, target schedules (1,712L)
│   ├── RandS2.lean                         # Strategy 2 heavy-block cover & linear-eta Abel renewal (1,425L)
│   ├── RandUpper.lean                      # Strategy 1 (n<=9), 50/50 mixture (n>=10), vRand upper (1,364L)
│   ├── RandLower.lean                      # Dirac (n<=200) & quartic h(t) (n>=201) Yao lower bounds (1,191L)
│   ├── RandChar.lean                       # Main Thm 2A: randomized level-bidding vRand = wRand (1,763L)
│   ├── RandCharExt.lean                    # Classical v_2^{rand}=e/(e-1) & directed power-down transfer (801L)
│   ├── RandOBLP.lean                       # Main Thm 2B: O(n^2) DAG unit-flow LP duality & OB_1..3 (1,393L)
│   ├── DetOBSpec.lean                      # Main Thm 3: OB_n = max rho(B_p), monotonicity, lag-1 (1,533L)
│   ├── DetOBCerts.lean                     # 59 upper + 7 lower pure-Nat CW certs (583L)
│   ├── DetStructure.lean                   # Main Thm 4: tree-depth, 3-term M_p^(B)/M_p^(C), const-lag (1,439L)
│   ├── NonVacuity.lean                     # Concrete kernel witnesses NV1-NV5 (153L)
│   └── Master.lean                         # All 7 headline spec & summary theorems (119L)
├── scripts/
│   ├── check_axioms.lean                   # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit
│   └── specification_checks.lean           # Machine-checked SpecSanity & edge-case checks
├── verify/
│   ├── verify_multislope_ski.py            # Pure-stdlib exact Fraction/integer verifier (max_abs_error = 0)
│   ├── test_verify.py                      # 7 pytest verification checks
│   └── requirements.txt                    # Zero external runtime dependencies
├── paper/Main.{tex,pdf}                    # Archival v1.0.0 full-proof manuscript (immutable)
├── .github/workflows/
│   ├── verify.yml                          # Archival CI workflow (unchanged from main)
│   └── palomar-preflight.yml               # Official Palomar Mechanical Preflight workflow
├── formalization.yaml                      # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                         # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff / lakefile.toml / lake-manifest.json / lean-toolchain / LICENSE
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, soundness constraints, line-by-line auditing of formal specifications against the rendered PDF of `arXiv:2612.13287v1`, prior-art attribution, `Challenge.lean` selection, and explicit preservation of Lean-vs-prose and open-problem boundaries. The 9 selected declarations in [`comparator.json`](comparator.json) are independently checked by Palomar Comparator (including `con-ron` and `NanoDa` proof-export verification via `.github/workflows/palomar-preflight.yml` and Palomar Registry) against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks. The remaining repository theorems across all 13 declaration modules (outside `comparator.json`) are checked separately by the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, sequential `lake env leanchecker -v` `.olean` replay, and the standalone exact Python suite (`verify/test_verify.py`).

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
