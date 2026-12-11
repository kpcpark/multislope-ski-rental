# Multislope Ski Rental and Finite-Universe Online Bidding: Randomized Convergence Rate, Level-Bidding Characterization, and Spectral Structure

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (627 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(627%20lines)-blueviolet)](MultislopeSki/Statement.lean)
[![Verify CI](https://github.com/kpcpark/multislope-ski-rental/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/multislope-ski-rental/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25092176.svg)](https://doi.org/10.5281/zenodo.25092176)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`14,030` lines across `13` strictly acyclic declaration modules plus `24`-line zero-declaration thin root barrel `MultislopeSki.lean` = `14,054` total lines in independent namespace `MultislopeSki`; `333` source theorems / `367` non-internal kernel theorems / `2,041` total kernel declarations; `0` errors, `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `MultislopeSki.Statement`, Tier 1a/1b computability audit on `28` real/spec definitions under standard three axioms and `18` choice-free discrete definitions strictly under `[propext, Quot.sound]`, Tier 2 audit on `92` principal theorems across all `12` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 compiler-override & `unsafe` source guard across all `14` exported `.lean` files, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`MultislopeSki/Statement.lean`](MultislopeSki/Statement.lean) (`627` lines, 5 explicit Mathlib-only imports; mapped 1:1 to `arXiv:2612.13287v1` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **pure Python 3.10+ standard-library** exact verification suite (`verify/verify_multislope_ski.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml`).

> **Multislope Ski Rental and Finite-Universe Online Bidding: Randomized Convergence Rate, Level-Bidding Characterization, and Spectral Structure**
> Yoon-Jong Lee (2026)
> Resolving the Section 7 open problems of Tylor Meng, *Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast*, [`arXiv:2612.13287v1`](https://arxiv.org/abs/2612.13287) (`[cs.DS]`, 8 Dec 2026, `DOI: 10.48550/arXiv.2612.13287`).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25092176`](https://doi.org/10.5281/zenodo.25092176)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25092177`](https://doi.org/10.5281/zenodo.25092177)
- **Repository:** [`kpcpark/multislope-ski-rental`](https://github.com/kpcpark/multislope-ski-rental)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex))
- **Proof-free specification & audit map:** [`MultislopeSki/Statement.lean`](MultislopeSki/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions match the non-additive multislope ski rental, power-down, online bidding, level-bidding, and Catalan-table spectral conventions of `arXiv:2612.13287v1`. Inspect the single proof-free file **[`MultislopeSki/Statement.lean`](MultislopeSki/Statement.lean)** (`627` lines) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and implicit conventions):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `MultislopeSki/Statement.lean` declares `5` explicit `import Mathlib.*` lines (`L1–L5`; `7` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`3,732` transitive external/toolchain module entries, `0` other `MultislopeSki.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`23` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `146` non-internal / `220` total kernel declarations.
2. **Model fidelity (`arXiv:2612.13287v1` §§2–7):** Non-additive `(n + 1)`-option `MSSRInstance`, general finite nondecreasing `Schedule` (permitting `t = 0`, simultaneous, and out-of-order buys) with piecewise-constant finite-sum `algCost` (zero `MeasureTheory`), constructive finite-support randomized upper bounds vs. Yao-minimax lower bounds valid against every deterministic strategy (ruling out arbitrary Borel probability spaces), directed quasi-metric `PowerDownInstance`, finite-universe `OBUniverse`, Meng Def. 5.1 `lbStepsValid`/`lbCost`, `IsCatalanTable`, `bMatrix`/`cMatrix`/`mMatrixB`/`mMatrixC`, and Collatz–Wielandt `spectralRadius`.
3. **Fail-closed kernel, computability & source audit (`scripts/check_axioms.lean`):**
   - **Compile-time specification locks:** definitional equality between `multislopeSki_master` (`MultislopeSki/Master.lean`) + all `5` headline specification theorems and the `: Prop` specs in `MultislopeSki/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `MultislopeSki.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`28` real/spec defs) & Tier 1b (`18` choice-free discrete defs):** `28` computable real/specification definitions verified `!isNoncomputable && !isUnsafe` inside `[propext, Classical.choice, Quot.sound]`, and `18` pure `ℕ`/`List`/`Bool` Catalan, tree-depth, and integer Collatz–Wielandt definitions verified strictly inside `[propext, Quot.sound]` (zero `Classical.choice`).
   - **Tier 2 (`92` theorems):** all `7` headline theorems in `MultislopeSki/Master.lean` plus `85` principal theorems spanning all `12` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 (`14` `.lean` files):** strips comments/strings/raw strings/char literals and rejects `unsafe`, `implemented_by`, `csimp`, and attribute `implemented_by`/`extern`/`csimp` (enforced in both `scripts/check_axioms.lean` and `.github/workflows/verify.yml`), followed by `scripts/specification_checks.lean` and required sequential `lake env leanchecker -v` `.olean` replay.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Main Theorem 1 (§7 Randomized Convergence Rate)** | With explicit rational constants $`c_1 = \frac{1}{10000}`$ and $`c_2 = 60`$, for **every** $`n \ge 1`$, $`c_1 n^{-2/3} \le e - v_{n+1}^{\mathrm{rand}} \le e - \mathrm{OB}_n^{\mathrm{rand}} \le c_2 n^{-2/3}`$, combining a constructive finite-support 50/50 mixture of discrete $`M`$-phase rounded `PhaseExp` and linear $`\eta`$ Abel-summation renewal (upper bound) with a quartic polynomial $`h(t) = t^2(L - t)^2`$ Yao-minimax dual (lower bound) | `mainTheorem1Spec` (`Master.lean` / `RandUpper.lean` / `RandLower.lean`) |
| **Main Theorem 2 (§7 Randomized Level-Bidding, Power-Down & `O(n²)` DAG LP)** | For **every** $`n \ge 1`$, $`v_{n+1}^{\mathrm{rand}} = W_n^{\mathrm{rand}} = \mathrm{pd}_{n+1}^{\mathrm{rand}}`$ (recovering classical $`v_2^{\mathrm{rand}} = W_1^{\mathrm{rand}} = \frac{e}{e - 1}`$ and transferring identically to directed quasi-metric Augustine–Irani–Swamy power-down); exact $`O(n^2)`$ forward-DAG unit-flow LP equivalence and strong duality $`\mathrm{OB}^{\mathrm{rand}}(U) = \mathrm{LP}(U) = \mathrm{Dual}(U)`$; exact $`\mathrm{OB}_1^{\mathrm{rand}} = 1`$, $`\mathrm{OB}_2^{\mathrm{rand}} = \frac{4}{3}`$ (uniquely at $`\{1, 2\}`$), $`\mathrm{OB}^{\mathrm{rand}}(\{1, 2, 4\}) = \frac{3}{2}`$, and strict non-geometric separation $`\mathrm{OB}_3^{\mathrm{rand}} \ge \mathrm{OB}^{\mathrm{rand}}(\{1, \frac{12}{5}, \frac{102}{25}\}) = \frac{102}{67} = \frac{3}{2} + \frac{3}{134} > \frac{3}{2}`$ | `mainTheorem2Spec` (`Master.lean` / `RandChar*.lean` / `RandOBLP.lean`) |
| **Main Theorem 3 (§7 Unproved Det. `OB_n` Spectral Theorem & Dichotomy)** | Complete proof of Meng §7's unproved formula $`\mathrm{OB}_n = \max_{p \in \mathcal{T}_n} \rho(B_p)`$ and strict monotonicity $`\mathrm{OB}_n < \mathrm{OB}_{n+1}`$ for all $`n \ge 1`$, exact lag-1 eigenvalue $`\rho(B_{\mathrm{lag\text{-}1}, m}) = 1 + 2\cos(\frac{2\pi}{m+3})`$, exact equality $`\mathrm{OB}_n = 1 + 2\cos(\frac{2\pi}{n+3})`$ for **all** $`1 \le n \le 6`$ (59 pure-`ℕ` kernel CW certificates), and strict failure $`\mathrm{OB}_n > 1 + 2\cos(\frac{2\pi}{n+3})`$ for **all** $`n \ge 7`$ with $`\mathrm{OB}_{13} > 3`$ (7 uniform lag-2 middle integer CW certificates) | `mainTheorem3Spec` (`Master.lean` / `DetOBSpec.lean` / `DetOBCerts.lean`) |
| **Main Theorem 4 (Universal Spectral Structure toward Conj. 7.1)** | For all $`m \ge 1, p \in \mathcal{T}_m`$ ($`L = \mathrm{depth}_p(m-1)`$), $`\rho(B_p) \le 4\cos^2(\frac{\pi}{L+3})`$ and $`1 + \rho(C_p) \le 4\cos^2(\frac{\pi}{L+4})`$; for all $`m \ge 2, R > 1`$, explicit unsigned nonnegative 3-term elimination matrices $`M_p^{(B)}(R)`$ and $`M_p^{(C)}(R)`$ with monotone positive Perron vectors satisfying $`x \le M_p x`$ and $`1 \le \rho(M_p)`$; and uniform spectral gap $`4 - \rho(B_{p_{m,K}}) \ge \frac{1}{2} m^{-2/3}`$ for all constant-lag $`K`$ tables | `mainTheorem4Spec` (`Master.lean` / `DetStructure.lean`) |
| **Non-Vacuity (`NV1`–`NV5`)** | Concrete kernel witnesses for `classicalSkiInst`, `univ12`, `univNonGeom3`, `tableWitness7`/`cwVec7`, and `constLagTable 3 3` ruling out `sInf`/`sSup` collapse | `nonVacuitySpec` (`Master.lean` / `NonVacuity.lean`) |

---

## 2. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_multislope_ski.py`](verify/verify_multislope_ski.py) (`verify/test_verify.py`, `7` pytest tests, ~1.7s) uses **100% Python 3.10+ standard library only** (`pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)). It achieves exact zero error (`max_abs_error = "0"`) across all exact `fractions.Fraction` and integer certificate checks (Main Theorem 1 rational bounds, Main Theorem 2 DAG unit-flow / shortest-path duality, all 59 upper and 7 lower integer Collatz–Wielandt certificates, Main Theorem 4 exact `M_p` nonnegativity, NV1–NV5, and SHA-256 checksums), supplemented by auxiliary pure-stdlib `math` float diagnostics on 19 adversarial mixtures and 626 Catalan-table power-iteration checks (all formal mathematical soundness rests solely on the Lean 4.36.0 kernel).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), heuristic numerical diagnostics using `scipy.optimize.linprog`, `numpy`, and `sympy` were used to discover candidate rational DAG duals and integer Collatz–Wielandt vectors prior to formalization. No mathematical claim depends on any numerical solver: every exact certificate check in `verify/verify_multislope_ski.py` uses pure-stdlib `Fraction`/integer arithmetic (`max_abs_error = 0`), and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 3. Open Boundaries Preserved

The following four problems from `arXiv:2612.13287v1` remain **open** and are not claimed:

1. **Full Conjecture 7.1 & deterministic online bidding conjecture:** Proving $`4 - v_{n+1} \ge c n^{-2/3}`$ and $`4 - \mathrm{OB}_n \ge c n^{-2/3}`$ over **all** arbitrary unbounded-lag Catalan tables $`p \in \mathcal{T}_m`$ remains open (Main Theorem 4 reduces the problem to tables with tree depth $`L = \Omega(m^{1/3})`$ and the unsigned 3-term matrices $`M_p^{(B)}, M_p^{(C)}`$).
2. **Sharp asymptotic limiting constants of the randomized rate:** Determining the exact limits $`\lim_{n \to \infty} n^{2/3}(e - v_{n+1}^{\mathrm{rand}})`$ and $`\lim_{n \to \infty} n^{2/3}(e - \mathrm{OB}_n^{\mathrm{rand}})`$ beyond our explicit universal constants $`c_1 = \frac{1}{10000}`$ and $`c_2 = 60`$.
3. **Exact algebraic values for small $`k, n \ge 3`$:** Determining exact closed-form values of $`v_k^{\mathrm{rand}}`$ ($`k \ge 3`$) and $`\mathrm{OB}_n^{\mathrm{rand}}`$ ($`n \ge 3`$) beyond $`\mathrm{OB}_1^{\mathrm{rand}} = 1`$, $`\mathrm{OB}_2^{\mathrm{rand}} = \frac{4}{3}`$, $`v_2^{\mathrm{rand}} = \frac{e}{e - 1}`$, and $`\mathrm{OB}_3^{\mathrm{rand}} \ge \frac{102}{67} > \frac{3}{2}`$.
4. **Dynamic capital investment (`arXiv:2612.13287v1` §7, p. 26):** Closing the competitive ratio gap in $`[4, 4 + 2\sqrt{2}]`$ when convex options arrive dynamically over time.

---

## 4. Repository Layout

```text
multislope-ski-rental/
├── MultislopeSki.lean                      # Thin 0-declaration root barrel (24 lines)
├── MultislopeSki/
│   ├── Statement.lean                      # Proof-free Mathlib-only spec (627L, 0 user thms)
│   ├── Base.lean                           # Essential hull, scale-sep embedding, target schedules (1,706L)
│   ├── RandS2.lean                         # Strategy 2 heavy-block cover & linear-eta Abel renewal (1,419L)
│   ├── RandUpper.lean                      # Strategy 1 PhaseExp, 50/50 mixture, vRand <= e - c_1 n^{-2/3} (1,358L)
│   ├── RandLower.lean                      # Quartic h(t)=t^2(L-t)^2 Yao-minimax lower bound (1,185L)
│   ├── RandChar.lean                       # Main Thm 2A: randomized level-bidding vRand = wRand (1,757L)
│   ├── RandCharExt.lean                    # Classical v_2^{rand}=e/(e-1) & directed power-down transfer (795L)
│   ├── RandOBLP.lean                       # Main Thm 2B: O(n^2) DAG unit-flow LP duality & OB_1..3 (1,387L)
│   ├── DetOBSpec.lean                      # Main Thm 3: OB_n = max rho(B_p), monotonicity, lag-1 (1,527L)
│   ├── DetOBCerts.lean                     # 59 upper + 7 lower pure-Nat CW certs (n<=6 vs n>=7, OB_13>3) (577L)
│   ├── DetStructure.lean                   # Main Thm 4: tree-depth, 3-term M_p^(B)/M_p^(C), const-lag gap (1,432L)
│   ├── NonVacuity.lean                     # Concrete kernel witnesses NV1-NV5 (147L)
│   └── Master.lean                         # All 7 headline spec & summary theorems (113L)
├── scripts/
│   ├── check_axioms.lean                   # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit
│   └── specification_checks.lean           # Machine-checked SpecSanity & edge-case checks
├── verify/
│   ├── verify_multislope_ski.py            # Pure-stdlib exact Fraction/integer verifier (max_abs_error = 0)
│   ├── test_verify.py                      # 7 pytest verification checks (~1.7s)
│   └── requirements.txt                    # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                            # Self-contained full-proof manuscript
│   └── Main.pdf                            # Compiled manuscript (pdflatex, 0 warnings)
├── .github/workflows/verify.yml            # Serial build, formalization.yaml audit, check_axioms, spec_checks, leanchecker, pytest
├── formalization.yaml                      # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                         # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff                            # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                                 # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, soundness constraints, line-by-line auditing of formal specifications against the rendered PDF of `arXiv:2612.13287v1` (and cited references), prior-art attribution, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks.

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
