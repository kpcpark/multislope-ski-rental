module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul

/-!
# Multislope Ski Rental and Finite-Universe Online Bidding:
# Randomized Convergence Rate, Level-Bidding Characterization, and Spectral Structure
## Module 0: Proof-Free Formal Specification (`MultislopeSki/Statement.lean`)

This proof-free specification module isolates every mathematical definition and
headline theorem statement resolving the Section 7 open problems of:

- Tylor Meng,
  *"Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast"*,
  `arXiv:2612.13287v1` (`[cs.DS]`, 8 Dec 2026; rendered PDF 28 pp.,
  `sha256[:16] = 879205ec5e353d10`).

It uses **Mathlib-only imports** and contains **zero** local imports and **zero** proofs
(`theorem` / `lemma` / `example` / `by` count = `0`), verified via
`scripts/check_axioms.lean` (Tier 0 `.olean` isolation). Every top-level `: Prop` specification
is proved verbatim in `MultislopeSki/Master.lean`.

### Rendered Source Conventions (`arXiv:2612.13287v1` §§2–7)

- **Non-additive Multislope Ski Rental (`Def. 2.1`, pp. 5–6):**
  `MSSRInstance n` has `k = n + 1` options indexed by `Fin (n + 1)` with
  `0 = b 0 < b 1 < ... < b n` and `1 = r 0 > r 1 > ... > r n ≥ 0`.
  `optCost I T = min_{i} (b i + r i * T)`.
  A general deterministic `Schedule n` is an arbitrary finite nondecreasing sequence of
  purchases `(t_j, o_j)` with `0 ≤ t_j` (allowing `t = 0`, simultaneous buys, and
  out-of-order buys). `algCost I s T` computes the exact piecewise-constant rent integral
  plus cumulative non-additive purchase cost `∑_{t_j ≤ T} b_{o_j}` as a finite sum
  (zero `MeasureTheory`).
- **Randomized Model & Yao Minimax Strength:**
  Upper bounds exhibit explicit finite-support distributions (`RandSchedule n`,
  `RandOBStrat`, `RandLBStrat`) over deterministic strategies, hence hold in every
  measure-theoretic model. Lower bounds are stated in **Yao minimax form** (explicit
  finite adversary distributions over deadlines / thresholds holding for EVERY valid
  deterministic schedule / bidding sequence), ruling out arbitrary Borel probability spaces.
- **Online Bidding (`Def. 2.7`, p. 9) & Level-Bidding (`Def. 5.1`, p. 16):**
  `OBUniverse n` is a strictly increasing 0-indexed family `0 < d 0 < ... < d (n - 1)`.
  `ValidOBBids U bids` permits arbitrary nonnegative real bids eventually exceeding every
  `d i`. `lbStepsValid` and `lbCost` encode Meng Def. 5.1 level-bidding verbatim.
- **Catalan Tables & Collatz–Wielandt Spectral Radius (`Def. 6.1–6.4`, pp. 19–22):**
  `IsCatalanTable m p` encodes `p 0 = 0`, `p m = m`, `0 ≤ p j < j` for `1 ≤ j < m`, and
  nondecreasing `p` on `0..m`. `bMatrix m p` (`m × m`), `cMatrix m p` (`(2m - 1) × (2m - 1)`),
  and the exact unsigned nonnegative 3-term elimination matrices `mMatrixB m p R`,
  `mMatrixC m p R` are defined directly; `spectralRadius M` is the Collatz–Wielandt `sInf`.

### Headline Results Specified Here (Proved Verbatim in `MultislopeSki/Master.lean`)

1. **`MainTheorem1Spec` (§7 Randomized Rate `Θ(n^{-2/3})`):**
   With explicit rational constants `c₁ = 1/10000` and `c₂ = 60`, for every `n ≥ 1`,
   `c₁ n^{-2/3} ≤ e - v_{n+1}^{rand} ≤ e - OB_n^{rand} ≤ c₂ n^{-2/3}`,
   with constructive finite-support upper bounds and Yao minimax lower bounds for both
   `OB_n^{rand}` and `v_{n+1}^{rand}`.
2. **`MainTheorem2Spec` (§7 Randomized Level-Bidding & `O(n²)` DAG Unit-Flow LP):**
   Exact characterization `v_{n+1}^{rand} = W_n^{rand}` for every `n ≥ 1` (recovering
   classical `v₂^{rand} = W₁^{rand} = e / (e - 1)` and transferring identically to
   randomized Augustine–Irani–Swamy general power-down `pdRand n = vRand n`), plus exact
   `O(n²)` DAG unit-flow LP equivalence and strong duality for `OB^{rand}(U)`, exact
   `OB₁^{rand} = 1`, `OB₂^{rand} = 4/3`, `OB^{rand}({1,2,4}) = 3/2`, and strict
   non-geometric separation `OB₃^{rand} ≥ OB^{rand}({1, 12/5, 102/25}) = 102/67 > 3/2`.
3. **`MainTheorem3Spec` (§7 Unproved Deterministic `OB_n` Spectral Theorem & `n ≤ 6` vs `n ≥ 7`):**
   Complete proof of `OB_n = max_{p ∈ T_n} ρ(B_p)` and strict monotonicity `OB_n < OB_{n+1}`
   for all `n ≥ 1`, exact lag-1 formula `ρ(B_{lag-1, m}) = 1 + 2 cos(2π / (m + 3))`, exact
   dichotomy `OB_n = 1 + 2 cos(2π / (n + 3))` for `1 ≤ n ≤ 6` and
   `OB_n > 1 + 2 cos(2π / (n + 3))` for all `n ≥ 7`, with `OB₁₃ > 3`.
4. **`MainTheorem4Spec` (Universal Deterministic Spectral Structure toward Conjecture 7.1):**
   Universal tree-depth bounds `ρ(B_p) ≤ 4 cos²(π / (L + 3))` and
   `1 + ρ(C_p) ≤ 4 cos²(π / (L + 4))`, exact unsigned nonnegative 3-term elimination
   matrices `M_p^{(B)}` and `M_p^{(C)}` with `1 ≤ ρ(M_p^{(B)}(ρ(B_p)))` and
   `1 ≤ ρ(M_p^{(C)}(1 + ρ(C_p)))` for all `m ≥ 2`, and sharp uniform `Ω(m^{-2/3})`
   spectral gap `4 - ρ(B_{p_{m,K}}) ≥ (1/2) m^{-2/3}` for all constant-lag-`K` tables.
5. **`NonVacuitySpec` (`NV1`–`NV5`):**
   Concrete kernel witnesses ruling out `sInf`/`sSup` collapse and vacuous hypotheses.

### Explicitly Preserved Open Boundaries (Never Overclaimed)

- Full Conjecture 7.1 (`4 - v_{n+1} ≥ c n^{-2/3}` and `4 - OB_n ≥ c n^{-2/3}`) over ALL
  arbitrary unbounded-lag Catalan tables `p ∈ T_m` remains open.
- Sharp asymptotic limiting constants `lim_{n → ∞} n^{2/3}(e - v_{n+1}^{rand})` and
  `lim_{n → ∞} n^{2/3}(e - OB_n^{rand})`.
- Exact algebraic values of `v_k^{rand}` (`k ≥ 3`) and `OB_n^{rand}` (`n ≥ 3`) beyond
  `OB₁^{rand} = 1`, `OB₂^{rand} = 4/3`, `v₂^{rand} = e/(e-1)`, and `OB₃^{rand} ≥ 102/67`.
- Dynamic capital investment (Section 7, p. 26) in `[4, 4 + 2√2]`.
-/

@[expose] public section

namespace MultislopeSki

open Finset

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Non-Additive Multislope Ski Rental (Meng Def. 2.1) -/

/-- A non-additive multislope ski rental instance with `k = n + 1` options. -/
structure MSSRInstance (n : ℕ) where
  b : Fin (n + 1) → ℝ
  r : Fin (n + 1) → ℝ

/-- Validity of an MSSR instance (`0 = b₀ < b₁ < ... < bₙ`, `1 = r₀ > r₁ > ... > rₙ ≥ 0`). -/
def MSSRInstance.Valid {n : ℕ} (I : MSSRInstance n) : Prop :=
  I.b 0 = 0 ∧ I.r 0 = 1 ∧ StrictMono I.b ∧ StrictAnti I.r ∧ ∀ i : Fin (n + 1), 0 ≤ I.r i

/-- Optimal offline cost `OPT(T) = min_i (b_i + r_i T)`. -/
noncomputable def optCost {n : ℕ} (I : MSSRInstance n) (T : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) => I.b i + I.r i * T)

/-- A general finite deterministic purchase schedule: list of `(buyTime, optionIndex)` pairs. -/
structure Schedule (n : ℕ) where
  steps : List (ℝ × Fin (n + 1))

/-- Validity of a deterministic schedule: nonnegative nondecreasing purchase times.
Zero-time buys, simultaneous buys, and out-of-order option indices are all permitted. -/
def Schedule.Valid {n : ℕ} (s : Schedule n) : Prop :=
  (∀ e ∈ s.steps, 0 ≤ e.1) ∧ s.steps.Pairwise (fun a b => a.1 ≤ b.1)

/-- Piecewise-constant finite-sum evaluation of `ALG(T)` starting from `(curTime, bestOpt)`. -/
noncomputable def algCostAux {n : ℕ} (I : MSSRInstance n) (T curTime : ℝ) (bestOpt : Fin (n + 1)) :
    List (ℝ × Fin (n + 1)) → ℝ
  | [] => I.r bestOpt * max 0 (T - curTime)
  | (t, o) :: rest =>
    if t ≤ T then
      I.r bestOpt * max 0 (t - curTime) + I.b o +
        algCostAux I T (max curTime t) (max bestOpt o) rest
    else
      I.r bestOpt * max 0 (T - curTime)

/-- Total online cost `ALG_s(T) = ∑_{t_j ≤ T} b_{o_j} + ∫_0^T r_{β(t)} dt` as a finite sum. -/
noncomputable def algCost {n : ℕ} (I : MSSRInstance n) (s : Schedule n) (T : ℝ) : ℝ :=
  algCostAux I T 0 0 s.steps

/-- A finite-support randomized MSSR algorithm. -/
structure RandSchedule (n : ℕ) where
  m : ℕ
  weights : Fin m → ℝ
  scheds : Fin m → Schedule n

/-- Validity of a finite-support randomized MSSR schedule. -/
def RandSchedule.Valid {n : ℕ} (μ : RandSchedule n) : Prop :=
  (∀ j : Fin μ.m, 0 ≤ μ.weights j) ∧
  (∑ j : Fin μ.m, μ.weights j = 1) ∧
  (∀ j : Fin μ.m, (μ.scheds j).Valid)

/-- Expected cost `E[ALG_μ(T)]` of a finite-support randomized schedule. -/
noncomputable def randAlgCost {n : ℕ} (I : MSSRInstance n) (μ : RandSchedule n) (T : ℝ) : ℝ :=
  ∑ j : Fin μ.m, μ.weights j * algCost I (μ.scheds j) T

/-- `μ` is a valid `R`-competitive randomized algorithm on MSSR instance `I`. -/
def IsRandCompetitive {n : ℕ} (I : MSSRInstance n) (μ : RandSchedule n) (R : ℝ) : Prop :=
  μ.Valid ∧ ∀ T : ℝ, 0 < T → randAlgCost I μ T ≤ R * optCost I T

/-- Optimal randomized competitive ratio `c_rand*(I)` of an MSSR instance `I`. -/
noncomputable def cRandInst {n : ℕ} (I : MSSRInstance n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandSchedule n, IsRandCompetitive I μ R }

/-- Worst-case randomized competitive ratio `v_{n+1}^{rand}` over all `(n+1)`-option instances. -/
noncomputable def vRand (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ I : MSSRInstance n, I.Valid ∧ r = cRandInst I }

/-! ### 2. General Directed (Quasi-Metric) Power-Down Systems (Augustine–Irani–Swamy / Meng Cor. 3.7) -/

/-- A `(n+1)`-state general power-down instance with transition costs `trans i j`. -/
structure PowerDownInstance (n : ℕ) where
  r : Fin (n + 1) → ℝ
  trans : Fin (n + 1) → Fin (n + 1) → ℝ

/-- Round-trip buy cost `B_i = trans 0 i + trans i 0` of power-down state `i`. -/
def PowerDownInstance.roundTrip {n : ℕ} (P : PowerDownInstance n) (i : Fin (n + 1)) : ℝ :=
  P.trans 0 i + P.trans i 0

/-- Validity of a general directed (quasi-metric) power-down instance (triangle inequality, `r₀ = 1`,
strictly decreasing rates `r`, strictly increasing round-trip costs `B`). -/
def PowerDownInstance.Valid {n : ℕ} (P : PowerDownInstance n) : Prop :=
  P.r 0 = 1 ∧ StrictAnti P.r ∧ (∀ i, 0 ≤ P.r i) ∧
  (∀ i j, 0 ≤ P.trans i j) ∧ (∀ i, P.trans i i = 0) ∧
  (∀ i j k, P.trans i k ≤ P.trans i j + P.trans j k) ∧
  StrictMono P.roundTrip

/-- Offline optimal power-down cost for idle length `T`. -/
noncomputable def pdOptCost {n : ℕ} (P : PowerDownInstance n) (T : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) => P.roundTrip i + P.r i * T)

/-- Piecewise-constant power-down execution cost including final wake-up `trans curState 0`. -/
noncomputable def pdAlgCostAux {n : ℕ} (P : PowerDownInstance n) (T curTime : ℝ) (curState : Fin (n + 1)) :
    List (ℝ × Fin (n + 1)) → ℝ
  | [] => P.r curState * max 0 (T - curTime) + P.trans curState 0
  | (t, o) :: rest =>
    if t ≤ T then
      P.r curState * max 0 (t - curTime) + P.trans curState o +
        pdAlgCostAux P T (max curTime t) o rest
    else
      P.r curState * max 0 (T - curTime) + P.trans curState 0

/-- Online power-down cost of deterministic schedule `s` at idle length `T`. -/
noncomputable def pdAlgCost {n : ℕ} (P : PowerDownInstance n) (s : Schedule n) (T : ℝ) : ℝ :=
  pdAlgCostAux P T 0 0 s.steps

/-- Expected power-down cost of a finite-support randomized schedule `μ`. -/
noncomputable def randPDAlgCost {n : ℕ} (P : PowerDownInstance n) (μ : RandSchedule n) (T : ℝ) : ℝ :=
  ∑ j : Fin μ.m, μ.weights j * pdAlgCost P (μ.scheds j) T

/-- `μ` is `R`-competitive on power-down instance `P`. -/
def IsRandPDCompetitive {n : ℕ} (P : PowerDownInstance n) (μ : RandSchedule n) (R : ℝ) : Prop :=
  μ.Valid ∧ ∀ T : ℝ, 0 < T → randPDAlgCost P μ T ≤ R * pdOptCost P T

/-- Optimal randomized competitive ratio of power-down instance `P`. -/
noncomputable def cRandPDInst {n : ℕ} (P : PowerDownInstance n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandSchedule n, IsRandPDCompetitive P μ R }

/-- Worst-case randomized competitive ratio of `(n+1)`-state general power-down. -/
noncomputable def pdRand (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ P : PowerDownInstance n, P.Valid ∧ r = cRandPDInst P }

/-! ### 3. Online Bidding over Finite Universes (Meng Def. 2.7) & `O(n²)` DAG Unit-Flow LP -/

/-- A finite universe of `n` positive thresholds (0-indexed: `d 0 < d 1 < ... < d (n - 1)`). -/
structure OBUniverse (n : ℕ) where
  d : Fin n → ℝ

/-- Validity of a finite bidding universe: all thresholds strictly positive and strictly increasing. -/
def OBUniverse.Valid {n : ℕ} (U : OBUniverse n) : Prop :=
  (∀ i : Fin n, 0 < U.d i) ∧ StrictMono U.d

/-- Cost of a deterministic bid sequence `bids` on hidden threshold `u`: sum of bids up to and
including the first bid `x ≥ u`. -/
noncomputable def obBidCost : List ℝ → ℝ → ℝ
  | [], _ => 0
  | x :: xs, u => if u ≤ x then x else x + obBidCost xs u

/-- Validity of a deterministic bid sequence on `U`: nonnegative bids eventually covering every `d i`. -/
def ValidOBBids {n : ℕ} (U : OBUniverse n) (bids : List ℝ) : Prop :=
  (∀ x ∈ bids, 0 ≤ x) ∧ ∀ i : Fin n, ∃ x ∈ bids, U.d i ≤ x

/-- Deterministic `R`-competitiveness for online bidding on universe `U`. -/
def IsDetOBCompetitive {n : ℕ} (U : OBUniverse n) (bids : List ℝ) (R : ℝ) : Prop :=
  ValidOBBids U bids ∧ ∀ i : Fin n, obBidCost bids (U.d i) ≤ R * U.d i

/-- Optimal deterministic online bidding ratio `OB(U)`. -/
noncomputable def obDetUniv {n : ℕ} (U : OBUniverse n) : ℝ :=
  sInf { R : ℝ | ∃ bids : List ℝ, IsDetOBCompetitive U bids R }

/-- Worst-case deterministic online bidding ratio `OB_n` over all `n`-element universes. -/
noncomputable def obDet (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = obDetUniv U }

/-- A finite-support randomized online bidding strategy. -/
structure RandOBStrat where
  m : ℕ
  weights : Fin m → ℝ
  bids : Fin m → List ℝ

/-- Validity of a finite-support randomized online bidding strategy on `U`. -/
def RandOBStrat.Valid {n : ℕ} (U : OBUniverse n) (μ : RandOBStrat) : Prop :=
  (∀ j : Fin μ.m, 0 ≤ μ.weights j) ∧
  (∑ j : Fin μ.m, μ.weights j = 1) ∧
  (∀ j : Fin μ.m, ValidOBBids U (μ.bids j))

/-- Expected online bidding cost `E[OBCost_μ(u)]`. -/
noncomputable def randOBCost (μ : RandOBStrat) (u : ℝ) : ℝ :=
  ∑ j : Fin μ.m, μ.weights j * obBidCost (μ.bids j) u

/-- Randomized `R`-competitiveness for online bidding on `U`. -/
def IsRandOBCompetitive {n : ℕ} (U : OBUniverse n) (μ : RandOBStrat) (R : ℝ) : Prop :=
  μ.Valid U ∧ ∀ i : Fin n, randOBCost μ (U.d i) ≤ R * U.d i

/-- Optimal randomized online bidding ratio `OB^{rand}(U)`. -/
noncomputable def obRandUniv {n : ℕ} (U : OBUniverse n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandOBStrat, IsRandOBCompetitive U μ R }

/-- Worst-case randomized online bidding ratio `OB_n^{rand}` over all `n`-element universes. -/
noncomputable def obRand (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = obRandUniv U }

/-- A valid unit flow on the `(n+1)`-vertex forward DAG `{0, 1, ..., n}`. -/
def IsDAGUnitFlow (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j) ∧
  (∀ i j, ¬ i < j → f i j = 0) ∧
  (∑ j : Fin (n + 1), f 0 j = 1) ∧
  (∀ k : Fin (n + 1), 0 < k.val → k.val < n →
    ∑ i : Fin (n + 1), f i k = ∑ j : Fin (n + 1), f k j)

/-- Expected cost at threshold `t : Fin n` induced by a DAG flow `f`. -/
noncomputable def dagFlowCost {n : ℕ} (U : OBUniverse n) (f : Fin (n + 1) → Fin (n + 1) → ℝ) (t : Fin n) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if h : i.val ≤ t.val ∧ i < j then
      f i j * U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩
    else 0

/-- Primal `O(n²)` DAG unit-flow LP value for `OB^{rand}(U)`. -/
noncomputable def obDAGLPVal {n : ℕ} (U : OBUniverse n) : ℝ :=
  sInf { R : ℝ | ∃ f : Fin (n + 1) → Fin (n + 1) → ℝ,
    IsDAGUnitFlow n f ∧ ∀ t : Fin n, dagFlowCost U f t ≤ R * U.d t }

/-- Dual adversary (Yao / DAG shortest-path) value for `OB^{rand}(U)`. -/
noncomputable def obDAGDualVal {n : ℕ} (U : OBUniverse n) : ℝ :=
  sSup { v : ℝ | ∃ p : Fin n → ℝ,
    (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
    ∀ bids : List ℝ, ValidOBBids U bids →
      v ≤ ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) }

/-! ### 4. Randomized Level-Bidding Game (Meng Def. 5.1) -/

/-- Meng Def. 5.1 validity of a pure level-bidding sequence `[(y₀, a₀), ..., (y_{M-1}, a_{M-1})]`:
`0 < y₀ ≤ d₀`, `a₀ < a₁ < ... < a_{M-1} = n - 1`, and `d_{a_{k-1}} ≤ y_k ≤ d_{a_{k-1}+1}`. -/
def lbStepsValid {n : ℕ} (U : OBUniverse n) : Option (Fin n) → List (ℝ × Fin n) → Prop
  | _, [] => False
  | none, [(y0, a0)] =>
      0 < y0 ∧ (∀ h0 : 0 < n, y0 ≤ U.d ⟨0, h0⟩) ∧ a0.val + 1 = n
  | none, (y0, a0) :: rest =>
      0 < y0 ∧ (∀ h0 : 0 < n, y0 ≤ U.d ⟨0, h0⟩) ∧ lbStepsValid U (some a0) rest
  | some prev, [(yk, ak)] =>
      prev < ak ∧ U.d prev ≤ yk ∧
      (∀ h1 : prev.val + 1 < n, yk ≤ U.d ⟨prev.val + 1, h1⟩) ∧
      ak.val + 1 = n
  | some prev, (yk, ak) :: rest =>
      prev < ak ∧ U.d prev ≤ yk ∧
      (∀ h1 : prev.val + 1 < n, yk ≤ U.d ⟨prev.val + 1, h1⟩) ∧
      lbStepsValid U (some ak) rest

/-- Recursive evaluation of level-bidding cost `LBCost(S, y)`. -/
noncomputable def lbCostAux {n : ℕ} (U : OBUniverse n) (acc y : ℝ) : List (ℝ × Fin n) → ℝ
  | [] => acc + y
  | [(yk, ak)] =>
      if y < yk then acc + y else (acc + yk) + max y (U.d ak)
  | (yk, ak) :: (yNext, aNext) :: rest =>
      if y < yk then acc + y
      else if y < yNext then (acc + yk) + max y (U.d ak)
      else lbCostAux U (acc + yk) y ((yNext, aNext) :: rest)

/-- Pure level-bidding cost `LBCost(S, y)` at stopping level `y > 0`. -/
noncomputable def lbCost {n : ℕ} (U : OBUniverse n) (steps : List (ℝ × Fin n)) (y : ℝ) : ℝ :=
  lbCostAux U 0 y steps

/-- A finite-support randomized level-bidding strategy. -/
structure RandLBStrat (n : ℕ) where
  m : ℕ
  weights : Fin m → ℝ
  strats : Fin m → List (ℝ × Fin n)

/-- Validity of a finite-support randomized level-bidding strategy on `U`. -/
def RandLBStrat.Valid {n : ℕ} (U : OBUniverse n) (μ : RandLBStrat n) : Prop :=
  (∀ j : Fin μ.m, 0 ≤ μ.weights j) ∧
  (∑ j : Fin μ.m, μ.weights j = 1) ∧
  (∀ j : Fin μ.m, lbStepsValid U none (μ.strats j))

/-- Expected level-bidding cost `E[LBCost_μ(y)]`. -/
noncomputable def randLBCost {n : ℕ} (U : OBUniverse n) (μ : RandLBStrat n) (y : ℝ) : ℝ :=
  ∑ j : Fin μ.m, μ.weights j * lbCost U (μ.strats j) y

/-- Randomized `R`-competitiveness in the level-bidding game on `U`. -/
def IsRandLBCompetitive {n : ℕ} (U : OBUniverse n) (μ : RandLBStrat n) (R : ℝ) : Prop :=
  μ.Valid U ∧ ∀ y : ℝ, 0 < y → randLBCost U μ y ≤ R * y

/-- Optimal randomized level-bidding ratio `W^{rand}(U)`. -/
noncomputable def wRandUniv {n : ℕ} (U : OBUniverse n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandLBStrat n, IsRandLBCompetitive U μ R }

/-- Worst-case randomized level-bidding ratio `W_n^{rand}` over all `n`-element universes. -/
noncomputable def wRand (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = wRandUniv U }

/-! ### 5. Catalan Tables, Spectral Matrices `B_p`, `C_p`, `M_p`, and Collatz–Wielandt Radius -/

/-- Catalan table predicate `p ∈ T_m` (Meng Def. 6.1): `p 0 = 0`, `p m = m`,
`0 ≤ p j < j` for `1 ≤ j < m`, and nondecreasing on `0..m`. -/
def IsCatalanTable (m : ℕ) (p : ℕ → ℕ) : Prop :=
  0 < m ∧ p 0 = 0 ∧ p m = m ∧
  (∀ j, 1 ≤ j → j < m → p j < j) ∧
  (∀ i j, i ≤ j → j ≤ m → p i ≤ p j)

/-- Upward fuel scan computing `q_p(i) = min { j ∈ {1, ..., m} | p j > i }`. -/
def catalanQScan (p : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => j
  | fuel + 1 => if i < p j then j else catalanQScan p i (j + 1) fuel

/-- Meng Def. 6.1 successor `q_p(i) = min { j ∈ {1, ..., m} | p j > i }`. -/
def catalanQ (p : ℕ → ℕ) (m i : ℕ) : ℕ :=
  catalanQScan p i 1 m

/-- Fuel-bounded tree depth `depth_p(idx)` along the parent pointer `p`. -/
def catalanDepthAux (p : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, idx => catalanDepthAux p fuel (p idx) + 1

/-- Tree depth `depth_p(idx)` from `idx` to root `0` under `p`. -/
def catalanDepth (p : ℕ → ℕ) (idx : ℕ) : ℕ :=
  catalanDepthAux p idx idx

/-- Lag-1 Catalan table `p(0) = 0`, `p(j) = j - 1` (`1 ≤ j < m`), `p(m) = m`. -/
def lag1Table (m : ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j < m then j - 1 else m

/-- Constant-lag-`K` Catalan table `p(0) = 0`, `p(j) = j - K` (`1 ≤ j < m`), `p(m) = m`. -/
def constLagTable (m K : ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j < m then j - K else m

/-- Indicator sum of hits `cur - 1 = k` along the ancestor path `cur → p(cur) → ... → 0`. -/
def ancestorHit (p : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, cur =>
    (if cur - 1 = k then (1 : ℝ) else 0) + ancestorHit p k fuel (p cur)

/-- Online-bidding spectral matrix `B_p` of size `m × m` (Meng §7, p. 25). -/
def bMatrix (m : ℕ) (p : ℕ → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k =>
    (if catalanQ p m i.val - 1 = k.val then (1 : ℝ) else 0) +
    ancestorHit p k.val i.val i.val

/-- MSSR spectral matrix `C_p` of size `(2m - 1) × (2m - 1)` (Meng Def. 6.4, p. 21). -/
def cMatrix (m : ℕ) (p : ℕ → ℕ) : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) ℝ :=
  Matrix.of fun r k =>
    if r.val < m then
      if k.val < m then
        if catalanQ p m r.val - 1 = k.val then (1 : ℝ) else 0
      else
        ancestorHit p (k.val - m) r.val r.val
    else
      if k.val < m then
        if r.val - m = k.val then (1 : ℝ) else 0
      else
        ancestorHit p (k.val - m) (p (r.val - m + 1)) (p (r.val - m + 1))

/-- Unsigned nonnegative 3-term elimination matrix `M_p^{(B)}(R)` (size `m × m`). -/
noncomputable def mMatrixB (m : ℕ) (p : ℕ → ℕ) (R : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k =>
    if i.val = 0 then
      if catalanQ p m 0 - 1 = k.val then 1 / R else 0
    else if p i.val = 0 then
      (if catalanQ p m i.val - 1 = k.val then 1 / R else 0) +
      (if i.val - 1 = k.val then 1 / R else 0)
    else
      (if catalanQ p m i.val - 1 = k.val then 1 / (R + 1) else 0) +
      (if p i.val = k.val then R / (R + 1) else 0) +
      (if i.val - 1 = k.val then 1 / (R + 1) else 0)

/-- Unsigned nonnegative 3-term elimination matrix `M_p^{(C)}(R)` (size `m × m`, `Λ = R - 1`). -/
noncomputable def mMatrixC (m : ℕ) (p : ℕ → ℕ) (R : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let lam := R - 1
  let gam := 1 / lam
  Matrix.of fun i k =>
    if i.val = 0 then
      if catalanQ p m 0 - 1 = k.val then 1 / lam else 0
    else if p i.val = 0 then
      (if catalanQ p m i.val - 1 = k.val then 1 / lam else 0) +
      (if i.val - 1 = k.val then 1 / (lam * lam) else 0)
    else
      (if catalanQ p m i.val - 1 = k.val then 1 / (R + gam) else 0) +
      (if p i.val = k.val then R / (R + gam) else 0) +
      (if i.val - 1 = k.val then gam / (R + gam) else 0)

/-- Collatz–Wielandt spectral radius `ρ(M) = inf { R > 0 | ∃ w > 0, M w ≤ R w }`. -/
noncomputable def spectralRadius {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sInf { R : ℝ | 0 < R ∧ ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (M.mulVec w) i ≤ R * w i }

/-! ### 6. Concrete Universes & Constants for Headline Specifications -/

/-- Explicit upper-bound constant `c₁ = 1 / 10000` in Main Theorem 1. -/
noncomputable def c1Rand : ℝ := (1 : ℝ) / 10000

/-- Explicit lower-bound constant `c₂ = 60` in Main Theorem 1. -/
noncomputable def c2Rand : ℝ := (60 : ℝ)

/-- Geometric 3-threshold universe `{1, 2, 4}`. -/
noncomputable def univGeom3 : OBUniverse 3 where
  d := fun i => match i.val with
    | 0 => 1
    | 1 => 2
    | _ => 4

/-- Non-geometric 3-threshold universe `{1, 12/5, 102/25}` achieving `OB^{rand} = 102/67 > 3/2`. -/
noncomputable def univNonGeom3 : OBUniverse 3 where
  d := fun i => match i.val with
    | 0 => 1
    | 1 => (12 : ℝ) / 5
    | _ => (102 : ℝ) / 25

/-- Meng §7 witness table `p₇ = (0, 0, 1, 1, 2, 3, 5, 7)` for `n = 7`. -/
def tableWitness7 (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 5
  | _ => 7

/-- Positive integer Collatz–Wielandt vector certifying `ρ(B_{p₇}) > 21 / 8`. -/
def cwVec7 : Fin 7 → ℝ := fun i =>
  match i.val with
  | 0 => 400
  | 1 => 1051
  | 2 => 1699
  | 3 => 2360
  | 4 => 3012
  | 5 => 4101
  | _ => 5662

/-- Classical 2-option ski rental MSSR instance `b = (0, 1)`, `r = (1, 0)`. -/
def classicalSkiInst : MSSRInstance 1 where
  b := fun i => if i.val = 0 then 0 else 1
  r := fun i => if i.val = 0 then 1 else 0

/-- Two-threshold universe `{1, 2}` uniquely attaining `OB₂^{rand} = 4/3`. -/
def univ12 : OBUniverse 2 where
  d := fun i => if i.val = 0 then 1 else 2

/-! ### 7. Five Top-Level Headline Specifications (Proved Verbatim in `MultislopeSki/Master.lean`) -/

/-- **Main Theorem 1:** Exact two-sided randomized convergence rate
`c₁ n^{-2/3} ≤ e - v_{n+1}^{rand} ≤ e - OB_n^{rand} ≤ c₂ n^{-2/3}` for all `n ≥ 1`,
with explicit finite-support upper bounds and Yao-minimax lower bounds for both
online bidding and multislope ski rental (`c₁ = 1/10000`, `c₂ = 60`). -/
def MainTheorem1Spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ I : MSSRInstance n, I.Valid →
      ∃ μ : RandSchedule n,
        IsRandCompetitive I μ (Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3))) ∧
    vRand n ≤ Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ∧
    obRand n ≤ vRand n ∧
    (∃ U : OBUniverse n, U.Valid ∧
      ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
        ∀ bids : List ℝ, ValidOBBids U bids →
          Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
            ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i)) ∧
    (∃ I : MSSRInstance n, I.Valid ∧
      ∃ (p : Fin n → ℝ) (T : Fin n → ℝ),
        (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧ (∀ i, 0 < T i) ∧
        ∀ s : Schedule n, s.Valid →
          Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
            ∑ i : Fin n, p i * (algCost I s (T i) / optCost I (T i))) ∧
    Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ obRand n

/-- **Main Theorem 2:** Randomized level-bidding characterization `v_{n+1}^{rand} = W_n^{rand}`
(with classical `v₂^{rand} = W₁^{rand} = e / (e - 1)` and general directed (quasi-metric) power-down transfer
`pdRand n = vRand n`) plus exact `O(n²)` DAG unit-flow LP equivalence, strong duality, and
exact small-`n` randomized online bidding values (`OB₁^{rand} = 1`, `OB₂^{rand} = 4/3`,
`OB^{rand}({1,2,4}) = 3/2`, and `OB₃^{rand} ≥ OB^{rand}({1, 12/5, 102/25}) = 102/67 > 3/2`). -/
def MainTheorem2Spec : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    vRand n = wRand n ∧
    pdRand n = vRand n ∧
    (∀ I : MSSRInstance n, I.Valid → cRandInst I ≤ wRand n) ∧
    (∀ U : OBUniverse n, U.Valid → ∀ ε : ℝ, 0 < ε →
      ∃ I : MSSRInstance n, I.Valid ∧ wRandUniv U - ε ≤ cRandInst I)) ∧
  (vRand 1 = Real.exp 1 / (Real.exp 1 - 1) ∧ wRand 1 = Real.exp 1 / (Real.exp 1 - 1)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ U : OBUniverse n, U.Valid →
    obRandUniv U = obDAGLPVal U ∧ obDAGLPVal U = obDAGDualVal U) ∧
  obRand 1 = 1 ∧
  (∀ U : OBUniverse 2, U.Valid →
    obRandUniv U = (U.d 1 / U.d 0) ^ 2 / ((U.d 1 / U.d 0) ^ 2 - (U.d 1 / U.d 0) + 1)) ∧
  obRand 2 = (4 : ℝ) / 3 ∧
  (univGeom3.Valid ∧ obRandUniv univGeom3 = (3 : ℝ) / 2) ∧
  (univNonGeom3.Valid ∧ obRandUniv univNonGeom3 = (102 : ℝ) / 67 ∧
    (3 : ℝ) / 2 < (102 : ℝ) / 67 ∧ (102 : ℝ) / 67 ≤ obRand 3)

/-- **Main Theorem 3:** Complete proof of Meng §7's unproved deterministic online bidding
spectral formula `OB_n = max_{p ∈ T_n} ρ(B_p)`, strict monotonicity `OB_n < OB_{n+1}`,
exact lag-1 spectral formula `1 + 2 cos(2π / (m + 3))`, exact dichotomy (`n ≤ 6` equality vs
`n ≥ 7` strict failure), and `OB₁₃ > 3`. -/
def MainTheorem3Spec : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    (∃ p : ℕ → ℕ, IsCatalanTable n p ∧ obDet n = spectralRadius (bMatrix n p) ∧
      ∀ q : ℕ → ℕ, IsCatalanTable n q → spectralRadius (bMatrix n q) ≤ obDet n) ∧
    obDet n < obDet (n + 1)) ∧
  (∀ m : ℕ, 1 ≤ m →
    IsCatalanTable m (lag1Table m) ∧
    spectralRadius (bMatrix m (lag1Table m)) =
      1 + 2 * Real.cos (2 * Real.pi / ((m : ℝ) + 3))) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ 6 →
    obDet n = 1 + 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 3))) ∧
  (∀ n : ℕ, 7 ≤ n →
    1 + 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 3)) < obDet n) ∧
  (3 : ℝ) < obDet 13

/-- **Main Theorem 4:** Universal tree-depth spectral upper bounds for `B_p` and `C_p`,
exact unsigned nonnegative 3-term elimination matrices `M_p^{(B)}` and `M_p^{(C)}` with
monotone positive Perron vectors and `ρ ≥ 1` reductions for all `m ≥ 2`, and sharp uniform
`Ω(m^{-2/3})` spectral gap for all constant-lag-`K` tables. -/
def MainTheorem4Spec : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∀ p : ℕ → ℕ, IsCatalanTable m p →
    let L := catalanDepth p (m - 1)
    spectralRadius (bMatrix m p) ≤ 4 * (Real.cos (Real.pi / ((L : ℝ) + 3))) ^ 2 ∧
    1 + spectralRadius (cMatrix m p) ≤ 4 * (Real.cos (Real.pi / ((L : ℝ) + 4))) ^ 2) ∧
  (∀ m : ℕ, 2 ≤ m → ∀ p : ℕ → ℕ, IsCatalanTable m p →
    (∀ R : ℝ, 1 < R →
      (∀ i j, 0 ≤ mMatrixB m p R i j) ∧ (∀ i j, 0 ≤ mMatrixC m p R i j)) ∧
    (∃ x : Fin m → ℝ, (∀ i, 0 < x i) ∧ Monotone x ∧
      (bMatrix m p).mulVec x = (spectralRadius (bMatrix m p)) • x ∧
      ∀ i, x i ≤ ((mMatrixB m p (spectralRadius (bMatrix m p))).mulVec x) i) ∧
    1 ≤ spectralRadius (mMatrixB m p (spectralRadius (bMatrix m p))) ∧
    (∃ (w : Fin (2 * m - 1) → ℝ) (x : Fin m → ℝ),
      (∀ r, 0 < w r) ∧
      (cMatrix m p).mulVec w = (spectralRadius (cMatrix m p)) • w ∧
      (∀ (i : Fin m) (h : i.val < 2 * m - 1), x i = w ⟨i.val, h⟩) ∧
      (∀ i, 0 < x i) ∧ Monotone x ∧
      ∀ i, x i ≤ ((mMatrixC m p (1 + spectralRadius (cMatrix m p))).mulVec x) i) ∧
    1 ≤ spectralRadius (mMatrixC m p (1 + spectralRadius (cMatrix m p)))) ∧
  (∀ m K : ℕ, 1 ≤ m → 1 ≤ K →
    IsCatalanTable m (constLagTable m K) ∧
    (1 : ℝ) / 2 * (m : ℝ) ^ (-(2 : ℝ) / 3) ≤
      4 - spectralRadius (bMatrix m (constLagTable m K)))

/-- **Non-Vacuity Witnesses (`NV1`–`NV5`):** Concrete kernel witnesses ruling out `sInf`/`sSup`
collapse and vacuous universal quantification across every model component. -/
def NonVacuitySpec : Prop :=
  (classicalSkiInst.Valid ∧ optCost classicalSkiInst 2 = 1 ∧
    1 < vRand 1 ∧ vRand 1 < 2) ∧
  (univ12.Valid ∧ obRandUniv univ12 = (4 : ℝ) / 3 ∧ 1 < obRandUniv univ12) ∧
  (univNonGeom3.Valid ∧ obRandUniv univNonGeom3 = (102 : ℝ) / 67) ∧
  (IsCatalanTable 7 tableWitness7 ∧
    (∀ i : Fin 7, 0 < cwVec7 i) ∧
    (∀ i : Fin 7, (21 : ℝ) * cwVec7 i < 8 * ((bMatrix 7 tableWitness7).mulVec cwVec7) i) ∧
    (21 : ℝ) / 8 < spectralRadius (bMatrix 7 tableWitness7)) ∧
  (IsCatalanTable 3 (constLagTable 3 3) ∧
    catalanDepth (constLagTable 3 3) 2 = 1 ∧
    spectralRadius (bMatrix 3 (constLagTable 3 3)) ≤ 2)

end MultislopeSki

end
