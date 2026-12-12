module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators

/-!
# Palomar Challenge: Randomized Multislope Ski Rental & Finite-Universe Online Bidding

Self-contained, Mathlib-only specification of the 9 selected core randomized theorems developed in
*Multislope Ski Rental and Finite-Universe Online Bidding: Randomized Convergence Rate,
Level-Bidding Characterization, and Spectral Structure* (Yoon-Jong Lee, 2026; archival release
`doi:10.5281/zenodo.25092177`), addressing the randomized Section 7 open problems of Tylor Meng
(*Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast*, `arXiv:2612.13287v1`):

1. **Exact Two-Sided Randomized `Θ(n^{-2/3})` Convergence Rate (`∀ n ≥ 1`):**
   With explicit rational constants `c₁ = 1/10000` (`c1Rand`) and `c₂ = 60` (`c2Rand`),
   `mainThm1_upper_pointwise`, `vRand_le_upper`, `obRand_le_vRand`, `mainThm1_lower_ob_yao`,
   `mainThm1_lower_mssr_yao`, and `obRand_ge_lower` establish
   `c₁ n^{-2/3} ≤ e - v_{n+1}^{rand} ≤ e - OB_n^{rand} ≤ c₂ n^{-2/3}` for every `n ≥ 1`,
   pairing constructive finite-support upper bounds with Yao-minimax lower bounds holding
   against every valid deterministic strategy (here `MSSRInstance n` has `k = n + 1` options,
   so `vRand n` denotes `v_{n+1}^{rand}` while `obRand n` denotes `OB_n^{rand}`).
2. **Randomized Level-Bidding Characterization, Power-Down Transfer & `O(n²)` DAG LP Duality:**
   `vRand_eq_wRand` (`v_{n+1}^{rand} = W_n^{rand}`), `pdRand_eq_vRand` (`pd_{n+1}^{rand} = v_{n+1}^{rand}`
   for directed quasi-metric power-down systems), and `obRandUniv_eq_dagLP_and_dual`
   (`OB^{rand}(U) = obDAGLPVal U = obDAGDualVal U` for every valid `n`-threshold universe `U`).

Scope & priority note: This `Challenge.lean` isolates 9 universal (`∀ n ≥ 1`) randomized theorems
developed in the accompanying work (under 300 lines for direct human audit); comprehensive priority
relative to the wider literature outside the checked anchors (in particular for `pdRand_eq_vRand`
and `obRandUniv_eq_dagLP_and_dual`) has not been established by an exhaustive literature search and
is unknown. The full repository (`MultislopeSki/Statement.lean` + `Master.lean`) additionally proves
classical 2-option recovery `vRand 1 = wRand 1 = e / (e - 1)`, exact small-`n` online bidding
benchmarks (`OB₁^{rand} = 1`, `OB₂^{rand} = 4/3`, `OB^{rand}({1, 2, 4}) = 3/2`,
`OB₃^{rand} ≥ 102/67`), deterministic `OB_n` spectral characterizations (`n ≤ 6` vs `n ≥ 7`,
`OB₁₃ > 3`), universal Catalan tree-depth / 3-term elimination structure toward Conjecture 7.1, and
non-vacuity witnesses `NV1–NV5`.
-/

@[expose] public section

namespace MultislopeSki
open Finset

/-! ### 1. Non-Additive Multislope Ski Rental (`MSSRInstance n`, `k = n + 1` Options) -/

/-- A non-additive multislope ski rental instance with `k = n + 1` options `(b_i, r_i)`. -/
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
structure Schedule (n : ℕ) where steps : List (ℝ × Fin (n + 1))

/-- Validity of a deterministic schedule: nonnegative nondecreasing purchase times (allowing `t = 0`, simultaneous, and out-of-order buys). -/
def Schedule.Valid {n : ℕ} (s : Schedule n) : Prop :=
  (∀ e ∈ s.steps, 0 ≤ e.1) ∧ s.steps.Pairwise (fun a b => a.1 ≤ b.1)

/-- Piecewise-constant finite-sum evaluation of `ALG(T)` starting from `(curTime, bestOpt)`. -/
noncomputable def algCostAux {n : ℕ} (I : MSSRInstance n) (T curTime : ℝ) (bestOpt : Fin (n + 1)) :
    List (ℝ × Fin (n + 1)) → ℝ
  | [] => I.r bestOpt * max 0 (T - curTime)
  | (t, o) :: rest =>
    if t ≤ T then I.r bestOpt * max 0 (t - curTime) + I.b o + algCostAux I T (max curTime t) (max bestOpt o) rest
    else I.r bestOpt * max 0 (T - curTime)

/-- Total online cost `ALG_s(T) = ∑_{t_j ≤ T} b_{o_j} + ∫_0^T r_{β(t)} dt` as a finite sum. -/
noncomputable def algCost {n : ℕ} (I : MSSRInstance n) (s : Schedule n) (T : ℝ) : ℝ := algCostAux I T 0 0 s.steps

/-- A finite-support randomized MSSR algorithm over `Fin m`. -/
structure RandSchedule (n : ℕ) where (m : ℕ) (weights : Fin m → ℝ) (scheds : Fin m → Schedule n)

/-- Validity of a finite-support randomized MSSR schedule. -/
def RandSchedule.Valid {n : ℕ} (μ : RandSchedule n) : Prop :=
  (∀ j : Fin μ.m, 0 ≤ μ.weights j) ∧ (∑ j : Fin μ.m, μ.weights j = 1) ∧ (∀ j : Fin μ.m, (μ.scheds j).Valid)

/-- Expected cost `E[ALG_μ(T)]` of a finite-support randomized schedule. -/
noncomputable def randAlgCost {n : ℕ} (I : MSSRInstance n) (μ : RandSchedule n) (T : ℝ) : ℝ :=
  ∑ j : Fin μ.m, μ.weights j * algCost I (μ.scheds j) T

/-- `μ` is a valid `R`-competitive randomized algorithm on MSSR instance `I`. -/
def IsRandCompetitive {n : ℕ} (I : MSSRInstance n) (μ : RandSchedule n) (R : ℝ) : Prop :=
  μ.Valid ∧ ∀ T : ℝ, 0 < T → randAlgCost I μ T ≤ R * optCost I T

/-- Optimal randomized competitive ratio `c_rand*(I)` of an MSSR instance `I`. -/
noncomputable def cRandInst {n : ℕ} (I : MSSRInstance n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandSchedule n, IsRandCompetitive I μ R }

/-- Worst-case randomized competitive ratio `v_{n+1}^{rand}` over all valid `(n+1)`-option instances. -/
noncomputable def vRand (n : ℕ) : ℝ := sSup { r : ℝ | ∃ I : MSSRInstance n, I.Valid ∧ r = cRandInst I }

/-- Explicit upper-bound constant `c₁ = 1 / 10000`. -/
noncomputable def c1Rand : ℝ := (1 : ℝ) / 10000

/-- Explicit lower-bound constant `c₂ = 60`. -/
noncomputable def c2Rand : ℝ := (60 : ℝ)

/-! ### 2. Directed (Quasi-Metric) Power-Down Systems -/

/-- An `(n+1)`-state general power-down instance with transition costs `trans i j`. -/
structure PowerDownInstance (n : ℕ) where (r : Fin (n + 1) → ℝ) (trans : Fin (n + 1) → Fin (n + 1) → ℝ)

/-- Round-trip buy cost `B_i = trans 0 i + trans i 0` of power-down state `i`. -/
def PowerDownInstance.roundTrip {n : ℕ} (P : PowerDownInstance n) (i : Fin (n + 1)) : ℝ := P.trans 0 i + P.trans i 0

/-- Validity of a general directed (quasi-metric) power-down instance (triangle inequality, `r₀ = 1`, strictly decreasing `r`, strictly increasing `roundTrip`). -/
def PowerDownInstance.Valid {n : ℕ} (P : PowerDownInstance n) : Prop :=
  P.r 0 = 1 ∧ StrictAnti P.r ∧ (∀ i, 0 ≤ P.r i) ∧ (∀ i j, 0 ≤ P.trans i j) ∧ (∀ i, P.trans i i = 0) ∧
  (∀ i j k, P.trans i k ≤ P.trans i j + P.trans j k) ∧ StrictMono P.roundTrip

/-- Offline optimal power-down cost for idle length `T`. -/
noncomputable def pdOptCost {n : ℕ} (P : PowerDownInstance n) (T : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) => P.roundTrip i + P.r i * T)

/-- Piecewise-constant power-down execution cost including final wake-up `trans curState 0`. -/
noncomputable def pdAlgCostAux {n : ℕ} (P : PowerDownInstance n) (T curTime : ℝ) (curState : Fin (n + 1)) :
    List (ℝ × Fin (n + 1)) → ℝ
  | [] => P.r curState * max 0 (T - curTime) + P.trans curState 0
  | (t, o) :: rest =>
    if t ≤ T then P.r curState * max 0 (t - curTime) + P.trans curState o + pdAlgCostAux P T (max curTime t) o rest
    else P.r curState * max 0 (T - curTime) + P.trans curState 0

/-- Online power-down cost of deterministic schedule `s` at idle length `T`. -/
noncomputable def pdAlgCost {n : ℕ} (P : PowerDownInstance n) (s : Schedule n) (T : ℝ) : ℝ := pdAlgCostAux P T 0 0 s.steps

/-- Expected power-down cost of a finite-support randomized schedule `μ`. -/
noncomputable def randPDAlgCost {n : ℕ} (P : PowerDownInstance n) (μ : RandSchedule n) (T : ℝ) : ℝ :=
  ∑ j : Fin μ.m, μ.weights j * pdAlgCost P (μ.scheds j) T

/-- `μ` is `R`-competitive on power-down instance `P`. -/
def IsRandPDCompetitive {n : ℕ} (P : PowerDownInstance n) (μ : RandSchedule n) (R : ℝ) : Prop :=
  μ.Valid ∧ ∀ T : ℝ, 0 < T → randPDAlgCost P μ T ≤ R * pdOptCost P T

/-- Optimal randomized competitive ratio of power-down instance `P`. -/
noncomputable def cRandPDInst {n : ℕ} (P : PowerDownInstance n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandSchedule n, IsRandPDCompetitive P μ R }

/-- Worst-case randomized competitive ratio `pd_{n+1}^{rand}` of `(n+1)`-state general power-down. -/
noncomputable def pdRand (n : ℕ) : ℝ := sSup { r : ℝ | ∃ P : PowerDownInstance n, P.Valid ∧ r = cRandPDInst P }

/-! ### 3. Finite-Universe Online Bidding & `O(n²)` Forward-DAG Unit-Flow LP -/

/-- A finite universe of `n` positive thresholds (`0 < d 0 < ... < d (n - 1)`). -/
structure OBUniverse (n : ℕ) where d : Fin n → ℝ

/-- Validity of a finite bidding universe: strictly positive and strictly increasing thresholds. -/
def OBUniverse.Valid {n : ℕ} (U : OBUniverse n) : Prop := (∀ i : Fin n, 0 < U.d i) ∧ StrictMono U.d

/-- Cost of a deterministic bid sequence `bids` on hidden threshold `u`: sum of bids through the first bid `x ≥ u`. -/
noncomputable def obBidCost : List ℝ → ℝ → ℝ
  | [], _ => 0
  | x :: xs, u => if u ≤ x then x else x + obBidCost xs u

/-- Validity of a deterministic bid sequence on `U`: nonnegative bids eventually covering every `d i`. -/
def ValidOBBids {n : ℕ} (U : OBUniverse n) (bids : List ℝ) : Prop :=
  (∀ x ∈ bids, 0 ≤ x) ∧ ∀ i : Fin n, ∃ x ∈ bids, U.d i ≤ x

/-- A finite-support randomized online bidding strategy. -/
structure RandOBStrat where (m : ℕ) (weights : Fin m → ℝ) (bids : Fin m → List ℝ)

/-- Validity of a finite-support randomized online bidding strategy on `U`. -/
def RandOBStrat.Valid {n : ℕ} (U : OBUniverse n) (μ : RandOBStrat) : Prop :=
  (∀ j : Fin μ.m, 0 ≤ μ.weights j) ∧ (∑ j : Fin μ.m, μ.weights j = 1) ∧ (∀ j : Fin μ.m, ValidOBBids U (μ.bids j))

/-- Expected online bidding cost `E[OBCost_μ(u)]`. -/
noncomputable def randOBCost (μ : RandOBStrat) (u : ℝ) : ℝ := ∑ j : Fin μ.m, μ.weights j * obBidCost (μ.bids j) u

/-- Randomized `R`-competitiveness for online bidding on `U`. -/
def IsRandOBCompetitive {n : ℕ} (U : OBUniverse n) (μ : RandOBStrat) (R : ℝ) : Prop :=
  μ.Valid U ∧ ∀ i : Fin n, randOBCost μ (U.d i) ≤ R * U.d i

/-- Optimal randomized online bidding ratio `OB^{rand}(U)`. -/
noncomputable def obRandUniv {n : ℕ} (U : OBUniverse n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandOBStrat, IsRandOBCompetitive U μ R }

/-- Worst-case randomized online bidding ratio `OB_n^{rand}` over all valid `n`-element universes. -/
noncomputable def obRand (n : ℕ) : ℝ := sSup { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = obRandUniv U }

/-- A valid unit flow on the `(n+1)`-vertex forward DAG `{0, 1, ..., n}`. -/
def IsDAGUnitFlow (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j) ∧ (∀ i j, ¬ i < j → f i j = 0) ∧ (∑ j : Fin (n + 1), f 0 j = 1) ∧
  (∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∑ i : Fin (n + 1), f i k = ∑ j : Fin (n + 1), f k j)

/-- Expected cost at threshold `t : Fin n` induced by a forward-DAG unit flow `f`. -/
noncomputable def dagFlowCost {n : ℕ} (U : OBUniverse n) (f : Fin (n + 1) → Fin (n + 1) → ℝ) (t : Fin n) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if h : i.val ≤ t.val ∧ i < j then
      f i j * U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩
    else 0

/-- Primal `O(n²)` forward-DAG unit-flow LP value for `OB^{rand}(U)`. -/
noncomputable def obDAGLPVal {n : ℕ} (U : OBUniverse n) : ℝ :=
  sInf { R : ℝ | ∃ f : Fin (n + 1) → Fin (n + 1) → ℝ, IsDAGUnitFlow n f ∧ ∀ t : Fin n, dagFlowCost U f t ≤ R * U.d t }

/-- Dual adversary (Yao / DAG shortest-path) value for `OB^{rand}(U)`. -/
noncomputable def obDAGDualVal {n : ℕ} (U : OBUniverse n) : ℝ :=
  sSup { v : ℝ | ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
    ∀ bids : List ℝ, ValidOBBids U bids → v ≤ ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) }

/-! ### 4. Randomized Level-Bidding Game (Meng Def. 5.1) -/

/-- Meng Def. 5.1 validity of a pure level-bidding sequence `[(y₀, a₀), ..., (y_{M-1}, a_{M-1})]`. -/
def lbStepsValid {n : ℕ} (U : OBUniverse n) : Option (Fin n) → List (ℝ × Fin n) → Prop
  | _, [] => False
  | none, [(y0, a0)] => 0 < y0 ∧ (∀ h0 : 0 < n, y0 ≤ U.d ⟨0, h0⟩) ∧ a0.val + 1 = n
  | none, (y0, a0) :: rest => 0 < y0 ∧ (∀ h0 : 0 < n, y0 ≤ U.d ⟨0, h0⟩) ∧ lbStepsValid U (some a0) rest
  | some prev, [(yk, ak)] => prev < ak ∧ U.d prev ≤ yk ∧ (∀ h1 : prev.val + 1 < n, yk ≤ U.d ⟨prev.val + 1, h1⟩) ∧ ak.val + 1 = n
  | some prev, (yk, ak) :: rest => prev < ak ∧ U.d prev ≤ yk ∧ (∀ h1 : prev.val + 1 < n, yk ≤ U.d ⟨prev.val + 1, h1⟩) ∧ lbStepsValid U (some ak) rest

/-- Recursive evaluation of level-bidding cost `LBCost(S, y)`. -/
noncomputable def lbCostAux {n : ℕ} (U : OBUniverse n) (acc y : ℝ) : List (ℝ × Fin n) → ℝ
  | [] => acc + y
  | [(yk, ak)] => if y < yk then acc + y else (acc + yk) + max y (U.d ak)
  | (yk, ak) :: (yNext, aNext) :: rest =>
    if y < yk then acc + y else if y < yNext then (acc + yk) + max y (U.d ak)
    else lbCostAux U (acc + yk) y ((yNext, aNext) :: rest)

/-- Pure level-bidding cost `LBCost(S, y)` at stopping level `y > 0`. -/
noncomputable def lbCost {n : ℕ} (U : OBUniverse n) (steps : List (ℝ × Fin n)) (y : ℝ) : ℝ := lbCostAux U 0 y steps

/-- A finite-support randomized level-bidding strategy. -/
structure RandLBStrat (n : ℕ) where (m : ℕ) (weights : Fin m → ℝ) (strats : Fin m → List (ℝ × Fin n))

/-- Validity of a finite-support randomized level-bidding strategy on `U`. -/
def RandLBStrat.Valid {n : ℕ} (U : OBUniverse n) (μ : RandLBStrat n) : Prop :=
  (∀ j : Fin μ.m, 0 ≤ μ.weights j) ∧ (∑ j : Fin μ.m, μ.weights j = 1) ∧ (∀ j : Fin μ.m, lbStepsValid U none (μ.strats j))

/-- Expected level-bidding cost `E[LBCost_μ(y)]`. -/
noncomputable def randLBCost {n : ℕ} (U : OBUniverse n) (μ : RandLBStrat n) (y : ℝ) : ℝ :=
  ∑ j : Fin μ.m, μ.weights j * lbCost U (μ.strats j) y

/-- Randomized `R`-competitiveness in the level-bidding game on `U`. -/
def IsRandLBCompetitive {n : ℕ} (U : OBUniverse n) (μ : RandLBStrat n) (R : ℝ) : Prop :=
  μ.Valid U ∧ ∀ y : ℝ, 0 < y → randLBCost U μ y ≤ R * y

/-- Optimal randomized level-bidding ratio `W^{rand}(U)`. -/
noncomputable def wRandUniv {n : ℕ} (U : OBUniverse n) : ℝ :=
  sInf { R : ℝ | ∃ μ : RandLBStrat n, IsRandLBCompetitive U μ R }

/-- Worst-case randomized level-bidding ratio `W_n^{rand}` over all valid `n`-element universes. -/
noncomputable def wRand (n : ℕ) : ℝ := sSup { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = wRandUniv U }

/-! ### 5. Compared Original Headline Theorems (9 Declarations) -/

/-- Constructive finite-support randomized upper bound: for every `n ≥ 1` and valid `(n+1)`-option MSSR instance `I`, there exists a valid finite-support randomized schedule achieving competitive ratio `e - (1/10000) n^{-2/3}`. -/
theorem mainThm1_upper_pointwise {n : ℕ} (hn : 1 ≤ n) {I : MSSRInstance n} (hI : I.Valid) :
    ∃ μ : RandSchedule n, IsRandCompetitive I μ (Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by sorry

/-- Universal worst-case randomized MSSR upper bound: `v_{n+1}^{rand} ≤ e - (1/10000) n^{-2/3}` for all `n ≥ 1`. -/
theorem vRand_le_upper {n : ℕ} (hn : 1 ≤ n) :
    vRand n ≤ Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by sorry

/-- Randomized online bidding is bounded above by randomized MSSR: `OB_n^{rand} ≤ v_{n+1}^{rand}` for all `n ≥ 1`. -/
theorem obRand_le_vRand {n : ℕ} (hn : 1 ≤ n) : obRand n ≤ vRand n := by sorry

/-- Yao-minimax lower bound for finite-universe online bidding: for every `n ≥ 1`, there exist a valid `n`-threshold universe `U` and a probability distribution `p` on `Fin n` forcing expected competitive ratio `≥ e - 60 n^{-2/3}` against every valid deterministic bid list. -/
theorem mainThm1_lower_ob_yao {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : OBUniverse n, U.Valid ∧
      ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
        ∀ bids : List ℝ, ValidOBBids U bids →
          Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
            ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) := by sorry

/-- Yao-minimax lower bound for non-additive MSSR: for every `n ≥ 1`, there exist a valid `(n+1)`-option instance `I`, a probability distribution `p`, and positive deadlines `T` forcing expected competitive ratio `≥ e - 60 n^{-2/3}` against every valid deterministic schedule. -/
theorem mainThm1_lower_mssr_yao {n : ℕ} (hn : 1 ≤ n) :
    ∃ I : MSSRInstance n, I.Valid ∧
      ∃ (p : Fin n → ℝ) (T : Fin n → ℝ),
        (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧ (∀ i, 0 < T i) ∧
        ∀ s : Schedule n, s.Valid →
          Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
            ∑ i : Fin n, p i * (algCost I s (T i) / optCost I (T i)) := by sorry

/-- Universal worst-case randomized online bidding lower bound: `e - 60 n^{-2/3} ≤ OB_n^{rand}` for all `n ≥ 1`. -/
theorem obRand_ge_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ obRand n := by sorry

/-- Exact randomized level-bidding characterization resolving Meng §7: `v_{n+1}^{rand} = W_n^{rand}` for every `n ≥ 1`. -/
theorem vRand_eq_wRand {n : ℕ} (hn : 1 ≤ n) : vRand n = wRand n := by sorry

/-- Exact randomized transfer to general directed (quasi-metric) power-down systems: `pd_{n+1}^{rand} = v_{n+1}^{rand}` for every `n ≥ 1`. -/
theorem pdRand_eq_vRand {n : ℕ} (hn : 1 ≤ n) : pdRand n = vRand n := by sorry

/-- Exact `O(n²)` forward-DAG unit-flow LP equivalence and zero-gap strong duality: `OB^{rand}(U) = obDAGLPVal U = obDAGDualVal U` for every `n ≥ 1` and valid `n`-threshold universe `U`. -/
theorem obRandUniv_eq_dagLP_and_dual {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    obRandUniv U = obDAGLPVal U ∧ obDAGLPVal U = obDAGDualVal U := by sorry

end MultislopeSki

end
