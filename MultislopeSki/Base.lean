module

public import MultislopeSki.Statement
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 1: Core Infrastructure (`MultislopeSki/Base.lean`)

Provides foundational lemmas for:
1. `optCost`, `algCost`, `cRandInst`, and `vRand` (monotonicity, positivity, offline optimality
   `optCost I T ≤ algCost I s T`, `BddBelow`/`Nonempty` witnesses).
2. Scale-separated instances `scaleSepInst U lam` (Meng Def. 3.1) and the 3-line Yao-strength
   randomized embedding `OB^{rand}(U) ≤ v_{n+1}^{rand}` holding pointwise for EVERY valid
   deterministic schedule `s : Schedule n` (including `t = 0`, duplicate, and out-of-order buys).
3. Essential option lower hull (`EssentialHull I`, Meng §2.2 Lem. 2.3 / Fact 2.5 / Lem. 2.6)
   and the universal target-schedule cost bound `algCost_targetSchedule_le` shared by both
   Strategy 1 and Strategy 2 in `RandS2.lean` and `RandUpper.lean`.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Basic Properties of `MSSRInstance`, `optCost`, and `algCost` -/

lemma MSSRInstance.Valid.b_nonneg {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (i : Fin (n + 1)) :
    0 ≤ I.b i := by
  have h0 : (0 : Fin (n + 1)) ≤ i := Fin.zero_le i
  rcases h0.eq_or_lt with rfl | hlt
  · linarith [hI.1]
  · linarith [hI.1, hI.2.2.1 hlt]

lemma MSSRInstance.Valid.b_pos_of_ne_zero {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {i : Fin (n + 1)} (hi : i ≠ 0) : 0 < I.b i := by
  have hlt : (0 : Fin (n + 1)) < i := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  linarith [hI.1, hI.2.2.1 hlt]

lemma MSSRInstance.Valid.r_antitone {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {i j : Fin (n + 1)} (hij : i ≤ j) : I.r j ≤ I.r i :=
  hI.2.2.2.1.antitone hij

lemma MSSRInstance.Valid.b_monotone {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {i j : Fin (n + 1)} (hij : i ≤ j) : I.b i ≤ I.b j :=
  hI.2.2.1.monotone hij

lemma optCost_le {n : ℕ} (I : MSSRInstance n) (T : ℝ) (i : Fin (n + 1)) :
    optCost I T ≤ I.b i + I.r i * T :=
  Finset.inf'_le (f := fun j : Fin (n + 1) => I.b j + I.r j * T) (Finset.mem_univ i)

lemma exists_optCost_eq {n : ℕ} (I : MSSRInstance n) (T : ℝ) :
    ∃ i : Fin (n + 1), optCost I T = I.b i + I.r i * T := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) => I.b j + I.r j * T)
  exact ⟨i, hi⟩

lemma le_optCost {n : ℕ} (I : MSSRInstance n) (T c : ℝ)
    (h : ∀ i : Fin (n + 1), c ≤ I.b i + I.r i * T) : c ≤ optCost I T :=
  (Finset.le_inf'_iff Finset.univ_nonempty (f := fun j : Fin (n + 1) => I.b j + I.r j * T)).2
    (fun i _ => h i)

lemma optCost_le_self {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (T : ℝ) :
    optCost I T ≤ T := by
  have h := optCost_le I T 0
  rw [hI.1, hI.2.1] at h
  linarith

lemma optCost_pos {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) {T : ℝ} (hT : 0 < T) :
    0 < optCost I T := by
  obtain ⟨i, hi⟩ := exists_optCost_eq I T
  rw [hi]
  by_cases h0 : i = 0
  · subst h0
    rw [hI.1, hI.2.1]
    linarith
  · have hb : 0 < I.b i := hI.b_pos_of_ne_zero h0
    have hr : 0 ≤ I.r i * T := mul_nonneg (hI.2.2.2.2 i) hT.le
    linarith

lemma optCost_nonneg {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ optCost I T := by
  apply le_optCost
  intro i
  linarith [hI.b_nonneg i, mul_nonneg (hI.2.2.2.2 i) hT]

lemma optCost_zero {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) :
    optCost I 0 = 0 := by
  apply le_antisymm
  · exact optCost_le_self hI 0
  · exact optCost_nonneg hI le_rfl

lemma optCost_mono {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    optCost I T₁ ≤ optCost I T₂ := by
  apply le_optCost
  intro i
  calc optCost I T₁ ≤ I.b i + I.r i * T₁ := optCost_le I T₁ i
    _ ≤ I.b i + I.r i * T₂ := by
        have := mul_le_mul_of_nonneg_left hT (hI.2.2.2.2 i)
        linarith

lemma algCostAux_nonneg {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (T curTime : ℝ) (bestOpt : Fin (n + 1)) (steps : List (ℝ × Fin (n + 1))) :
    0 ≤ algCostAux I T curTime bestOpt steps := by
  induction steps generalizing curTime bestOpt with
  | nil =>
    simp only [algCostAux]
    exact mul_nonneg (hI.2.2.2.2 bestOpt) (le_max_left 0 _)
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    simp only [algCostAux]
    split_ifs
    · have h1 : 0 ≤ I.r bestOpt * max 0 (t - curTime) :=
        mul_nonneg (hI.2.2.2.2 bestOpt) (le_max_left 0 _)
      have h2 : 0 ≤ I.b o := hI.b_nonneg o
      have h3 : 0 ≤ algCostAux I T (max curTime t) (max bestOpt o) tl := ih _ _
      linarith
    · exact mul_nonneg (hI.2.2.2.2 bestOpt) (le_max_left 0 _)

lemma algCost_nonneg {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (s : Schedule n) (T : ℝ) :
    0 ≤ algCost I s T :=
  algCostAux_nonneg hI T 0 0 s.steps

/-- Offline optimality invariant: for any valid schedule suffix, `OPT(T)` never exceeds
the prepaid buy+rent potential plus the remaining online cost. -/
lemma optCost_le_algCostAux {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {T : ℝ} (steps : List (ℝ × Fin (n + 1))) :
    ∀ (curTime : ℝ) (bestOpt : Fin (n + 1)),
      0 ≤ curTime → curTime ≤ T →
      (∀ e ∈ steps, curTime ≤ e.1) →
      steps.Pairwise (fun a b => a.1 ≤ b.1) →
      optCost I T ≤ I.b bestOpt + I.r bestOpt * curTime + algCostAux I T curTime bestOpt steps := by
  induction steps with
  | nil =>
    intro curTime bestOpt _ hcurT _ _
    simp only [algCostAux]
    rw [max_eq_right (sub_nonneg.2 hcurT)]
    calc optCost I T ≤ I.b bestOpt + I.r bestOpt * T := optCost_le I T bestOpt
      _ = I.b bestOpt + I.r bestOpt * curTime + I.r bestOpt * (T - curTime) := by ring
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime bestOpt h0 hcurT hall hpw
    rw [List.pairwise_cons] at hpw
    have hcur_le_t : curTime ≤ t := hall (t, o) (List.mem_cons_self ..)
    simp only [algCostAux]
    split_ifs with htT
    · rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t]
      have hih := ih t (max bestOpt o) (le_trans h0 hcur_le_t) htT
        (fun e he => hpw.1 e he) hpw.2
      have hstep : I.b (max bestOpt o) + I.r (max bestOpt o) * t ≤
          I.b bestOpt + I.r bestOpt * t + I.b o := by
        rcases le_total o bestOpt with hob | hbo
        · rw [max_eq_left hob]
          linarith [hI.b_nonneg o]
        · rw [max_eq_right hbo]
          have hr : I.r o * t ≤ I.r bestOpt * t :=
            mul_le_mul_of_nonneg_right (hI.r_antitone hbo) (le_trans h0 hcur_le_t)
          linarith [hI.b_nonneg bestOpt]
      linarith
    · rw [max_eq_right (sub_nonneg.2 hcurT)]
      calc optCost I T ≤ I.b bestOpt + I.r bestOpt * T := optCost_le I T bestOpt
        _ = I.b bestOpt + I.r bestOpt * curTime + I.r bestOpt * (T - curTime) := by ring

/-- Every valid deterministic schedule pays at least `OPT(T)` for all `T ≥ 0`. -/
lemma optCost_le_algCost {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {s : Schedule n} (hs : s.Valid) {T : ℝ} (hT : 0 ≤ T) :
    optCost I T ≤ algCost I s T := by
  have h := optCost_le_algCostAux hI s.steps 0 0 le_rfl hT hs.1 hs.2
  rw [hI.1, mul_zero, add_zero, zero_add] at h
  exact h

/-- Every valid randomized schedule has expected cost at least `OPT(T)` for all `T ≥ 0`. -/
lemma optCost_le_randAlgCost {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {μ : RandSchedule n} (hμ : μ.Valid) {T : ℝ} (hT : 0 ≤ T) :
    optCost I T ≤ randAlgCost I μ T := by
  unfold randAlgCost
  calc optCost I T = (∑ j : Fin μ.m, μ.weights j) * optCost I T := by rw [hμ.2.1, one_mul]
    _ = ∑ j : Fin μ.m, μ.weights j * optCost I T := by rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin μ.m, μ.weights j * algCost I (μ.scheds j) T := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (optCost_le_algCost hI (hμ.2.2 j) hT) (hμ.1 j)

lemma one_le_of_isRandCompetitive {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {μ : RandSchedule n} {R : ℝ} (hR : IsRandCompetitive I μ R) : 1 ≤ R := by
  have h1 : optCost I 1 ≤ randAlgCost I μ 1 := optCost_le_randAlgCost hI hR.1 zero_le_one
  have h2 : randAlgCost I μ 1 ≤ R * optCost I 1 := hR.2 1 zero_lt_one
  have hpos : 0 < optCost I 1 := optCost_pos hI zero_lt_one
  nlinarith

lemma cRandInst_bddBelow {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) :
    BddBelow { R : ℝ | ∃ μ : RandSchedule n, IsRandCompetitive I μ R } :=
  ⟨1, fun _ ⟨_, hR⟩ => one_le_of_isRandCompetitive hI hR⟩

/-- Canonical valid `(n+1)`-option MSSR instance (`b i = i`, `r i = 1 / (i + 1)`). -/
noncomputable def canonicalMSSRInst (n : ℕ) : MSSRInstance n where
  b := fun i => (i.val : ℝ)
  r := fun i => 1 / ((i.val : ℝ) + 1)

lemma canonicalMSSRInst_valid (n : ℕ) : (canonicalMSSRInst n).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [canonicalMSSRInst]
  · simp [canonicalMSSRInst]
  · intro i j hij
    simp only [canonicalMSSRInst]
    exact Nat.cast_lt.2 hij
  · intro i j hij
    simp only [canonicalMSSRInst]
    have h1 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have h2 : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.2 hij
      linarith
    exact one_div_lt_one_div_of_lt h1 h2
  · intro i
    simp only [canonicalMSSRInst]
    positivity

/-! ### 2. Basic Properties of Online Bidding (`OBUniverse`, `obBidCost`, `obRandUniv`) -/

lemma obBidCost_nonneg {bids : List ℝ} (h : ∀ x ∈ bids, 0 ≤ x) (u : ℝ) :
    0 ≤ obBidCost bids u := by
  induction bids with
  | nil => simp [obBidCost]
  | cons x xs ih =>
    simp only [obBidCost]
    have hx : 0 ≤ x := h x (List.mem_cons_self ..)
    have hxs : 0 ≤ obBidCost xs u := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    split_ifs <;> linarith

lemma obBidCost_le_sum {bids : List ℝ} (h : ∀ x ∈ bids, 0 ≤ x) (u : ℝ) :
    obBidCost bids u ≤ bids.sum := by
  induction bids with
  | nil => simp [obBidCost]
  | cons x xs ih =>
    simp only [obBidCost, List.sum_cons]
    have hxs_nonneg : 0 ≤ xs.sum :=
      List.sum_nonneg (fun y hy => h y (List.mem_cons_of_mem _ hy))
    split_ifs
    · linarith
    · linarith [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

lemma le_obBidCost_of_exists_ge {bids : List ℝ} (h : ∀ x ∈ bids, 0 ≤ x) {u : ℝ}
    (hex : ∃ x ∈ bids, u ≤ x) : u ≤ obBidCost bids u := by
  induction bids with
  | nil => rcases hex with ⟨_, hmem, _⟩; exact False.elim (List.not_mem_nil hmem)
  | cons x xs ih =>
    simp only [obBidCost]
    split_ifs with hux
    · exact hux
    · have hx : 0 ≤ x := h x (List.mem_cons_self ..)
      have hex' : ∃ y ∈ xs, u ≤ y := by
        rcases hex with ⟨y, hy, huy⟩
        rcases List.mem_cons.1 hy with rfl | hmem
        · exact False.elim (hux huy)
        · exact ⟨y, hmem, huy⟩
      linarith [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hex']

lemma obBidCost_append_left {b1 b2 : List ℝ} {u : ℝ} (hex : ∃ x ∈ b1, u ≤ x) :
    obBidCost (b1 ++ b2) u = obBidCost b1 u := by
  induction b1 with
  | nil => rcases hex with ⟨_, hmem, _⟩; exact False.elim (List.not_mem_nil hmem)
  | cons x xs ih =>
    simp only [List.cons_append, obBidCost]
    split_ifs with hux
    · rfl
    · have hex' : ∃ y ∈ xs, u ≤ y := by
        rcases hex with ⟨y, hy, huy⟩
        rcases List.mem_cons.1 hy with rfl | hmem
        · exact False.elim (hux huy)
        · exact ⟨y, hmem, huy⟩
      rw [ih hex']

lemma one_le_of_isRandOBCompetitive {n : ℕ} (hn : 0 < n) {U : OBUniverse n} (hU : U.Valid)
    {μ : RandOBStrat} {R : ℝ} (hR : IsRandOBCompetitive U μ R) : 1 ≤ R := by
  let i0 : Fin n := ⟨0, hn⟩
  have h1 : U.d i0 ≤ randOBCost μ (U.d i0) := by
    unfold randOBCost
    calc U.d i0 = (∑ j : Fin μ.m, μ.weights j) * U.d i0 := by rw [hR.1.2.1, one_mul]
      _ = ∑ j : Fin μ.m, μ.weights j * U.d i0 := by rw [Finset.sum_mul]
      _ ≤ ∑ j : Fin μ.m, μ.weights j * obBidCost (μ.bids j) (U.d i0) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left
            (le_obBidCost_of_exists_ge (hR.1.2.2 j).1 ((hR.1.2.2 j).2 i0)) (hR.1.1 j)
  have h2 : randOBCost μ (U.d i0) ≤ R * U.d i0 := hR.2 i0
  have hpos : 0 < U.d i0 := hU.1 i0
  nlinarith

lemma obRandUniv_bddBelow {n : ℕ} (hn : 0 < n) {U : OBUniverse n} (hU : U.Valid) :
    BddBelow { R : ℝ | ∃ μ : RandOBStrat, IsRandOBCompetitive U μ R } :=
  ⟨1, fun _ ⟨_, hR⟩ => one_le_of_isRandOBCompetitive hn hU hR⟩

lemma obRandUniv_nonempty {n : ℕ} (hn : 0 < n) {U : OBUniverse n} (hU : U.Valid) :
    { R : ℝ | ∃ μ : RandOBStrat, IsRandOBCompetitive U μ R }.Nonempty := by
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let i0 : Fin n := ⟨0, hn⟩
  let μ : RandOBStrat := ⟨1, fun _ => 1, fun _ => [U.d iLast]⟩
  refine ⟨U.d iLast / U.d i0, μ, ?_, ?_⟩
  · refine ⟨fun _ => zero_le_one, by simp [μ], fun _ => ⟨?_, ?_⟩⟩
    · intro x hx
      simp only [μ, List.mem_singleton] at hx
      rw [hx]
      exact (hU.1 iLast).le
    · intro i
      refine ⟨U.d iLast, by simp [μ], ?_⟩
      exact hU.2.monotone (Nat.le_sub_one_of_lt i.isLt)
  · intro i
    simp only [randOBCost, μ, Finset.univ_unique, Finset.sum_singleton, one_mul, obBidCost]
    have hle : U.d i ≤ U.d iLast := hU.2.monotone (Nat.le_sub_one_of_lt i.isLt)
    simp only [hle, ↓reduceIte]
    have h0le : U.d i0 ≤ U.d i := hU.2.monotone (Nat.zero_le i.val)
    have h0pos : 0 < U.d i0 := hU.1 i0
    have hipos : 0 < U.d i := hU.1 i
    have hlast : 0 ≤ U.d iLast := (hU.1 iLast).le
    rw [div_mul_eq_mul_div, le_div_iff₀ h0pos]
    nlinarith

/-! ### 3. Scale-Separated Instances `I(D, λ)` (Meng Def. 3.1) & Yao-Strength OB Embedding -/

/-- Scale-separated MSSR instance `I(U, λ)` (Meng Def. 3.1):
`b 0 = 0`, `b (i + 1) = U.d i`, `r i = λ ^ i`. -/
noncomputable def scaleSepInst {n : ℕ} (U : OBUniverse n) (lam : ℝ) : MSSRInstance n where
  b := fun i =>
    if h : i.val = 0 then 0
    else U.d ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) i.isLt⟩
  r := fun i => lam ^ i.val

lemma scaleSepInst_valid {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (scaleSepInst U lam).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [scaleSepInst]
  · simp [scaleSepInst]
  · intro i j hij
    simp only [scaleSepInst]
    have hj0 : j.val ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij)
    simp only [hj0, ↓reduceDIte]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      exact hU.1 _
    · simp only [hi0, ↓reduceDIte]
      apply hU.2
      show i.val - 1 < j.val - 1
      omega
  · intro i j hij
    simp only [scaleSepInst]
    exact pow_lt_pow_right_of_lt_one₀ hlam0 hlam1 hij
  · intro i
    simp only [scaleSepInst]
    exact pow_nonneg hlam0.le _

/-- Record-breaking positive option purchases extracted from a deterministic schedule. -/
noncomputable def recordBidsAux {n : ℕ} (U : OBUniverse n) (bestOpt : Fin (n + 1)) :
    List (ℝ × Fin (n + 1)) → List ℝ
  | [] => []
  | (_, o) :: rest =>
    if h : bestOpt < o then
      U.d ⟨o.val - 1, Nat.sub_lt_right_of_lt_add
        (Nat.lt_of_le_of_lt (Nat.zero_le _) h) o.isLt⟩ :: recordBidsAux U o rest
    else
      recordBidsAux U bestOpt rest

/-- Deterministic online bidding strategy extracted from an arbitrary schedule `s : Schedule n`. -/
noncomputable def bidsOfSchedule {n : ℕ} (U : OBUniverse n) (hn : 0 < n) (s : Schedule n) : List ℝ :=
  recordBidsAux U 0 s.steps ++ [U.d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]

lemma recordBidsAux_nonneg {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    (bestOpt : Fin (n + 1)) (steps : List (ℝ × Fin (n + 1))) :
    ∀ x ∈ recordBidsAux U bestOpt steps, 0 ≤ x := by
  induction steps generalizing bestOpt with
  | nil => intro x hx; simp [recordBidsAux] at hx
  | cons hd tl ih =>
    rcases hd with ⟨_, o⟩
    intro x hx
    simp only [recordBidsAux] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with rfl | hmem
      · exact (hU.1 _).le
      · exact ih o x hmem
    · exact ih bestOpt x hx

lemma bidsOfSchedule_valid {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    (hn : 0 < n) (s : Schedule n) : ValidOBBids U (bidsOfSchedule U hn s) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [bidsOfSchedule, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact recordBidsAux_nonneg hU 0 s.steps x h1
    · exact (hU.1 _).le
  · intro i
    refine ⟨U.d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_, ?_⟩
    · rw [bidsOfSchedule, List.mem_append, List.mem_singleton]
      exact Or.inr rfl
    · exact hU.2.monotone (Nat.le_sub_one_of_lt i.isLt)

lemma recordBidsAux_sum_le {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    (bestOpt : Fin (n + 1)) (steps : List (ℝ × Fin (n + 1))) :
    (recordBidsAux U bestOpt steps).sum ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => bestOpt.val ≤ j.val), U.d j := by
  induction steps generalizing bestOpt with
  | nil =>
    simp only [recordBidsAux, List.sum_nil]
    exact Finset.sum_nonneg (fun j _ => (hU.1 j).le)
  | cons hd tl ih =>
    rcases hd with ⟨_, o⟩
    simp only [recordBidsAux]
    split_ifs with h
    · simp only [List.sum_cons]
      let jo : Fin n := ⟨o.val - 1, Nat.sub_lt_right_of_lt_add
        (Nat.lt_of_le_of_lt (Nat.zero_le _) h) o.isLt⟩
      have hih := ih o
      have hmem : jo ∈ Finset.univ.filter (fun j : Fin n => bestOpt.val ≤ j.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, jo]
        have : bestOpt.val < o.val := h
        omega
      have hsub : Finset.univ.filter (fun j : Fin n => o.val ≤ j.val) ⊆
          (Finset.univ.filter (fun j : Fin n => bestOpt.val ≤ j.val)).erase jo := by
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨?_, ?_⟩
        · intro heq
          have hv : j.val = o.val - 1 := congrArg Fin.val heq
          have : bestOpt.val < o.val := h
          omega
        · exact le_trans (le_of_lt h) hj
      have hsum_sub :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => o.val ≤ j.val), U.d j ≤
            ∑ j ∈ (Finset.univ.filter (fun j : Fin n => bestOpt.val ≤ j.val)).erase jo, U.d j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hU.1 j).le)
      have hadd := Finset.add_sum_erase
        (Finset.univ.filter (fun j : Fin n => bestOpt.val ≤ j.val)) U.d hmem
      linarith
    · exact ih bestOpt

lemma bidsOfSchedule_sum_le {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    (hn : 0 < n) (s : Schedule n) :
    (bidsOfSchedule U hn s).sum ≤ 2 * ∑ j : Fin n, U.d j := by
  rw [bidsOfSchedule, List.sum_append, List.sum_singleton]
  have h1 := recordBidsAux_sum_le hU 0 s.steps
  have hflt : Finset.univ.filter (fun j : Fin n => (0 : Fin (n + 1)).val ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [hflt] at h1
  have h2 : U.d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ ∑ j : Fin n, U.d j :=
    Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ _)
  linarith

/-- Key pointwise lemma for the 3-line Yao embedding: if the schedule buys some option `> i`
by time `T`, then `obBidCost` of its record bids on `U.d i` is bounded by `algCostAux`;
otherwise the schedule pays at least `lam^i * (T - curTime)` in rent alone. -/
lemma obBidCost_recordBids_le_or_rent {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (i : Fin n) (T : ℝ) (steps : List (ℝ × Fin (n + 1))) :
    ∀ (curTime : ℝ) (bestOpt : Fin (n + 1)),
      curTime ≤ T → bestOpt.val ≤ i.val →
      (∀ e ∈ steps, curTime ≤ e.1) →
      steps.Pairwise (fun a b => a.1 ≤ b.1) →
      ((∃ x ∈ recordBidsAux U bestOpt steps, U.d i ≤ x) ∧
        obBidCost (recordBidsAux U bestOpt steps) (U.d i) ≤
          algCostAux (scaleSepInst U lam) T curTime bestOpt steps) ∨
      lam ^ i.val * (T - curTime) ≤
        algCostAux (scaleSepInst U lam) T curTime bestOpt steps := by
  have hI : (scaleSepInst U lam).Valid := scaleSepInst_valid hU hlam0 hlam1
  induction steps with
  | nil =>
    intro curTime bestOpt hcurT hbi _ _
    right
    simp only [algCostAux, scaleSepInst]
    rw [max_eq_right (sub_nonneg.2 hcurT)]
    have hr : lam ^ i.val ≤ lam ^ bestOpt.val :=
      pow_le_pow_of_le_one hlam0.le hlam1.le hbi
    exact mul_le_mul_of_nonneg_right hr (sub_nonneg.2 hcurT)
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime bestOpt hcurT hbi hall hpw
    rw [List.pairwise_cons] at hpw
    have hcur_le_t : curTime ≤ t := hall (t, o) (List.mem_cons_self ..)
    simp only [algCostAux]
    split_ifs with htT
    · rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t]
      by_cases ho_gt : i.val < o.val
      · left
        have hbo : bestOpt < o := Fin.lt_def.2 (lt_of_le_of_lt hbi ho_gt)
        have hrec : recordBidsAux U bestOpt ((t, o) :: tl) =
            U.d ⟨o.val - 1, Nat.sub_lt_right_of_lt_add
              (Nat.lt_of_le_of_lt (Nat.zero_le _) hbo) o.isLt⟩ :: recordBidsAux U o tl := by
          simp [recordBidsAux, hbo]
        rw [hrec]
        have hdi_le : U.d i ≤ U.d ⟨o.val - 1, Nat.sub_lt_right_of_lt_add
            (Nat.lt_of_le_of_lt (Nat.zero_le _) hbo) o.isLt⟩ := by
          apply hU.2.monotone
          show i.val ≤ o.val - 1
          omega
        refine ⟨⟨_, List.mem_cons_self .., hdi_le⟩, ?_⟩
        simp only [obBidCost, hdi_le, ↓reduceIte]
        have hb_eq : (scaleSepInst U lam).b o =
            U.d ⟨o.val - 1, Nat.sub_lt_right_of_lt_add
              (Nat.lt_of_le_of_lt (Nat.zero_le _) hbo) o.isLt⟩ := by
          have ho0 : o.val ≠ 0 := by omega
          simp only [scaleSepInst, ho0, ↓reduceDIte]
        have hrent : 0 ≤ (scaleSepInst U lam).r bestOpt * (t - curTime) :=
          mul_nonneg (hI.2.2.2.2 bestOpt) (sub_nonneg.2 hcur_le_t)
        have htl : 0 ≤ algCostAux (scaleSepInst U lam) T t (max bestOpt o) tl :=
          algCostAux_nonneg hI T t (max bestOpt o) tl
        linarith
      · have ho_le : o.val ≤ i.val := Nat.le_of_not_lt ho_gt
        have hmax_le : (max bestOpt o).val ≤ i.val := by
          rcases le_total o bestOpt with hob | hbo
          · rw [max_eq_left hob]; exact hbi
          · rw [max_eq_right hbo]; exact ho_le
        have hih := ih t (max bestOpt o) htT hmax_le (fun e he => hpw.1 e he) hpw.2
        rcases hih with ⟨hex, hcost⟩ | hrent_tl
        · left
          simp only [recordBidsAux]
          split_ifs with hbo
          · have hdi_lt : ¬ (U.d i ≤ U.d ⟨o.val - 1, Nat.sub_lt_right_of_lt_add
                (Nat.lt_of_le_of_lt (Nat.zero_le _) hbo) o.isLt⟩) := by
              apply not_le_of_gt
              apply hU.2
              show o.val - 1 < i.val
              omega
            rw [max_eq_right (le_of_lt hbo)] at hex hcost ⊢
            refine ⟨?_, ?_⟩
            · rcases hex with ⟨x, hx, hux⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, hux⟩
            · simp only [obBidCost, hdi_lt, ↓reduceIte]
              have hb_eq : (scaleSepInst U lam).b o =
                  U.d ⟨o.val - 1, Nat.sub_lt_right_of_lt_add
                    (Nat.lt_of_le_of_lt (Nat.zero_le _) hbo) o.isLt⟩ := by
                have ho0 : o.val ≠ 0 := by
                  have : bestOpt.val < o.val := hbo
                  omega
                simp only [scaleSepInst, ho0, ↓reduceDIte]
              have hrent0 : 0 ≤ (scaleSepInst U lam).r bestOpt * (t - curTime) :=
                mul_nonneg (hI.2.2.2.2 bestOpt) (sub_nonneg.2 hcur_le_t)
              linarith
          · have hmax_eq : max bestOpt o = bestOpt := max_eq_left (le_of_not_gt hbo)
            rw [hmax_eq] at hex hcost ⊢
            refine ⟨hex, ?_⟩
            have hrent0 : 0 ≤ (scaleSepInst U lam).r bestOpt * (t - curTime) :=
              mul_nonneg (hI.2.2.2.2 bestOpt) (sub_nonneg.2 hcur_le_t)
            have hb0 : 0 ≤ (scaleSepInst U lam).b o := hI.b_nonneg o
            linarith
        · right
          have hr : lam ^ i.val ≤ (scaleSepInst U lam).r bestOpt := by
            simp only [scaleSepInst]
            exact pow_le_pow_of_le_one hlam0.le hlam1.le hbi
          have hrent0 : lam ^ i.val * (t - curTime) ≤
              (scaleSepInst U lam).r bestOpt * (t - curTime) :=
            mul_le_mul_of_nonneg_right hr (sub_nonneg.2 hcur_le_t)
          have hb0 : 0 ≤ (scaleSepInst U lam).b o := hI.b_nonneg o
          linarith
    · right
      rw [max_eq_right (sub_nonneg.2 hcurT)]
      have hr : lam ^ i.val ≤ (scaleSepInst U lam).r bestOpt := by
        simp only [scaleSepInst]
        exact pow_le_pow_of_le_one hlam0.le hlam1.le hbi
      exact mul_le_mul_of_nonneg_right hr (sub_nonneg.2 hcurT)

/-- **3-Line Yao-Strength Pointwise Scale-Separated Embedding:**
For any valid `U : OBUniverse n` (`n ≥ 1`), `M := 2 (∑ d_j) / d_0`, `λ ∈ (0, 1/M)`,
and deadlines `T_i := M d_i / λ^i`, EVERY valid deterministic schedule `s : Schedule n`
satisfies `optCost I (T i) ≤ (1 + M λ) d_i` and
`obBidCost (bidsOfSchedule U hn s) (d_i) ≤ algCost I s (T i)`. -/
theorem scaleSep_pointwise_embedding {n : ℕ} (hn : 0 < n) {U : OBUniverse n} (hU : U.Valid)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlamM : lam * (2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn⟩) < 1)
    (s : Schedule n) (hs : s.Valid) (i : Fin n) :
    let M := 2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn⟩
    let T := M * U.d i / lam ^ i.val
    0 < T ∧
    optCost (scaleSepInst U lam) T ≤ (1 + M * lam) * U.d i ∧
    obBidCost (bidsOfSchedule U hn s) (U.d i) ≤ algCost (scaleSepInst U lam) s T := by
  intro M T
  have hd0 : 0 < U.d ⟨0, hn⟩ := hU.1 ⟨0, hn⟩
  have hdi : 0 < U.d i := hU.1 i
  have hsum_pos : U.d ⟨0, hn⟩ ≤ ∑ j : Fin n, U.d j :=
    Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hM_ge2 : 2 ≤ M := by
    dsimp only [M]
    rw [le_div_iff₀ hd0]
    linarith
  have hM_pos : 0 < M := by linarith
  have hlam1 : lam < 1 := by nlinarith
  have hT_pos : 0 < T := by
    dsimp only [T]
    positivity
  refine ⟨hT_pos, ?_, ?_⟩
  · let optI : Fin (n + 1) := ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
    have hopt := optCost_le (scaleSepInst U lam) T optI
    have hb_eq : (scaleSepInst U lam).b optI = U.d i := by
      simp [scaleSepInst, optI]
    have hr_eq : (scaleSepInst U lam).r optI = lam ^ (i.val + 1) := by
      simp [scaleSepInst, optI]
    rw [hb_eq, hr_eq] at hopt
    have hpow_ne : lam ^ i.val ≠ 0 := pow_ne_zero _ hlam0.ne'
    have hcalc : U.d i + lam ^ (i.val + 1) * T = (1 + M * lam) * U.d i := by
      dsimp only [T]
      rw [pow_succ]
      field_simp [hpow_ne]
    linarith
  · have hcase := obBidCost_recordBids_le_or_rent hU hlam0 hlam1 i T s.steps 0 0
      hT_pos.le (Nat.zero_le _) hs.1 hs.2
    rcases hcase with ⟨hex, hcost⟩ | hrent
    · rw [bidsOfSchedule, obBidCost_append_left hex]
      exact hcost
    · have hvalid := bidsOfSchedule_valid hU hn s
      have h1 : obBidCost (bidsOfSchedule U hn s) (U.d i) ≤ (bidsOfSchedule U hn s).sum :=
        obBidCost_le_sum hvalid.1 _
      have h2 : (bidsOfSchedule U hn s).sum ≤ 2 * ∑ j : Fin n, U.d j :=
        bidsOfSchedule_sum_le hU hn s
      have hpow_ne : lam ^ i.val ≠ 0 := pow_ne_zero _ hlam0.ne'
      have h3 : lam ^ i.val * (T - 0) = M * U.d i := by
        dsimp only [T]
        rw [sub_zero]
        field_simp [hpow_ne]
      have hd0_le_di : U.d ⟨0, hn⟩ ≤ U.d i := hU.2.monotone (Nat.zero_le i.val)
      have hsum_nonneg : 0 ≤ ∑ j : Fin n, U.d j :=
        Finset.sum_nonneg (fun j _ => (hU.1 j).le)
      have h4 : 2 * ∑ j : Fin n, U.d j ≤ M * U.d i := by
        dsimp only [M]
        rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
        nlinarith
      unfold algCost
      linarith

/-- Consequence for `obRandUniv` and `vRand`: `obRandUniv U ≤ vRand n` for every valid
`n`-element universe `U` (assuming `vRand n` is bounded above by any constant `B`, or directly
`obRandUniv U ≤ (1 + M λ) * cRandInst (scaleSepInst U λ)`). -/
theorem obRandUniv_le_scaleSep_cRandInst {n : ℕ} (hn : 0 < n) {U : OBUniverse n} (hU : U.Valid)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlamM : lam * (2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn⟩) < 1)
    (hBdd : { R : ℝ | ∃ μ : RandSchedule n, IsRandCompetitive (scaleSepInst U lam) μ R }.Nonempty) :
    obRandUniv U ≤ (1 + (2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn⟩) * lam) *
      cRandInst (scaleSepInst U lam) := by
  set M := 2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn⟩ with hM_def
  have hd0 : 0 < U.d ⟨0, hn⟩ := hU.1 ⟨0, hn⟩
  have hsum_pos : U.d ⟨0, hn⟩ ≤ ∑ j : Fin n, U.d j :=
    Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hsum_gt0 : 0 < ∑ j : Fin n, U.d j := lt_of_lt_of_le hd0 hsum_pos
  have hM_pos : 0 < M := by
    rw [hM_def]
    positivity
  have hfac_pos : 0 < 1 + M * lam := by positivity
  rw [← div_le_iff₀' hfac_pos]
  apply le_csInf hBdd
  rintro R ⟨μ, hμ⟩
  rw [div_le_iff₀' hfac_pos]
  let ν : RandOBStrat := ⟨μ.m, μ.weights, fun j => bidsOfSchedule U hn (μ.scheds j)⟩
  have hν_comp : IsRandOBCompetitive U ν ((1 + M * lam) * R) := by
    refine ⟨⟨hμ.1.1, hμ.1.2.1, fun j => bidsOfSchedule_valid hU hn (μ.scheds j)⟩, ?_⟩
    intro i
    let T := M * U.d i / lam ^ i.val
    have hT_pos : 0 < T := by
      have : 0 < U.d i := hU.1 i
      positivity
    have hopt : optCost (scaleSepInst U lam) T ≤ (1 + M * lam) * U.d i := by
      have hsp := scaleSep_pointwise_embedding hn hU hlam0 hlamM ⟨[]⟩ ⟨by simp, by simp⟩ i
      exact hsp.2.1
    have hR_nonneg : 0 ≤ R := by
      have hlam1 : lam < 1 := by
        have hM2 : 2 ≤ M := by rw [hM_def, le_div_iff₀ hd0]; linarith
        nlinarith
      linarith [one_le_of_isRandCompetitive (scaleSepInst_valid hU hlam0 hlam1) hμ]
    calc randOBCost ν (U.d i)
        = ∑ j : Fin μ.m, μ.weights j * obBidCost (bidsOfSchedule U hn (μ.scheds j)) (U.d i) := rfl
      _ ≤ ∑ j : Fin μ.m, μ.weights j * algCost (scaleSepInst U lam) (μ.scheds j) T := by
          apply Finset.sum_le_sum
          intro j _
          have hsp := scaleSep_pointwise_embedding hn hU hlam0 hlamM (μ.scheds j) (hμ.1.2.2 j) i
          exact mul_le_mul_of_nonneg_left hsp.2.2 (hμ.1.1 j)
      _ = randAlgCost (scaleSepInst U lam) μ T := rfl
      _ ≤ R * optCost (scaleSepInst U lam) T := hμ.2 T hT_pos
      _ ≤ R * ((1 + M * lam) * U.d i) := mul_le_mul_of_nonneg_left hopt hR_nonneg
      _ = ((1 + M * lam) * R) * U.d i := by ring
  exact csInf_le (obRandUniv_bddBelow hn hU) ⟨ν, hν_comp⟩

/-- Consequence: whenever every valid MSSR instance admits some competitive randomized algorithm
and `{ cRandInst I | I.Valid }` is bounded above, `obRand n ≤ vRand n`. -/
theorem obRand_le_vRand_of_bddAbove {n : ℕ} (hn : 0 < n)
    (hNonempty : ∀ I : MSSRInstance n, I.Valid →
      { R : ℝ | ∃ μ : RandSchedule n, IsRandCompetitive I μ R }.Nonempty)
    (hBdd : BddAbove { r : ℝ | ∃ I : MSSRInstance n, I.Valid ∧ r = cRandInst I }) :
    obRand n ≤ vRand n := by
  have hUex : { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = obRandUniv U }.Nonempty := by
    let U0 : OBUniverse n := ⟨fun i => (i.val : ℝ) + 1⟩
    refine ⟨obRandUniv U0, U0, ⟨fun i => by positivity, fun i j hij => by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.2 hij; linarith⟩, rfl⟩
  apply csSup_le hUex
  rintro r ⟨U, hU, rfl⟩
  set M := 2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn⟩ with hM_def
  have hd0 : 0 < U.d ⟨0, hn⟩ := hU.1 ⟨0, hn⟩
  have hsum_pos : U.d ⟨0, hn⟩ ≤ ∑ j : Fin n, U.d j :=
    Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hsum_gt0 : 0 < ∑ j : Fin n, U.d j := lt_of_lt_of_le hd0 hsum_pos
  have hM_ge2 : 2 ≤ M := by rw [hM_def, le_div_iff₀ hd0]; linarith
  have hM_pos : 0 < M := by linarith
  have hv_nonneg : 0 ≤ vRand n := by
    have hI0 := canonicalMSSRInst_valid n
    have h1 : 1 ≤ cRandInst (canonicalMSSRInst n) :=
      le_csInf (hNonempty _ hI0) (fun _ ⟨_, hR⟩ => one_le_of_isRandCompetitive hI0 hR)
    have h2 : cRandInst (canonicalMSSRInst n) ≤ vRand n :=
      le_csSup hBdd ⟨canonicalMSSRInst n, hI0, rfl⟩
    linarith
  by_contra hlt
  push Not at hlt
  set δ := obRandUniv U - vRand n with hδ_def
  have hδ_pos : 0 < δ := by linarith
  set lam := min (1 / (2 * M)) (δ / (2 * M * (vRand n + 1))) with hlam_def
  have hlam0 : 0 < lam := by
    rw [hlam_def]
    exact lt_min (by positivity) (by positivity)
  have hlamM : lam * M < 1 := by
    have hle : lam ≤ 1 / (2 * M) := min_le_left _ _
    have hmul : lam * M ≤ 1 / (2 * M) * M := mul_le_mul_of_nonneg_right hle hM_pos.le
    have hne : M ≠ 0 := hM_pos.ne'
    have hhalf : 1 / (2 * M) * M = 1 / 2 := by field_simp [hne]
    linarith
  have hlam1 : lam < 1 := by nlinarith
  have hI_val := scaleSepInst_valid hU hlam0 hlam1
  have h1 := obRandUniv_le_scaleSep_cRandInst hn hU hlam0 hlamM (hNonempty _ hI_val)
  have h2 : cRandInst (scaleSepInst U lam) ≤ vRand n :=
    le_csSup hBdd ⟨scaleSepInst U lam, hI_val, rfl⟩
  have hfac_nonneg : 0 ≤ 1 + M * lam := by positivity
  have h3 : obRandUniv U ≤ (1 + M * lam) * vRand n :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 hfac_nonneg)
  have hlam_le2 : lam ≤ δ / (2 * M * (vRand n + 1)) := min_le_right _ _
  have h4 : M * lam * vRand n ≤ δ / 2 := by
    have hden_pos : 0 < 2 * M * (vRand n + 1) := by positivity
    have hmul : M * lam * vRand n ≤ M * (δ / (2 * M * (vRand n + 1))) * vRand n := by
      have : M * lam ≤ M * (δ / (2 * M * (vRand n + 1))) :=
        mul_le_mul_of_nonneg_left hlam_le2 hM_pos.le
      exact mul_le_mul_of_nonneg_right this hv_nonneg
    have hcalc : M * (δ / (2 * M * (vRand n + 1))) * vRand n =
        (δ / 2) * (vRand n / (vRand n + 1)) := by
      have hMne : M ≠ 0 := hM_pos.ne'
      have hv1ne : vRand n + 1 ≠ 0 := by linarith
      field_simp [hMne, hv1ne]
    have hfrac : vRand n / (vRand n + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
  linarith

/-! ### 4. Essential Options Lower Hull (`EssentialHull`) & Universal Target-Schedule Bound -/

/-- The lower-envelope essential options `0 = e₀ < e₁ < ... < e_len = n`, transition times
`0 = τ₀ < τ₁ < ... < τ_len`, and checkpoint levels `0 = L₀ < L₁ < ... < L_len` of a valid
MSSR instance `I` (Meng §2.2, Lem. 2.3, Fact 2.5, Lem. 2.6). -/
structure EssentialHull {n : ℕ} (I : MSSRInstance n) where
  len : ℕ
  hlen_pos : 1 ≤ len
  hlen_le : len ≤ n
  optIdx : Fin (len + 1) → Fin (n + 1)
  optIdx_zero : optIdx 0 = 0
  optIdx_last : optIdx (Fin.last len) = Fin.last n
  optIdx_strictMono : StrictMono optIdx
  τ : Fin (len + 1) → ℝ
  τ_zero : τ 0 = 0
  τ_strictMono : StrictMono τ
  L : Fin (len + 1) → ℝ
  L_eq : ∀ j, L j = optCost I (τ j)
  L_zero : L 0 = 0
  L_strictMono : StrictMono L
  seg_opt : ∀ (j : Fin len) (t : ℝ), τ j.castSucc ≤ t → t ≤ τ j.succ →
    optCost I t = I.b (optIdx j.castSucc) + I.r (optIdx j.castSucc) * t
  tail_opt : ∀ t : ℝ, τ (Fin.last len) ≤ t →
    optCost I t = I.b (Fin.last n) + I.r (Fin.last n) * t
  buy_le_L : ∀ j : Fin (len + 1), I.b (optIdx j) ≤ L j

private lemma build_hull_chain {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) :
    ∀ (rem : ℕ) (cur : Fin (n + 1)) (tCur : ℝ),
      n - cur.val ≤ rem →
      0 ≤ tCur →
      (∀ i : Fin (n + 1), i < cur → I.b cur + I.r cur * tCur ≤ I.b i + I.r i * tCur) →
      (∀ k : Fin (n + 1), cur < k → I.b cur + I.r cur * tCur < I.b k + I.r k * tCur) →
      ∃ (len : ℕ) (opts : Fin (len + 1) → Fin (n + 1)) (ts : Fin (len + 1) → ℝ),
        len ≤ n - cur.val ∧
        opts 0 = cur ∧ opts (Fin.last len) = Fin.last n ∧ StrictMono opts ∧
        ts 0 = tCur ∧ StrictMono ts ∧
        (∀ (j : Fin len) (t : ℝ), ts j.castSucc ≤ t → t ≤ ts j.succ →
          optCost I t = I.b (opts j.castSucc) + I.r (opts j.castSucc) * t) ∧
        (∀ t : ℝ, ts (Fin.last len) ≤ t →
          optCost I t = I.b (Fin.last n) + I.r (Fin.last n) * t) := by
  intro rem
  induction rem with
  | zero =>
    intro cur tCur hrem _ hlt _
    have hcur_eq : cur = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    refine ⟨0, fun _ => Fin.last n, fun _ => tCur, by omega, hcur_eq.symm, rfl,
      fun a b hab => absurd hab (by omega), rfl, fun a b hab => absurd hab (by omega),
      fun j => Fin.elim0 j, ?_⟩
    intro t ht
    apply le_antisymm (optCost_le I t (Fin.last n))
    apply le_optCost
    intro i
    by_cases hi : i = Fin.last n
    · subst hi; exact le_rfl
    · have hilt : i < cur := by
        rw [hcur_eq]
        exact lt_of_le_of_ne (Fin.le_last i) hi
      have h1 := hlt i hilt
      rw [hcur_eq] at h1
      have hr : I.r (Fin.last n) < I.r i := hI.2.2.2.1 (by rwa [← hcur_eq])
      have ht' : tCur ≤ t := ht
      nlinarith
  | succ rem ih =>
    intro cur tCur hrem ht0 hlt hgt
    by_cases hlast : cur = Fin.last n
    · refine ⟨0, fun _ => Fin.last n, fun _ => tCur, by omega, hlast.symm, rfl,
        fun a b hab => absurd hab (by omega), rfl, fun a b hab => absurd hab (by omega),
        fun j => Fin.elim0 j, ?_⟩
      intro t ht
      apply le_antisymm (optCost_le I t (Fin.last n))
      apply le_optCost
      intro i
      by_cases hi : i = Fin.last n
      · subst hi; exact le_rfl
      · have hilt : i < cur := by rw [hlast]; exact lt_of_le_of_ne (Fin.le_last i) hi
        have h1 := hlt i hilt
        rw [hlast] at h1
        have hr : I.r (Fin.last n) < I.r i := hI.2.2.2.1 (by rwa [← hlast])
        have ht' : tCur ≤ t := ht
        nlinarith
    · have hcur_lt : cur < Fin.last n := lt_of_le_of_ne (Fin.le_last cur) hlast
      let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => cur < k)
      have hS_ne : S.Nonempty := ⟨Fin.last n, by simp [S, hcur_lt]⟩
      let inter : Fin (n + 1) → ℝ := fun k => (I.b k - I.b cur) / (I.r cur - I.r k)
      let tNext : ℝ := S.inf' hS_ne inter
      let Tmin : Finset (Fin (n + 1)) := S.filter (fun k => inter k = tNext)
      have hTmin_ne : Tmin.Nonempty := by
        obtain ⟨k0, hk0, hkeq⟩ := Finset.exists_mem_eq_inf' hS_ne inter
        exact ⟨k0, Finset.mem_filter.2 ⟨hk0, hkeq.symm⟩⟩
      let kNext : Fin (n + 1) := Tmin.max' hTmin_ne
      have hkNext_Tmin : kNext ∈ Tmin := Finset.max'_mem Tmin hTmin_ne
      have hkNext_S : kNext ∈ S := (Finset.mem_filter.1 hkNext_Tmin).1
      have hkNext_eq : inter kNext = tNext := (Finset.mem_filter.1 hkNext_Tmin).2
      have hcur_lt_kNext : cur < kNext := (Finset.mem_filter.1 hkNext_S).2
      have hr_diff_pos : 0 < I.r cur - I.r kNext := sub_pos.2 (hI.2.2.2.1 hcur_lt_kNext)
      have htCur_lt_tNext : tCur < tNext := by
        rw [← hkNext_eq]
        dsimp only [inter]
        rw [lt_div_iff₀ hr_diff_pos]
        have h1 := hgt kNext hcur_lt_kNext
        linarith
      have hseg_cur : ∀ t : ℝ, tCur ≤ t → t ≤ tNext →
          optCost I t = I.b cur + I.r cur * t := by
        intro t ht1 ht2
        apply le_antisymm (optCost_le I t cur)
        apply le_optCost
        intro i
        rcases lt_trichotomy i cur with hic | rfl | hci
        · have h1 := hlt i hic
          have hr : I.r cur < I.r i := hI.2.2.2.1 hic
          nlinarith
        · exact le_rfl
        · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hci⟩
          have hle_inter : tNext ≤ inter i := Finset.inf'_le inter hiS
          have hti : t ≤ inter i := le_trans ht2 hle_inter
          have hrpos : 0 < I.r cur - I.r i := sub_pos.2 (hI.2.2.2.1 hci)
          dsimp only [inter] at hti
          rw [le_div_iff₀ hrpos] at hti
          linarith
      have hline_eq : I.b kNext + I.r kNext * tNext = I.b cur + I.r cur * tNext := by
        have h1 : tNext * (I.r cur - I.r kNext) = I.b kNext - I.b cur := by
          rw [← hkNext_eq]
          dsimp only [inter]
          exact div_mul_cancel₀ _ hr_diff_pos.ne'
        linarith
      have hlt_next : ∀ i : Fin (n + 1), i < kNext →
          I.b kNext + I.r kNext * tNext ≤ I.b i + I.r i * tNext := by
        intro i _
        rw [hline_eq, ← hseg_cur tNext htCur_lt_tNext.le le_rfl]
        exact optCost_le I tNext i
      have hgt_next : ∀ k : Fin (n + 1), kNext < k →
          I.b kNext + I.r kNext * tNext < I.b k + I.r k * tNext := by
        intro k hk
        have hck : cur < k := lt_trans hcur_lt_kNext hk
        have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k, hck⟩
        have hle_inter : tNext ≤ inter k := Finset.inf'_le inter hkS
        have hne_inter : inter k ≠ tNext := by
          intro heq
          have hkT : k ∈ Tmin := Finset.mem_filter.2 ⟨hkS, heq⟩
          exact not_le_of_gt hk (Finset.le_max' Tmin k hkT)
        have hlt_inter : tNext < inter k := lt_of_le_of_ne hle_inter hne_inter.symm
        have hrpos : 0 < I.r cur - I.r k := sub_pos.2 (hI.2.2.2.1 hck)
        dsimp only [inter] at hlt_inter
        rw [lt_div_iff₀ hrpos] at hlt_inter
        linarith
      have hrem_next : n - kNext.val ≤ rem := by
        have : cur.val < kNext.val := hcur_lt_kNext
        omega
      obtain ⟨len', opts', ts', hlen', hopts0, hoptsL, hoptsM, hts0, htsM, hseg', htail'⟩ :=
        ih kNext tNext hrem_next (le_trans ht0 htCur_lt_tNext.le) hlt_next hgt_next
      let optsNew : Fin (len' + 2) → Fin (n + 1) := Fin.cons cur opts'
      let tsNew : Fin (len' + 2) → ℝ := Fin.cons tCur ts'
      refine ⟨len' + 1, optsNew, tsNew, by
        have : cur.val < kNext.val := hcur_lt_kNext; omega,
        by simp [optsNew], by
          change optsNew (Fin.last len').succ = Fin.last n
          simp [optsNew, hoptsL],
        ?_, by simp [tsNew], ?_, ?_, ?_⟩
      · intro a b
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => intro hab; exact False.elim (lt_irrefl 0 hab)
          | succ b' =>
            intro _
            simp only [optsNew, Fin.cons_zero, Fin.cons_succ]
            exact lt_of_lt_of_le hcur_lt_kNext (hopts0 ▸ hoptsM.monotone (Fin.zero_le b'))
        | succ a' =>
          induction b using Fin.cases with
          | zero => intro hab; exact False.elim (not_lt_of_ge (Fin.zero_le _) hab)
          | succ b' =>
            intro hab
            simp only [optsNew, Fin.cons_succ]
            exact hoptsM (Fin.succ_lt_succ_iff.1 hab)
      · intro a b
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => intro hab; exact False.elim (lt_irrefl 0 hab)
          | succ b' =>
            intro _
            simp only [tsNew, Fin.cons_zero, Fin.cons_succ]
            exact lt_of_lt_of_le htCur_lt_tNext (hts0 ▸ htsM.monotone (Fin.zero_le b'))
        | succ a' =>
          induction b using Fin.cases with
          | zero => intro hab; exact False.elim (not_lt_of_ge (Fin.zero_le _) hab)
          | succ b' =>
            intro hab
            simp only [tsNew, Fin.cons_succ]
            exact htsM (Fin.succ_lt_succ_iff.1 hab)
      · intro j t
        induction j using Fin.cases with
        | zero =>
          intro ht1 ht2
          change tsNew 0 ≤ t at ht1
          change t ≤ tsNew (0 : Fin (len' + 1)).succ at ht2
          simp only [tsNew, Fin.cons_zero, Fin.cons_succ, hts0] at ht1 ht2
          change optCost I t = I.b (optsNew 0) + I.r (optsNew 0) * t
          simp only [optsNew, Fin.cons_zero]
          exact hseg_cur t ht1 ht2
        | succ j' =>
          intro ht1 ht2
          change tsNew j'.castSucc.succ ≤ t at ht1
          change t ≤ tsNew j'.succ.succ at ht2
          simp only [tsNew, Fin.cons_succ] at ht1 ht2
          change optCost I t = I.b (optsNew j'.castSucc.succ) +
            I.r (optsNew j'.castSucc.succ) * t
          simp only [optsNew, Fin.cons_succ]
          exact hseg' j' t ht1 ht2
      · intro t ht
        change tsNew (Fin.last len').succ ≤ t at ht
        simp only [tsNew, Fin.cons_succ] at ht
        exact htail' t ht

/-- Construct the essential-option lower hull for any valid MSSR instance (`n ≥ 1`). -/
theorem EssentialHull.exists {n : ℕ} (hn : 1 ≤ n) {I : MSSRInstance n} (hI : I.Valid) :
    Nonempty (EssentialHull I) := by
  have hlt0 : ∀ i : Fin (n + 1), i < 0 → I.b 0 + I.r 0 * 0 ≤ I.b i + I.r i * 0 :=
    fun i hi => False.elim (not_lt_of_ge (Fin.zero_le i) hi)
  have hgt0 : ∀ k : Fin (n + 1), 0 < k → I.b 0 + I.r 0 * 0 < I.b k + I.r k * 0 := by
    intro k hk
    rw [hI.1, mul_zero, add_zero, mul_zero, add_zero]
    exact hI.b_pos_of_ne_zero (Fin.ne_of_gt hk)
  obtain ⟨len, opts, ts, hlen_le, hopts0, hoptsL, hoptsM, hts0, htsM, hseg, htail⟩ :=
    build_hull_chain hI n 0 0 (by simp) le_rfl hlt0 hgt0
  have hlen_pos : 1 ≤ len := by
    by_contra h0
    have hlen0 : len = 0 := by omega
    subst hlen0
    have h0eq : (0 : Fin (n + 1)) = Fin.last n := by rw [← hopts0, ← hoptsL]; rfl
    have hval := congrArg Fin.val h0eq
    simp only [Fin.val_zero, Fin.val_last] at hval
    omega
  have hL_strict : StrictMono (fun j => optCost I (ts j)) := by
    intro a b hab
    have ha_lt : a.val < len := by
      have : a.val < b.val := hab
      have : b.val ≤ len := Fin.is_le b
      omega
    let ja : Fin len := ⟨a.val, ha_lt⟩
    have ha_eq : ja.castSucc = a := Fin.ext rfl
    have hsucc_le_b : ja.succ ≤ b := by
      show a.val + 1 ≤ b.val
      exact hab
    have h1 : optCost I (ts ja.castSucc) = I.b (opts ja.castSucc) + I.r (opts ja.castSucc) * ts ja.castSucc :=
      hseg ja (ts ja.castSucc) le_rfl (htsM Fin.castSucc_lt_succ).le
    have h2 : optCost I (ts ja.succ) = I.b (opts ja.castSucc) + I.r (opts ja.castSucc) * ts ja.succ :=
      hseg ja (ts ja.succ) (htsM Fin.castSucc_lt_succ).le le_rfl
    have hr_pos : 0 < I.r (opts ja.castSucc) := by
      have hlt_last : opts ja.castSucc < Fin.last n := by
        rw [← hoptsL]
        exact hoptsM (Fin.castSucc_lt_last ja)
      have hr_gt := hI.2.2.2.1 hlt_last
      linarith [hI.2.2.2.2 (Fin.last n)]
    have hlt_step : optCost I (ts ja.castSucc) < optCost I (ts ja.succ) := by
      rw [h1, h2]
      have htlt : ts ja.castSucc < ts ja.succ := htsM Fin.castSucc_lt_succ
      nlinarith
    have hmono : optCost I (ts ja.succ) ≤ optCost I (ts b) :=
      optCost_mono hI (htsM.monotone hsucc_le_b)
    rw [ha_eq] at hlt_step
    exact lt_of_lt_of_le hlt_step hmono
  have hbuy_le : ∀ j : Fin (len + 1), I.b (opts j) ≤ optCost I (ts j) := by
    intro j
    have htj_nonneg : 0 ≤ ts j := hts0 ▸ htsM.monotone (Fin.zero_le j)
    by_cases hj : j = Fin.last len
    · subst hj
      rw [hoptsL, htail (ts (Fin.last len)) le_rfl]
      linarith [mul_nonneg (hI.2.2.2.2 (Fin.last n)) htj_nonneg]
    · have hjlt : j.val < len := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
      let jf : Fin len := ⟨j.val, hjlt⟩
      have hjeq : jf.castSucc = j := Fin.ext rfl
      rw [← hjeq, hseg jf (ts jf.castSucc) le_rfl (htsM Fin.castSucc_lt_succ).le]
      rw [hjeq]
      linarith [mul_nonneg (hI.2.2.2.2 (opts j)) htj_nonneg]
  exact ⟨{
    len := len
    hlen_pos := hlen_pos
    hlen_le := by simpa using hlen_le
    optIdx := opts
    optIdx_zero := hopts0
    optIdx_last := hoptsL
    optIdx_strictMono := hoptsM
    τ := ts
    τ_zero := hts0
    τ_strictMono := htsM
    L := fun j => optCost I (ts j)
    L_eq := fun _ => rfl
    L_zero := by rw [hts0]; exact optCost_zero hI
    L_strictMono := hL_strict
    seg_opt := hseg
    tail_opt := htail
    buy_le_L := hbuy_le
  }⟩

/-- Every valid MSSR instance's `optCost` is strictly increasing on `[0, H.τ (Fin.last H.len)]`. -/
lemma EssentialHull.optCost_strictMonoOn {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ < t₂)
    (ht₂ : t₂ ≤ H.τ (Fin.last H.len)) :
    optCost I t₁ < optCost I t₂ := by
  let S : Finset (Fin H.len) := Finset.univ.filter (fun j => H.τ j.castSucc ≤ t₁)
  have h0S : (⟨0, H.hlen_pos⟩ : Fin H.len) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change H.τ 0 ≤ t₁
    rw [H.τ_zero]; exact ht₁
  let j := S.max' ⟨_, h0S⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨_, h0S⟩
  have htj_le : H.τ j.castSucc ≤ t₁ := (Finset.mem_filter.1 hjS).2
  have ht1_lt_succ : t₁ < H.τ j.succ := by
    by_contra hge
    push Not at hge
    by_cases hlast : j.val + 1 = H.len
    · have heq : j.succ = Fin.last H.len := Fin.ext hlast
      rw [heq] at hge
      linarith
    · have hj'lt : j.val + 1 < H.len := by omega
      let j' : Fin H.len := ⟨j.val + 1, hj'lt⟩
      have hj'S : j' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : j'.castSucc = j.succ := Fin.ext rfl
        rw [this]; exact hge
      have hle := Finset.le_max' S j' hj'S
      have : j.val + 1 ≤ j.val := hle
      omega
  let t' := min t₂ (H.τ j.succ)
  have ht1_lt_t' : t₁ < t' := lt_min h12 ht1_lt_succ
  have hopt1 := H.seg_opt j t₁ htj_le ht1_lt_succ.le
  have hopt' := H.seg_opt j t' (le_trans htj_le ht1_lt_t'.le) (min_le_right _ _)
  have hr_pos : 0 < I.r (H.optIdx j.castSucc) := by
    have hlt_last : H.optIdx j.castSucc < Fin.last n := by
      rw [← H.optIdx_last]
      exact H.optIdx_strictMono (Fin.castSucc_lt_last j)
    linarith [hI.2.2.2.1 hlt_last, hI.2.2.2.2 (Fin.last n)]
  have hlt1 : optCost I t₁ < optCost I t' := by rw [hopt1, hopt']; nlinarith
  have hle2 : optCost I t' ≤ optCost I t₂ := optCost_mono hI (min_le_left _ _)
  exact lt_of_lt_of_le hlt1 hle2

/-- Existence of exact inverse time `t ∈ [0, τ_last]` for every level `y ∈ [0, L_last]`. -/
lemma EssentialHull.exists_inv {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {y : ℝ} (hy0 : 0 ≤ y) (hyL : y ≤ H.L (Fin.last H.len)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ H.τ (Fin.last H.len) ∧ optCost I t = y := by
  let S : Finset (Fin H.len) := Finset.univ.filter (fun j => H.L j.castSucc ≤ y)
  have h0S : (⟨0, H.hlen_pos⟩ : Fin H.len) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change H.L 0 ≤ y
    rw [H.L_zero]; exact hy0
  let j := S.max' ⟨_, h0S⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨_, h0S⟩
  have hLj_le : H.L j.castSucc ≤ y := (Finset.mem_filter.1 hjS).2
  have hy_le_succ : y ≤ H.L j.succ := by
    by_cases hlast : j.val + 1 = H.len
    · have heq : j.succ = Fin.last H.len := Fin.ext hlast
      rw [heq]; exact hyL
    · by_contra hgt
      push Not at hgt
      have hj'lt : j.val + 1 < H.len := by omega
      let j' : Fin H.len := ⟨j.val + 1, hj'lt⟩
      have hj'S : j' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : j'.castSucc = j.succ := Fin.ext rfl
        rw [this]; exact hgt.le
      have hle := Finset.le_max' S j' hj'S
      have : j.val + 1 ≤ j.val := hle
      omega
  have hr_pos : 0 < I.r (H.optIdx j.castSucc) := by
    have hlt_last : H.optIdx j.castSucc < Fin.last n := by
      rw [← H.optIdx_last]
      exact H.optIdx_strictMono (Fin.castSucc_lt_last j)
    linarith [hI.2.2.2.1 hlt_last, hI.2.2.2.2 (Fin.last n)]
  let t := (y - I.b (H.optIdx j.castSucc)) / I.r (H.optIdx j.castSucc)
  have hL1 : H.L j.castSucc = I.b (H.optIdx j.castSucc) + I.r (H.optIdx j.castSucc) * H.τ j.castSucc := by
    rw [H.L_eq]; exact H.seg_opt j (H.τ j.castSucc) le_rfl (H.τ_strictMono Fin.castSucc_lt_succ).le
  have hL2 : H.L j.succ = I.b (H.optIdx j.castSucc) + I.r (H.optIdx j.castSucc) * H.τ j.succ := by
    rw [H.L_eq]; exact H.seg_opt j (H.τ j.succ) (H.τ_strictMono Fin.castSucc_lt_succ).le le_rfl
  have htj1 : H.τ j.castSucc ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ hr_pos]; nlinarith
  have htj2 : t ≤ H.τ j.succ := by
    dsimp only [t]; rw [div_le_iff₀ hr_pos]; nlinarith
  have ht0 : 0 ≤ t := le_trans (H.τ_zero ▸ H.τ_strictMono.monotone (Fin.zero_le j.castSucc)) htj1
  have htL : t ≤ H.τ (Fin.last H.len) :=
    le_trans htj2 (H.τ_strictMono.monotone (Fin.le_last j.succ))
  refine ⟨t, ht0, htL, ?_⟩
  rw [H.seg_opt j t htj1 htj2]
  dsimp only [t]
  rw [mul_div_cancel₀ _ hr_pos.ne']
  ring

/-- Inverse time `τ(y) ∈ [0, τ_last]` with `optCost I (τ(y)) = y` for `y ∈ [0, L_last]`. -/
noncomputable def EssentialHull.invOpt {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) (y : ℝ) : ℝ :=
  if h : 0 ≤ y ∧ y ≤ H.L (Fin.last H.len) then
    Classical.choose (H.exists_inv hI h.1 h.2)
  else if y < 0 then 0 else H.τ (Fin.last H.len)

lemma EssentialHull.invOpt_spec {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {y : ℝ} (hy0 : 0 ≤ y) (hyL : y ≤ H.L (Fin.last H.len)) :
    0 ≤ H.invOpt hI y ∧ H.invOpt hI y ≤ H.τ (Fin.last H.len) ∧
    optCost I (H.invOpt hI y) = y := by
  have h : 0 ≤ y ∧ y ≤ H.L (Fin.last H.len) := ⟨hy0, hyL⟩
  unfold EssentialHull.invOpt
  simp only [h]
  exact Classical.choose_spec (H.exists_inv hI hy0 hyL)

lemma EssentialHull.invOpt_nonneg {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) (y : ℝ) : 0 ≤ H.invOpt hI y := by
  unfold EssentialHull.invOpt
  split_ifs with h1 h2
  · exact (Classical.choose_spec (H.exists_inv hI h1.1 h1.2)).1
  · exact le_rfl
  · exact H.τ_zero ▸ H.τ_strictMono.monotone (Fin.zero_le _)

lemma EssentialHull.invOpt_mono {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {y₁ y₂ : ℝ} (h12 : y₁ ≤ y₂) :
    H.invOpt hI y₁ ≤ H.invOpt hI y₂ := by
  by_cases hy₁ : 0 ≤ y₁ ∧ y₁ ≤ H.L (Fin.last H.len)
  · by_cases hy₂ : 0 ≤ y₂ ∧ y₂ ≤ H.L (Fin.last H.len)
    · have s1 := H.invOpt_spec hI hy₁.1 hy₁.2
      have s2 := H.invOpt_spec hI hy₂.1 hy₂.2
      by_contra hgt
      push Not at hgt
      have hlt := H.optCost_strictMonoOn hI s2.1 hgt s1.2.1
      linarith
    · have hge : H.L (Fin.last H.len) < y₂ := by
        rcases not_and_or.1 hy₂ with hneg | hbig
        · linarith
        · exact lt_of_not_ge hbig
      have hinv2 : H.invOpt hI y₂ = H.τ (Fin.last H.len) := by
        unfold EssentialHull.invOpt
        have hnot1 : ¬ (0 ≤ y₂ ∧ y₂ ≤ H.L (Fin.last H.len)) := hy₂
        have hnot2 : ¬ (y₂ < 0) := by linarith
        simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte]
      rw [hinv2]
      exact (H.invOpt_spec hI hy₁.1 hy₁.2).2.1
  · rcases not_and_or.1 hy₁ with hneg | hbig
    · have hinv1 : H.invOpt hI y₁ = 0 := by
        unfold EssentialHull.invOpt
        have hlt0 : y₁ < 0 := lt_of_not_ge hneg
        simp only [hy₁, hlt0, ↓reduceDIte, ↓reduceIte]
      rw [hinv1]
      exact H.invOpt_nonneg hI y₂
    · have hgtL : H.L (Fin.last H.len) < y₁ := lt_of_not_ge hbig
      have hgtL2 : H.L (Fin.last H.len) < y₂ := lt_of_lt_of_le hgtL h12
      have hL0 : 0 ≤ H.L (Fin.last H.len) := H.L_zero ▸ H.L_strictMono.monotone (Fin.zero_le _)
      have hinv1 : H.invOpt hI y₁ = H.τ (Fin.last H.len) := by
        unfold EssentialHull.invOpt
        have hnot2 : ¬ (y₁ < 0) := by linarith
        simp only [hy₁, hnot2, ↓reduceDIte, ↓reduceIte]
      have hinv2 : H.invOpt hI y₂ = H.τ (Fin.last H.len) := by
        unfold EssentialHull.invOpt
        have hnot1 : ¬ (0 ≤ y₂ ∧ y₂ ≤ H.L (Fin.last H.len)) := fun h => not_lt_of_ge h.2 hgtL2
        have hnot2 : ¬ (y₂ < 0) := by linarith
        simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte]
      rw [hinv1, hinv2]

lemma EssentialHull.invOpt_le_iff {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {t y : ℝ} (ht : 0 ≤ t) (hy0 : 0 ≤ y) (hyL : y ≤ H.L (Fin.last H.len)) :
    H.invOpt hI y ≤ t ↔ y ≤ optCost I t := by
  have hs := H.invOpt_spec hI hy0 hyL
  constructor
  · intro hle
    calc y = optCost I (H.invOpt hI y) := hs.2.2.symm
      _ ≤ optCost I t := optCost_mono hI hle
  · intro hopt
    by_contra hlt
    push Not at hlt
    have := H.optCost_strictMonoOn hI ht hlt hs.2.1
    linarith

lemma EssentialHull.lt_invOpt_iff {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {t y : ℝ} (ht : 0 ≤ t) (hy0 : 0 ≤ y) (hyL : y ≤ H.L (Fin.last H.len)) :
    t < H.invOpt hI y ↔ optCost I t < y := by
  rw [← not_le, ← not_le, H.invOpt_le_iff hI ht hy0 hyL]

lemma EssentialHull.le_invOpt_iff_of_lt {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {t y : ℝ} (_ht : 0 ≤ t) (hy0 : 0 ≤ y) (hyL : y < H.L (Fin.last H.len)) :
    t ≤ H.invOpt hI y ↔ optCost I t ≤ y := by
  have hs := H.invOpt_spec hI hy0 hyL.le
  constructor
  · intro hle
    calc optCost I t ≤ optCost I (H.invOpt hI y) := optCost_mono hI hle
      _ = y := hs.2.2
  · intro hopt
    by_contra hgt
    push Not at hgt
    by_cases htL : t ≤ H.τ (Fin.last H.len)
    · have := H.optCost_strictMonoOn hI hs.1 hgt htL
      linarith
    · push Not at htL
      have h1 : optCost I (H.τ (Fin.last H.len)) ≤ optCost I t := optCost_mono hI htL.le
      rw [← H.L_eq] at h1
      linarith

/-! ### 5. Checkpoint Rounding (`floorIdx`, `floorLevel`) & Universal Target Schedule Bound -/

/-- Largest essential index `j` with `H.L j ≤ Z` (`0` if `Z < 0`). -/
noncomputable def EssentialHull.floorIdx {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    (Z : ℝ) : Fin (H.len + 1) :=
  if h : (Finset.univ.filter (fun j : Fin (H.len + 1) => H.L j ≤ Z)).Nonempty then
    (Finset.univ.filter (fun j : Fin (H.len + 1) => H.L j ≤ Z)).max' h
  else 0

/-- Rounded checkpoint level `⌊Z⌋_D = H.L (H.floorIdx Z)` (`0` if `Z < H.L 1`). -/
noncomputable def EssentialHull.floorLevel {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    (Z : ℝ) : ℝ :=
  H.L (H.floorIdx Z)

lemma EssentialHull.L_floorIdx_le {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {Z : ℝ} (hZ : 0 ≤ Z) : H.floorLevel Z ≤ Z := by
  have hne : (Finset.univ.filter (fun j : Fin (H.len + 1) => H.L j ≤ Z)).Nonempty :=
    ⟨0, by simp [H.L_zero, hZ]⟩
  unfold EssentialHull.floorLevel EssentialHull.floorIdx
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2

lemma EssentialHull.le_floorIdx_of_L_le {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {Z : ℝ} {j : Fin (H.len + 1)} (hLj : H.L j ≤ Z) : j ≤ H.floorIdx Z := by
  have hne : (Finset.univ.filter (fun k : Fin (H.len + 1) => H.L k ≤ Z)).Nonempty :=
    ⟨j, by simp [hLj]⟩
  unfold EssentialHull.floorIdx
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ j (by simp [hLj])

lemma EssentialHull.floorIdx_mono {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {Z₁ Z₂ : ℝ} (h1 : 0 ≤ Z₁) (h12 : Z₁ ≤ Z₂) : H.floorIdx Z₁ ≤ H.floorIdx Z₂ :=
  H.le_floorIdx_of_L_le (le_trans (H.L_floorIdx_le h1) h12)

lemma EssentialHull.floorIdx_eq_last {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {Z : ℝ} (hZ : H.L (Fin.last H.len) ≤ Z) : H.floorIdx Z = Fin.last H.len :=
  le_antisymm (Fin.le_last _) (H.le_floorIdx_of_L_le hZ)

lemma EssentialHull.lt_L_succ_of_floorIdx_eq {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {Z : ℝ} (j : Fin H.len) (hj : H.floorIdx Z = j.castSucc) : Z < H.L j.succ := by
  by_contra hge
  push Not at hge
  have hle := H.le_floorIdx_of_L_le hge
  rw [hj] at hle
  exact not_lt_of_ge hle Fin.castSucc_lt_succ

lemma EssentialHull.L_eq_line {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    (j : Fin (H.len + 1)) :
    H.L j = I.b (H.optIdx j) + I.r (H.optIdx j) * H.τ j := by
  rw [H.L_eq]
  by_cases hj : j = Fin.last H.len
  · subst hj
    rw [H.optIdx_last]
    exact H.tail_opt (H.τ (Fin.last H.len)) le_rfl
  · have hjlt : j.val < H.len := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
    let jf : Fin H.len := ⟨j.val, hjlt⟩
    have hjeq : jf.castSucc = j := Fin.ext rfl
    rw [← hjeq]
    exact H.seg_opt jf (H.τ jf.castSucc) le_rfl (H.τ_strictMono Fin.castSucc_lt_succ).le

/-- Universal 1-phase cost bound: holding option `H.optIdx (H.floorIdx Z)` up to time `T`
costs at most `max (optCost I T) (H.floorLevel Z)` whenever `optCost I T ≤ Z` or `L_last ≤ Z`. -/
lemma EssentialHull.phase_cost_le {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {Z T : ℝ} (_hZ : 0 ≤ Z) (_hT : 0 ≤ T)
    (hcover : optCost I T ≤ Z ∨ H.L (Fin.last H.len) ≤ Z) :
    let o := H.optIdx (H.floorIdx Z)
    I.b o + I.r o * T ≤ max (optCost I T) (H.floorLevel Z) := by
  intro o
  set j := H.floorIdx Z with hj_def
  by_cases hTτ : T ≤ H.τ j
  · calc I.b o + I.r o * T
        ≤ I.b o + I.r o * H.τ j := by
            linarith [mul_le_mul_of_nonneg_left hTτ (hI.2.2.2.2 o)]
      _ = H.L j := (H.L_eq_line j).symm
      _ = H.floorLevel Z := rfl
      _ ≤ max (optCost I T) (H.floorLevel Z) := le_max_right _ _
  · push Not at hTτ
    by_cases hjL : j = Fin.last H.len
    · have hoL : o = Fin.last n := by dsimp only [o]; rw [← hj_def, hjL, H.optIdx_last]
      rw [hoL, ← H.tail_opt T (hjL ▸ hTτ.le)]
      exact le_max_left _ _
    · have hjlt : j.val < H.len := lt_of_le_of_ne (Fin.is_le j) (fun h => hjL (Fin.ext h))
      let jf : Fin H.len := ⟨j.val, hjlt⟩
      have hjeq : jf.castSucc = j := Fin.ext rfl
      have hZ_lt : Z < H.L jf.succ := H.lt_L_succ_of_floorIdx_eq jf hjeq.symm
      have hoptZ : optCost I T ≤ Z := by
        rcases hcover with h1 | h2
        · exact h1
        · exact False.elim (hjL (H.floorIdx_eq_last h2))
      have hT_le_succ : T ≤ H.τ jf.succ := by
        by_contra hgt
        push Not at hgt
        have h1 := optCost_mono hI hgt.le
        rw [← H.L_eq] at h1
        linarith
      have hseg := H.seg_opt jf T (hjeq ▸ hTτ.le) hT_le_succ
      have ho_eq : o = H.optIdx jf.castSucc := by dsimp only [o]; rw [hjeq]
      rw [ho_eq, ← hseg]
      exact le_max_left _ _

/-- Helper generating target-schedule steps from index `k` up to `p` (`p ≤ q`). -/
noncomputable def EssentialHull.targetStepsFrom {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {q : ℕ} (Z : Fin (q + 1) → ℝ) (p : ℕ) (hp : p ≤ q) :
    ℕ → List (ℝ × Fin (n + 1))
  | k =>
    if hk : k < p then
      (H.invOpt hI (Z ⟨k, by omega⟩), H.optIdx (H.floorIdx (Z ⟨k + 1, by omega⟩))) ::
        H.targetStepsFrom hI Z p hp (k + 1)
    else []
termination_by k => p - k

/-- Construct a deterministic schedule from target levels `Z : Fin (q + 1) → ℝ` truncated at
the first index `p ≤ q` with `H.L (Fin.last H.len) ≤ Z ⟨p, _⟩`. -/
noncomputable def EssentialHull.targetSchedule {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {q : ℕ} (Z : Fin (q + 1) → ℝ) (p : ℕ) (hp : p ≤ q) : Schedule n where
  steps := H.targetStepsFrom hI Z p hp 0

private lemma targetStepsFrom_valid {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {q : ℕ} {Z : Fin (q + 1) → ℝ} (hZ_mono : StrictMono Z)
    (p : ℕ) (hp : p ≤ q) :
    ∀ k : ℕ,
      (∀ e ∈ H.targetStepsFrom hI Z p hp k, 0 ≤ e.1) ∧
      (∀ e ∈ H.targetStepsFrom hI Z p hp k, ∀ hk : k < p, H.invOpt hI (Z ⟨k, by omega⟩) ≤ e.1) ∧
      (H.targetStepsFrom hI Z p hp k).Pairwise (fun a b => a.1 ≤ b.1) := by
  intro k
  induction hrem : p - k generalizing k with
  | zero =>
    have hnot : ¬ k < p := by omega
    rw [EssentialHull.targetStepsFrom]
    simp only [hnot, ↓reduceDIte]
    exact ⟨by simp, by simp, List.Pairwise.nil⟩
  | succ rem ih =>
    have hk : k < p := by omega
    rw [EssentialHull.targetStepsFrom]
    simp only [hk, ↓reduceDIte]
    obtain ⟨h0, hge, hpw⟩ := ih (k + 1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | hmem
      · exact H.invOpt_nonneg hI _
      · exact h0 e hmem
    · intro e he _
      rcases List.mem_cons.1 he with rfl | hmem
      · exact le_rfl
      · by_cases hk1 : k + 1 < p
        · have h1 := hge e hmem hk1
          have h2 : H.invOpt hI (Z ⟨k, by omega⟩) ≤ H.invOpt hI (Z ⟨k + 1, by omega⟩) :=
            H.invOpt_mono hI (hZ_mono.monotone (show (⟨k, by omega⟩ : Fin (q + 1)) ≤ ⟨k + 1, by omega⟩ from Nat.le_succ k))
          exact le_trans h2 h1
        · rw [EssentialHull.targetStepsFrom] at hmem
          simp only [hk1, ↓reduceDIte] at hmem
          exact False.elim (List.not_mem_nil hmem)
    · rw [List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro e he
      by_cases hk1 : k + 1 < p
      · have h1 := hge e he hk1
        have h2 : H.invOpt hI (Z ⟨k, by omega⟩) ≤ H.invOpt hI (Z ⟨k + 1, by omega⟩) :=
          H.invOpt_mono hI (hZ_mono.monotone (show (⟨k, by omega⟩ : Fin (q + 1)) ≤ ⟨k + 1, by omega⟩ from Nat.le_succ k))
        exact le_trans h2 h1
      · rw [EssentialHull.targetStepsFrom] at he
        simp only [hk1, ↓reduceDIte] at he
        exact False.elim (List.not_mem_nil he)

lemma EssentialHull.targetSchedule_valid {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {q : ℕ} {Z : Fin (q + 1) → ℝ} (hZ_mono : StrictMono Z)
    (p : ℕ) (hp : p ≤ q) : (H.targetSchedule hI Z p hp).Valid :=
  let h := targetStepsFrom_valid hI H hZ_mono p hp 0
  ⟨h.1, h.2.2⟩

/-- If `y ≤ H.L 1`, then `H.invOpt hI y = y` (option `0` has cost `0 + 1 * t = t`). -/
lemma EssentialHull.invOpt_eq_self_of_le_L1 {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩) :
    H.invOpt hI y = y := by
  have h1le : (⟨1, Nat.succ_le_succ H.hlen_pos⟩ : Fin (H.len + 1)) ≤ Fin.last H.len := Fin.le_last _
  have hyL : y ≤ H.L (Fin.last H.len) := le_trans hy1 (H.L_strictMono.monotone h1le)
  have hs := H.invOpt_spec hI hy0 hyL
  let j0 : Fin H.len := ⟨0, H.hlen_pos⟩
  have hτ0 : H.τ j0.castSucc = 0 := H.τ_zero
  have hL1 : H.L j0.succ = H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := rfl
  have htle : H.invOpt hI y ≤ H.τ j0.succ := by
    by_contra hgt
    push Not at hgt
    have hlt := H.optCost_strictMonoOn hI (by rw [← hτ0]; exact (H.τ_strictMono Fin.castSucc_lt_succ).le.trans' (by rw [hτ0]))
      hgt hs.2.1
    rw [← H.L_eq, hL1, hs.2.2] at hlt
    linarith
  have hseg := H.seg_opt j0 (H.invOpt hI y) (hτ0.symm ▸ hs.1) htle
  have hopt0 : H.optIdx j0.castSucc = 0 := H.optIdx_zero
  rw [hs.2.2, hopt0, hI.1, hI.2.1, zero_add, one_mul] at hseg
  exact hseg.symm

/-- Inductive step bound for `targetStepsFrom` from index `k` up to stopping phase `m`. -/
private lemma algCostAux_targetStepsFrom_le {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {q : ℕ} {Z : Fin (q + 1) → ℝ}
    (hZ0 : 0 < Z 0) (hZ_mono : StrictMono Z)
    (hZ0_lt_L1 : Z 0 < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩)
    (p : ℕ) (hp : p ≤ q)
    (hp_lt : ∀ j : ℕ, (hj : j < p) → Z ⟨j, by omega⟩ < H.L (Fin.last H.len))
    (hp_top : H.L (Fin.last H.len) ≤ Z ⟨p, by omega⟩)
    (T : ℝ) (hT : 0 ≤ T) (m : ℕ) (hm_le_p : m ≤ p)
    (hm_upper : ∀ hmp : m < p, optCost I T < Z ⟨m, by omega⟩)
    (hm_lower : ∀ hm0 : 0 < m, Z ⟨m - 1, by omega⟩ ≤ optCost I T) :
    ∀ (k : ℕ) (hkm : k ≤ m),
      let curTime := if hk0 : k = 0 then 0 else H.invOpt hI (Z ⟨k - 1, by omega⟩)
      let bestOpt := if hk0 : k = 0 then 0 else H.optIdx (H.floorIdx (Z ⟨k, by omega⟩))
      I.b bestOpt + algCostAux I T curTime bestOpt (H.targetStepsFrom hI Z p hp k) ≤
        (∑ j ∈ Finset.Ico k m, if hj : j ≤ q then Z ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
        (if m = 0 then optCost I T else max (optCost I T) (H.floorLevel (Z ⟨m, by omega⟩))) := by
  intro k
  induction hrem : m - k generalizing k with
  | zero =>
    intro hkm
    have hkeq : k = m := by omega
    subst k
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceDIte, ↓reduceIte, hI.1, zero_add]
      have hp0 : 0 < p := by
        by_contra h0
        have hp_eq : p = 0 := by omega
        have hL1_le : H.L (Fin.last H.len) ≤ Z 0 := by simpa [hp_eq] using hp_top
        have hL1_le_last : H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ ≤ H.L (Fin.last H.len) :=
          H.L_strictMono.monotone (Fin.le_last _)
        linarith
      rw [EssentialHull.targetStepsFrom]
      simp only [hp0, ↓reduceDIte, algCostAux]
      have hlt : optCost I T < Z 0 := hm_upper hp0
      have hZ0_ltL : Z 0 < H.L (Fin.last H.len) := hp_lt 0 hp0
      have h0fin : (⟨0, by omega⟩ : Fin (q + 1)) = 0 := rfl
      have hTlt : ¬ H.invOpt hI (Z ⟨0, by omega⟩) ≤ T := by
        rw [h0fin, H.invOpt_le_iff hI hT hZ0.le hZ0_ltL.le]
        exact not_le_of_gt hlt
      simp only [hTlt, ↓reduceIte, hI.2.1, sub_zero, one_mul, max_eq_right hT]
      let j0 : Fin H.len := ⟨0, H.hlen_pos⟩
      have hT_le_τ1 : T ≤ H.τ j0.succ := by
        by_contra hgt
        push Not at hgt
        have h1 := optCost_mono hI hgt.le
        rw [← H.L_eq] at h1
        have hL1 : H.L j0.succ = H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := rfl
        linarith
      have hseg := H.seg_opt j0 T (H.τ_zero.symm ▸ hT) hT_le_τ1
      have hopt0 : H.optIdx j0.castSucc = 0 := H.optIdx_zero
      rw [hopt0, hI.1, hI.2.1, zero_add, one_mul] at hseg
      linarith
    · simp only [hm0, ↓reduceDIte, ↓reduceIte]
      have hZm_nonneg : 0 ≤ Z ⟨m, by omega⟩ :=
        le_trans hZ0.le (hZ_mono.monotone (Fin.zero_le _))
      have hZm1_nonneg : 0 ≤ Z ⟨m - 1, by omega⟩ :=
        le_trans hZ0.le (hZ_mono.monotone (Fin.zero_le _))
      have hZm1_ltL : Z ⟨m - 1, by omega⟩ < H.L (Fin.last H.len) := hp_lt (m - 1) (by omega)
      have hcur_le_T : H.invOpt hI (Z ⟨m - 1, by omega⟩) ≤ T :=
        (H.invOpt_le_iff hI hT hZm1_nonneg hZm1_ltL.le).2 (hm_lower (Nat.pos_of_ne_zero hm0))
      have hcur_nonneg : 0 ≤ H.invOpt hI (Z ⟨m - 1, by omega⟩) := H.invOpt_nonneg hI _
      have hcover : optCost I T ≤ Z ⟨m, by omega⟩ ∨ H.L (Fin.last H.len) ≤ Z ⟨m, by omega⟩ := by
        by_cases hmp : m < p
        · exact Or.inl (hm_upper hmp).le
        · have heq : m = p := by omega
          exact Or.inr (heq ▸ hp_top)
      have hphase := H.phase_cost_le hI hZm_nonneg hT hcover
      have hrest_eq : algCostAux I T (H.invOpt hI (Z ⟨m - 1, by omega⟩))
          (H.optIdx (H.floorIdx (Z ⟨m, by omega⟩))) (H.targetStepsFrom hI Z p hp m) =
          I.r (H.optIdx (H.floorIdx (Z ⟨m, by omega⟩))) *
            (T - H.invOpt hI (Z ⟨m - 1, by omega⟩)) := by
        by_cases hmp : m < p
        · rw [EssentialHull.targetStepsFrom]
          simp only [hmp, ↓reduceDIte, algCostAux]
          have hZm_ltL : Z ⟨m, by omega⟩ < H.L (Fin.last H.len) := hp_lt m hmp
          have hnot : ¬ H.invOpt hI (Z ⟨m, by omega⟩) ≤ T := by
            rw [H.invOpt_le_iff hI hT hZm_nonneg hZm_ltL.le]
            exact not_le_of_gt (hm_upper hmp)
          simp only [hnot, ↓reduceIte, max_eq_right (sub_nonneg.2 hcur_le_T)]
        · rw [EssentialHull.targetStepsFrom]
          simp only [hmp, ↓reduceDIte, algCostAux, max_eq_right (sub_nonneg.2 hcur_le_T)]
      rw [hrest_eq]
      have hrmul : I.r (H.optIdx (H.floorIdx (Z ⟨m, by omega⟩))) *
          (T - H.invOpt hI (Z ⟨m - 1, by omega⟩)) ≤
          I.r (H.optIdx (H.floorIdx (Z ⟨m, by omega⟩))) * T := by
        have := mul_nonneg (hI.2.2.2.2 (H.optIdx (H.floorIdx (Z ⟨m, by omega⟩)))) hcur_nonneg
        linarith
      linarith
  | succ rem ih =>
    intro hkm
    have hk_lt_m : k < m := by omega
    have hk_lt_p : k < p := by omega
    have hk_le_q : k ≤ q := by omega
    have hm_ne0 : m ≠ 0 := by omega
    have hZk_nonneg : 0 ≤ Z ⟨k, by omega⟩ :=
      le_trans hZ0.le (hZ_mono.monotone (Fin.zero_le _))
    have hZk_ltL : Z ⟨k, by omega⟩ < H.L (Fin.last H.len) := hp_lt k hk_lt_p
    have htk_le_T : H.invOpt hI (Z ⟨k, by omega⟩) ≤ T := by
      rw [H.invOpt_le_iff hI hT hZk_nonneg hZk_ltL.le]
      have h1 := hm_lower (by omega)
      have h2 : Z ⟨k, by omega⟩ ≤ Z ⟨m - 1, by omega⟩ :=
        hZ_mono.monotone (show (⟨k, by omega⟩ : Fin (q + 1)) ≤ ⟨m - 1, by omega⟩ by
          change k ≤ m - 1; omega)
      exact le_trans h2 h1
    rw [EssentialHull.targetStepsFrom]
    simp only [hk_lt_p, ↓reduceDIte, algCostAux, htk_le_T, ↓reduceIte]
    have hih := ih (k + 1) (by omega) (by omega)
    have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hk1_ne0, ↓reduceDIte, Nat.add_sub_cancel] at hih
    have hsum_split :
        (∑ j ∈ Finset.Ico k m, if hj : j ≤ q then Z ⟨j, Nat.lt_succ_of_le hj⟩ else 0) =
        Z ⟨k, Nat.lt_succ_of_le hk_le_q⟩ +
        (∑ j ∈ Finset.Ico (k + 1) m, if hj : j ≤ q then Z ⟨j, Nat.lt_succ_of_le hj⟩ else 0) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hk_lt_m]
      simp only [hk_le_q, ↓reduceDIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceDIte, hI.1, zero_add, sub_zero, hI.2.1, one_mul]
      have h0fin : (⟨0, Nat.lt_succ_of_le hk_le_q⟩ : Fin (q + 1)) = 0 := rfl
      have htk0 : H.invOpt hI (Z 0) = Z 0 := H.invOpt_eq_self_of_le_L1 hI hZ0.le hZ0_lt_L1.le
      have hmax_o : max 0 (H.optIdx (H.floorIdx (Z ⟨1, by omega⟩))) =
          H.optIdx (H.floorIdx (Z ⟨1, by omega⟩)) := max_eq_right (Fin.zero_le _)
      rw [max_eq_right (H.invOpt_nonneg hI _), hmax_o]
      simp only [hm_ne0, ↓reduceIte] at hih ⊢
      have htk0' : H.invOpt hI (Z ⟨0, by omega⟩) = Z ⟨0, by omega⟩ := htk0
      linarith
    · simp only [hk0, ↓reduceDIte]
      have hcur_le_tk : H.invOpt hI (Z ⟨k - 1, by omega⟩) ≤ H.invOpt hI (Z ⟨k, by omega⟩) :=
        H.invOpt_mono hI (hZ_mono.monotone (show (⟨k - 1, by omega⟩ : Fin (q + 1)) ≤ ⟨k, by omega⟩ by
          change k - 1 ≤ k; omega))
      have ho_le : H.optIdx (H.floorIdx (Z ⟨k, by omega⟩)) ≤
          H.optIdx (H.floorIdx (Z ⟨k + 1, by omega⟩)) :=
        H.optIdx_strictMono.monotone (H.floorIdx_mono hZk_nonneg
          (hZ_mono.monotone (show (⟨k, by omega⟩ : Fin (q + 1)) ≤ ⟨k + 1, by omega⟩ from Nat.le_succ k)))
      rw [max_eq_right (sub_nonneg.2 hcur_le_tk), max_eq_right hcur_le_tk, max_eq_right ho_le]
      have hphase_k := H.phase_cost_le hI hZk_nonneg (H.invOpt_nonneg hI _)
        (Or.inl (H.invOpt_spec hI hZk_nonneg hZk_ltL.le).2.2.le)
      rw [(H.invOpt_spec hI hZk_nonneg hZk_ltL.le).2.2,
          max_eq_left (H.L_floorIdx_le hZk_nonneg)] at hphase_k
      have hcur_nonneg : 0 ≤ H.invOpt hI (Z ⟨k - 1, by omega⟩) := H.invOpt_nonneg hI _
      have hrmul : I.r (H.optIdx (H.floorIdx (Z ⟨k, by omega⟩))) *
          (H.invOpt hI (Z ⟨k, by omega⟩) - H.invOpt hI (Z ⟨k - 1, by omega⟩)) ≤
          I.r (H.optIdx (H.floorIdx (Z ⟨k, by omega⟩))) * H.invOpt hI (Z ⟨k, by omega⟩) := by
        have := mul_nonneg (hI.2.2.2.2 (H.optIdx (H.floorIdx (Z ⟨k, by omega⟩)))) hcur_nonneg
        linarith
      simp only [hm_ne0, ↓reduceIte] at hih ⊢
      linarith

/-- **Universal Target-Schedule Cost Bound:**
Given any strictly increasing target sequence `Z : Fin (q + 1) → ℝ` with
`0 < Z 0 < H.L 1` and `H.L (Fin.last H.len) ≤ Z (Fin.last q)`, let `p ≤ q` be the first
index with `H.L (Fin.last H.len) ≤ Z ⟨p, _⟩`. Then for every `T ≥ 0` and the unique phase
`m ≤ p` containing `y = optCost I T`:
- If `y < Z 0`, `algCost I (H.targetSchedule hI Z p hp) T ≤ y`.
- If `1 ≤ m ≤ p`, `algCost I (H.targetSchedule hI Z p hp) T ≤ (∑ j < m, Z j) + max y (H.floorLevel (Z m))`. -/
theorem EssentialHull.algCost_targetSchedule_le {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {q : ℕ} {Z : Fin (q + 1) → ℝ}
    (hZ0 : 0 < Z 0) (hZ_mono : StrictMono Z)
    (hZ0_lt_L1 : Z 0 < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩)
    (p : ℕ) (hp : p ≤ q)
    (hp_lt : ∀ j : ℕ, (hj : j < p) → Z ⟨j, by omega⟩ < H.L (Fin.last H.len))
    (hp_top : H.L (Fin.last H.len) ≤ Z ⟨p, by omega⟩)
    (T : ℝ) (hT : 0 ≤ T) (m : ℕ) (hm_le_p : m ≤ p)
    (hm_upper : ∀ hmp : m < p, optCost I T < Z ⟨m, by omega⟩)
    (hm_lower : ∀ hm0 : 0 < m, Z ⟨m - 1, by omega⟩ ≤ optCost I T) :
    algCost I (H.targetSchedule hI Z p hp) T ≤
      (∑ j ∈ Finset.Ico 0 m, if hj : j ≤ q then Z ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
      (if m = 0 then optCost I T else max (optCost I T) (H.floorLevel (Z ⟨m, by omega⟩))) := by
  have h := algCostAux_targetStepsFrom_le hI H hZ0 hZ_mono hZ0_lt_L1 p hp hp_lt hp_top
    T hT m hm_le_p hm_upper hm_lower 0 (Nat.zero_le m)
  simp only [↓reduceDIte, hI.1, zero_add] at h
  exact h

/-- When `optCost I T < H.L 1` and every target up to the stopping phase `m` satisfies
`Z m < H.L 1`, every bought option before `T` is option `0` (`b 0 = 0`, `r 0 = 1`),
so `algCost I (targetSchedule) T = optCost I T`. -/
lemma algCostAux_all_zero_opts {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (T : ℝ) (steps : List (ℝ × Fin (n + 1))) :
    ∀ curTime : ℝ, curTime ≤ T →
      (∀ e ∈ steps, curTime ≤ e.1) →
      steps.Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ e ∈ steps, e.1 ≤ T → e.2 = 0) →
      algCostAux I T curTime 0 steps = T - curTime := by
  induction steps with
  | nil =>
    intro curTime hcurT _ _ _
    simp only [algCostAux, hI.2.1, one_mul, max_eq_right (sub_nonneg.2 hcurT)]
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime hcurT hall hpw hzero
    rw [List.pairwise_cons] at hpw
    have hcur_le_t : curTime ≤ t := hall (t, o) (List.mem_cons_self ..)
    simp only [algCostAux]
    split_ifs with htT
    · have ho0 : o = 0 := hzero (t, o) (List.mem_cons_self ..) htT
      subst ho0
      rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t, max_self,
          hI.1, hI.2.1, one_mul, add_zero]
      have hih := ih t htT (fun e he => hpw.1 e he) hpw.2
        (fun e he het => hzero e (List.mem_cons_of_mem _ he) het)
      linarith
    · rw [hI.2.1, one_mul, max_eq_right (sub_nonneg.2 hcurT)]

theorem EssentialHull.algCost_targetSchedule_eq_opt_of_lt_L1 {n : ℕ} {I : MSSRInstance n}
    (hI : I.Valid) (H : EssentialHull I) {q : ℕ} {Z : Fin (q + 1) → ℝ}
    (hZ0 : 0 < Z 0) (hZ_mono : StrictMono Z)
    (p : ℕ) (hp : p ≤ q)
    (hp_lt : ∀ j : ℕ, (hj : j < p) → Z ⟨j, by omega⟩ < H.L (Fin.last H.len))
    (T : ℝ) (hT : 0 ≤ T)
    (hT_small : optCost I T < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩)
    (hno_buy : ∀ j : ℕ, (hj : j < p) → Z ⟨j, by omega⟩ ≤ optCost I T →
      Z ⟨j + 1, by omega⟩ < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩) :
    algCost I (H.targetSchedule hI Z p hp) T = optCost I T := by
  have hval := H.targetSchedule_valid hI hZ_mono p hp
  have hzero : ∀ e ∈ (H.targetSchedule hI Z p hp).steps, e.1 ≤ T → e.2 = 0 := by
    intro e he het
    have hmem : ∃ j : ℕ, ∃ hj : j < p,
        e = (H.invOpt hI (Z ⟨j, by omega⟩), H.optIdx (H.floorIdx (Z ⟨j + 1, by omega⟩))) := by
      have aux : ∀ k : ℕ, ∀ x ∈ H.targetStepsFrom hI Z p hp k,
          ∃ j : ℕ, ∃ hj : j < p,
            x = (H.invOpt hI (Z ⟨j, by omega⟩), H.optIdx (H.floorIdx (Z ⟨j + 1, by omega⟩))) := by
        intro k
        induction hrem : p - k generalizing k with
        | zero =>
          have hnot : ¬ k < p := by omega
          intro x hx
          rw [EssentialHull.targetStepsFrom] at hx
          simp only [hnot, ↓reduceDIte] at hx
          exact False.elim (List.not_mem_nil hx)
        | succ rem ih =>
          have hk : k < p := by omega
          intro x hx
          rw [EssentialHull.targetStepsFrom] at hx
          simp only [hk, ↓reduceDIte] at hx
          rcases List.mem_cons.1 hx with rfl | htl
          · exact ⟨k, hk, rfl⟩
          · exact ih (k + 1) (by omega) x htl
      exact aux 0 e he
    rcases hmem with ⟨j, hj, rfl⟩
    have hZj0 : 0 ≤ Z ⟨j, by omega⟩ := le_trans hZ0.le (hZ_mono.monotone (Fin.zero_le _))
    have hZj_le : Z ⟨j, by omega⟩ ≤ optCost I T :=
      (H.invOpt_le_iff hI hT hZj0 (hp_lt j hj).le).1 het
    have hZj1_lt : Z ⟨j + 1, by omega⟩ < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ :=
      hno_buy j hj hZj_le
    have hfl0 : H.floorIdx (Z ⟨j + 1, by omega⟩) = 0 := by
      by_contra hne
      have hge1 : (⟨1, Nat.succ_le_succ H.hlen_pos⟩ : Fin (H.len + 1)) ≤
          H.floorIdx (Z ⟨j + 1, by omega⟩) := by
        have hpos : 0 < (H.floorIdx (Z ⟨j + 1, by omega⟩)).val :=
          Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        exact hpos
      have hLle := H.L_strictMono.monotone hge1
      have hZj1_0 : 0 ≤ Z ⟨j + 1, by omega⟩ := le_trans hZ0.le (hZ_mono.monotone (Fin.zero_le _))
      have hLfl := H.L_floorIdx_le hZj1_0
      unfold EssentialHull.floorLevel at hLfl
      linarith
    simp only [hfl0, H.optIdx_zero]
  have h1 := algCostAux_all_zero_opts hI T (H.targetSchedule hI Z p hp).steps 0 hT hval.1 hval.2 hzero
  rw [sub_zero] at h1
  unfold algCost
  rw [h1]
  let j0 : Fin H.len := ⟨0, H.hlen_pos⟩
  have hT_le_τ1 : T ≤ H.τ j0.succ := by
    by_contra hgt
    push Not at hgt
    have hmono := optCost_mono hI hgt.le
    rw [← H.L_eq] at hmono
    have hL1 : H.L j0.succ = H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := rfl
    linarith
  have hseg := H.seg_opt j0 T (H.τ_zero.symm ▸ hT) hT_le_τ1
  have hopt0 : H.optIdx j0.castSucc = 0 := H.optIdx_zero
  rw [hopt0, hI.1, hI.2.1, zero_add, one_mul] at hseg
  exact hseg.symm

end MultislopeSki


end
