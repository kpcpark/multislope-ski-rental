module

public import MultislopeSki.RandUpper
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 5: Randomized Level-Bidding Characterization & Power-Down Transfer (`MultislopeSki/RandChar.lean`)

Proves Main Theorem 2 Part A (resolving Meng §7's open problem on whether the randomized
competitive ratio admits a Theorem 5.4 characterization):
1. Level-bidding infrastructure: shift invariance, `y ≤ lbCost`, tail dominance (`y > d_{n-1}`),
   and exact universe monotonicity `wRand m ≤ wRand n` (`1 ≤ m ≤ n`).
2. Forward bound (`cRandInst I ≤ wRandUniv U_H ≤ wRand n`): every randomized level-bidding
   strategy on the essential-hull universe `U_H` maps pointwise to a valid MSSR schedule on `I`.
3. Reverse bound (`wRandUniv U - ε ≤ cRandInst (scaleSepInst U λ)`): pointwise scale-separated
   extraction evaluated at the `ω`-independent shifted time `t'(y) = τ_I((1 + √λ) y)`,
   establishing `vRand n = wRand n` for all `n ≥ 1`.

Classical `vRand 1 = wRand 1 = e / (e - 1)` and general directed (quasi-metric) power-down transfer
`pdRand n = vRand n` are proved in the companion leaf `MultislopeSki/RandCharExt.lean`.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Basic Level-Bidding Infrastructure & Universe Monotonicity -/

lemma lbCostAux_add_acc {n : ℕ} (U : OBUniverse n) (acc c y : ℝ) :
    ∀ steps : List (ℝ × Fin n),
      lbCostAux U (acc + c) y steps = c + lbCostAux U acc y steps
  | [] => by simp [lbCostAux]; ring
  | [(yk, ak)] => by
    simp only [lbCostAux]
    split_ifs <;> ring
  | (yk, ak) :: (yNext, aNext) :: rest => by
    simp only [lbCostAux]
    split_ifs
    · ring
    · ring
    · have h := lbCostAux_add_acc U (acc + yk) c y ((yNext, aNext) :: rest)
      have heq : acc + c + yk = acc + yk + c := by ring
      rw [heq, h]

lemma lbCostAux_eq_acc_add {n : ℕ} (U : OBUniverse n) (acc y : ℝ) (steps : List (ℝ × Fin n)) :
    lbCostAux U acc y steps = acc + lbCostAux U 0 y steps := by
  have h := lbCostAux_add_acc U 0 acc y steps
  simpa using h

lemma lbStepsValid_pos_all {n : ℕ} {U : OBUniverse n} (hU : U.Valid) :
    ∀ (prev : Option (Fin n)) (steps : List (ℝ × Fin n)),
      lbStepsValid U prev steps → ∀ e ∈ steps, 0 < e.1 := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro h; cases prev <;> simp [lbStepsValid] at h
  | cons hd tl ih =>
    rcases hd with ⟨yk, ak⟩
    cases tl with
    | nil =>
      cases prev with
      | none =>
        intro h e he
        simp only [List.mem_singleton] at he
        subst he
        exact h.1
      | some p =>
        intro h e he
        simp only [List.mem_singleton] at he
        subst he
        exact lt_of_lt_of_le (hU.1 p) h.2.1
    | cons hd2 tl2 =>
      cases prev with
      | none =>
        intro h e he
        rcases List.mem_cons.1 he with rfl | hmem
        · exact h.1
        · exact ih (some ak) h.2.2 e hmem
      | some p =>
        intro h e he
        rcases List.mem_cons.1 he with rfl | hmem
        · exact lt_of_lt_of_le (hU.1 p) h.2.1
        · exact ih (some ak) h.2.2.2 e hmem

lemma lbStepsValid_le_last {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    ∀ (prev : Option (Fin n)) (steps : List (ℝ × Fin n)),
      lbStepsValid U prev steps →
      ∀ e ∈ steps, e.1 ≤ U.d ⟨n - 1, by omega⟩ := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro h; cases prev <;> simp [lbStepsValid] at h
  | cons hd tl ih =>
    rcases hd with ⟨yk, ak⟩
    cases tl with
    | nil =>
      cases prev with
      | none =>
        intro h e he
        simp only [List.mem_singleton] at he
        subst he
        have h0 : yk ≤ U.d ⟨0, by omega⟩ := h.2.1 (by omega)
        exact le_trans h0 (hU.2.monotone (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from Nat.zero_le _))
      | some p =>
        intro h e he
        simp only [List.mem_singleton] at he
        subst he
        have hp1 : p.val + 1 < n := by
          have h1 : p.val < ak.val := h.1
          have h2 : ak.val + 1 = n := h.2.2.2
          omega
        have hle := h.2.2.1 hp1
        exact le_trans hle (hU.2.monotone (show (⟨p.val + 1, hp1⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
          change p.val + 1 ≤ n - 1; omega))
    | cons hd2 tl2 =>
      cases prev with
      | none =>
        intro h e he
        rcases List.mem_cons.1 he with rfl | hmem
        · have h0 : yk ≤ U.d ⟨0, by omega⟩ := h.2.1 (by omega)
          exact le_trans h0 (hU.2.monotone (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from Nat.zero_le _))
        · exact ih (some ak) h.2.2 e hmem
      | some p =>
        intro h e he
        rcases List.mem_cons.1 he with rfl | hmem
        · have hp1 : p.val + 1 < n := by
            have h1 : p.val < ak.val := h.1
            have h2 : ak.val < n := ak.isLt
            omega
          have hle := h.2.2.1 hp1
          exact le_trans hle (hU.2.monotone (show (⟨p.val + 1, hp1⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
            change p.val + 1 ≤ n - 1; omega))
        · exact ih (some ak) h.2.2.2 e hmem

lemma lbCostAux_ge_acc_add_y {n : ℕ} (U : OBUniverse n) (acc y : ℝ) :
    ∀ steps : List (ℝ × Fin n),
      (∀ e ∈ steps, 0 ≤ e.1) → acc + y ≤ lbCostAux U acc y steps
  | [], _ => le_rfl
  | [(yk, ak)], hall => by
    simp only [lbCostAux]
    split_ifs
    · exact le_rfl
    · have hyk : 0 ≤ yk := hall (yk, ak) (List.mem_singleton.2 rfl)
      linarith [le_max_left y (U.d ak)]
  | (yk, ak) :: (yNext, aNext) :: rest, hall => by
    have hyk : 0 ≤ yk := hall (yk, ak) (List.mem_cons_self ..)
    simp only [lbCostAux]
    split_ifs
    · exact le_rfl
    · linarith [le_max_left y (U.d ak)]
    · have hih := lbCostAux_ge_acc_add_y U (acc + yk) y ((yNext, aNext) :: rest)
        (fun e he => hall e (List.mem_cons_of_mem _ he))
      linarith

lemma y_le_lbCost {n : ℕ} {U : OBUniverse n} (hU : U.Valid) {steps : List (ℝ × Fin n)}
    (hval : lbStepsValid U none steps) (y : ℝ) :
    y ≤ lbCost U steps y := by
  have h := lbCostAux_ge_acc_add_y U 0 y steps (fun e he => (lbStepsValid_pos_all hU none steps hval e he).le)
  simpa [lbCost] using h

lemma one_le_of_isRandLBCompetitive {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    {μ : RandLBStrat n} {R : ℝ} (hR : IsRandLBCompetitive U μ R) : 1 ≤ R := by
  have h1 : (1 : ℝ) ≤ randLBCost U μ 1 := by
    unfold randLBCost
    calc (1 : ℝ) = ∑ j : Fin μ.m, μ.weights j * 1 := by rw [← Finset.sum_mul, hR.1.2.1, one_mul]
      _ ≤ ∑ j : Fin μ.m, μ.weights j * lbCost U (μ.strats j) 1 :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (y_le_lbCost hU (hR.1.2.2 j) 1) (hR.1.1 j)
  have h2 := hR.2 1 zero_lt_one
  linarith

lemma wRandUniv_bddBelow {n : ℕ} {U : OBUniverse n} (hU : U.Valid) :
    BddBelow { R : ℝ | ∃ μ : RandLBStrat n, IsRandLBCompetitive U μ R } :=
  ⟨1, fun _ ⟨_, hR⟩ => one_le_of_isRandLBCompetitive hU hR⟩

lemma wRandUniv_nonempty {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    { R : ℝ | ∃ μ : RandLBStrat n, IsRandLBCompetitive U μ R }.Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let μ : RandLBStrat n := ⟨1, fun _ => 1, fun _ => [(U.d i0, iLast)]⟩
  refine ⟨1 + U.d iLast / U.d i0, μ, ?_, ?_⟩
  · refine ⟨fun _ => zero_le_one, by simp [μ], fun _ => ?_⟩
    exact ⟨hU.1 i0, fun _ => le_rfl, by simp [iLast]; omega⟩
  · intro y hy
    simp only [randLBCost, μ, Finset.univ_unique, Finset.sum_singleton, one_mul, lbCost, lbCostAux,
      zero_add]
    have hd0 : 0 < U.d i0 := hU.1 i0
    have hdL : 0 < U.d iLast := hU.1 iLast
    split_ifs with hlt
    · have hdiv : 0 ≤ U.d iLast / U.d i0 := by positivity
      nlinarith
    · push Not at hlt
      have hmax : max y (U.d iLast) ≤ (U.d iLast / U.d i0) * y := by
        apply max_le
        · have hle : U.d i0 ≤ U.d iLast := hU.2.monotone (show i0 ≤ iLast from Nat.zero_le _)
          have h1 : 1 ≤ U.d iLast / U.d i0 := (one_le_div hd0).2 hle
          nlinarith
        · rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
          nlinarith
      linarith

/-- For any `y ≥ U.d (n - 1)`, `lbCostAux` evaluates to `(acc + ∑ y_k) + y`. -/
lemma lbCostAux_ge_last {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    (acc y : ℝ) (hy : U.d ⟨n - 1, by omega⟩ ≤ y) :
    ∀ (prev : Option (Fin n)) (steps : List (ℝ × Fin n)),
      lbStepsValid U prev steps →
      lbCostAux U acc y steps = acc + (steps.map Prod.fst).sum + y := by
  intro prev steps
  induction steps generalizing prev acc with
  | nil => intro h; cases prev <;> simp [lbStepsValid] at h
  | cons hd tl ih =>
    rcases hd with ⟨yk, ak⟩
    cases tl with
    | nil =>
      intro hval
      have hyk_le : yk ≤ U.d ⟨n - 1, by omega⟩ :=
        lbStepsValid_le_last hn hU prev [(yk, ak)] hval (yk, ak) (List.mem_singleton.2 rfl)
      have hnot : ¬ y < yk := not_lt_of_ge (le_trans hyk_le hy)
      have hak_eq : ak = ⟨n - 1, by omega⟩ := by
        cases prev with
        | none => exact Fin.ext (by have := hval.2.2; change ak.val = n - 1; omega)
        | some p => exact Fin.ext (by have := hval.2.2.2; change ak.val = n - 1; omega)
      simp only [lbCostAux, hnot, ↓reduceIte, hak_eq, max_eq_left hy, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
    | cons hd2 tl2 =>
      rcases hd2 with ⟨yNext, aNext⟩
      intro hval
      have hle_all := lbStepsValid_le_last hn hU prev ((yk, ak) :: (yNext, aNext) :: tl2) hval
      have hnot1 : ¬ y < yk := not_lt_of_ge (le_trans (hle_all _ (List.mem_cons_self ..)) hy)
      have hnot2 : ¬ y < yNext :=
        not_lt_of_ge (le_trans (hle_all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hy)
      have htl_val : lbStepsValid U (some ak) ((yNext, aNext) :: tl2) := by
        cases prev with
        | none => exact hval.2.2
        | some p => exact hval.2.2.2
      simp only [lbCostAux, hnot1, hnot2, ↓reduceIte]
      rw [ih (acc + yk) (some ak) htl_val]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- Tail dominance: to verify `IsRandLBCompetitive U μ R`, it suffices to check `0 < y ≤ d_{n-1}`. -/
lemma isRandLBCompetitive_of_le_last {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {μ : RandLBStrat n} (hμ : μ.Valid U) {R : ℝ}
    (hbound : ∀ y : ℝ, 0 < y → y ≤ U.d ⟨n - 1, by omega⟩ → randLBCost U μ y ≤ R * y) :
    IsRandLBCompetitive U μ R := by
  refine ⟨hμ, fun y hy => ?_⟩
  let dLast := U.d ⟨n - 1, by omega⟩
  have hdL : 0 < dLast := hU.1 ⟨n - 1, by omega⟩
  by_cases hle : y ≤ dLast
  · exact hbound y hy hle
  · push Not at hle
    have hR_ge1 : 1 ≤ R := by
      have h1 : dLast ≤ randLBCost U μ dLast := by
        unfold randLBCost
        calc dLast = ∑ j : Fin μ.m, μ.weights j * dLast := by
              rw [← Finset.sum_mul, hμ.2.1, one_mul]
          _ ≤ ∑ j : Fin μ.m, μ.weights j * lbCost U (μ.strats j) dLast :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (y_le_lbCost hU (hμ.2.2 j) dLast) (hμ.1 j)
      have h2 := hbound dLast hdL le_rfl
      nlinarith
    have hdiff : randLBCost U μ y - randLBCost U μ dLast = y - dLast := by
      unfold randLBCost
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin μ.m,
          μ.weights j * lbCost U (μ.strats j) y - μ.weights j * lbCost U (μ.strats j) dLast =
            μ.weights j * (y - dLast) := by
        intro j
        unfold lbCost
        rw [lbCostAux_ge_last hn hU 0 y hle.le none (μ.strats j) (hμ.2.2 j),
            lbCostAux_ge_last hn hU 0 dLast le_rfl none (μ.strats j) (hμ.2.2 j)]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, hμ.2.1, one_mul]
    have hAtLast := hbound dLast hdL le_rfl
    nlinarith

/-- Truncate a level-bidding strategy on an `n`-element extension universe `U'` to its
`m`-element prefix `U` (`1 ≤ m ≤ n`). -/
def truncLBSteps (m : ℕ) (hm : 1 ≤ m) {n : ℕ} : List (ℝ × Fin n) → List (ℝ × Fin m)
  | [] => []
  | (y, a) :: rest =>
    if h : a.val < m - 1 then
      (y, ⟨a.val, by omega⟩) :: truncLBSteps m hm rest
    else
      [(y, ⟨m - 1, by omega⟩)]

lemma truncLBSteps_valid {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {U : OBUniverse m} {U' : OBUniverse n}
    (hagree : ∀ i : Fin m, U'.d ⟨i.val, by omega⟩ = U.d i) :
    ∀ (prev : Option (Fin n)) (steps : List (ℝ × Fin n)),
      lbStepsValid U' prev steps →
      (∀ p, prev = some p → p.val < m - 1) →
      lbStepsValid U (prev.map fun p => ⟨min p.val (m - 1), by omega⟩) (truncLBSteps m hm steps) := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro h; cases prev <;> simp [lbStepsValid] at h
  | cons hd tl ih =>
    rcases hd with ⟨yk, ak⟩
    intro hval hprev
    cases tl with
    | nil =>
      have hak_last : ak.val + 1 = n := by
        cases prev with
        | none => exact hval.2.2
        | some p => exact hval.2.2.2
      have hnot : ¬ ak.val < m - 1 := by omega
      simp only [truncLBSteps, hnot, ↓reduceDIte]
      cases prev with
      | none =>
        simp only [Option.map_none, lbStepsValid]
        refine ⟨hval.1, fun _ => ?_, by omega⟩
        have h0 := hval.2.1 (by omega)
        have ha0 := hagree ⟨0, by omega⟩
        simpa [ha0] using h0
      | some p =>
        have hp_lt : p.val < m - 1 := hprev p rfl
        simp only [Option.map_some, lbStepsValid, min_eq_left hp_lt.le]
        refine ⟨show p.val < m - 1 from hp_lt, ?_, fun h1 => ?_, by omega⟩
        · have := hval.2.1
          have ha := hagree ⟨p.val, by omega⟩
          simpa [ha] using this
        · have h1' : p.val + 1 < n := by omega
          have := hval.2.2.1 h1'
          have ha := hagree ⟨p.val + 1, h1⟩
          simpa [ha] using this
    | cons hd2 tl2 =>
      by_cases hak : ak.val < m - 1
      · rw [truncLBSteps]
        simp only [hak, ↓reduceDIte]
        have htl_val : lbStepsValid U' (some ak) (hd2 :: tl2) := by
          cases prev with
          | none => exact hval.2.2
          | some p => exact hval.2.2.2
        have hih := ih (some ak) htl_val (fun p hp => by cases hp; exact hak)
        simp only [Option.map_some, min_eq_left hak.le] at hih
        have htl_ne : truncLBSteps m hm (hd2 :: tl2) ≠ [] := by
          rcases hd2 with ⟨y2, a2⟩
          rw [truncLBSteps]
          split_ifs <;> simp
        cases htr : truncLBSteps m hm (hd2 :: tl2) with
        | nil => exact False.elim (htl_ne htr)
        | cons x xs =>
          rw [htr] at hih
          cases prev with
          | none =>
            simp only [Option.map_none, lbStepsValid]
            refine ⟨hval.1, fun _ => ?_, hih⟩
            have h0 := hval.2.1 (by omega)
            have ha0 := hagree ⟨0, by omega⟩
            simpa [ha0] using h0
          | some p =>
            have hp_lt : p.val < m - 1 := hprev p rfl
            simp only [Option.map_some, lbStepsValid, min_eq_left hp_lt.le]
            refine ⟨hval.1, ?_, fun h1 => ?_, hih⟩
            · have := hval.2.1
              have ha := hagree ⟨p.val, by omega⟩
              simpa [ha] using this
            · have h1' : p.val + 1 < n := by omega
              have := hval.2.2.1 h1'
              have ha := hagree ⟨p.val + 1, h1⟩
              simpa [ha] using this
      · simp only [truncLBSteps, hak, ↓reduceDIte]
        cases prev with
        | none =>
          simp only [Option.map_none, lbStepsValid]
          refine ⟨hval.1, fun _ => ?_, by omega⟩
          have h0 := hval.2.1 (by omega)
          have ha0 := hagree ⟨0, by omega⟩
          simpa [ha0] using h0
        | some p =>
          have hp_lt : p.val < m - 1 := hprev p rfl
          simp only [Option.map_some, lbStepsValid, min_eq_left hp_lt.le]
          refine ⟨show p.val < m - 1 from hp_lt, ?_, fun h1 => ?_, by omega⟩
          · have := hval.2.1
            have ha := hagree ⟨p.val, by omega⟩
            simpa [ha] using this
          · have h1' : p.val + 1 < n := by omega
            have := hval.2.2.1 h1'
            have ha := hagree ⟨p.val + 1, h1⟩
            simpa [ha] using this

lemma lbCostAux_truncLBSteps_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {U : OBUniverse m} {U' : OBUniverse n} (hU' : U'.Valid)
    (hagree : ∀ i : Fin m, U'.d ⟨i.val, by omega⟩ = U.d i)
    (acc y : ℝ) :
    ∀ (prev : Option (Fin n)) (steps : List (ℝ × Fin n)),
      lbStepsValid U' prev steps →
      lbCostAux U acc y (truncLBSteps m hm steps) ≤ lbCostAux U' acc y steps := by
  intro prev steps
  induction steps generalizing prev acc with
  | nil => intro h; cases prev <;> simp [lbStepsValid] at h
  | cons hd tl ih =>
    rcases hd with ⟨yk, ak⟩
    intro hval
    cases tl with
    | nil =>
      have hak_last : ak.val + 1 = n := by
        cases prev with
        | none => exact hval.2.2
        | some p => exact hval.2.2.2
      have hnot : ¬ ak.val < m - 1 := by omega
      simp only [truncLBSteps, hnot, ↓reduceDIte, lbCostAux]
      split_ifs
      · exact le_rfl
      · have hdle : U.d ⟨m - 1, by omega⟩ ≤ U'.d ak := by
          rw [← hagree ⟨m - 1, by omega⟩]
          exact hU'.2.monotone (show (⟨m - 1, by omega⟩ : Fin n) ≤ ak by
            change m - 1 ≤ ak.val; omega)
        linarith [max_le_max_left y hdle]
    | cons hd2 tl2 =>
      rcases hd2 with ⟨yNext, aNext⟩
      have htl_val : lbStepsValid U' (some ak) ((yNext, aNext) :: tl2) := by
        cases prev with
        | none => exact hval.2.2
        | some p => exact hval.2.2.2
      by_cases hak : ak.val < m - 1
      · rw [truncLBSteps]
        simp only [hak, ↓reduceDIte]
        have hhead : ∃ a2', ∃ rest',
            truncLBSteps m hm ((yNext, aNext) :: tl2) = (yNext, a2') :: rest' := by
          rw [truncLBSteps]
          split_ifs
          · exact ⟨_, _, rfl⟩
          · exact ⟨_, _, rfl⟩
        rcases hhead with ⟨a2', rest', htr⟩
        rw [htr]
        simp only [lbCostAux]
        split_ifs
        · exact le_rfl
        · have ha : U.d ⟨ak.val, by omega⟩ = U'.d ak := (hagree ⟨ak.val, by omega⟩).symm
          rw [ha]
        · rw [← htr]
          exact ih (acc + yk) (some ak) htl_val
      · simp only [truncLBSteps, hak, ↓reduceDIte, lbCostAux]
        split_ifs with h1 h2
        · exact le_rfl
        · have hdle : U.d ⟨m - 1, by omega⟩ ≤ U'.d ak := by
            rw [← hagree ⟨m - 1, by omega⟩]
            exact hU'.2.monotone (show (⟨m - 1, by omega⟩ : Fin n) ≤ ak by
              change m - 1 ≤ ak.val; omega)
          linarith [max_le_max_left y hdle]
        · push Not at h2
          have hd_le_yNext : U'.d ak ≤ yNext := by
            cases tl2 with
            | nil => exact htl_val.2.1
            | cons _ _ => exact htl_val.2.1
          have hd_le_y : U.d ⟨m - 1, by omega⟩ ≤ y := by
            rw [← hagree ⟨m - 1, by omega⟩]
            have h1' : U'.d ⟨m - 1, by omega⟩ ≤ U'.d ak :=
              hU'.2.monotone (show (⟨m - 1, by omega⟩ : Fin n) ≤ ak by
                change m - 1 ≤ ak.val; omega)
            linarith
          rw [max_eq_left hd_le_y]
          exact lbCostAux_ge_acc_add_y U' (acc + yk) y ((yNext, aNext) :: tl2)
            (fun e he => (lbStepsValid_pos_all hU' (some ak) _ htl_val e he).le)

/-- Prefix monotonicity of `wRandUniv`: extending `U` with larger thresholds never decreases
the optimal randomized level-bidding ratio. -/
lemma wRandUniv_le_extension {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {U : OBUniverse m} (hU : U.Valid) {U' : OBUniverse n} (hU' : U'.Valid)
    (hagree : ∀ i : Fin m, U'.d ⟨i.val, by omega⟩ = U.d i) :
    wRandUniv U ≤ wRandUniv U' := by
  apply le_csInf (wRandUniv_nonempty (by omega) hU')
  rintro R ⟨μ', hμ'⟩
  let μ : RandLBStrat m := ⟨μ'.m, μ'.weights, fun j => truncLBSteps m hm (μ'.strats j)⟩
  have hμ_comp : IsRandLBCompetitive U μ R := by
    refine ⟨⟨hμ'.1.1, hμ'.1.2.1, fun j => ?_⟩, ?_⟩
    · have hv := truncLBSteps_valid hm hmn hagree none (μ'.strats j) (hμ'.1.2.2 j) (by simp)
      simpa using hv
    · intro y hy
      calc randLBCost U μ y
          = ∑ j : Fin μ'.m, μ'.weights j * lbCost U (truncLBSteps m hm (μ'.strats j)) y := rfl
        _ ≤ ∑ j : Fin μ'.m, μ'.weights j * lbCost U' (μ'.strats j) y :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left
              (lbCostAux_truncLBSteps_le hm hmn hU' hagree 0 y none (μ'.strats j) (hμ'.1.2.2 j))
              (hμ'.1.1 j)
        _ = randLBCost U' μ' y := rfl
        _ ≤ R * y := hμ'.2 y hy
  exact csInf_le (wRandUniv_bddBelow hU) ⟨μ, hμ_comp⟩

/-! ### 2. Forward Bound: `cRandInst I ≤ wRandUniv U_H` via Essential Hull -/

/-- Essential-hull bidding universe `U_H.d i = H.L (i + 1)` of size `H.len`. -/
noncomputable def EssentialHull.toOBUniverse {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I) :
    OBUniverse H.len where
  d := fun i => H.L i.succ

lemma EssentialHull.toOBUniverse_valid {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I) :
    H.toOBUniverse.Valid := by
  refine ⟨fun i => ?_, fun a b hab => ?_⟩
  · have hlt : (0 : Fin (H.len + 1)) < i.succ := Fin.succ_pos i
    change 0 < H.L i.succ
    linarith [H.L_zero, H.L_strictMono hlt]
  · exact H.L_strictMono (Fin.succ_lt_succ_iff.2 hab)

/-- Convert a pure level-bidding strategy on `H.toOBUniverse` to a deterministic MSSR schedule. -/
noncomputable def schedStepsOfLB {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (H : EssentialHull I) :
    List (ℝ × Fin H.len) → List (ℝ × Fin (n + 1))
  | [] => []
  | (yk, ak) :: rest => (H.invOpt hI yk, H.optIdx ak.succ) :: schedStepsOfLB hI H rest

noncomputable def schedOfLB {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (H : EssentialHull I)
    (steps : List (ℝ × Fin H.len)) : Schedule n where
  steps := schedStepsOfLB hI H steps

lemma lbStepsValid_pairwise_le {n : ℕ} {U : OBUniverse n} (hU : U.Valid) :
    ∀ (prev : Option (Fin n)) (steps : List (ℝ × Fin n)),
      lbStepsValid U prev steps →
      (∀ p, prev = some p → ∀ e ∈ steps, U.d p ≤ e.1) ∧
      steps.Pairwise (fun a b => a.1 ≤ b.1) := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro h; cases prev <;> simp [lbStepsValid] at h
  | cons hd tl ih =>
    rcases hd with ⟨yk, ak⟩
    intro hval
    cases tl with
    | nil =>
      refine ⟨fun p hp e he => ?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_singleton] at he
      subst he; subst hp
      exact hval.2.1
    | cons hd2 tl2 =>
      have htl_val : lbStepsValid U (some ak) (hd2 :: tl2) := by
        cases prev with
        | none => exact hval.2.2
        | some p => exact hval.2.2.2
      obtain ⟨hge, hpw⟩ := ih (some ak) htl_val
      have hyk_le_ak : yk ≤ U.d ak := by
        cases prev with
        | none =>
          have h0 : yk ≤ U.d ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) ak.isLt⟩ :=
            hval.2.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) ak.isLt)
          exact le_trans h0 (hU.2.monotone (Nat.zero_le ak.val))
        | some p =>
          have hp1 : p.val + 1 < n := by
            have : p.val < ak.val := hval.1; have := ak.isLt; omega
          have h1 := hval.2.2.1 hp1
          exact le_trans h1 (hU.2.monotone (show (⟨p.val + 1, hp1⟩ : Fin n) ≤ ak by
            change p.val + 1 ≤ ak.val; exact hval.1))
      refine ⟨fun p hp e he => ?_, ?_⟩
      · subst hp
        rcases List.mem_cons.1 he with rfl | hmem
        · exact hval.2.1
        · exact le_trans (hU.2.monotone (le_of_lt hval.1)) (hge ak rfl e hmem)
      · rw [List.pairwise_cons]
        exact ⟨fun e he => le_trans hyk_le_ak (hge ak rfl e he), hpw⟩

lemma schedOfLB_valid {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (H : EssentialHull I)
    {steps : List (ℝ × Fin H.len)} (hval : lbStepsValid H.toOBUniverse none steps) :
    (schedOfLB hI H steps).Valid := by
  have hpw := (lbStepsValid_pairwise_le H.toOBUniverse_valid none steps hval).2
  refine ⟨?_, ?_⟩
  · intro e he
    have aux : ∀ l : List (ℝ × Fin H.len), ∀ x ∈ schedStepsOfLB hI H l, 0 ≤ x.1 := by
      intro l
      induction l with
      | nil => intro x hx; simp [schedStepsOfLB] at hx
      | cons hd tl ih =>
        rcases hd with ⟨yk, ak⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hmem
        · exact H.invOpt_nonneg hI yk
        · exact ih x hmem
    exact aux steps e he
  · have aux : ∀ l : List (ℝ × Fin H.len), l.Pairwise (fun a b => a.1 ≤ b.1) →
        (schedStepsOfLB hI H l).Pairwise (fun a b => a.1 ≤ b.1) := by
      intro l
      induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons hd tl ih =>
        rcases hd with ⟨yk, ak⟩
        intro hp
        rw [List.pairwise_cons] at hp
        rw [schedStepsOfLB, List.pairwise_cons]
        refine ⟨fun x hx => ?_, ih hp.2⟩
        have hmem : ∃ e ∈ tl, x = (H.invOpt hI e.1, H.optIdx e.2.succ) := by
          clear hp ih
          induction tl with
          | nil => simp [schedStepsOfLB] at hx
          | cons hd2 tl2 ih2 =>
            rcases hd2 with ⟨y2, a2⟩
            rcases List.mem_cons.1 hx with rfl | hm
            · exact ⟨(y2, a2), List.mem_cons_self .., rfl⟩
            · obtain ⟨e, he, rfl⟩ := ih2 hm
              exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
        rcases hmem with ⟨e, he, rfl⟩
        exact H.invOpt_mono hI (hp.1 e he)
    exact aux steps hpw

private lemma algCostAux_schedStepsOfLB_le {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) (T : ℝ) (hT : 0 ≤ T) :
    ∀ (rest : List (ℝ × Fin H.len)) (prev : Option (Fin H.len)) (yk : ℝ) (ak : Fin H.len),
      lbStepsValid H.toOBUniverse prev ((yk, ak) :: rest) →
      yk ≤ optCost I T →
      I.b (H.optIdx ak.succ) +
        algCostAux I T (H.invOpt hI yk) (H.optIdx ak.succ) (schedStepsOfLB hI H rest) ≤
      lbCostAux H.toOBUniverse 0 (optCost I T) ((yk, ak) :: rest) - yk := by
  intro rest
  induction rest with
  | nil =>
    intro prev yk ak hval hyk_le
    have hyk_pos : 0 < yk :=
      lbStepsValid_pos_all H.toOBUniverse_valid prev [(yk, ak)] hval (yk, ak) (List.mem_singleton.2 rfl)
    have hyk_leL : yk ≤ H.L (Fin.last H.len) := by
      have hlen := H.hlen_pos
      have h1 := lbStepsValid_le_last hlen H.toOBUniverse_valid prev [(yk, ak)] hval (yk, ak)
        (List.mem_singleton.2 rfl)
      have hlast : (⟨H.len - 1, by omega⟩ : Fin H.len).succ = Fin.last H.len := by
        ext; simp only [Fin.val_succ, Fin.val_last]; omega
      simpa [EssentialHull.toOBUniverse, hlast] using h1
    have hak_last : ak.succ = Fin.last H.len := by
      have hlen := H.hlen_pos
      cases prev with
      | none => exact Fin.ext (by have := hval.2.2; simp only [Fin.val_succ, Fin.val_last]; exact this)
      | some p => exact Fin.ext (by have := hval.2.2.2; simp only [Fin.val_succ, Fin.val_last]; exact this)
    have hcur_le_T : H.invOpt hI yk ≤ T := (H.invOpt_le_iff hI hT hyk_pos.le hyk_leL).2 hyk_le
    have hcur_nn : 0 ≤ H.invOpt hI yk := H.invOpt_nonneg hI yk
    have hnot : ¬ optCost I T < yk := not_lt_of_ge hyk_le
    simp only [schedStepsOfLB, algCostAux, lbCostAux, hnot, ↓reduceIte, zero_add,
      max_eq_right (sub_nonneg.2 hcur_le_T), hak_last, H.optIdx_last]
    have hr_le : I.r (Fin.last n) * (T - H.invOpt hI yk) ≤ I.r (Fin.last n) * T := by
      have := mul_nonneg (hI.2.2.2.2 (Fin.last n)) hcur_nn
      linarith
    have htop : I.b (Fin.last n) + I.r (Fin.last n) * T ≤
        max (optCost I T) (H.L (Fin.last H.len)) := by
      by_cases hTτ : T ≤ H.τ (Fin.last H.len)
      · calc I.b (Fin.last n) + I.r (Fin.last n) * T
            ≤ I.b (Fin.last n) + I.r (Fin.last n) * H.τ (Fin.last H.len) := by
              linarith [mul_le_mul_of_nonneg_left hTτ (hI.2.2.2.2 (Fin.last n))]
          _ = H.L (Fin.last H.len) := by
              have hL := H.L_eq_line (Fin.last H.len)
              rw [H.optIdx_last] at hL; exact hL.symm
          _ ≤ max (optCost I T) (H.L (Fin.last H.len)) := le_max_right _ _
      · push Not at hTτ
        rw [← H.tail_opt T hTτ.le]
        exact le_max_left _ _
    have hd_eq : H.toOBUniverse.d ak = H.L (Fin.last H.len) := by
      simp [EssentialHull.toOBUniverse, hak_last]
    rw [hd_eq]
    linarith
  | cons hd2 tl2 ih =>
    rcases hd2 with ⟨yNext, aNext⟩
    intro prev yk ak hval hyk_le
    have htl_val : lbStepsValid H.toOBUniverse (some ak) ((yNext, aNext) :: tl2) := by
      cases prev with
      | none => exact hval.2.2
      | some p => exact hval.2.2.2
    have hle_all := lbStepsValid_le_last H.hlen_pos H.toOBUniverse_valid prev
      ((yk, ak) :: (yNext, aNext) :: tl2) hval
    have hlen := H.hlen_pos
    have hlast_eq : (⟨H.len - 1, by omega⟩ : Fin H.len).succ = Fin.last H.len := by
      ext; simp only [Fin.val_succ, Fin.val_last]; omega
    have hyk_pos : 0 < yk :=
      lbStepsValid_pos_all H.toOBUniverse_valid prev _ hval (yk, ak) (List.mem_cons_self ..)
    have hyk_leL : yk ≤ H.L (Fin.last H.len) := by
      have h1 := hle_all (yk, ak) (List.mem_cons_self ..)
      simpa [EssentialHull.toOBUniverse, hlast_eq] using h1
    have hyN_pos : 0 < yNext :=
      lbStepsValid_pos_all H.toOBUniverse_valid prev _ hval (yNext, aNext)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hyN_leL : yNext ≤ H.L (Fin.last H.len) := by
      have h1 := hle_all (yNext, aNext) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simpa [EssentialHull.toOBUniverse, hlast_eq] using h1
    have hak_lt : ak < aNext := by
      cases tl2 with
      | nil => exact htl_val.1
      | cons _ _ => exact htl_val.1
    have hak1_lt : ak.val + 1 < H.len := by
      have : ak.val < aNext.val := hak_lt; have := aNext.isLt; omega
    have hL_ak_le_yN : H.L ak.succ ≤ yNext := by
      cases tl2 with
      | nil => exact htl_val.2.1
      | cons _ _ => exact htl_val.2.1
    have hyN_le_L_succ : yNext ≤ H.L ⟨ak.val + 2, by omega⟩ := by
      have h1 : yNext ≤ H.toOBUniverse.d ⟨ak.val + 1, hak1_lt⟩ := by
        cases tl2 with
        | nil => exact htl_val.2.2.1 hak1_lt
        | cons _ _ => exact htl_val.2.2.1 hak1_lt
      simpa [EssentialHull.toOBUniverse] using h1
    have hyk_le_yN : yk ≤ yNext :=
      (lbStepsValid_pairwise_le H.toOBUniverse_valid prev _ hval).2 |>
        (fun hp => (List.pairwise_cons.1 hp).1 (yNext, aNext) (List.mem_cons_self ..))
    have hcur_le_T : H.invOpt hI yk ≤ T := (H.invOpt_le_iff hI hT hyk_pos.le hyk_leL).2 hyk_le
    have hcur_nn : 0 ≤ H.invOpt hI yk := H.invOpt_nonneg hI yk
    have hnot1 : ¬ optCost I T < yk := not_lt_of_ge hyk_le
    let jf : Fin H.len := ⟨ak.val + 1, hak1_lt⟩
    have hjf_cast : jf.castSucc = ak.succ := Fin.ext rfl
    have hjf_succ : jf.succ = ⟨ak.val + 2, by omega⟩ := Fin.ext rfl
    by_cases hltN : optCost I T < yNext
    · have hnotT : ¬ H.invOpt hI yNext ≤ T := by
        rw [H.invOpt_le_iff hI hT hyN_pos.le hyN_leL]; exact not_le_of_gt hltN
      simp only [schedStepsOfLB, algCostAux, lbCostAux, hnot1, hltN, hnotT, ↓reduceIte, zero_add,
        max_eq_right (sub_nonneg.2 hcur_le_T)]
      have hr_le : I.r (H.optIdx ak.succ) * (T - H.invOpt hI yk) ≤ I.r (H.optIdx ak.succ) * T := by
        have := mul_nonneg (hI.2.2.2.2 (H.optIdx ak.succ)) hcur_nn
        linarith
      have hseg_bound : I.b (H.optIdx ak.succ) + I.r (H.optIdx ak.succ) * T ≤
          max (optCost I T) (H.L ak.succ) := by
        by_cases hTτ : T ≤ H.τ ak.succ
        · calc I.b (H.optIdx ak.succ) + I.r (H.optIdx ak.succ) * T
              ≤ I.b (H.optIdx ak.succ) + I.r (H.optIdx ak.succ) * H.τ ak.succ := by
                linarith [mul_le_mul_of_nonneg_left hTτ (hI.2.2.2.2 (H.optIdx ak.succ))]
            _ = H.L ak.succ := (H.L_eq_line ak.succ).symm
            _ ≤ max (optCost I T) (H.L ak.succ) := le_max_right _ _
        · push Not at hTτ
          have hT_le_succ : T ≤ H.τ jf.succ := by
            by_contra hgt
            push Not at hgt
            have h1 := optCost_mono hI hgt.le
            rw [← H.L_eq, hjf_succ] at h1
            linarith
          have hseg := H.seg_opt jf T (hjf_cast.symm ▸ hTτ.le) hT_le_succ
          rw [hjf_cast] at hseg
          rw [← hseg]
          exact le_max_left _ _
      change _ ≤ yk + max (optCost I T) (H.L ak.succ) - yk
      linarith
    · push Not at hltN
      have htN_le_T : H.invOpt hI yNext ≤ T := (H.invOpt_le_iff hI hT hyN_pos.le hyN_leL).2 hltN
      have hcur_le_tN : H.invOpt hI yk ≤ H.invOpt hI yNext := H.invOpt_mono hI hyk_le_yN
      have ho_le : H.optIdx ak.succ ≤ H.optIdx aNext.succ :=
        H.optIdx_strictMono.monotone (Fin.succ_le_succ_iff.2 hak_lt.le)
      have hnot2 : ¬ optCost I T < yNext := not_lt_of_ge hltN
      simp only [schedStepsOfLB, algCostAux, lbCostAux, hnot1, hnot2, htN_le_T, ↓reduceIte,
        zero_add, max_eq_right (sub_nonneg.2 hcur_le_tN), max_eq_right hcur_le_tN,
        max_eq_right ho_le]
      have hih := ih (some ak) yNext aNext htl_val hltN
      have hsN := H.invOpt_spec hI hyN_pos.le hyN_leL
      have hτ1 : H.τ jf.castSucc ≤ H.invOpt hI yNext := by
        rw [hjf_cast]
        by_contra hlt
        push Not at hlt
        have h1 := H.optCost_strictMonoOn hI hsN.1 hlt (H.τ_strictMono.monotone (Fin.le_last _))
        rw [hsN.2.2, ← H.L_eq] at h1
        linarith
      have hτ2 : H.invOpt hI yNext ≤ H.τ jf.succ := by
        by_contra hgt
        push Not at hgt
        have h1 := H.optCost_strictMonoOn hI (H.τ_zero ▸ H.τ_strictMono.monotone (Fin.zero_le _))
          hgt hsN.2.1
        rw [hsN.2.2, ← H.L_eq, hjf_succ] at h1
        linarith
      have hsegN := H.seg_opt jf (H.invOpt hI yNext) hτ1 hτ2
      rw [hjf_cast, hsN.2.2] at hsegN
      have hr_le : I.r (H.optIdx ak.succ) * (H.invOpt hI yNext - H.invOpt hI yk) ≤
          I.r (H.optIdx ak.succ) * H.invOpt hI yNext := by
        have := mul_nonneg (hI.2.2.2.2 (H.optIdx ak.succ)) hcur_nn
        linarith
      rw [lbCostAux_eq_acc_add H.toOBUniverse yk (optCost I T)]
      linarith

/-- Pointwise forward bound: `algCost I (schedOfLB hI H steps) T ≤ lbCost U_H steps (optCost I T)`. -/
theorem algCost_schedOfLB_le {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (H : EssentialHull I)
    {steps : List (ℝ × Fin H.len)} (hval : lbStepsValid H.toOBUniverse none steps)
    {T : ℝ} (hT : 0 ≤ T) :
    algCost I (schedOfLB hI H steps) T ≤ lbCost H.toOBUniverse steps (optCost I T) := by
  cases steps with
  | nil => simp [lbStepsValid] at hval
  | cons hd tl =>
    rcases hd with ⟨y0, a0⟩
    have hy0_pos : 0 < y0 := by
      cases tl with
      | nil => exact hval.1
      | cons _ _ => exact hval.1
    have hy0_le_L1 : y0 ≤ H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
      have h1 : y0 ≤ H.toOBUniverse.d ⟨0, H.hlen_pos⟩ := by
        cases tl with
        | nil => exact hval.2.1 H.hlen_pos
        | cons _ _ => exact hval.2.1 H.hlen_pos
      simpa [EssentialHull.toOBUniverse] using h1
    have hy0_leL : y0 ≤ H.L (Fin.last H.len) :=
      le_trans hy0_le_L1 (H.L_strictMono.monotone (Fin.le_last _))
    by_cases hlt0 : optCost I T < y0
    · have hnotT : ¬ H.invOpt hI y0 ≤ T := by
        rw [H.invOpt_le_iff hI hT hy0_pos.le hy0_leL]; exact not_le_of_gt hlt0
      unfold algCost schedOfLB lbCost
      simp only [schedStepsOfLB, algCostAux, hnotT, ↓reduceIte, hI.2.1, sub_zero, one_mul,
        max_eq_right hT]
      have hlb : lbCostAux H.toOBUniverse 0 (optCost I T) ((y0, a0) :: tl) = optCost I T := by
        cases tl with
        | nil => simp [lbCostAux, hlt0]
        | cons hd2 tl2 => simp [lbCostAux, hlt0]
      rw [hlb]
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
    · push Not at hlt0
      have ht0_le_T : H.invOpt hI y0 ≤ T := (H.invOpt_le_iff hI hT hy0_pos.le hy0_leL).2 hlt0
      have ht0_eq : H.invOpt hI y0 = y0 := H.invOpt_eq_self_of_le_L1 hI hy0_pos.le hy0_le_L1
      unfold algCost schedOfLB lbCost
      simp only [schedStepsOfLB, algCostAux, ht0_le_T, ↓reduceIte, hI.2.1, sub_zero, one_mul,
        max_eq_right (H.invOpt_nonneg hI y0), max_eq_right (Fin.zero_le _)]
      have hstep := algCostAux_schedStepsOfLB_le hI H T hT tl none y0 a0 hval hlt0
      linarith

/-- Forward instance bound: `cRandInst I ≤ wRandUniv H.toOBUniverse`. -/
theorem cRandInst_le_wRandUniv {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (H : EssentialHull I) :
    cRandInst I ≤ wRandUniv H.toOBUniverse := by
  apply le_csInf (wRandUniv_nonempty H.hlen_pos H.toOBUniverse_valid)
  rintro R ⟨μ, hμ⟩
  let ν : RandSchedule n := ⟨μ.m, μ.weights, fun j => schedOfLB hI H (μ.strats j)⟩
  have hν : IsRandCompetitive I ν R := by
    refine ⟨⟨hμ.1.1, hμ.1.2.1, fun j => schedOfLB_valid hI H (hμ.1.2.2 j)⟩, ?_⟩
    intro T hT
    calc randAlgCost I ν T
        = ∑ j : Fin μ.m, μ.weights j * algCost I (schedOfLB hI H (μ.strats j)) T := rfl
      _ ≤ ∑ j : Fin μ.m, μ.weights j * lbCost H.toOBUniverse (μ.strats j) (optCost I T) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (algCost_schedOfLB_le hI H (hμ.1.2.2 j) hT.le) (hμ.1.1 j)
      _ = randLBCost H.toOBUniverse μ (optCost I T) := rfl
      _ ≤ R * optCost I T := hμ.2 (optCost I T) (optCost_pos hI hT)
  exact csInf_le (cRandInst_bddBelow hI) ⟨ν, hν⟩

/-! ### 3. Reverse Scale-Separated Map & `vRand n = wRand n` -/

/-- `optCost` of a scale-separated instance `scaleSepInst U lam` (`0 < lam < 1`) is strictly
increasing on `[0, ∞)` because every rate `lam ^ i` is strictly positive. -/
lemma scaleSep_optCost_strictMonoOn {n : ℕ} {U : OBUniverse n} {lam : ℝ} (hlam0 : 0 < lam) :
    StrictMonoOn (optCost (scaleSepInst U lam)) (Set.Ici 0) := by
  intro t₁ _ t₂ _ h12
  obtain ⟨i, hi⟩ := exists_optCost_eq (scaleSepInst U lam) t₂
  have hle := optCost_le (scaleSepInst U lam) t₁ i
  have hr : 0 < (scaleSepInst U lam).r i := by simp only [scaleSepInst]; positivity
  nlinarith

/-- For every `z > 0`, there is an exact inverse time `t' > 0` with `optCost (scaleSepInst U lam) t' = z`. -/
lemma scaleSep_exists_invOpt {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {z : ℝ} (hz : 0 < z) :
    ∃ t : ℝ, 0 < t ∧ optCost (scaleSepInst U lam) t = z := by
  have hI := scaleSepInst_valid hU hlam0 hlam1
  let I := scaleSepInst U lam
  let tHi := z / lam ^ n
  have htHi_nn : 0 ≤ tHi := by positivity
  have hcont : Continuous (optCost I) := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    refine ⟨ε, hε, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hdiff : ∀ x y : ℝ, optCost I x - optCost I y ≤ |x - y| := by
      intro x y
      obtain ⟨i, hi⟩ := exists_optCost_eq I y
      have hle := optCost_le I x i
      have hr0 : 0 ≤ I.r i := hI.2.2.2.2 i
      have hr1 : I.r i ≤ 1 := by
        have := hI.r_antitone (Fin.zero_le i); rw [hI.2.1] at this; exact this
      have h1 : I.r i * (x - y) ≤ I.r i * |x - y| := mul_le_mul_of_nonneg_left (le_abs_self _) hr0
      have h2 : I.r i * |x - y| ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      linarith
    have h1 := hdiff t t₀
    have h2 := hdiff t₀ t
    rw [abs_sub_comm] at h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have h0 : optCost I 0 = 0 := optCost_zero hI
  have hhi : z ≤ optCost I tHi := by
    apply le_optCost
    intro i
    have hb : 0 ≤ I.b i := hI.b_nonneg i
    have hr : lam ^ n ≤ I.r i := by
      simp only [I, scaleSepInst]
      exact pow_le_pow_of_le_one hlam0.le hlam1.le (Fin.is_le i)
    have hmul : lam ^ n * tHi ≤ I.r i * tHi := mul_le_mul_of_nonneg_right hr htHi_nn
    have hcalc : lam ^ n * tHi = z := by
      dsimp only [tHi]; exact mul_div_cancel₀ z (pow_ne_zero n hlam0.ne')
    linarith
  have hmem : z ∈ Set.Icc (optCost I 0) (optCost I tHi) := ⟨by linarith, hhi⟩
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc htHi_nn hcont.continuousOn hmem
  have ht_pos : 0 < t := by
    rcases lt_or_eq_of_le ht_Icc.1 with hlt | rfl
    · exact hlt
    · linarith
  exact ⟨t, ht_pos, ht_eq⟩

/-- Strip all non-record-breaking purchases (`o ≤ bestOpt`) from a schedule step list. -/
def monotoneSteps {n : ℕ} (bestOpt : Fin (n + 1)) :
    List (ℝ × Fin (n + 1)) → List (ℝ × Fin (n + 1))
  | [] => []
  | (t, o) :: rest =>
    if bestOpt < o then (t, o) :: monotoneSteps o rest
    else monotoneSteps bestOpt rest

lemma algCostAux_curTime_shift {n : ℕ} {I : MSSRInstance n}
    (T t₁ t₂ : ℝ) (bestOpt : Fin (n + 1)) (steps : List (ℝ × Fin (n + 1)))
    (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ T) (hall : ∀ e ∈ steps, t₂ ≤ e.1) :
    algCostAux I T t₁ bestOpt steps =
      I.r bestOpt * (t₂ - t₁) + algCostAux I T t₂ bestOpt steps := by
  cases steps with
  | nil =>
    simp only [algCostAux, max_eq_right (sub_nonneg.2 (le_trans h12 h2T)),
      max_eq_right (sub_nonneg.2 h2T)]
    ring
  | cons hd tl =>
    rcases hd with ⟨t, o⟩
    have ht2 : t₂ ≤ t := hall (t, o) (List.mem_cons_self ..)
    have ht1 : t₁ ≤ t := le_trans h12 ht2
    simp only [algCostAux]
    split_ifs with htT
    · rw [max_eq_right (sub_nonneg.2 ht1), max_eq_right ht1,
          max_eq_right (sub_nonneg.2 ht2), max_eq_right ht2]
      ring
    · rw [max_eq_right (sub_nonneg.2 (le_trans h12 h2T)), max_eq_right (sub_nonneg.2 h2T)]
      ring

lemma algCostAux_monotoneSteps_le {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (T : ℝ) :
    ∀ (steps : List (ℝ × Fin (n + 1))) (curTime : ℝ) (bestOpt : Fin (n + 1)),
      curTime ≤ T → (∀ e ∈ steps, curTime ≤ e.1) →
      steps.Pairwise (fun a b => a.1 ≤ b.1) →
      algCostAux I T curTime bestOpt (monotoneSteps bestOpt steps) ≤
        algCostAux I T curTime bestOpt steps := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _; simp [monotoneSteps]
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime bestOpt hcurT hall hpw
    rw [List.pairwise_cons] at hpw
    have hcur_le_t : curTime ≤ t := hall (t, o) (List.mem_cons_self ..)
    rw [monotoneSteps]
    split_ifs with hbo
    · simp only [algCostAux]
      split_ifs with htT
      · rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t,
            max_eq_right (le_of_lt hbo)]
        linarith [ih t o htT hpw.1 hpw.2]
      · exact le_rfl
    · simp only [algCostAux]
      split_ifs with htT
      · rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t,
            max_eq_left (le_of_not_gt hbo)]
        have hmem_ge : ∀ e ∈ monotoneSteps bestOpt tl, t ≤ e.1 := by
          have aux : ∀ (l : List (ℝ × Fin (n + 1))) (b : Fin (n + 1)),
              (∀ e ∈ l, t ≤ e.1) → ∀ e ∈ monotoneSteps b l, t ≤ e.1 := by
            intro l
            induction l with
            | nil => intro b _ e he; simp [monotoneSteps] at he
            | cons x xs ihl =>
              rcases x with ⟨tx, ox⟩
              intro b hx e he
              rw [monotoneSteps] at he
              split_ifs at he
              · rcases List.mem_cons.1 he with rfl | hm
                · exact hx (tx, ox) (List.mem_cons_self ..)
                · exact ihl ox (fun y hy => hx y (List.mem_cons_of_mem _ hy)) e hm
              · exact ihl b (fun y hy => hx y (List.mem_cons_of_mem _ hy)) e he
          exact aux tl bestOpt hpw.1
        rw [algCostAux_curTime_shift T curTime t bestOpt (monotoneSteps bestOpt tl) hcur_le_t htT hmem_ge]
        have hih := ih t bestOpt htT hpw.1 hpw.2
        linarith [hI.b_nonneg o]
      · have hgt_all : ∀ e ∈ monotoneSteps bestOpt tl, T < e.1 := by
          have aux : ∀ (l : List (ℝ × Fin (n + 1))) (b : Fin (n + 1)),
              (∀ e ∈ l, T < e.1) → ∀ e ∈ monotoneSteps b l, T < e.1 := by
            intro l
            induction l with
            | nil => intro b _ e he; simp [monotoneSteps] at he
            | cons x xs ihl =>
              rcases x with ⟨tx, ox⟩
              intro b hx e he
              rw [monotoneSteps] at he
              split_ifs at he
              · rcases List.mem_cons.1 he with rfl | hm
                · exact hx (tx, ox) (List.mem_cons_self ..)
                · exact ihl ox (fun y hy => hx y (List.mem_cons_of_mem _ hy)) e hm
              · exact ihl b (fun y hy => hx y (List.mem_cons_of_mem _ hy)) e he
          exact aux tl bestOpt (fun e he => lt_of_lt_of_le (lt_of_not_ge htT) (hpw.1 e he))
        cases hm : monotoneSteps bestOpt tl with
        | nil => simp [algCostAux]
        | cons x xs =>
          have hnotx : ¬ x.1 ≤ T := not_le_of_gt (hgt_all x (hm ▸ List.mem_cons_self ..))
          simp [algCostAux, hnotx]

private lemma monotoneSteps_props {n : ℕ} :
    ∀ (steps : List (ℝ × Fin (n + 1))) (bestOpt : Fin (n + 1)),
      steps.Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ e ∈ monotoneSteps bestOpt steps, bestOpt < e.2) ∧
      (∀ e ∈ monotoneSteps bestOpt steps, e ∈ steps) ∧
      (monotoneSteps bestOpt steps).Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 < b.2) ∧
      (monotoneSteps bestOpt steps).length ≤ n - bestOpt.val := by
  intro steps
  induction steps with
  | nil => intro bestOpt _; simp [monotoneSteps]
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro bestOpt hpw
    rw [List.pairwise_cons] at hpw
    rw [monotoneSteps]
    split_ifs with hbo
    · obtain ⟨hgt, hmem, hpw', hlen⟩ := ih o hpw.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | hm
        · exact hbo
        · exact lt_trans hbo (hgt e hm)
      · intro e he
        rcases List.mem_cons.1 he with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hmem e hm)
      · rw [List.pairwise_cons]
        exact ⟨fun e he => ⟨hpw.1 e (hmem e he), hgt e he⟩, hpw'⟩
      · simp only [List.length_cons]
        have : bestOpt.val < o.val := hbo
        have : o.val ≤ n := Fin.is_le o
        omega
    · obtain ⟨hgt, hmem, hpw', hlen⟩ := ih bestOpt hpw.2
      exact ⟨hgt, fun e he => List.mem_cons_of_mem _ (hmem e he), hpw', hlen⟩

private lemma algCostAux_ge_buy_of_mem {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (T : ℝ) :
    ∀ (steps : List (ℝ × Fin (n + 1))) (curTime : ℝ) (bestOpt : Fin (n + 1)),
      steps.Pairwise (fun a b => a.1 ≤ b.1) →
      ∀ e ∈ steps, e.1 ≤ T → I.b e.2 ≤ algCostAux I T curTime bestOpt steps := by
  intro steps
  induction steps with
  | nil => intro _ _ _ e he; simp at he
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime bestOpt hpw e he heT
    rw [List.pairwise_cons] at hpw
    have htT : t ≤ T := by
      rcases List.mem_cons.1 he with rfl | hm
      · exact heT
      · exact le_trans (hpw.1 e hm) heT
    simp only [algCostAux, htT, ↓reduceIte]
    have hrent : 0 ≤ I.r bestOpt * max 0 (t - curTime) :=
      mul_nonneg (hI.2.2.2.2 bestOpt) (le_max_left 0 _)
    rcases List.mem_cons.1 he with rfl | hm
    · linarith [algCostAux_nonneg hI T (max curTime t) (max bestOpt o) tl]
    · have hih := ih (max curTime t) (max bestOpt o) hpw.2 e hm heT
      linarith [hI.b_nonneg o]

/-- Every positive-weight schedule in a competitive randomized algorithm has `0 < t` for every
nonzero option buy `(t, o)`. -/
private lemma no_zero_pos_buy_of_competitive {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    {μ : RandSchedule n} {R : ℝ} (hμ : IsRandCompetitive I μ R)
    {j : Fin μ.m} (hw : 0 < μ.weights j) :
    ∀ e ∈ (μ.scheds j).steps, e.2 ≠ 0 → 0 < e.1 := by
  intro e he ho
  have hge0 : 0 ≤ e.1 := (hμ.1.2.2 j).1 e he
  by_contra hnot
  have he0 : e.1 = 0 := le_antisymm (le_of_not_gt hnot) hge0
  have hb_pos : 0 < I.b e.2 := hI.b_pos_of_ne_zero ho
  have hR_ge1 : 1 ≤ R := one_le_of_isRandCompetitive hI hμ
  let T := μ.weights j * I.b e.2 / (2 * R)
  have hT_pos : 0 < T := by positivity
  have hbuy : I.b e.2 ≤ algCost I (μ.scheds j) T :=
    algCostAux_ge_buy_of_mem hI T (μ.scheds j).steps 0 0 (hμ.1.2.2 j).2 e he (by linarith)
  have hterm : μ.weights j * I.b e.2 ≤ randAlgCost I μ T := by
    calc μ.weights j * I.b e.2
        ≤ μ.weights j * algCost I (μ.scheds j) T := mul_le_mul_of_nonneg_left hbuy hw.le
      _ ≤ ∑ k : Fin μ.m, μ.weights k * algCost I (μ.scheds k) T :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hμ.1.1 k) (algCost_nonneg hI _ _))
          (Finset.mem_univ j)
  have hcomp := hμ.2 T hT_pos
  have hopt := optCost_le_self hI T
  have hRT : R * T = μ.weights j * I.b e.2 / 2 := by
    dsimp only [T]; field_simp [show R ≠ 0 by linarith]
  nlinarith

/-- Clamped level-bidding extraction from a strictly monotone positive-option MSSR step list. -/
noncomputable def lbOfMono {n : ℕ} (U : OBUniverse n) (hn : 1 ≤ n) (I : MSSRInstance n) :
    Option (Fin n) → List (ℝ × Fin (n + 1)) → List (ℝ × Fin n)
  | none, [] => [(U.d ⟨0, by omega⟩, ⟨n - 1, by omega⟩)]
  | some p, [] =>
      if hp : p.val + 1 < n then [(U.d ⟨p.val + 1, hp⟩, ⟨n - 1, by omega⟩)] else []
  | none, (t, o) :: rest =>
      let a : Fin n := ⟨min (o.val - 1) (n - 1), by omega⟩
      let y0 := min (optCost I t) (U.d ⟨0, by omega⟩)
      if a.val + 1 = n then [(y0, a)] else (y0, a) :: lbOfMono U hn I (some a) rest
  | some p, (t, o) :: rest =>
      let a : Fin n := ⟨min (o.val - 1) (n - 1), by omega⟩
      let yk :=
        if hp : p.val + 1 < n then min (max (optCost I t) (U.d p)) (U.d ⟨p.val + 1, hp⟩)
        else max (optCost I t) (U.d p)
      if a.val + 1 = n then [(yk, a)] else (yk, a) :: lbOfMono U hn I (some a) rest

private lemma lbOfMono_ne_nil {n : ℕ} (U : OBUniverse n) (hn : 1 ≤ n) (I : MSSRInstance n)
    (prev : Option (Fin n)) (steps : List (ℝ × Fin (n + 1)))
    (hprev : ∀ p, prev = some p → p.val + 1 < n) :
    lbOfMono U hn I prev steps ≠ [] := by
  cases prev with
  | none =>
    cases steps with
    | nil => simp [lbOfMono]
    | cons hd tl =>
      rcases hd with ⟨t, o⟩
      simp only [lbOfMono]
      split_ifs <;> simp
  | some p =>
    have hp := hprev p rfl
    cases steps with
    | nil => simp [lbOfMono, hp]
    | cons hd tl =>
      rcases hd with ⟨t, o⟩
      simp only [lbOfMono]
      split_ifs <;> simp

private lemma lbOfMono_valid {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {I : MSSRInstance n} (hI : I.Valid) :
    ∀ (steps : List (ℝ × Fin (n + 1))) (prev : Option (Fin n)),
      (∀ p, prev = some p → p.val + 1 < n) →
      (∀ e ∈ steps, 0 < e.1 ∧ (match prev with | none => 0 | some p => p.succ) < e.2) →
      steps.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 < b.2) →
      lbStepsValid U prev (lbOfMono U hn I prev steps) := by
  intro steps
  induction steps with
  | nil =>
    intro prev hprev _ _
    cases prev with
    | none =>
      simp only [lbOfMono, lbStepsValid]
      exact ⟨hU.1 ⟨0, by omega⟩, fun _ => le_rfl, by omega⟩
    | some p =>
      have hp := hprev p rfl
      simp only [lbOfMono, hp, ↓reduceDIte, lbStepsValid]
      refine ⟨show p.val < n - 1 by omega, ?_, fun _ => le_rfl, by omega⟩
      exact hU.2.monotone (show p ≤ ⟨p.val + 1, hp⟩ from Nat.le_succ _)
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro prev hprev hall hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨ht_pos, ho_gt⟩ := hall (t, o) (List.mem_cons_self ..)
    have ho_pos : 0 < o.val := by
      cases prev with
      | none => exact ho_gt
      | some p => have : p.val + 1 < o.val := ho_gt; omega
    have ha_val : min (o.val - 1) (n - 1) = o.val - 1 := by
      have : o.val ≤ n := Fin.is_le o; omega
    let a : Fin n := ⟨min (o.val - 1) (n - 1), by omega⟩
    have ha_succ : a.succ = o := Fin.ext (by simp [a, ha_val]; omega)
    cases prev with
    | none =>
      rw [lbOfMono]
      dsimp only
      split_ifs with hlast
      · simp only [lbStepsValid]
        exact ⟨lt_min (optCost_pos hI ht_pos) (hU.1 _), fun _ => min_le_right _ _, hlast⟩
      · have ha1 : a.val + 1 < n := by
          have := a.isLt
          change min (o.val - 1) (n - 1) + 1 < n
          omega
        have htl_valid := ih (some a) (fun p hp => by cases hp; exact ha1)
          (fun e he => ⟨(hall e (List.mem_cons_of_mem _ he)).1,
            by dsimp only; rw [ha_succ]; exact (hpw.1 e he).2⟩) hpw.2
        have hne := lbOfMono_ne_nil U hn I (some a) tl (fun p hp => by cases hp; exact ha1)
        cases hres : lbOfMono U hn I (some a) tl with
        | nil => exact False.elim (hne hres)
        | cons x xs =>
          rw [hres] at htl_valid
          simp only [lbStepsValid]
          exact ⟨lt_min (optCost_pos hI ht_pos) (hU.1 _), fun _ => min_le_right _ _, htl_valid⟩
    | some p =>
      have hp := hprev p rfl
      have hpa : p < a := by
        show p.val < a.val
        have : p.val + 1 < o.val := ho_gt
        simp only [a, ha_val]; omega
      have hdp_le : U.d p ≤ U.d ⟨p.val + 1, hp⟩ := hU.2.monotone (Nat.le_succ p.val)
      rw [lbOfMono]
      dsimp only
      simp only [hp, ↓reduceDIte]
      split_ifs with hlast
      · simp only [lbStepsValid]
        exact ⟨hpa, le_min (le_max_right _ _) hdp_le, fun _ => min_le_right _ _, hlast⟩
      · have ha1 : a.val + 1 < n := by
          have := a.isLt
          change min (o.val - 1) (n - 1) + 1 < n
          omega
        have htl_valid := ih (some a) (fun q hq => by cases hq; exact ha1)
          (fun e he => ⟨(hall e (List.mem_cons_of_mem _ he)).1,
            by dsimp only; rw [ha_succ]; exact (hpw.1 e he).2⟩) hpw.2
        have hne := lbOfMono_ne_nil U hn I (some a) tl (fun q hq => by cases hq; exact ha1)
        cases hres : lbOfMono U hn I (some a) tl with
        | nil => exact False.elim (hne hres)
        | cons x xs =>
          rw [hres] at htl_valid
          simp only [lbStepsValid]
          exact ⟨hpa, le_min (le_max_right _ _) hdp_le, fun _ => min_le_right _ _, htl_valid⟩

private def optLower {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some p => p.val + 1

/-- Universal upper bound `lbCostAux U 0 y steps ≤ 2 * ∑ d_j` for any valid `steps` and `y ≤ d_{n-1}`. -/
private lemma lbCostAux_le_two_sum {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {y : ℝ} (hyL : y ≤ U.d ⟨n - 1, by omega⟩) :
    ∀ (steps : List (ℝ × Fin n)) (prev : Option (Fin n)),
      lbStepsValid U prev steps →
      lbCostAux U 0 y steps ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => optLower prev ≤ j.val), U.d j) +
        U.d ⟨n - 1, by omega⟩ := by
  intro steps
  induction steps with
  | nil => intro prev h; cases prev <;> simp [lbStepsValid] at h
  | cons hd tl ih =>
    rcases hd with ⟨yk, ak⟩
    intro prev hval
    have hak_mem : ak ∈ Finset.univ.filter (fun j : Fin n => optLower prev ≤ j.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases prev with
      | none => exact Nat.zero_le _
      | some p => cases tl with | nil => exact hval.1 | cons _ _ => exact hval.1
    have hyk_le_ak : yk ≤ U.d ak := by
      cases prev with
      | none =>
        have h0 : yk ≤ U.d ⟨0, by omega⟩ := by
          cases tl with | nil => exact hval.2.1 (by omega) | cons _ _ => exact hval.2.1 (by omega)
        exact le_trans h0 (hU.2.monotone (Nat.zero_le ak.val))
      | some p =>
        have hp_lt_ak : p < ak := by cases tl with | nil => exact hval.1 | cons _ _ => exact hval.1
        have hp1 : p.val + 1 < n := by have : p.val < ak.val := hp_lt_ak; have := ak.isLt; omega
        have h1 : yk ≤ U.d ⟨p.val + 1, hp1⟩ := by
          cases tl with | nil => exact hval.2.2.1 hp1 | cons _ _ => exact hval.2.2.1 hp1
        exact le_trans h1 (hU.2.monotone (show (⟨p.val + 1, hp1⟩ : Fin n) ≤ ak by
          change p.val + 1 ≤ ak.val; exact hp_lt_ak))
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => optLower prev ≤ j.val), U.d j :=
      Finset.sum_nonneg fun j _ => (hU.1 j).le
    have hmax_le : max y (U.d ak) ≤ U.d ⟨n - 1, by omega⟩ :=
      max_le hyL (hU.2.monotone (Nat.le_sub_one_of_lt ak.isLt))
    have hsingle : U.d ak ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => optLower prev ≤ j.val), U.d j :=
      Finset.single_le_sum (fun j _ => (hU.1 j).le) hak_mem
    cases tl with
    | nil =>
      simp only [lbCostAux, zero_add]
      split_ifs <;> linarith
    | cons hd2 tl2 =>
      rcases hd2 with ⟨yNext, aNext⟩
      have htl_val : lbStepsValid U (some ak) ((yNext, aNext) :: tl2) := by
        cases prev with | none => exact hval.2.2 | some p => exact hval.2.2.2
      simp only [lbCostAux, zero_add]
      split_ifs
      · linarith
      · linarith
      · rw [lbCostAux_eq_acc_add U yk y]
        have hih := ih (some ak) htl_val
        have hsub : Finset.univ.filter (fun j : Fin n => optLower (some ak) ≤ j.val) ⊆
            (Finset.univ.filter (fun j : Fin n => optLower prev ≤ j.val)).erase ak := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_erase, Finset.mem_filter]
          have hja : ak.val + 1 ≤ j.val := hj.2
          refine ⟨fun heq => by have := congrArg Fin.val heq; omega, Finset.mem_univ j, ?_⟩
          cases prev with
          | none => exact Nat.zero_le _
          | some p => change p.val + 1 ≤ j.val; have : p.val < ak.val := hval.1; omega
        have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hU.1 j).le)
        have hadd := Finset.add_sum_erase
          (Finset.univ.filter (fun j : Fin n => optLower prev ≤ j.val)) U.d hak_mem
        linarith

private lemma lbCostAux_le_two_total {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {y : ℝ} (hyL : y ≤ U.d ⟨n - 1, by omega⟩) (prev : Option (Fin n))
    (steps : List (ℝ × Fin n)) (hval : lbStepsValid U prev steps) :
    lbCostAux U 0 y steps ≤ 2 * ∑ j : Fin n, U.d j := by
  have h1 := lbCostAux_le_two_sum hn hU hyL steps prev hval
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => optLower prev ≤ j.val), U.d j ≤
      ∑ j : Fin n, U.d j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (hU.1 j).le)
  have h3 : U.d ⟨n - 1, by omega⟩ ≤ ∑ j : Fin n, U.d j :=
    Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ _)
  linarith

/-- One-line forcing bound for scale-separated instances: if `optCost I t' = (1 + √λ) y`
and `U.d a ≤ y`, then `U.d a / √λ ≤ λ ^ a.val * t'`. -/
private lemma scaleSep_forcing_bound {n : ℕ} {U : OBUniverse n} {lam y t' : ℝ}
    (hlam0 : 0 < lam) {a : Fin n} (hday : U.d a ≤ y)
    (ht' : optCost (scaleSepInst U lam) t' = (1 + Real.sqrt lam) * y) :
    U.d a / Real.sqrt lam ≤ lam ^ a.val * t' := by
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hopt := optCost_le (scaleSepInst U lam) t' a.succ
  have hb : (scaleSepInst U lam).b a.succ = U.d a := by simp [scaleSepInst]
  have hr : (scaleSepInst U lam).r a.succ = lam ^ (a.val + 1) := by simp [scaleSepInst]
  rw [hb, hr, ht'] at hopt
  have h1 : Real.sqrt lam * U.d a ≤ lam ^ (a.val + 1) * t' := by nlinarith
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam0.le
  rw [div_le_iff₀ hsqrt_pos]
  have hpow : lam ^ (a.val + 1) * t' = (Real.sqrt lam * Real.sqrt lam) * (lam ^ a.val * t') := by
    rw [pow_succ, hsq]; ring
  nlinarith

/-- Core pointwise induction for the reverse map `lbOfMono`:
at the `ω`-independent shifted time `t'` with `optCost I t' = (1 + √λ) y`,
`lbCostAux U 0 y (lbOfMono prev steps) ≤ I.b curOpt + algCostAux ... + (steps.length + 1) * λ * A_tot`. -/
private lemma lbCostAux_lbOfMono_le {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {lam y t' A_tot : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_small : Real.sqrt lam ≤ U.d ⟨0, by omega⟩ / (2 * ∑ j : Fin n, U.d j))
    (hy0 : 0 < y) (hyL : y ≤ U.d ⟨n - 1, by omega⟩)
    (ht'_pos : 0 < t') (ht'_eq : optCost (scaleSepInst U lam) t' = (1 + Real.sqrt lam) * y)
    (hA_nn : 0 ≤ A_tot) :
    ∀ (steps : List (ℝ × Fin (n + 1))) (prev : Option (Fin n)) (curTime prevCost : ℝ),
      (∀ p, prev = some p → p.val + 1 < n) →
      0 ≤ curTime → curTime ≤ t' → 0 ≤ prevCost →
      let curOpt : Fin (n + 1) := match prev with | none => 0 | some p => p.succ
      prevCost + algCostAux (scaleSepInst U lam) t' curTime curOpt steps = A_tot →
      lam ^ curOpt.val * curTime ≤ prevCost →
      lam ^ curOpt.val * curTime ≤ lam * A_tot →
      (∀ e ∈ steps, curTime ≤ e.1 ∧ 0 < e.1 ∧ curOpt < e.2) →
      steps.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 < b.2) →
      lbCostAux U 0 y (lbOfMono U hn (scaleSepInst U lam) prev steps) ≤
        (scaleSepInst U lam).b curOpt +
          algCostAux (scaleSepInst U lam) t' curTime curOpt steps +
          ((steps.length : ℝ) + 1) * lam * A_tot := by
  let I := scaleSepInst U lam
  have hI : I.Valid := scaleSepInst_valid hU hlam0 hlam1
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hsum_pos : 0 < ∑ j : Fin n, U.d j :=
    lt_of_lt_of_le (hU.1 ⟨0, by omega⟩) (Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ _))
  have h2sum_le : 2 * ∑ j : Fin n, U.d j ≤ U.d ⟨0, by omega⟩ / Real.sqrt lam := by
    rw [le_div_iff₀ hsqrt_pos]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ∑ j : Fin n, U.d j)).1 hlam_small
    linarith
  intro steps
  induction steps with
  | nil =>
    intro prev curTime prevCost hprev hcur0 hcurT hpc0 curOpt htot hcur_pc hcur_lam _ _
    have hopt_le := optCost_le_algCostAux hI ([] : List (ℝ × Fin (n + 1))) curTime curOpt
      hcur0 hcurT (by simp) List.Pairwise.nil
    have hr_cur : I.r curOpt = lam ^ curOpt.val := rfl
    have hp_lt : curOpt.val < n := by
      cases prev with
      | none => exact hn
      | some p => exact hprev p rfl
    let pFin : Fin n := ⟨curOpt.val, hp_lt⟩
    have hlb_eq : lbOfMono U hn I prev [] = [(U.d pFin, ⟨n - 1, by omega⟩)] := by
      cases prev with
      | none => rfl
      | some p => simp [lbOfMono, hprev p rfl, pFin, curOpt]
    rw [hlb_eq]
    simp only [lbCostAux, zero_add, List.length_nil, Nat.cast_zero]
    split_ifs with hlt
    · -- `y < U.d pFin`: `y < optCost I t' ≤ b + r*curTime + algCostAux`
      have hyle : y ≤ optCost I t' := by rw [ht'_eq]; nlinarith
      rw [hr_cur] at hopt_le
      linarith
    · -- `U.d pFin ≤ y`: forcing bound
      push Not at hlt
      have hval_nil : lbStepsValid U prev (lbOfMono U hn I prev []) :=
        lbOfMono_valid hn hU hI [] prev hprev (by simp) List.Pairwise.nil
      have hle2 := lbCostAux_le_two_total hn hU hyL prev (lbOfMono U hn I prev []) hval_nil
      rw [hlb_eq] at hle2
      simp only [lbCostAux, zero_add, not_lt_of_ge hlt, ↓reduceIte] at hle2
      have hforce := scaleSep_forcing_bound hlam0 hlt ht'_eq
      have hd0_le : U.d ⟨0, by omega⟩ / Real.sqrt lam ≤ U.d pFin / Real.sqrt lam :=
        div_le_div_of_nonneg_right (hU.2.monotone (Nat.zero_le pFin.val)) hsqrt_pos.le
      have halg_nil : algCostAux I t' curTime curOpt [] = lam ^ curOpt.val * (t' - curTime) := by
        simp [algCostAux, hr_cur, max_eq_right (sub_nonneg.2 hcurT)]
      have hb_nn : 0 ≤ I.b curOpt := hI.b_nonneg curOpt
      change U.d pFin + max y (U.d ⟨n - 1, by omega⟩) ≤
        I.b curOpt + algCostAux I t' curTime curOpt [] + 1 * lam * A_tot
      rw [halg_nil]
      have hpval : pFin.val = curOpt.val := rfl
      rw [hpval] at hforce
      linarith
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro prev curTime prevCost hprev hcur0 hcurT hpc0 curOpt htot hcur_pc hcur_lam hall hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨hcur_le_t, ht_pos, hcur_lt_o⟩ := hall (t, o) (List.mem_cons_self ..)
    have hpw0 : ((t, o) :: tl).Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 < b.2) :=
      List.pairwise_cons.2 hpw
    have hpw_le : ((t, o) :: tl).Pairwise (fun a b => a.1 ≤ b.1) :=
      hpw0.imp fun h => h.1
    have hr_cur : I.r curOpt = lam ^ curOpt.val := rfl
    have hp_lt : curOpt.val < n := by
      cases prev with
      | none => exact hn
      | some p => exact hprev p rfl
    let pFin : Fin n := ⟨curOpt.val, hp_lt⟩
    have ha_val : min (o.val - 1) (n - 1) = o.val - 1 := by have := Fin.is_le o; omega
    let a : Fin n := ⟨min (o.val - 1) (n - 1), by omega⟩
    have ho_pos : 0 < o.val := lt_of_le_of_lt (Nat.zero_le _) hcur_lt_o
    have ha_succ : a.succ = o := Fin.ext (by simp [a, ha_val]; omega)
    have hbo_eq : I.b o = U.d a := by
      rw [← ha_succ]; simp [I, scaleSepInst]
    let yk : ℝ := match prev with
      | none => min (optCost I t) (U.d ⟨0, by omega⟩)
      | some p => min (max (optCost I t) (U.d p)) (U.d ⟨p.val + 1, hprev p rfl⟩)
    have hyk_le_line : yk ≤ I.b curOpt + lam ^ curOpt.val * t := by
      have hopt_t : optCost I t ≤ I.b curOpt + lam ^ curOpt.val * t := optCost_le I t curOpt
      cases prev with
      | none =>
        have : yk = min (optCost I t) (U.d ⟨0, by omega⟩) := rfl
        rw [this]; exact le_trans (min_le_left _ _) hopt_t
      | some p =>
        have : yk = min (max (optCost I t) (U.d p)) (U.d ⟨p.val + 1, hprev p rfl⟩) := rfl
        rw [this]
        apply le_trans (min_le_left _ _)
        apply max_le hopt_t
        have hbp : I.b curOpt = U.d p := by simp [curOpt, I, scaleSepInst]
        rw [hbp]
        linarith [mul_nonneg (pow_nonneg hlam0.le curOpt.val) ht_pos.le]
    have hlb_val : lbStepsValid U prev (lbOfMono U hn I prev ((t, o) :: tl)) :=
      lbOfMono_valid hn hU hI ((t, o) :: tl) prev hprev
        (fun e he => ⟨(hall e he).2.1, (hall e he).2.2⟩) (List.pairwise_cons.2 hpw)
    have hlb_head : ∃ rest', lbOfMono U hn I prev ((t, o) :: tl) = (yk, a) :: rest' ∧
        (if a.val + 1 = n then rest' = [] else rest' = lbOfMono U hn I (some a) tl) := by
      cases prev with
      | none =>
        rw [lbOfMono]; dsimp only
        split_ifs with hlast
        · exact ⟨[], rfl, by simp⟩
        · exact ⟨lbOfMono U hn I (some a) tl, rfl, by simp⟩
      | some p =>
        rw [lbOfMono]; dsimp only; simp only [hprev p rfl, ↓reduceDIte]
        split_ifs with hlast
        · exact ⟨[], rfl, by simp⟩
        · exact ⟨lbOfMono U hn I (some a) tl, rfl, by simp⟩
    rcases hlb_head with ⟨rest', hlb_eq, hrest'_eq⟩
    -- Branch 1: `y < yk`
    by_cases hy_lt : y < yk
    · have hcost_y : lbCostAux U 0 y (lbOfMono U hn I prev ((t, o) :: tl)) = y := by
        rw [hlb_eq]
        cases rest' with
        | nil => simp [lbCostAux, hy_lt]
        | cons x xs => simp [lbCostAux, hy_lt]
      rw [hcost_y]
      have hopt_le := optCost_le_algCostAux hI ((t, o) :: tl) curTime curOpt
        hcur0 hcurT (fun e he => (hall e he).1) hpw_le
      have hyle : y ≤ optCost I t' := by rw [ht'_eq]; nlinarith only [hy0, hsqrt_pos]
      rw [hr_cur] at hopt_le
      have hlen_ge : (1 : ℝ) ≤ ((t, o) :: tl).length + 1 := by simp; positivity
      have hlamA : 0 ≤ lam * A_tot := mul_nonneg hlam0.le hA_nn
      have hterm_ge : lam * A_tot ≤ ((((t, o) :: tl).length : ℝ) + 1) * lam * A_tot := by
        nlinarith only [hlen_ge, hlamA]
      linarith only [hyle, hopt_le, hcur_lam, hterm_ge]
    · push Not at hy_lt
      -- Branch 2: `t' < t` (forcing case)
      by_cases ht_le : t ≤ t'
      · -- Branch 3: on-time case `t ≤ t'`
        have halg_step : algCostAux I t' curTime curOpt ((t, o) :: tl) =
            lam ^ curOpt.val * (t - curTime) + U.d a + algCostAux I t' t o tl := by
          simp only [algCostAux, ht_le, ↓reduceIte, hr_cur, hbo_eq,
            max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t,
            max_eq_right (le_of_lt hcur_lt_o)]
        have htl_nn : 0 ≤ algCostAux I t' t o tl := algCostAux_nonneg hI t' t o tl
        have hpc_new_nn : 0 ≤ prevCost + lam ^ curOpt.val * (t - curTime) + U.d a := by
          have h1 : 0 ≤ lam ^ curOpt.val * (t - curTime) :=
            mul_nonneg (pow_nonneg hlam0.le _) (sub_nonneg.2 hcur_le_t)
          linarith only [hpc0, h1, hU.1 a]
        have hlam_t : lam ^ curOpt.val * t ≤ prevCost + lam ^ curOpt.val * (t - curTime) := by
          linarith only [hcur_pc]
        have hlam_t_A : lam ^ curOpt.val * t ≤ A_tot := by
          have hda_nn : 0 ≤ U.d a := (hU.1 a).le
          linarith only [hlam_t, htot, halg_step, htl_nn, hda_nn]
        have ho_ge_succ : curOpt.val + 1 ≤ o.val := hcur_lt_o
        have hpow_o : lam ^ o.val ≤ lam * lam ^ curOpt.val := by
          have h1 : lam ^ o.val ≤ lam ^ (curOpt.val + 1) :=
            pow_le_pow_of_le_one hlam0.le hlam1.le ho_ge_succ
          rw [pow_succ'] at h1; exact h1
        have hlam_o_t : lam ^ o.val * t ≤ lam * A_tot := by
          calc lam ^ o.val * t
              ≤ (lam * lam ^ curOpt.val) * t := mul_le_mul_of_nonneg_right hpow_o ht_pos.le
            _ = lam * (lam ^ curOpt.val * t) := by ring
            _ ≤ lam * A_tot := mul_le_mul_of_nonneg_left hlam_t_A hlam0.le
        have hmax_bound : max y (U.d a) ≤ U.d a + algCostAux I t' t o tl + lam * A_tot := by
          apply max_le
          · have hopt_tl := optCost_le_algCostAux hI tl t o ht_pos.le ht_le
              (fun e he => (hpw.1 e he).1) (List.Pairwise.imp (fun h => h.1) hpw.2)
            have hyle : y ≤ optCost I t' := by rw [ht'_eq]; nlinarith only [hy0, hsqrt_pos]
            have hro : I.r o = lam ^ o.val := rfl
            rw [hbo_eq, hro] at hopt_tl
            linarith only [hyle, hopt_tl, hlam_o_t]
          · have hlamA : 0 ≤ lam * A_tot := mul_nonneg hlam0.le hA_nn
            linarith only [htl_nn, hlamA]
        have hyk_step : yk ≤ I.b curOpt + lam ^ curOpt.val * (t - curTime) + lam * A_tot := by
          linarith only [hyk_le_line, hcur_lam]
        have hlen_ge2 : (2 : ℝ) ≤ (((t, o) :: tl).length : ℝ) + 1 := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith only [Nat.cast_nonneg (α := ℝ) tl.length]
        have hlamA : 0 ≤ lam * A_tot := mul_nonneg hlam0.le hA_nn
        have h2lam : 2 * (lam * A_tot) ≤ ((((t, o) :: tl).length : ℝ) + 1) * lam * A_tot := by
          nlinarith only [hlen_ge2, hlamA]
        rw [hlb_eq]
        by_cases hlast : a.val + 1 = n
        · simp only [hlast, ↓reduceIte] at hrest'_eq
          subst hrest'_eq
          simp only [lbCostAux, not_lt_of_ge hy_lt, ↓reduceIte, zero_add]
          rw [halg_step]
          linarith only [hyk_step, hmax_bound, h2lam]
        · simp only [hlast, ↓reduceIte] at hrest'_eq
          have ha1 : a.val + 1 < n := by omega
          have hne_tail := lbOfMono_ne_nil U hn I (some a) tl (fun q hq => by cases hq; exact ha1)
          rw [← hrest'_eq] at hne_tail
          cases hrt : rest' with
          | nil => exact False.elim (hne_tail hrt)
          | cons hd2 tl2 =>
            rcases hd2 with ⟨yNext, aNext⟩
            simp only [lbCostAux, not_lt_of_ge hy_lt, ↓reduceIte, zero_add]
            split_ifs with hyN
            · rw [halg_step]
              linarith only [hyk_step, hmax_bound, h2lam]
            · rw [lbCostAux_eq_acc_add U yk y, ← hrt, hrest'_eq]
              have hlam_o_pc : lam ^ o.val * t ≤ prevCost + lam ^ curOpt.val * (t - curTime) + U.d a := by
                have h1 : lam ^ o.val * t ≤ lam ^ curOpt.val * t :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one hlam0.le hlam1.le (le_of_lt hcur_lt_o)) ht_pos.le
                linarith only [h1, hlam_t, hU.1 a]
              have hih := ih (some a) t (prevCost + lam ^ curOpt.val * (t - curTime) + U.d a)
                (fun q hq => by cases hq; exact ha1) ht_pos.le ht_le hpc_new_nn
                (by dsimp only; rw [ha_succ]; linarith only [htot, halg_step])
                (by dsimp only; rw [ha_succ]; exact hlam_o_pc)
                (by dsimp only; rw [ha_succ]; exact hlam_o_t)
                (fun e he => ⟨(hpw.1 e he).1, (hall e (List.mem_cons_of_mem _ he)).2.1,
                  by dsimp only; rw [ha_succ]; exact (hpw.1 e he).2⟩) hpw.2
              dsimp only at hih
              rw [ha_succ, hbo_eq] at hih
              rw [halg_step]
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith only [hyk_step, hih]
      · -- Branch 2: `t' < t` -> forcing bound
        push Not at ht_le
        have hu_gt : (1 + Real.sqrt lam) * y < optCost I t := by
          rw [← ht'_eq]
          exact scaleSep_optCost_strictMonoOn hlam0 ht'_pos.le ht_pos.le ht_le
        have hyk_lt_u : yk < optCost I t := by nlinarith only [hy_lt, hu_gt, hy0, hsqrt_pos]
        have hyk_eq_dhi : yk = U.d pFin := by
          cases prev with
          | none =>
            have hyk_def : yk = min (optCost I t) (U.d ⟨0, by omega⟩) := rfl
            rw [hyk_def] at hyk_lt_u ⊢
            rcases min_cases (optCost I t) (U.d ⟨0, by omega⟩) with ⟨h, _⟩ | ⟨h, _⟩
            · linarith only [h, hyk_lt_u]
            · exact h
          | some p =>
            have hyk_def : yk = min (max (optCost I t) (U.d p)) (U.d ⟨p.val + 1, hprev p rfl⟩) := rfl
            rw [hyk_def] at hyk_lt_u ⊢
            rcases min_cases (max (optCost I t) (U.d p)) (U.d ⟨p.val + 1, hprev p rfl⟩) with ⟨h, _⟩ | ⟨h, _⟩
            · have := le_max_left (optCost I t) (U.d p); linarith only [h, hyk_lt_u, this]
            · exact h
        have hdhi_le_y : U.d pFin ≤ y := by linarith only [hyk_eq_dhi, hy_lt]
        have hforce := scaleSep_forcing_bound hlam0 hdhi_le_y ht'_eq
        have hd0_le : U.d ⟨0, by omega⟩ / Real.sqrt lam ≤ U.d pFin / Real.sqrt lam :=
          div_le_div_of_nonneg_right (hU.2.monotone (Nat.zero_le pFin.val)) hsqrt_pos.le
        have hle2 := lbCostAux_le_two_total hn hU hyL prev _ hlb_val
        have halg_stop : algCostAux I t' curTime curOpt ((t, o) :: tl) =
            lam ^ curOpt.val * (t' - curTime) := by
          simp [algCostAux, not_le_of_gt ht_le, hr_cur, max_eq_right (sub_nonneg.2 hcurT)]
        rw [halg_stop]
        have hpval : pFin.val = curOpt.val := rfl
        rw [hpval] at hforce
        have hb_nn : 0 ≤ I.b curOpt := hI.b_nonneg curOpt
        have hlen_ge : (1 : ℝ) ≤ (((t, o) :: tl).length : ℝ) + 1 := by simp; positivity
        have hlamA : 0 ≤ lam * A_tot := mul_nonneg hlam0.le hA_nn
        have hterm_ge : lam * A_tot ≤ ((((t, o) :: tl).length : ℝ) + 1) * lam * A_tot := by
          nlinarith only [hlen_ge, hlamA]
        linarith only [hle2, h2sum_le, hd0_le, hforce, hcur_lam, hb_nn, hterm_ge]

/-- Reverse instance bound: for small `λ`,
`wRandUniv U ≤ (1 + (n + 1) λ) (1 + √λ) cRandInst (scaleSepInst U λ)`. -/
theorem wRandUniv_le_scaleSep_cRandInst {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hlam_small : Real.sqrt lam ≤ U.d ⟨0, by omega⟩ / (2 * ∑ j : Fin n, U.d j)) :
    wRandUniv U ≤ (1 + ((n : ℝ) + 1) * lam) * (1 + Real.sqrt lam) *
      cRandInst (scaleSepInst U lam) := by
  let I := scaleSepInst U lam
  have hI : I.Valid := scaleSepInst_valid hU hlam0 hlam1
  have hfac_pos : 0 < (1 + ((n : ℝ) + 1) * lam) * (1 + Real.sqrt lam) := by positivity
  rw [← div_le_iff₀' hfac_pos]
  apply le_csInf ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), mainThm1_upper_pointwise hn hI⟩
  rintro R ⟨μ, hμ⟩
  rw [div_le_iff₀' hfac_pos]
  let fallback : List (ℝ × Fin n) := [(U.d ⟨0, by omega⟩, ⟨n - 1, by omega⟩)]
  let ν : RandLBStrat n :=
    ⟨μ.m, μ.weights, fun j =>
      if 0 < μ.weights j then lbOfMono U hn I none (monotoneSteps 0 (μ.scheds j).steps)
      else fallback⟩
  have hν_valid : ν.Valid U := by
    refine ⟨hμ.1.1, hμ.1.2.1, fun j => ?_⟩
    dsimp only [ν]
    split_ifs with hw
    · have hprops := monotoneSteps_props (μ.scheds j).steps 0 (hμ.1.2.2 j).2
      have hpos_all := no_zero_pos_buy_of_competitive hI hμ hw
      exact lbOfMono_valid hn hU hI (monotoneSteps 0 (μ.scheds j).steps) none (by simp)
        (fun e he => ⟨hpos_all e (hprops.2.1 e he) (Fin.ne_of_gt (hprops.1 e he)), hprops.1 e he⟩)
        hprops.2.2.1
    · exact ⟨hU.1 ⟨0, by omega⟩, fun _ => le_rfl, by change n - 1 + 1 = n; omega⟩
  have hν_comp : IsRandLBCompetitive U ν ((1 + ((n : ℝ) + 1) * lam) * (1 + Real.sqrt lam) * R) := by
    apply isRandLBCompetitive_of_le_last hn hU hν_valid
    intro y hy0 hyL
    have hz_pos : 0 < (1 + Real.sqrt lam) * y := by positivity
    obtain ⟨t', ht'_pos, ht'_eq⟩ := scaleSep_exists_invOpt hU hlam0 hlam1 hz_pos
    have hR_nn : 0 ≤ R := by linarith [one_le_of_isRandCompetitive hI hμ]
    have hterm : ∀ j : Fin μ.m,
        μ.weights j * lbCost U (ν.strats j) y ≤
          μ.weights j * ((1 + ((n : ℝ) + 1) * lam) * algCost I (μ.scheds j) t') := by
      intro j
      dsimp only [ν]
      split_ifs with hw
      · apply mul_le_mul_of_nonneg_left _ hw.le
        have hprops := monotoneSteps_props (μ.scheds j).steps 0 (hμ.1.2.2 j).2
        have hpos_all := no_zero_pos_buy_of_competitive hI hμ hw
        let ms := monotoneSteps 0 (μ.scheds j).steps
        let A_tot := algCostAux I t' 0 0 ms
        have hA_nn : 0 ≤ A_tot := algCostAux_nonneg hI t' 0 0 ms
        have h1 := lbCostAux_lbOfMono_le hn hU hlam0 hlam1 hlam_small hy0 hyL ht'_pos ht'_eq hA_nn
          ms none 0 0 (by simp) le_rfl ht'_pos.le le_rfl (by simp [A_tot, I]) (by simp)
          (by simp [mul_nonneg hlam0.le hA_nn])
          (fun e he => ⟨(hpos_all e (hprops.2.1 e he) (Fin.ne_of_gt (hprops.1 e he))).le,
            hpos_all e (hprops.2.1 e he) (Fin.ne_of_gt (hprops.1 e he)), hprops.1 e he⟩)
          hprops.2.2.1
        dsimp only at h1
        rw [hI.1, zero_add] at h1
        have hlen : (ms.length : ℝ) ≤ (n : ℝ) := by
          have := hprops.2.2.2; simp only [Fin.val_zero, Nat.sub_zero] at this
          exact Nat.cast_le.2 this
        have hmono_le : A_tot ≤ algCost I (μ.scheds j) t' :=
          algCostAux_monotoneSteps_le hI t' (μ.scheds j).steps 0 0 ht'_pos.le
            (hμ.1.2.2 j).1 (hμ.1.2.2 j).2
        have hlamA : 0 ≤ lam * A_tot := mul_nonneg hlam0.le hA_nn
        have h2 : lbCost U (lbOfMono U hn I none ms) y ≤ (1 + ((n : ℝ) + 1) * lam) * A_tot := by
          unfold lbCost; nlinarith
        exact le_trans h2 (mul_le_mul_of_nonneg_left hmono_le (by positivity))
      · have hw0 : μ.weights j = 0 := le_antisymm (le_of_not_gt hw) (hμ.1.1 j)
        simp [hw0]
    calc randLBCost U ν y
        = ∑ j : Fin μ.m, μ.weights j * lbCost U (ν.strats j) y := rfl
      _ ≤ ∑ j : Fin μ.m, μ.weights j * ((1 + ((n : ℝ) + 1) * lam) * algCost I (μ.scheds j) t') :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = (1 + ((n : ℝ) + 1) * lam) * randAlgCost I μ t' := by
        unfold randAlgCost; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (1 + ((n : ℝ) + 1) * lam) * (R * optCost I t') :=
        mul_le_mul_of_nonneg_left (hμ.2 t' ht'_pos) (by positivity)
      _ = (1 + ((n : ℝ) + 1) * lam) * (1 + Real.sqrt lam) * R * y := by rw [ht'_eq]; ring
  exact csInf_le (wRandUniv_bddBelow hU) ⟨ν, hν_comp⟩

/-- Main Theorem 2 Part A (Reverse ε-witness): for every valid `U : OBUniverse n` and `ε > 0`,
there exists a valid MSSR instance `I` with `wRandUniv U - ε ≤ cRandInst I`. -/
theorem exists_mssr_ge_wRandUniv_sub {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I : MSSRInstance n, I.Valid ∧ wRandUniv U - ε ≤ cRandInst I := by
  have hsum_pos : 0 < ∑ j : Fin n, U.d j :=
    lt_of_lt_of_le (hU.1 ⟨0, by omega⟩) (Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ _))
  let s := min (min (1 / 2 : ℝ) (U.d ⟨0, by omega⟩ / (2 * ∑ j : Fin n, U.d j)))
    (ε / (12 * ((n : ℝ) + 2)))
  have hs_pos : 0 < s := by
    dsimp only [s]
    exact lt_min (lt_min (by norm_num) (div_pos (hU.1 _) (by positivity))) (by positivity)
  have hs_le_half : s ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  let lam := s ^ 2
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := by dsimp only [lam]; nlinarith
  have hsqrt : Real.sqrt lam = s := Real.sqrt_sq hs_pos.le
  have hlam_small : Real.sqrt lam ≤ U.d ⟨0, by omega⟩ / (2 * ∑ j : Fin n, U.d j) := by
    rw [hsqrt]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hI_val := scaleSepInst_valid hU hlam0 hlam1
  refine ⟨scaleSepInst U lam, hI_val, ?_⟩
  have h1 := wRandUniv_le_scaleSep_cRandInst hn hU hlam0 hlam1 hlam_small
  rw [hsqrt] at h1
  have hc_le : cRandInst (scaleSepInst U lam) ≤ 3 := by
    have hu := cRandInst_le_upper hn hI_val
    have hpow_nn : 0 ≤ c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by unfold c1Rand; positivity
    linarith [exp_one_bounds.2]
  have hc_nn : 0 ≤ cRandInst (scaleSepInst U lam) := by
    have hge1 : 1 ≤ cRandInst (scaleSepInst U lam) :=
      le_csInf ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), mainThm1_upper_pointwise hn hI_val⟩
        (fun _ ⟨_, hR⟩ => one_le_of_isRandCompetitive hI_val hR)
    linarith
  have hlam_le_s : lam ≤ s := by dsimp only [lam]; nlinarith
  have hfac_sub : (1 + ((n : ℝ) + 1) * lam) * (1 + s) - 1 ≤ 3 * ((n : ℝ) + 2) * s := by
    have hns : ((n : ℝ) + 1) * lam ≤ ((n : ℝ) + 1) * s :=
      mul_le_mul_of_nonneg_left hlam_le_s (by positivity)
    have hprod : ((n : ℝ) + 1) * lam * s ≤ ((n : ℝ) + 1) * s := by nlinarith
    nlinarith
  have hs_eps : s ≤ ε / (12 * ((n : ℝ) + 2)) := min_le_right _ _
  have h3s : 3 * ((n : ℝ) + 2) * s * 3 ≤ ε := by
    have hpos : 0 < 12 * ((n : ℝ) + 2) := by positivity
    have hle := (le_div_iff₀ hpos).1 hs_eps
    nlinarith
  nlinarith

lemma wRandUniv_le_vRand {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    wRandUniv U ≤ vRand n := by
  have hBdd : BddAbove { r : ℝ | ∃ I : MSSRInstance n, I.Valid ∧ r = cRandInst I } :=
    ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), fun _ ⟨_, hI, h⟩ => h ▸ cRandInst_le_upper hn hI⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨I, hI, hge⟩ := exists_mssr_ge_wRandUniv_sub hn hU (show 0 < (wRandUniv U - vRand n) / 2 by linarith)
  have hle : cRandInst I ≤ vRand n := le_csSup hBdd ⟨I, hI, rfl⟩
  linarith

lemma wRand_bddAbove {n : ℕ} (hn : 1 ≤ n) :
    BddAbove { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = wRandUniv U } :=
  ⟨vRand n, fun _ ⟨_, hU, h⟩ => h ▸ wRandUniv_le_vRand hn hU⟩

lemma wRand_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : wRand m ≤ wRand n := by
  let U0 : OBUniverse m := ⟨fun i => (i.val : ℝ) + 1⟩
  have hU0 : U0.Valid := ⟨fun i => by positivity, fun a b hab => by
    have : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.2 hab; linarith⟩
  have hne : { r : ℝ | ∃ U : OBUniverse m, U.Valid ∧ r = wRandUniv U }.Nonempty :=
    ⟨wRandUniv U0, U0, hU0, rfl⟩
  unfold wRand
  apply csSup_le hne
  rintro r ⟨U, hU, rfl⟩
  let U' : OBUniverse n := ⟨fun i =>
    if hi : i.val < m then U.d ⟨i.val, hi⟩
    else U.d ⟨m - 1, by omega⟩ + ((i.val - m + 1 : ℕ) : ℝ)⟩
  have hU'_val : U'.Valid := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · dsimp only [U']
      split_ifs with hi
      · exact hU.1 _
      · have := hU.1 ⟨m - 1, by omega⟩; positivity
    · dsimp only [U']
      split_ifs with ha hb hb
      · exact hU.2 hab
      · have hle : U.d ⟨a.val, ha⟩ ≤ U.d ⟨m - 1, by omega⟩ :=
          hU.2.monotone (show (⟨a.val, ha⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by change a.val ≤ m - 1; omega)
        have hpos : (0 : ℝ) < ((b.val - m + 1 : ℕ) : ℝ) := by positivity
        linarith
      · exfalso; have : a.val < b.val := hab; omega
      · have hlt : a.val - m + 1 < b.val - m + 1 := by have : a.val < b.val := hab; omega
        have hcast : ((a.val - m + 1 : ℕ) : ℝ) < ((b.val - m + 1 : ℕ) : ℝ) := Nat.cast_lt.2 hlt
        linarith
  have hagree : ∀ i : Fin m, U'.d ⟨i.val, by omega⟩ = U.d i := by
    intro i; dsimp only [U']; simp [i.isLt]
  exact le_trans (wRandUniv_le_extension hm hmn hU hU'_val hagree)
    (le_csSup (wRand_bddAbove (by omega)) ⟨U', hU'_val, rfl⟩)

/-- Main Theorem 2 Part A (Forward Bound): `cRandInst I ≤ wRand n` for every valid `I`. -/
theorem cRandInst_le_wRand {n : ℕ} (hn : 1 ≤ n) {I : MSSRInstance n} (hI : I.Valid) :
    cRandInst I ≤ wRand n := by
  obtain ⟨H⟩ := EssentialHull.exists hn hI
  calc cRandInst I
      ≤ wRandUniv H.toOBUniverse := cRandInst_le_wRandUniv hI H
    _ ≤ wRand H.len := le_csSup (wRand_bddAbove H.hlen_pos) ⟨H.toOBUniverse, H.toOBUniverse_valid, rfl⟩
    _ ≤ wRand n := wRand_mono H.hlen_pos H.hlen_le

/-- **Main Theorem 2 Part A (Randomized Level-Bidding Characterization):**
`v_{n+1}^{rand} = W_n^{rand}` for every `n ≥ 1`. -/
theorem vRand_eq_wRand {n : ℕ} (hn : 1 ≤ n) : vRand n = wRand n := by
  apply le_antisymm
  · have hne : { r : ℝ | ∃ I : MSSRInstance n, I.Valid ∧ r = cRandInst I }.Nonempty :=
      ⟨cRandInst (canonicalMSSRInst n), canonicalMSSRInst n, canonicalMSSRInst_valid n, rfl⟩
    unfold vRand
    apply csSup_le hne
    rintro r ⟨I, hI, rfl⟩
    exact cRandInst_le_wRand hn hI
  · let U0 : OBUniverse n := ⟨fun i => (i.val : ℝ) + 1⟩
    have hU0 : U0.Valid := ⟨fun i => by positivity, fun a b hab => by
      have : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.2 hab; linarith⟩
    have hne : { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = wRandUniv U }.Nonempty :=
      ⟨wRandUniv U0, U0, hU0, rfl⟩
    unfold wRand
    apply csSup_le hne
    rintro r ⟨U, hU, rfl⟩
    exact wRandUniv_le_vRand hn hU

end MultislopeSki

end
