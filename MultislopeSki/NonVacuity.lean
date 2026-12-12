module

public import MultislopeSki.DetStructure
public import MultislopeSki.DetOBCerts
public import MultislopeSki.RandCharExt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 11: Concrete Non-Vacuity Witnesses (`MultislopeSki/NonVacuity.lean`)

Provides concrete kernel-verified witnesses discharging `NonVacuitySpec` (`NV1`–`NV5`) from
`MultislopeSki/Statement.lean`, ruling out `sInf`/`sSup` `0`-collapse and vacuous universal
quantification across every component of the model:
- `NV1`: Classical 2-option ski rental `classicalSkiInst` (`Valid`, `optCost 2 = 1`, `1 < vRand 1 < 2`).
- `NV2`: Two-threshold universe `univ12 = {1, 2}` (`Valid`, `obRandUniv = 4 / 3 > 1`).
- `NV3`: Non-geometric 3-threshold universe `univNonGeom3 = {1, 12/5, 102/25}` (`Valid`, `obRandUniv = 102 / 67`).
- `NV4`: Meng §7 `n = 7` Catalan witness `tableWitness7` and positive integer CW vector `cwVec7`
  (`21 * cwVec7 i < 8 * (B_{p₇} cwVec7) i` for all `i : Fin 7`, certifying `21 / 8 < ρ(B_{p₇})`).
- `NV5`: Constant-lag witness `constLagTable 3 3` (`IsCatalanTable 3`, `catalanDepth = 1`,
  `ρ(B_{p_{3,3}}) ≤ 2` via the universal tree-depth bound at `L = 1`).
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. `NV1` — Classical 2-Option Ski Rental Witness -/

/-- `NV1`: `classicalSkiInst` is valid, achieves `optCost 2 = 1`, and satisfies `1 < vRand 1 < 2`. -/
theorem nonVacuity_NV1 :
    classicalSkiInst.Valid ∧ optCost classicalSkiInst 2 = 1 ∧
      1 < vRand 1 ∧ vRand 1 < 2 := by
  have hval : classicalSkiInst.Valid := by
    refine ⟨by simp [classicalSkiInst], by simp [classicalSkiInst], ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [classicalSkiInst]
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [classicalSkiInst]
    · intro i; fin_cases i <;> simp [classicalSkiInst]
  have hopt : optCost classicalSkiInst 2 = 1 := by
    unfold optCost
    apply le_antisymm
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))) (by simp [classicalSkiInst])
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i <;> simp [classicalSkiInst]
  have hv1_lo : 1 < vRand 1 := by
    rw [vRand_one, one_lt_div (by linarith [exp_one_bounds.1])]
    linarith
  have hv1_hi : vRand 1 < 2 := by
    rw [vRand_one, div_lt_iff₀ (by linarith [exp_one_bounds.1])]
    linarith [exp_one_bounds.1]
  exact ⟨hval, hopt, hv1_lo, hv1_hi⟩

/-! ### 2. `NV2` & `NV3` — Finite-Universe Randomized Online Bidding Witnesses -/

/-- `NV2`: `univ12 = {1, 2}` is valid and attains `obRandUniv univ12 = 4 / 3 > 1`. -/
theorem nonVacuity_NV2 :
    univ12.Valid ∧ obRandUniv univ12 = (4 : ℝ) / 3 ∧ 1 < obRandUniv univ12 := by
  have hval : univ12.Valid := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · fin_cases i <;> simp [univ12]
    · fin_cases a <;> fin_cases b <;> simp_all [univ12]
  have heq : obRandUniv univ12 = (4 : ℝ) / 3 := by
    rw [obRandUniv_two_eq univ12 hval]
    simp [univ12]; norm_num
  exact ⟨hval, heq, by linarith⟩

/-- `NV3`: `univNonGeom3 = {1, 12/5, 102/25}` is valid and attains `obRandUniv = 102 / 67`. -/
theorem nonVacuity_NV3 :
    univNonGeom3.Valid ∧ obRandUniv univNonGeom3 = (102 : ℝ) / 67 :=
  ⟨univNonGeom3_valid_and_eq.1, univNonGeom3_valid_and_eq.2.1⟩

/-! ### 3. `NV4` — Meng §7 `n = 7` Catalan Table & Integer Collatz–Wielandt Witness -/

private lemma tableWitness7_isCatalan : IsCatalanTable 7 tableWitness7 := by
  refine ⟨by omega, rfl, rfl, ?_, ?_⟩
  · intro j hj1 hj7
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i j hij hj7
    have hci : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    have hcj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hci with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hcj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | decide

/-- `NV4`: `tableWitness7` is a valid size-7 Catalan table, `cwVec7` is strictly positive,
every row satisfies `21 * cwVec7 i < 8 * (B_{p₇} cwVec7) i`, and `21 / 8 < ρ(B_{p₇})`. -/
theorem nonVacuity_NV4 :
    IsCatalanTable 7 tableWitness7 ∧
    (∀ i : Fin 7, 0 < cwVec7 i) ∧
    (∀ i : Fin 7, (21 : ℝ) * cwVec7 i < 8 * ((bMatrix 7 tableWitness7).mulVec cwVec7) i) ∧
    (21 : ℝ) / 8 < spectralRadius (bMatrix 7 tableWitness7) := by
  have hp : IsCatalanTable 7 tableWitness7 := tableWitness7_isCatalan
  have hw_pos : ∀ i : Fin 7, 0 < cwVec7 i := by
    intro i; fin_cases i <;> norm_num [cwVec7]
  have hrow : ∀ i : Fin 7,
      (21 : ℝ) * cwVec7 i < 8 * ((bMatrix 7 tableWitness7).mulVec cwVec7) i := by
    intro i
    rw [bMatrix_mulVec_eq hp cwVec7 i]
    have hq0 : catalanQ tableWitness7 7 0 = 2 := by decide
    have hq1 : catalanQ tableWitness7 7 1 = 4 := by decide
    have hq2 : catalanQ tableWitness7 7 2 = 5 := by decide
    have hq3 : catalanQ tableWitness7 7 3 = 6 := by decide
    have hq4 : catalanQ tableWitness7 7 4 = 6 := by decide
    have hq5 : catalanQ tableWitness7 7 5 = 7 := by decide
    have hq6 : catalanQ tableWitness7 7 6 = 7 := by decide
    fin_cases i
    · simp only [hq0, bAncSum, cwVec7]; norm_num
    · simp only [hq1, bAncSum, cwVec7]; norm_num
    · simp only [hq2, bAncSum, tableWitness7, cwVec7]; norm_num
    · simp only [hq3, bAncSum, tableWitness7, cwVec7]; norm_num
    · simp only [hq4, bAncSum, tableWitness7, cwVec7]; norm_num
    · simp only [hq5, bAncSum, tableWitness7, cwVec7]; norm_num
    · simp only [hq6, bAncSum, tableWitness7, cwVec7]; norm_num
  have hrad : (21 : ℝ) / 8 < spectralRadius (bMatrix 7 tableWitness7) := by
    refine lt_spectralRadius_of_cw (by omega) (bMatrix_nonneg tableWitness7) hw_pos fun i => ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 8)]
    linarith [hrow i]
  exact ⟨hp, hw_pos, hrow, hrad⟩

/-! ### 4. `NV5` — Tree-Depth Witness (`constLagTable 3 3`) & `NonVacuitySpec` Assembly -/

/-- `NV5`: `constLagTable 3 3` is a valid size-3 Catalan table with tree depth `1` and
`spectralRadius (bMatrix 3 (constLagTable 3 3)) ≤ 2`. -/
theorem nonVacuity_NV5 :
    IsCatalanTable 3 (constLagTable 3 3) ∧
    catalanDepth (constLagTable 3 3) 2 = 1 ∧
    spectralRadius (bMatrix 3 (constLagTable 3 3)) ≤ 2 := by
  have hp : IsCatalanTable 3 (constLagTable 3 3) := constLagTable_isCatalan 3 3 (by omega) (by omega)
  have hdepth : catalanDepth (constLagTable 3 3) 2 = 1 := by decide
  have hbound : spectralRadius (bMatrix 3 (constLagTable 3 3)) ≤ 2 := by
    have htd := bMatrix_tree_depth_bound hp
    change spectralRadius (bMatrix 3 (constLagTable 3 3)) ≤
      4 * (Real.cos (Real.pi / ((catalanDepth (constLagTable 3 3) 2 : ℝ) + 3))) ^ 2 at htd
    rw [hdepth] at htd
    have harg : Real.pi / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by norm_num
    rw [harg, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)] at htd
    linarith
  exact ⟨hp, hdepth, hbound⟩

/-- Complete assembly of `NonVacuitySpec` (`NV1`–`NV5`) from `MultislopeSki/NonVacuity.lean`. -/
theorem nonVacuity_proved : NonVacuitySpec :=
  ⟨nonVacuity_NV1, nonVacuity_NV2, nonVacuity_NV3, nonVacuity_NV4, nonVacuity_NV5⟩

end MultislopeSki

end
