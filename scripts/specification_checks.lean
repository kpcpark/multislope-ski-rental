module

public import MultislopeSki

/-!
# Standalone Specification Sanity & Edge-Case Checks (`scripts/specification_checks.lean`)

Machine-checked companion to `REVIEW_GUIDE.md` ("Specification Sanity Checks & Implicit Conventions"),
verifying:
1. Negative trap counterexamples: invalid MSSR buy costs (`b 1 = 0`), non-monotone schedule times,
   non-positive bidding universe threshold, incomplete bid sequence failing to cover `d 1`,
   empty level-bidding sequence, invalid Catalan table (`p 1 = 1` for `m = 2`), and
   power-down triangle-inequality violation.
2. Worked example & concrete parameter reproductions: `OB^{rand}({1, 3}) = 9/7 < 4/3 = OB_2^{rand}`,
   strict non-geometric separation `OB^{rand}({1, 12/5, 102/25}) - OB^{rand}({1, 2, 4}) = 3/134`,
   exact deterministic values `OB_1 = 1` and `OB_3 = 2`, `n = 7` and `n = 13` lower bounds,
   and `NV5` tree-depth witness `ρ(B_{p_{3,3}}) ≤ 2`.
3. Direct compile-time locks matching every `: Prop` specification in `MultislopeSki/Statement.lean`.
-/

public section

namespace MultislopeSki.SpecChecks

/-! ### 1. Negative Trap Counterexamples -/

theorem invalid_mssr_non_monotone_b :
    ¬ ({ b := fun _ => 0, r := fun i => if i.val = 0 then 1 else 0 } : MSSRInstance 1).Valid := by
  intro h
  have hlt : (0 : Fin 2) < 1 := by decide
  have hmono := h.2.2.1 hlt
  norm_num at hmono

theorem invalid_schedule_decreasing_times :
    ¬ ({ steps := [(2, 1), (1, 1)] } : Schedule 1).Valid := by
  intro h
  have hpw := h.2
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hpw
  linarith [hpw.1]

theorem invalid_ob_universe_non_pos :
    ¬ ({ d := fun i => if i.val = 0 then 0 else 2 } : OBUniverse 2).Valid := by
  intro h
  have h0 := h.1 0
  simp at h0

theorem invalid_ob_bids_missing_top : ¬ ValidOBBids univ12 [1] := by
  intro h
  obtain ⟨x, hx, hle⟩ := h.2 1
  simp only [List.mem_singleton] at hx
  subst hx
  simp only [univ12] at hle
  norm_num at hle

theorem invalid_lb_empty_steps : ¬ lbStepsValid univ12 none [] := by
  intro h
  exact h

theorem invalid_catalan_table_ge_j : ¬ IsCatalanTable 2 (fun j => j) := by
  intro h
  have hlt := h.2.2.2.1 1 (by omega) (by omega)
  exact Nat.lt_irrefl 1 hlt

theorem invalid_powerdown_triangle :
    ¬ ({ r := fun i => match i.val with | 0 => 1 | 1 => 1 / 2 | _ => 0,
         trans := fun i j =>
           if i = j then 0
           else if i.val = 0 ∧ j.val = 2 then 5
           else 1 } : PowerDownInstance 2).Valid := by
  intro h
  have htri := h.2.2.2.2.2.1 0 1 2
  norm_num at htri

/-! ### 2. Worked Example & Concrete Parameter Reproductions -/

def univ13 : OBUniverse 2 where
  d := fun i => if i.val = 0 then 1 else 3

theorem worked_example_ob2_suboptimal_13 :
    univ13.Valid ∧ obRandUniv univ13 = (9 : ℝ) / 7 ∧ obRandUniv univ13 < obRand 2 := by
  have hval : univ13.Valid := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · fin_cases i <;> simp [univ13]
    · fin_cases a <;> fin_cases b <;> simp_all [univ13]
  have heq : obRandUniv univ13 = (9 : ℝ) / 7 := by
    rw [obRandUniv_two_eq univ13 hval]
    simp [univ13]; norm_num
  have hlt : obRandUniv univ13 < obRand 2 := by
    rw [heq, obRand_two]; norm_num
  exact ⟨hval, heq, hlt⟩

theorem worked_example_ob3_strict_gap :
    obRandUniv univGeom3 = (3 : ℝ) / 2 ∧
    obRandUniv univNonGeom3 = (102 : ℝ) / 67 ∧
    obRandUniv univNonGeom3 - obRandUniv univGeom3 = (3 : ℝ) / 134 := by
  have hg := univGeom3_valid_and_eq.2
  have hng := univNonGeom3_valid_and_eq.2.1
  refine ⟨hg, hng, ?_⟩
  rw [hg, hng]; norm_num

theorem worked_example_det_ob_exact_small :
    obDet 1 = 1 ∧ obDet 3 = 2 := by
  constructor
  · have h1 := obDet_eq_lag1_le_six 1 (by omega) (by omega)
    have harg : 2 * Real.pi / ((1 : ℕ) + 3 : ℝ) = Real.pi / 2 := by norm_num; ring
    rw [h1, harg, Real.cos_pi_div_two]; ring
  · have h3 := obDet_eq_lag1_le_six 3 (by omega) (by omega)
    have harg : 2 * Real.pi / ((3 : ℕ) + 3 : ℝ) = Real.pi / 3 := by norm_num; ring
    rw [h3, harg, Real.cos_pi_div_three]; ring

theorem worked_example_det_ob_thresholds :
    (21 : ℝ) / 8 < spectralRadius (bMatrix 7 tableWitness7) ∧
    (3 : ℝ) < obDet 13 ∧
    catalanDepth (constLagTable 3 3) 2 = 1 ∧
    spectralRadius (bMatrix 3 (constLagTable 3 3)) ≤ 2 :=
  ⟨nonVacuity_NV4.2.2.2, three_lt_obDet_thirteen, nonVacuity_NV5.2.1, nonVacuity_NV5.2.2⟩

/-! ### 3. Direct Spec Lock Reproductions -/

example : MainTheorem1Spec := mainTheorem1Spec
example : MainTheorem2Spec := mainTheorem2Spec
example : MainTheorem3Spec := mainTheorem3Spec
example : MainTheorem4Spec := mainTheorem4Spec
example : NonVacuitySpec := nonVacuitySpec
example :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧
      MainTheorem4Spec ∧ NonVacuitySpec := multislopeSki_master

end MultislopeSki.SpecChecks

#eval IO.println "SPECIFICATION_CHECKS_PASS"

end
