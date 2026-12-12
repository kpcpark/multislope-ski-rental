module

public import MultislopeSki.Statement
public import MultislopeSki.Base
public import MultislopeSki.RandS2
public import MultislopeSki.RandUpper
public import MultislopeSki.RandLower
public import MultislopeSki.RandChar
public import MultislopeSki.RandCharExt
public import MultislopeSki.RandOBLP
public import MultislopeSki.DetOBSpec
public import MultislopeSki.DetOBCerts
public import MultislopeSki.DetStructure
public import MultislopeSki.NonVacuity

/-!
# Multislope Ski Rental and Finite-Universe Online Bidding
## Module 12: Thin Master Assembly (`MultislopeSki/Master.lean`)

Thin master assembly importing all 12 preceding modules (`Statement`, `Base`, `RandS2`,
`RandUpper`, `RandLower`, `RandChar`, `RandCharExt`, `RandOBLP`, `DetOBSpec`, `DetOBCerts`,
`DetStructure`, and `NonVacuity`) and discharging every top-level `: Prop` specification in
`MultislopeSki/Statement.lean` verbatim with zero `sorry`, zero custom `axiom`, zero
`native_decide`, and zero `maxHeartbeats` overrides:

1. `mainTheorem1Spec : MainTheorem1Spec` — Full resolution of Meng §7 (`arXiv:2612.13287v1`, p. 25)
   randomized convergence rate: with explicit rational constants `c₁ = 1/10000` and `c₂ = 60`,
   for every `n ≥ 1`, `c₁ n^{-2/3} ≤ e - v_{n+1}^{rand} ≤ e - OB_n^{rand} ≤ c₂ n^{-2/3}` with
   constructive finite-support upper bounds and Yao-minimax lower bounds for both online bidding
   and multislope ski rental.
2. `mainTheorem2Spec : MainTheorem2Spec` — Full resolution of Meng §7 randomized level-bidding
   characterization `v_{n+1}^{rand} = W_n^{rand}` (`n ≥ 1`), classical `v₂^{rand} = W₁^{rand} = e/(e-1)`,
   Augustine–Irani–Swamy general directed (quasi-metric) power-down transfer `pdRand n = vRand n`, exact `O(n²)`
   DAG unit-flow LP equivalence and strong duality for `OB^{rand}(U)`, and exact small-`n` values
   (`OB₁^{rand} = 1`, `OB₂^{rand} = 4/3`, `OB^{rand}({1,2,4}) = 3/2`, and non-geometric
   `OB₃^{rand} ≥ OB^{rand}({1, 12/5, 102/25}) = 102/67 > 3/2`).
3. `mainTheorem3Spec : MainTheorem3Spec` — Complete proof of Meng §7's unproved deterministic
   online-bidding spectral theorem `OB_n = max_{p ∈ T_n} ρ(B_p)`, strict monotonicity
   `OB_n < OB_{n+1}` (`n ≥ 1`), exact lag-1 formula `ρ(B_{lag-1, m}) = 1 + 2 cos(2π/(m+3))`,
   exact dichotomy (`1 ≤ n ≤ 6` equality via 59 rational CW certs vs `n ≥ 7` strict failure via
   7 integer CW certs), and `3 < OB₁₃`.
4. `mainTheorem4Spec : MainTheorem4Spec` — Universal deterministic spectral structure toward
   Conjecture 7.1: tree-depth bounds `ρ(B_p) ≤ 4 cos²(π/(L+3))` and `1 + ρ(C_p) ≤ 4 cos²(π/(L+4))`
   for all `m ≥ 1` and `p ∈ T_m`, unsigned nonnegative 3-term elimination matrices `M_p^{(B)}` and
   `M_p^{(C)}` with monotone positive Perron vectors and `1 ≤ ρ(M_p)` for all `m ≥ 2`, and sharp
   uniform `(1/2) m^{-2/3}` spectral gap for every constant-lag-`K` table `constLagTable m K`.
5. `nonVacuitySpec : NonVacuitySpec` — Concrete kernel-verified witnesses `NV1`–`NV5` ruling out
   `sInf`/`sSup` `0`-collapse and vacuous universal quantification.
-/

@[expose] public section

namespace MultislopeSki

/-- **Main Theorem 1:** Exact two-sided `Θ(n^{-2/3})` randomized convergence rate for both
    multislope ski rental and finite-universe online bidding (`c₁ = 1/10000`, `c₂ = 60`). -/
theorem mainTheorem1Spec : MainTheorem1Spec :=
  fun _ hn =>
    ⟨fun _ hI => mainThm1_upper_pointwise hn hI,
     vRand_le_upper hn,
     obRand_le_vRand hn,
     mainThm1_lower_ob_yao hn,
     mainThm1_lower_mssr_yao hn,
     obRand_ge_lower hn⟩

/-- **Main Theorem 2:** Randomized level-bidding characterization `v_{n+1}^{rand} = W_n^{rand}`,
    general directed (quasi-metric) power-down transfer `pdRand n = vRand n`, `O(n²)` DAG unit-flow LP strong
    duality, and exact small-`n` online bidding values (`OB₁=1`, `OB₂=4/3`, `OB₃ ≥ 102/67 > 3/2`). -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  ⟨fun _ hn =>
     ⟨vRand_eq_wRand hn,
      pdRand_eq_vRand hn,
      fun _ hI => cRandInst_le_wRand hn hI,
      fun _ hU _ hε => exists_mssr_ge_wRandUniv_sub hn hU hε⟩,
   ⟨vRand_one, wRand_one⟩,
   fun _ hn _ hU => obRandUniv_eq_dagLP_and_dual hn hU,
   obRand_one,
   obRandUniv_two_eq,
   obRand_two,
   univGeom3_valid_and_eq,
   univNonGeom3_valid_and_eq⟩

/-- **Main Theorem 3:** Complete proof of Meng §7's deterministic online-bidding spectral formula
    `OB_n = max_{p ∈ T_n} ρ(B_p)`, strict monotonicity, lag-1 formula, `n ≤ 6` vs `n ≥ 7`
    dichotomy, and `OB₁₃ > 3`. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  mainTheorem3_proved

/-- **Main Theorem 4:** Universal tree-depth bounds for `B_p` and `C_p`, unsigned nonnegative
    3-term elimination matrices `M_p^{(B)}` and `M_p^{(C)}` with `ρ ≥ 1`, and uniform
    `(1/2) m^{-2/3}` spectral gap for all `constLagTable m K`. -/
theorem mainTheorem4Spec : MainTheorem4Spec :=
  mainTheorem4_proved

/-- **Non-Vacuity (`NV1`–`NV5`):** Concrete kernel-verified witnesses across all model components. -/
theorem nonVacuitySpec : NonVacuitySpec :=
  nonVacuity_proved

/-- **Master Conjunction:** All five headline specifications verified jointly. -/
theorem multislopeSki_master :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧
      MainTheorem4Spec ∧ NonVacuitySpec :=
  ⟨mainTheorem1Spec, mainTheorem2Spec, mainTheorem3Spec, mainTheorem4Spec, nonVacuitySpec⟩

/-- Explicit universal `∀ n ≥ 1` summary of the two-sided randomized `Θ(n^{-2/3})` rate. -/
theorem multislopeSki_randomized_rate_all :
    ∀ n : ℕ, 1 ≤ n →
      c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ Real.exp 1 - vRand n ∧
      Real.exp 1 - vRand n ≤ Real.exp 1 - obRand n ∧
      Real.exp 1 - obRand n ≤ c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  intro n hn
  have h1 := vRand_le_upper hn
  have h2 := obRand_le_vRand hn
  have h3 := obRand_ge_lower hn
  exact ⟨by linarith, by linarith, by linarith⟩

end MultislopeSki

end
