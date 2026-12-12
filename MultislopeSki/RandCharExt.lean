module

public import MultislopeSki.RandChar

/-!
# MultislopeSki/RandCharExt.lean — Module 6: Classical Ski Rental & Power-Down Transfer

Companion leaf to `MultislopeSki/RandChar.lean`, completing Main Theorem 2 Part A:
1. Classical 2-option randomized ski rental: `wRand 1 = e / (e - 1)` and `vRand 1 = e / (e - 1)`
   via elementary finite geometric-sum primal and Yao-minimax dual certificates (zero integrals).
2. General directed (quasi-metric) power-down transfer (Augustine–Irani–Swamy / Meng Cor. 3.7):
   `pdRand n = vRand n` for every `n ≥ 1` via round-trip MSSR reduction and directed
   star quasi-metric embedding.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Classical 2-Option Ski Rental: `wRand 1 = vRand 1 = e / (e - 1)` -/

private lemma geom_telescoping_sum (q : ℝ) :
    ∀ j : ℕ, (q - 1) * ∑ k ∈ Finset.range j, q ^ k = q ^ j - 1
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_telescoping_sum q j, pow_succ]
    ring

private lemma arith_geom_telescoping (q δ : ℝ) :
    ∀ j : ℕ, (q - 1) * ∑ k ∈ Finset.range j, ((k : ℝ) + 1) * δ * q ^ k =
      (j : ℝ) * δ * q ^ j - δ * ∑ k ∈ Finset.range j, q ^ k
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, mul_add, arith_geom_telescoping q δ j, Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private lemma wRandUniv_one_le_approx {U : OBUniverse 1} (hU : U.Valid) {M : ℕ} (hM : 1 ≤ M) :
    wRandUniv U ≤ (Real.exp 1 + Real.exp 1 / (M : ℝ)) / (Real.exp 1 - 1) := by
  let d0 := U.d 0
  have hd0 : 0 < d0 := hU.1 0
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let δ : ℝ := 1 / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let q : ℝ := Real.exp δ
  have hq_gt1 : 1 < q := Real.one_lt_exp_iff.2 hδ_pos
  have hq_pos : 0 < q := by linarith
  have hqM : q ^ M = Real.exp 1 := by
    dsimp only [q, δ]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hM_pos.ne']
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith [Real.one_lt_exp_iff.2 zero_lt_one]
  let μ : RandLBStrat 1 :=
    ⟨M, fun k => (q - 1) / (Real.exp 1 - 1) * q ^ k.val,
        fun k => [(d0 * (((k.val : ℝ) + 1) * δ), 0)]⟩
  have hμ_valid : μ.Valid U := by
    refine ⟨fun k => by positivity, ?_, fun k => ?_⟩
    · dsimp only [μ]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => q ^ i) M]
      have htel := geom_telescoping_sum q M; rw [hqM] at htel
      have hsum : ∑ i ∈ Finset.range M, q ^ i = (Real.exp 1 - 1) / (q - 1) := by
        rw [eq_div_iff (by linarith : q - 1 ≠ 0), mul_comm]; exact htel
      rw [hsum]; field_simp [he1_pos.ne', (show q - 1 ≠ 0 by linarith)]
    · refine ⟨by positivity, fun _ => ?_, rfl⟩
      have hk_le : ((k.val : ℝ) + 1) * δ ≤ 1 := by
        dsimp only [δ]
        have h1 : (k.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
        rw [mul_one_div, div_le_one hM_pos]; exact h1
      change d0 * (((k.val : ℝ) + 1) * δ) ≤ d0; nlinarith
  have hμ_comp : IsRandLBCompetitive U μ ((Real.exp 1 + Real.exp 1 / (M : ℝ)) / (Real.exp 1 - 1)) := by
    apply isRandLBCompetitive_of_le_last (by omega) hU hμ_valid
    intro y hy0 hyL
    let x := y / d0
    have hx0 : 0 < x := div_pos hy0 hd0
    have hx1 : x ≤ 1 := (div_le_one hd0).2 hyL
    have hy_eq : y = d0 * x := (mul_div_cancel₀ y hd0.ne').symm
    let j := Nat.floor ((M : ℝ) * x)
    have hj_le_M : j ≤ M := Nat.floor_le_of_le (by nlinarith)
    have hj_δ_le : (j : ℝ) * δ ≤ x := by
      have hfl : (j : ℝ) ≤ (M : ℝ) * x := Nat.floor_le (by positivity)
      dsimp only [δ]; rw [mul_one_div, div_le_iff₀ hM_pos]; linarith
    have hcost_k : ∀ k : Fin M,
        lbCost U (μ.strats k) y =
          d0 * (if k.val < j then ((k.val : ℝ) + 1) * δ + 1 else x) := by
      intro k
      unfold lbCost lbCostAux; simp only [zero_add]
      have hiff : y < d0 * (((k.val : ℝ) + 1) * δ) ↔ ¬ k.val < j := by
        rw [hy_eq, mul_lt_mul_iff_right₀ hd0]
        constructor
        · intro hlt hk
          have hk1 : (k.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
          have h1 : ((k.val : ℝ) + 1) * δ ≤ (j : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδ_pos.le
          linarith
        · intro hnot
          have hj_le_k : j ≤ k.val := Nat.le_of_not_lt hnot
          have hlt_fl : (M : ℝ) * x < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          have hjk : (j : ℝ) + 1 ≤ (k.val : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj_le_k
          dsimp only [δ]; rw [mul_one_div, lt_div_iff₀ hM_pos]; linarith
      have hyL0 : y ≤ U.d 0 := by simpa [d0] using hyL
      split_ifs with h1 h2 h2
      · exact False.elim ((hiff.1 h1) h2)
      · exact hy_eq
      · rw [max_eq_right hyL0]; change d0 * (((k.val : ℝ) + 1) * δ) + d0 = _; ring
      · exact False.elim (h1 (hiff.2 h2))
    have hrand_eq : randLBCost U μ y =
        d0 / (Real.exp 1 - 1) *
          ((q - 1) * ∑ k ∈ Finset.range j, (((k : ℝ) + 1) * δ + 1) * q ^ k +
           (q - 1) * (∑ k ∈ Finset.Ico j M, q ^ k) * x) := by
      unfold randLBCost; simp_rw [hcost_k]
      have hrewrite :
          ∑ k : Fin M, μ.weights k * (d0 * (if k.val < j then ((k.val : ℝ) + 1) * δ + 1 else x)) =
          d0 / (Real.exp 1 - 1) * ((q - 1) *
            ∑ k ∈ Finset.range M, q ^ k * (if k < j then ((k : ℝ) + 1) * δ + 1 else x)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          ((q - 1) / (Real.exp 1 - 1) * q ^ k) *
            (d0 * (if k < j then ((k : ℝ) + 1) * δ + 1 else x))) M]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hrewrite, ← Finset.sum_range_add_sum_Ico _ hj_le_M]
      have hs1 : ∑ k ∈ Finset.range j, q ^ k * (if k < j then ((k : ℝ) + 1) * δ + 1 else x) =
          ∑ k ∈ Finset.range j, (((k : ℝ) + 1) * δ + 1) * q ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk; simp only [hk, ↓reduceIte]; ring
      have hs2 : ∑ k ∈ Finset.Ico j M, q ^ k * (if k < j then ((k : ℝ) + 1) * δ + 1 else x) =
          (∑ k ∈ Finset.Ico j M, q ^ k) * x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk; simp only [not_lt_of_ge hk.1, ↓reduceIte]
      rw [hs1, hs2]; ring
    have hS_split : ∑ k ∈ Finset.range j, (((k : ℝ) + 1) * δ + 1) * q ^ k =
        (∑ k ∈ Finset.range j, ((k : ℝ) + 1) * δ * q ^ k) + ∑ k ∈ Finset.range j, q ^ k := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    have hIco : (q - 1) * ∑ k ∈ Finset.Ico j M, q ^ k = Real.exp 1 - q ^ j := by
      have h1 := geom_telescoping_sum q M; have h2 := geom_telescoping_sum q j
      rw [← Finset.sum_range_add_sum_Ico _ hj_le_M, mul_add, hqM] at h1; linarith
    have htel_ag := arith_geom_telescoping q δ j
    have htel_g := geom_telescoping_sum q j
    have hsum_j : ∑ k ∈ Finset.range j, q ^ k = (q ^ j - 1) / (q - 1) := by
      rw [eq_div_iff (by linarith : q - 1 ≠ 0), mul_comm]; exact htel_g
    have h1_sub : 1 - δ / (q - 1) ≤ δ := by
      have hexp := Real.add_one_le_exp (-δ); rw [Real.exp_neg] at hexp
      have hq_sub : q - 1 ≤ δ * q := by
        have hmul : (1 - δ) * q ≤ q⁻¹ * q := by nlinarith [hexp, hq_pos]
        rw [inv_mul_cancel₀ hq_pos.ne'] at hmul; linarith
      have hdiv : 1 / q ≤ δ / (q - 1) := by
        rw [div_le_div_iff₀ hq_pos (by linarith : 0 < q - 1)]; linarith
      have h1q : 1 - 1 / q ≤ δ := by rw [one_div]; linarith
      linarith
    have hqj_sub : q ^ j - 1 ≤ Real.exp 1 * x := by
      have hqj_eq : q ^ j = Real.exp ((j : ℝ) * δ) := by dsimp only [q]; rw [← Real.exp_nat_mul]
      have hneg := Real.add_one_le_exp (-((j : ℝ) * δ)); rw [Real.exp_neg] at hneg
      have hpos_qj : 0 < Real.exp ((j : ℝ) * δ) := Real.exp_pos _
      have hmul : (1 - (j : ℝ) * δ) * Real.exp ((j : ℝ) * δ) ≤ 1 := by
        have h1 : (1 - (j : ℝ) * δ) * Real.exp ((j : ℝ) * δ) ≤
            (Real.exp ((j : ℝ) * δ))⁻¹ * Real.exp ((j : ℝ) * δ) := by nlinarith [hneg, hpos_qj]
        rwa [inv_mul_cancel₀ hpos_qj.ne'] at h1
      have hqj_le_e : Real.exp ((j : ℝ) * δ) ≤ Real.exp 1 := Real.exp_le_exp.2 (le_trans hj_δ_le hx1)
      have hjδ_nn : 0 ≤ (j : ℝ) * δ := by positivity
      rw [hqj_eq]; nlinarith
    have hqj_ge1 : 1 ≤ q ^ j := one_le_pow₀ hq_gt1.le
    have hinner : (q - 1) * ∑ k ∈ Finset.range j, (((k : ℝ) + 1) * δ + 1) * q ^ k +
        (q - 1) * (∑ k ∈ Finset.Ico j M, q ^ k) * x ≤ (Real.exp 1 + Real.exp 1 * δ) * x := by
      rw [hS_split, mul_add, htel_ag, htel_g, hsum_j, hIco]
      have hident :
          ((j : ℝ) * δ * q ^ j - δ * ((q ^ j - 1) / (q - 1))) + (q ^ j - 1) +
            (Real.exp 1 - q ^ j) * x =
          q ^ j * ((j : ℝ) * δ - x) + Real.exp 1 * x + (q ^ j - 1) * (1 - δ / (q - 1)) := by
        field_simp [show q - 1 ≠ 0 by linarith]; ring
      rw [hident]
      have ht1 : q ^ j * ((j : ℝ) * δ - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq_pos.le j) (by linarith)
      have ht3 : (q ^ j - 1) * (1 - δ / (q - 1)) ≤ Real.exp 1 * x * δ := by
        by_cases hsign : 0 ≤ 1 - δ / (q - 1)
        · exact mul_le_mul hqj_sub h1_sub hsign (by positivity)
        · push Not at hsign
          have hnp : (q ^ j - 1) * (1 - δ / (q - 1)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hsign.le
          have hnn : 0 ≤ Real.exp 1 * x * δ := by positivity
          linarith
      linarith
    rw [hrand_eq, hy_eq]
    have hmul := mul_le_mul_of_nonneg_left hinner (div_nonneg hd0.le he1_pos.le)
    have hEq : d0 / (Real.exp 1 - 1) * ((Real.exp 1 + Real.exp 1 * δ) * x) =
        (Real.exp 1 + Real.exp 1 / (M : ℝ)) / (Real.exp 1 - 1) * (d0 * x) := by
      dsimp only [δ]; field_simp [he1_pos.ne', hM_pos.ne']
    linarith
  exact csInf_le (wRandUniv_bddBelow hU) ⟨μ, hμ_comp⟩

private lemma dual_telescoping_sum (r δ : ℝ) :
    ∀ j : ℕ, ∑ k ∈ Finset.range j, ((k : ℝ) + 1) * δ * (r ^ k - r ^ (k + 1)) =
      δ * (∑ k ∈ Finset.range j, r ^ k) - (j : ℝ) * δ * r ^ j
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, dual_telescoping_sum r δ j, Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_one]
    ring

private lemma dual_suffix_telescoping (r : ℝ) :
    ∀ (M j : ℕ), j < M →
      (∑ k ∈ Finset.Ico j (M - 1), (r ^ k - r ^ (k + 1))) + r ^ (M - 1) = r ^ j := by
  intro M j hj
  induction hrem : (M - 1) - j generalizing j with
  | zero =>
    have hjeq : j = M - 1 := by omega
    rw [hjeq]; simp
  | succ rem ih =>
    have hj_lt : j < M - 1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hj_lt]
    have hih := ih (j + 1) (by omega) (by omega); linarith

private lemma le_wRandUniv_one_approx {U : OBUniverse 1} (hU : U.Valid) {M : ℕ} (hM : 1 ≤ M) :
    (1 / (1 + 1 / (M : ℝ))) * (Real.exp 1 / (Real.exp 1 - 1)) ≤ wRandUniv U := by
  let d0 := U.d 0
  have hd0 : 0 < d0 := hU.1 0
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let δ : ℝ := 1 / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let r : ℝ := Real.exp (-δ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hrM : r ^ M = Real.exp (-1) := by
    dsimp only [r, δ]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hM_pos.ne']
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith [Real.one_lt_exp_iff.2 zero_lt_one]
  let x : Fin M → ℝ := fun k => ((k.val : ℝ) + 1) * δ
  let a : Fin M → ℝ := fun k =>
    if k.val + 1 < M then x k * (r ^ k.val - r ^ (k.val + 1)) else r ^ (M - 1)
  have ha_nn : ∀ k : Fin M, 0 ≤ a k := by
    intro k; dsimp only [a, x]
    split_ifs
    · have hsub : 0 ≤ r ^ k.val - r ^ (k.val + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k.val]
      exact mul_nonneg (by positivity) hsub
    · exact pow_nonneg hr_pos.le _
  have hA_eq : ∑ k : Fin M, a k = δ * ∑ k ∈ Finset.range M, r ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if k + 1 < M then (((k : ℝ) + 1) * δ) * (r ^ k - r ^ (k + 1)) else r ^ (M - 1)) M]
    have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
    conv_lhs => arg 1; rw [← hM1]
    rw [Finset.sum_range_succ]
    simp only [show ¬ (M - 1 + 1 < M) by omega, ↓reduceIte]
    have hpref : ∑ k ∈ Finset.range (M - 1),
        (if k + 1 < M then (((k : ℝ) + 1) * δ) * (r ^ k - r ^ (k + 1)) else r ^ (M - 1)) =
        ∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 1) * δ * (r ^ k - r ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk; simp only [show k + 1 < M by omega, ↓reduceIte]
    rw [hpref, dual_telescoping_sum r δ (M - 1)]
    conv_rhs => arg 2; arg 1; rw [← hM1]
    rw [Finset.sum_range_succ]
    have hMδ : ((M - 1 : ℕ) : ℝ) * δ + δ = 1 := by
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hM1
      dsimp only [δ]; field_simp [hM_pos.ne']; linarith
    have hcoeff : (1 - ((M - 1 : ℕ) : ℝ) * δ) * r ^ (M - 1) = δ * r ^ (M - 1) := by
      rw [show 1 - ((M - 1 : ℕ) : ℝ) * δ = δ by linarith]
    linarith
  have h1r_le_δ : 1 - r ≤ δ := by have := Real.add_one_le_exp (-δ); dsimp only [r]; linarith
  have h1r_ge : δ / (1 + δ) ≤ 1 - r := by
    have hexp : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have hr_le : r ≤ 1 / (1 + δ) := by
      dsimp only [r]; rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp
    have hcalc : 1 - 1 / (1 + δ) = δ / (1 + δ) := by
      field_simp [show (1 : ℝ) + δ ≠ 0 by positivity]; ring
    linarith
  have hA_le : ∑ k : Fin M, a k ≤ (1 + δ) * (1 - Real.exp (-1)) := by
    rw [hA_eq]
    have htel := geom_telescoping_sum r M; rw [hrM] at htel
    have hsum_r : ∑ k ∈ Finset.range M, r ^ k = (1 - Real.exp (-1)) / (1 - r) := by
      rw [eq_div_iff (by linarith : 1 - r ≠ 0)]; linarith
    rw [hsum_r]
    have h1e_nn : 0 ≤ 1 - Real.exp (-1) := by linarith [Real.exp_le_one_iff.2 (show (-1 : ℝ) ≤ 0 by norm_num)]
    have hquot : δ / (1 - r) ≤ 1 + δ := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - r)]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + δ)).1 h1r_ge; linarith
    calc δ * ((1 - Real.exp (-1)) / (1 - r)) = (δ / (1 - r)) * (1 - Real.exp (-1)) := by ring
      _ ≤ (1 + δ) * (1 - Real.exp (-1)) := mul_le_mul_of_nonneg_right hquot h1e_nn
  apply le_csInf (wRandUniv_nonempty (by omega) hU)
  rintro R ⟨μ, hμ⟩
  have hsingle : ∀ steps : List (ℝ × Fin 1), lbStepsValid U none steps →
      1 ≤ ∑ k : Fin M, a k * (lbCost U steps (d0 * x k) / (d0 * x k)) := by
    intro steps hval
    have hsing : ∃ y0 : ℝ, steps = [(y0, 0)] ∧ 0 < y0 ∧ y0 ≤ d0 := by
      cases steps with
      | nil => simp [lbStepsValid] at hval
      | cons hd tl =>
        rcases hd with ⟨y0, a0⟩; have ha0 : a0 = 0 := Subsingleton.elim a0 0; subst ha0
        cases tl with
        | nil => exact ⟨y0, rfl, hval.1, hval.2.1 (by omega)⟩
        | cons hd2 tl2 =>
          rcases hd2 with ⟨y1, a1⟩
          have h1 : (0 : Fin 1) < a1 := by cases tl2 <;> exact hval.2.2.1
          exact False.elim (not_lt_of_ge (le_of_eq (Subsingleton.elim a1 0)) h1)
    rcases hsing with ⟨y0, rfl, hy0_pos, hy0_le⟩
    let z0 := y0 / d0
    have hz0_pos : 0 < z0 := div_pos hy0_pos hd0
    have hz0_le1 : z0 ≤ 1 := (div_le_one hd0).2 hy0_le
    let S : Finset (Fin M) := Finset.univ.filter (fun k => z0 ≤ x k)
    have hS_ne : S.Nonempty := by
      refine ⟨⟨M - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [x, δ]
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
      rw [hcast, mul_one_div, div_self hM_pos.ne']; exact hz0_le1
    let jFin := S.min' hS_ne
    let j := jFin.val
    have hj_lt_M : j < M := jFin.isLt
    have hjδ_le_z0 : (j : ℝ) * δ ≤ z0 := by
      by_cases hj0 : j = 0
      · rw [hj0, Nat.cast_zero, zero_mul]; exact hz0_pos.le
      · let jp : Fin M := ⟨j - 1, by omega⟩
        have hnot : jp ∉ S := fun hm => by
          have := Finset.min'_le S jp hm; change j ≤ j - 1 at this; omega
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
        dsimp only [x, jp] at hnot; rw [hcast] at hnot; exact hnot.le
    have hterm_k : ∀ k : Fin M,
        a k * (lbCost U [(y0, 0)] (d0 * x k) / (d0 * x k)) =
          if k.val < j then a k
          else (z0 + 1) * (if k.val + 1 < M then r ^ k.val - r ^ (k.val + 1) else r ^ (M - 1)) := by
      intro k
      have hxk_pos : 0 < x k := by dsimp only [x]; positivity
      have hxk_le1 : x k ≤ 1 := by
        dsimp only [x, δ]
        have h1 : (k.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
        rw [mul_one_div, div_le_one hM_pos]; exact h1
      have hd0xk_le : d0 * x k ≤ d0 := by nlinarith
      have hlt_iff : d0 * x k < y0 ↔ k.val < j := by
        have hy0_eq : y0 = d0 * z0 := (mul_div_cancel₀ y0 hd0.ne').symm
        rw [hy0_eq, mul_lt_mul_iff_right₀ hd0]
        constructor
        · intro hlt; by_contra hge
          have hle : jFin ≤ k := Nat.le_of_not_lt hge
          have hxm : x jFin ≤ x k := by
            dsimp only [x]; have : (jFin.val : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.2 hle; nlinarith
          have hz0_le_xj : z0 ≤ x jFin := (Finset.mem_filter.1 (Finset.min'_mem S hS_ne)).2
          linarith
        · intro hkj; by_contra hge; push Not at hge
          exact not_le_of_gt hkj (Finset.min'_le S k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩))
      unfold lbCost lbCostAux; simp only [zero_add]
      by_cases h1 : d0 * x k < y0
      · have hkj : k.val < j := hlt_iff.1 h1
        simp only [h1, hkj, ↓reduceIte, div_self (by positivity : d0 * x k ≠ 0), mul_one]
      · have hnot : ¬ k.val < j := fun hkj => h1 (hlt_iff.2 hkj)
        simp only [h1, hnot, ↓reduceIte]
        have hd0xk_le0 : d0 * x k ≤ U.d 0 := hd0xk_le
        rw [max_eq_right hd0xk_le0]
        have hy0_eq : y0 = d0 * z0 := (mul_div_cancel₀ y0 hd0.ne').symm
        have hrat : (y0 + U.d 0) / (d0 * x k) = (z0 + 1) / x k := by
          change (y0 + d0) / (d0 * x k) = (z0 + 1) / x k
          rw [hy0_eq]; field_simp [hd0.ne', hxk_pos.ne']
        rw [hrat]; dsimp only [a]
        split_ifs with hlast
        · field_simp [hxk_pos.ne']
        · have hk_eq : k.val = M - 1 := by have := k.isLt; omega
          have hxk1 : x k = 1 := by
            dsimp only [x, δ]; rw [hk_eq]
            have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
            rw [hcast, mul_one_div, div_self hM_pos.ne']
          rw [hxk1, div_one]; ring
    simp_rw [hterm_k]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      if k < j then (if k + 1 < M then (((k : ℝ) + 1) * δ) * (r ^ k - r ^ (k + 1)) else r ^ (M - 1))
      else (z0 + 1) * (if k + 1 < M then r ^ k - r ^ (k + 1) else r ^ (M - 1))) M]
    rw [← Finset.sum_range_add_sum_Ico _ hj_lt_M.le]
    have hpart1 : ∑ k ∈ Finset.range j,
        (if k < j then (if k + 1 < M then (((k : ℝ) + 1) * δ) * (r ^ k - r ^ (k + 1)) else r ^ (M - 1))
        else (z0 + 1) * (if k + 1 < M then r ^ k - r ^ (k + 1) else r ^ (M - 1))) =
        δ * (∑ k ∈ Finset.range j, r ^ k) - (j : ℝ) * δ * r ^ j := by
      have heq : ∑ k ∈ Finset.range j,
          (if k < j then (if k + 1 < M then (((k : ℝ) + 1) * δ) * (r ^ k - r ^ (k + 1)) else r ^ (M - 1))
          else (z0 + 1) * (if k + 1 < M then r ^ k - r ^ (k + 1) else r ^ (M - 1))) =
          ∑ k ∈ Finset.range j, ((k : ℝ) + 1) * δ * (r ^ k - r ^ (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk; simp only [hk, show k + 1 < M by omega, ↓reduceIte]
      rw [heq, dual_telescoping_sum r δ j]
    have hpart2 : ∑ k ∈ Finset.Ico j M,
        (if k < j then (if k + 1 < M then (((k : ℝ) + 1) * δ) * (r ^ k - r ^ (k + 1)) else r ^ (M - 1))
        else (z0 + 1) * (if k + 1 < M then r ^ k - r ^ (k + 1) else r ^ (M - 1))) =
        (z0 + 1) * r ^ j := by
      have heq : ∑ k ∈ Finset.Ico j M,
          (if k < j then (if k + 1 < M then (((k : ℝ) + 1) * δ) * (r ^ k - r ^ (k + 1)) else r ^ (M - 1))
          else (z0 + 1) * (if k + 1 < M then r ^ k - r ^ (k + 1) else r ^ (M - 1))) =
          (z0 + 1) * ∑ k ∈ Finset.Ico j M, (if k + 1 < M then r ^ k - r ^ (k + 1) else r ^ (M - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk; simp only [not_lt_of_ge hk.1, ↓reduceIte]
      rw [heq]
      have hsplit : ∑ k ∈ Finset.Ico j M, (if k + 1 < M then r ^ k - r ^ (k + 1) else r ^ (M - 1)) =
          (∑ k ∈ Finset.Ico j (M - 1), (r ^ k - r ^ (k + 1))) + r ^ (M - 1) := by
        have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
        conv_lhs => arg 1; rw [← hM1]
        rw [Finset.sum_Ico_succ_top (show j ≤ M - 1 by omega)]
        simp only [show ¬ (M - 1 + 1 < M) by omega, ↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk; simp only [show k + 1 < M by omega, ↓reduceIte]
      rw [hsplit, dual_suffix_telescoping r M j hj_lt_M]
    rw [hpart1, hpart2]
    have hsum_ge : 1 - r ^ j ≤ δ * ∑ k ∈ Finset.range j, r ^ k := by
      have htel := geom_telescoping_sum r j
      have hsum_eq : ∑ k ∈ Finset.range j, r ^ k = (1 - r ^ j) / (1 - r) := by
        rw [eq_div_iff (by linarith : 1 - r ≠ 0)]; linarith
      rw [hsum_eq]
      have h1rj : 0 ≤ 1 - r ^ j := sub_nonneg.2 (pow_le_one₀ hr_pos.le hr_lt1.le)
      have hquot : 1 ≤ δ / (1 - r) := (one_le_div (by linarith : 0 < 1 - r)).2 h1r_le_δ
      calc 1 - r ^ j = 1 * (1 - r ^ j) := (one_mul _).symm
        _ ≤ (δ / (1 - r)) * (1 - r ^ j) := mul_le_mul_of_nonneg_right hquot h1rj
        _ = δ * ((1 - r ^ j) / (1 - r)) := by ring
    nlinarith [pow_nonneg hr_pos.le j]
  have h1_le_RA : 1 ≤ R * ∑ k : Fin M, a k := by
    calc (1 : ℝ) = ∑ j : Fin μ.m, μ.weights j * 1 := by rw [← Finset.sum_mul, hμ.1.2.1, one_mul]
      _ ≤ ∑ j : Fin μ.m, μ.weights j *
            ∑ k : Fin M, a k * (lbCost U (μ.strats j) (d0 * x k) / (d0 * x k)) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hsingle (μ.strats j) (hμ.1.2.2 j)) (hμ.1.1 j)
      _ = ∑ k : Fin M, a k * (randLBCost U μ (d0 * x k) / (d0 * x k)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold randLBCost; rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ k : Fin M, a k * R := by
        apply Finset.sum_le_sum fun k _ => ?_
        have hxk_pos : 0 < d0 * x k := by dsimp only [x]; positivity
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hxk_pos).2 (hμ.2 (d0 * x k) hxk_pos)) (ha_nn k)
      _ = R * ∑ k : Fin M, a k := by rw [← Finset.sum_mul, mul_comm]
  have hR_nn : 0 ≤ R := by linarith [one_le_of_isRandLBCompetitive hU hμ]
  have h1_le : 1 ≤ R * ((1 + δ) * (1 - Real.exp (-1))) :=
    le_trans h1_le_RA (mul_le_mul_of_nonneg_left hA_le hR_nn)
  have hident : (1 + δ) * (1 - Real.exp (-1)) =
      (1 + 1 / (M : ℝ)) * ((Real.exp 1 - 1) / Real.exp 1) := by
    dsimp only [δ]; rw [Real.exp_neg]; field_simp [he_pos.ne', hM_pos.ne']
  rw [hident] at h1_le
  have hpos_rhs : 0 < (1 + 1 / (M : ℝ)) * ((Real.exp 1 - 1) / Real.exp 1) := by positivity
  have hgoal_eq : (1 / (1 + 1 / (M : ℝ))) * (Real.exp 1 / (Real.exp 1 - 1)) =
      1 / ((1 + 1 / (M : ℝ)) * ((Real.exp 1 - 1) / Real.exp 1)) := by
    field_simp [he_pos.ne', he1_pos.ne', show (1 : ℝ) + 1 / (M : ℝ) ≠ 0 by positivity]
  rw [hgoal_eq, div_le_iff₀ hpos_rhs]; linarith

lemma wRandUniv_one_eq {U : OBUniverse 1} (hU : U.Valid) :
    wRandUniv U = Real.exp 1 / (Real.exp 1 - 1) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith [Real.one_lt_exp_iff.2 zero_lt_one]
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp 1 / ((wRandUniv U - Real.exp 1 / (Real.exp 1 - 1)) * (Real.exp 1 - 1)))
    let M' := max 1 M
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
    have hM'_gt : Real.exp 1 / ((wRandUniv U - Real.exp 1 / (Real.exp 1 - 1)) * (Real.exp 1 - 1)) < (M' : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.2 (le_max_right 1 M))
    have h1 := wRandUniv_one_le_approx hU (le_max_left 1 M)
    have hdiff : (Real.exp 1 + Real.exp 1 / (M' : ℝ)) / (Real.exp 1 - 1) -
        Real.exp 1 / (Real.exp 1 - 1) = Real.exp 1 / ((M' : ℝ) * (Real.exp 1 - 1)) := by
      field_simp [he1_pos.ne', hM'_pos.ne']; ring
    have hlt : Real.exp 1 / ((M' : ℝ) * (Real.exp 1 - 1)) < wRandUniv U - Real.exp 1 / (Real.exp 1 - 1) := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (by positivity : 0 < (wRandUniv U - Real.exp 1 / (Real.exp 1 - 1)) * (Real.exp 1 - 1))).1 hM'_gt
      linarith
    linarith
  · by_contra hlt; push Not at hlt
    let target := Real.exp 1 / (Real.exp 1 - 1)
    have htarget_pos : 0 < target := div_pos he_pos he1_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (target / (target - wRandUniv U))
    let M' := max 1 M
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
    have hM'_gt : target / (target - wRandUniv U) < (M' : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.2 (le_max_right 1 M))
    have h1 := le_wRandUniv_one_approx hU (le_max_left 1 M)
    have h2 : target - (1 / (1 + 1 / (M' : ℝ))) * target < target - wRandUniv U := by
      have hcalc : target - (1 / (1 + 1 / (M' : ℝ))) * target = target / ((M' : ℝ) + 1) := by
        field_simp [show (M' : ℝ) + 1 ≠ 0 by positivity, hM'_pos.ne']; ring
      rw [hcalc, div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ (by linarith : 0 < target - wRandUniv U)).1 hM'_gt
      nlinarith
    linarith

/-- Classical randomized 2-option ski rental characterization: `W₁^{rand} = e / (e - 1)`. -/
theorem wRand_one : wRand 1 = Real.exp 1 / (Real.exp 1 - 1) := by
  let U0 : OBUniverse 1 := ⟨fun _ => 1⟩
  have hU0 : U0.Valid := ⟨fun _ => zero_lt_one, fun a b hab =>
    False.elim (not_lt_of_ge (le_of_eq (Subsingleton.elim b a)) hab)⟩
  apply le_antisymm
  · have hne : { r : ℝ | ∃ U : OBUniverse 1, U.Valid ∧ r = wRandUniv U }.Nonempty :=
      ⟨wRandUniv U0, U0, hU0, rfl⟩
    unfold wRand; apply csSup_le hne
    rintro r ⟨U, hU, rfl⟩; exact (wRandUniv_one_eq hU).le
  · have hle : wRandUniv U0 ≤ wRand 1 := le_csSup (wRand_bddAbove (by omega)) ⟨U0, hU0, rfl⟩
    rw [wRandUniv_one_eq hU0] at hle; exact hle

/-- Classical randomized 2-option ski rental ratio: `v₂^{rand} = e / (e - 1)`. -/
theorem vRand_one : vRand 1 = Real.exp 1 / (Real.exp 1 - 1) := by
  rw [vRand_eq_wRand (by omega), wRand_one]

/-! ### 2. General Directed (Quasi-Metric) Power-Down Transfer (`pdRand n = vRand n`) -/

private lemma pdAlgCostAux_ge_visited_max {n : ℕ} {P : PowerDownInstance n} (hP : P.Valid)
    (T : ℝ) :
    ∀ (steps : List (ℝ × Fin (n + 1))) (curTime : ℝ) (curState : Fin (n + 1)),
      curTime ≤ T → (∀ e ∈ steps, curTime ≤ e.1) → steps.Pairwise (fun a b => a.1 ≤ b.1) →
      ∃ m : Fin (n + 1), curState ≤ m ∧
        P.trans curState m + P.trans m 0 + P.r m * (T - curTime) ≤
          pdAlgCostAux P T curTime curState steps := by
  intro steps
  induction steps with
  | nil =>
    intro curTime curState hcurT _ _
    refine ⟨curState, le_rfl, ?_⟩
    simp only [pdAlgCostAux, hP.2.2.2.2.1 curState, zero_add, max_eq_right (sub_nonneg.2 hcurT)]
    linarith
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime curState hcurT hall hpw
    rw [List.pairwise_cons] at hpw
    have hcur_le_t : curTime ≤ t := hall (t, o) (List.mem_cons_self ..)
    simp only [pdAlgCostAux]
    split_ifs with htT
    · rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t]
      obtain ⟨m₁, ho_le, hih⟩ := ih t o htT hpw.1 hpw.2
      rcases le_total curState m₁ with hcm | hmc
      · refine ⟨m₁, hcm, ?_⟩
        have htri := hP.2.2.2.2.2.1 curState o m₁
        have hrate : P.r m₁ * (t - curTime) ≤ P.r curState * (t - curTime) :=
          mul_le_mul_of_nonneg_right (hP.2.1.antitone hcm) (sub_nonneg.2 hcur_le_t)
        have hsplit : P.r m₁ * (T - curTime) = P.r m₁ * (t - curTime) + P.r m₁ * (T - t) := by ring
        linarith
      · refine ⟨curState, le_rfl, ?_⟩
        have htri1 := hP.2.2.2.2.2.1 curState o 0
        have htri2 := hP.2.2.2.2.2.1 o m₁ 0
        have hrate : P.r curState * (T - t) ≤ P.r m₁ * (T - t) :=
          mul_le_mul_of_nonneg_right (hP.2.1.antitone hmc) (sub_nonneg.2 htT)
        have hsplit : P.r curState * (T - curTime) =
            P.r curState * (t - curTime) + P.r curState * (T - t) := by ring
        rw [hP.2.2.2.2.1 curState]
        linarith
    · refine ⟨curState, le_rfl, ?_⟩
      simp only [hP.2.2.2.2.1 curState, zero_add, max_eq_right (sub_nonneg.2 hcurT)]
      linarith

private lemma pdOptCost_le_pdAlgCost {n : ℕ} {P : PowerDownInstance n} (hP : P.Valid)
    {s : Schedule n} (hs : s.Valid) {T : ℝ} (hT : 0 ≤ T) :
    pdOptCost P T ≤ pdAlgCost P s T := by
  obtain ⟨m, _, hm⟩ := pdAlgCostAux_ge_visited_max hP T s.steps 0 0 hT hs.1 hs.2
  rw [sub_zero] at hm
  have hopt : pdOptCost P T ≤ P.roundTrip m + P.r m * T :=
    Finset.inf'_le (f := fun i => P.roundTrip i + P.r i * T) (Finset.mem_univ m)
  unfold PowerDownInstance.roundTrip at hopt
  unfold pdAlgCost; linarith

/-- Associated MSSR instance `mssrOfPD P` with buy costs `P.roundTrip` and rates `P.r`. -/
def mssrOfPD {n : ℕ} (P : PowerDownInstance n) : MSSRInstance n where
  b := P.roundTrip
  r := P.r

private lemma mssrOfPD_valid {n : ℕ} {P : PowerDownInstance n} (hP : P.Valid) :
    (mssrOfPD P).Valid := by
  refine ⟨?_, hP.1, hP.2.2.2.2.2.2, hP.2.1, hP.2.2.1⟩
  simp [mssrOfPD, PowerDownInstance.roundTrip, hP.2.2.2.2.1 0]

private lemma pdAlgCostAux_le_mssrOfPD {n : ℕ} {P : PowerDownInstance n} (hP : P.Valid) (T : ℝ) :
    ∀ (steps : List (ℝ × Fin (n + 1))) (curTime : ℝ) (curState : Fin (n + 1)),
      (∀ e ∈ steps, curState < e.2) →
      steps.Pairwise (fun a b => a.2 < b.2) →
      pdAlgCostAux P T curTime curState steps ≤
        P.trans curState 0 + algCostAux (mssrOfPD P) T curTime curState steps := by
  intro steps
  induction steps with
  | nil => intro curTime curState _ _; simp only [pdAlgCostAux, algCostAux, mssrOfPD]; linarith
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime curState hall hpw
    rw [List.pairwise_cons] at hpw
    have hlt : curState < o := hall (t, o) (List.mem_cons_self ..)
    simp only [pdAlgCostAux, algCostAux]
    split_ifs with htT
    · rw [max_eq_right (le_of_lt hlt)]
      have hih := ih (max curTime t) o hpw.1 hpw.2
      have htri := hP.2.2.2.2.2.1 curState 0 o
      have hbo : (mssrOfPD P).b o = P.trans 0 o + P.trans o 0 := rfl
      have hro : (mssrOfPD P).r curState = P.r curState := rfl
      rw [hbo, hro]; linarith
    · have hro : (mssrOfPD P).r curState = P.r curState := rfl
      rw [hro]; linarith

private lemma monotoneSteps_props' {n : ℕ} :
    ∀ (steps : List (ℝ × Fin (n + 1))) (bestOpt : Fin (n + 1)),
      steps.Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ e ∈ monotoneSteps bestOpt steps, bestOpt < e.2) ∧
      (∀ e ∈ monotoneSteps bestOpt steps, e ∈ steps) ∧
      (monotoneSteps bestOpt steps).Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 < b.2) := by
  intro steps
  induction steps with
  | nil => intro bestOpt _; simp [monotoneSteps]
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro bestOpt hpw
    rw [List.pairwise_cons] at hpw
    rw [monotoneSteps]
    split_ifs with hbo
    · obtain ⟨hgt, hmem, hpw'⟩ := ih o hpw.2
      refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
      · rcases List.mem_cons.1 he with rfl | hm
        · exact hbo
        · exact lt_trans hbo (hgt e hm)
      · rcases List.mem_cons.1 he with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hmem e hm)
      · rw [List.pairwise_cons]
        exact ⟨fun e he => ⟨hpw.1 e (hmem e he), hgt e he⟩, hpw'⟩
    · obtain ⟨hgt, hmem, hpw'⟩ := ih bestOpt hpw.2
      exact ⟨hgt, fun e he => List.mem_cons_of_mem _ (hmem e he), hpw'⟩

private lemma cRandPDInst_bddBelow {n : ℕ} {P : PowerDownInstance n} (hP : P.Valid) :
    BddBelow { R : ℝ | ∃ μ : RandSchedule n, IsRandPDCompetitive P μ R } := by
  refine ⟨1, fun R ⟨μ, hμ⟩ => ?_⟩
  have hpos : 0 < pdOptCost P 1 := optCost_pos (mssrOfPD_valid hP) zero_lt_one
  have h1 : pdOptCost P 1 ≤ randPDAlgCost P μ 1 := by
    unfold randPDAlgCost
    calc pdOptCost P 1 = ∑ j : Fin μ.m, μ.weights j * pdOptCost P 1 := by
          rw [← Finset.sum_mul, hμ.1.2.1, one_mul]
      _ ≤ ∑ j : Fin μ.m, μ.weights j * pdAlgCost P (μ.scheds j) 1 :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (pdOptCost_le_pdAlgCost hP (hμ.1.2.2 j) zero_le_one) (hμ.1.1 j)
  have h2 := hμ.2 1 zero_lt_one; nlinarith

private lemma cRandPDInst_le_cRandInst {n : ℕ} (hn : 1 ≤ n) {P : PowerDownInstance n} (hP : P.Valid) :
    cRandPDInst P ≤ cRandInst (mssrOfPD P) := by
  have hI := mssrOfPD_valid hP
  apply le_csInf ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), mainThm1_upper_pointwise hn hI⟩
  rintro R ⟨μ, hμ⟩
  let ν : RandSchedule n := ⟨μ.m, μ.weights, fun j => ⟨monotoneSteps 0 (μ.scheds j).steps⟩⟩
  have hν_valid : ν.Valid := by
    refine ⟨hμ.1.1, hμ.1.2.1, fun j => ?_⟩
    have hprops := monotoneSteps_props' (μ.scheds j).steps 0 (hμ.1.2.2 j).2
    exact ⟨fun e he => (hμ.1.2.2 j).1 e (hprops.2.1 e he), hprops.2.2.imp fun h => h.1⟩
  have hν_comp : IsRandPDCompetitive P ν R := by
    refine ⟨hν_valid, fun T hT => ?_⟩
    calc randPDAlgCost P ν T
        = ∑ j : Fin μ.m, μ.weights j * pdAlgCost P ⟨monotoneSteps 0 (μ.scheds j).steps⟩ T := rfl
      _ ≤ ∑ j : Fin μ.m, μ.weights j * algCost (mssrOfPD P) (μ.scheds j) T := by
        apply Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hμ.1.1 j)
        have hprops := monotoneSteps_props' (μ.scheds j).steps 0 (hμ.1.2.2 j).2
        have h1 := pdAlgCostAux_le_mssrOfPD hP T (monotoneSteps 0 (μ.scheds j).steps) 0 0
          hprops.1 (hprops.2.2.imp fun h => h.2)
        rw [hP.2.2.2.2.1 0, zero_add] at h1
        exact le_trans h1 (algCostAux_monotoneSteps_le hI T (μ.scheds j).steps 0 0 hT.le
          (hμ.1.2.2 j).1 (hμ.1.2.2 j).2)
      _ = randAlgCost (mssrOfPD P) μ T := rfl
      _ ≤ R * pdOptCost P T := hμ.2 T hT
  exact csInf_le (cRandPDInst_bddBelow hP) ⟨ν, hν_comp⟩

/-- Directed star quasi-metric power-down instance `pdOfMSSR I` realizing MSSR instance `I`. -/
def pdOfMSSR {n : ℕ} (I : MSSRInstance n) : PowerDownInstance n where
  r := I.r
  trans := fun i j => if i = j then 0 else if j = 0 then 0 else I.b j

private lemma pdOfMSSR_valid {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) :
    (pdOfMSSR I).Valid := by
  have hrt : (pdOfMSSR I).roundTrip = I.b := by
    funext i; unfold PowerDownInstance.roundTrip pdOfMSSR
    by_cases hi : i = 0
    · subst hi; simp [hI.1]
    · simp [Ne.symm hi, hi]
  refine ⟨hI.2.1, hI.2.2.2.1, hI.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only [pdOfMSSR]; split_ifs <;> [exact le_rfl; exact le_rfl; exact hI.b_nonneg j]
  · intro i; simp [pdOfMSSR]
  · intro i j k
    have hbk := hI.b_nonneg k; have hbj := hI.b_nonneg j
    dsimp only [pdOfMSSR]
    split_ifs <;> subst_vars <;> first | contradiction | linarith
  · rw [hrt]; exact hI.2.2.1

private lemma algCostAux_le_pdOfMSSR {n : ℕ} {I : MSSRInstance n} (hI : I.Valid) (T : ℝ) :
    ∀ (steps : List (ℝ × Fin (n + 1))) (curTime : ℝ) (curState bestOpt : Fin (n + 1)),
      curTime ≤ T → curState ≤ bestOpt →
      (∀ e ∈ steps, curTime ≤ e.1) → steps.Pairwise (fun a b => a.1 ≤ b.1) →
      algCostAux I T curTime bestOpt (monotoneSteps bestOpt steps) ≤
        pdAlgCostAux (pdOfMSSR I) T curTime curState steps := by
  intro steps
  induction steps with
  | nil =>
    intro curTime curState bestOpt hcurT hcb _ _
    simp only [monotoneSteps, algCostAux, pdAlgCostAux]
    have hr := mul_le_mul_of_nonneg_right (hI.r_antitone hcb) (le_max_left 0 (T - curTime))
    have htr : 0 ≤ (pdOfMSSR I).trans curState 0 := (pdOfMSSR_valid hI).2.2.2.1 curState 0
    have hro : (pdOfMSSR I).r curState = I.r curState := rfl
    rw [hro]; linarith
  | cons hd tl ih =>
    rcases hd with ⟨t, o⟩
    intro curTime curState bestOpt hcurT hcb hall hpw
    rw [List.pairwise_cons] at hpw
    have hcur_le_t : curTime ≤ t := hall (t, o) (List.mem_cons_self ..)
    rw [monotoneSteps]
    split_ifs with hbo
    · simp only [algCostAux, pdAlgCostAux]
      split_ifs with htT
      · rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t, max_eq_right (le_of_lt hbo)]
        have hih := ih t o o htT le_rfl hpw.1 hpw.2
        have hr := mul_le_mul_of_nonneg_right (hI.r_antitone hcb) (sub_nonneg.2 hcur_le_t)
        have hne1 : curState ≠ o := ne_of_lt (lt_of_le_of_lt hcb hbo)
        have hne2 : o ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le bestOpt) hbo)
        have htr : (pdOfMSSR I).trans curState o = I.b o := by simp [pdOfMSSR, hne1, hne2]
        have hro : (pdOfMSSR I).r curState = I.r curState := rfl
        rw [htr, hro]; linarith
      · have hr := mul_le_mul_of_nonneg_right (hI.r_antitone hcb) (le_max_left 0 (T - curTime))
        have htr : 0 ≤ (pdOfMSSR I).trans curState 0 := (pdOfMSSR_valid hI).2.2.2.1 curState 0
        have hro : (pdOfMSSR I).r curState = I.r curState := rfl
        rw [hro]; linarith
    · simp only [pdAlgCostAux]
      split_ifs with htT
      · rw [max_eq_right (sub_nonneg.2 hcur_le_t), max_eq_right hcur_le_t]
        have hmem_ge : ∀ e ∈ monotoneSteps bestOpt tl, t ≤ e.1 := fun e he =>
          hpw.1 e ((monotoneSteps_props' tl bestOpt hpw.2).2.1 e he)
        rw [algCostAux_curTime_shift T curTime t bestOpt (monotoneSteps bestOpt tl) hcur_le_t htT hmem_ge]
        have hih := ih t o bestOpt htT (le_of_not_gt hbo) hpw.1 hpw.2
        have hr := mul_le_mul_of_nonneg_right (hI.r_antitone hcb) (sub_nonneg.2 hcur_le_t)
        have htr : 0 ≤ (pdOfMSSR I).trans curState o := (pdOfMSSR_valid hI).2.2.2.1 curState o
        have hro : (pdOfMSSR I).r curState = I.r curState := rfl
        rw [hro]; linarith
      · have hgt_all : ∀ e ∈ monotoneSteps bestOpt tl, T < e.1 := fun e he =>
          lt_of_lt_of_le (lt_of_not_ge htT) (hpw.1 e ((monotoneSteps_props' tl bestOpt hpw.2).2.1 e he))
        have hlhs : algCostAux I T curTime bestOpt (monotoneSteps bestOpt tl) =
            I.r bestOpt * max 0 (T - curTime) := by
          cases hm : monotoneSteps bestOpt tl with
          | nil => simp [algCostAux]
          | cons x xs =>
            have hnotx : ¬ x.1 ≤ T := not_le_of_gt (hgt_all x (hm ▸ List.mem_cons_self ..))
            simp [algCostAux, hnotx]
        rw [hlhs]
        have hr := mul_le_mul_of_nonneg_right (hI.r_antitone hcb) (le_max_left 0 (T - curTime))
        have htr : 0 ≤ (pdOfMSSR I).trans curState 0 := (pdOfMSSR_valid hI).2.2.2.1 curState 0
        have hro : (pdOfMSSR I).r curState = I.r curState := rfl
        rw [hro]; linarith

private lemma cRandInst_le_cRandPDInst {n : ℕ} (hn : 1 ≤ n) {I : MSSRInstance n} (hI : I.Valid) :
    cRandInst I ≤ cRandPDInst (pdOfMSSR I) := by
  have hP := pdOfMSSR_valid hI
  have hne : { R : ℝ | ∃ μ : RandSchedule n, IsRandPDCompetitive (pdOfMSSR I) μ R }.Nonempty := by
    obtain ⟨μ, hμ⟩ := mainThm1_upper_pointwise hn (mssrOfPD_valid hP)
    let ν : RandSchedule n := ⟨μ.m, μ.weights, fun j => ⟨monotoneSteps 0 (μ.scheds j).steps⟩⟩
    refine ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), ν, ?_, ?_⟩
    · refine ⟨hμ.1.1, hμ.1.2.1, fun j => ?_⟩
      have hprops := monotoneSteps_props' (μ.scheds j).steps 0 (hμ.1.2.2 j).2
      exact ⟨fun e he => (hμ.1.2.2 j).1 e (hprops.2.1 e he), hprops.2.2.imp fun h => h.1⟩
    · intro T hT
      calc randPDAlgCost (pdOfMSSR I) ν T
          ≤ randAlgCost (mssrOfPD (pdOfMSSR I)) μ T := by
            apply Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hμ.1.1 j)
            have hprops := monotoneSteps_props' (μ.scheds j).steps 0 (hμ.1.2.2 j).2
            have h1 := pdAlgCostAux_le_mssrOfPD hP T (monotoneSteps 0 (μ.scheds j).steps) 0 0
              hprops.1 (hprops.2.2.imp fun h => h.2)
            rw [hP.2.2.2.2.1 0, zero_add] at h1
            exact le_trans h1 (algCostAux_monotoneSteps_le (mssrOfPD_valid hP) T _ 0 0 hT.le
              (hμ.1.2.2 j).1 (hμ.1.2.2 j).2)
        _ ≤ _ := hμ.2 T hT
  have hopt_eq : ∀ T, pdOptCost (pdOfMSSR I) T = optCost I T := by
    intro T; unfold pdOptCost optCost; congr 1; funext i
    have hrt : (pdOfMSSR I).roundTrip i = I.b i := by
      unfold PowerDownInstance.roundTrip pdOfMSSR
      by_cases hi : i = 0
      · subst hi; simp [hI.1]
      · simp [Ne.symm hi, hi]
    rw [hrt]; rfl
  apply le_csInf hne
  rintro R ⟨μ, hμ⟩
  let ν : RandSchedule n := ⟨μ.m, μ.weights, fun j => ⟨monotoneSteps 0 (μ.scheds j).steps⟩⟩
  have hν_valid : ν.Valid := by
    refine ⟨hμ.1.1, hμ.1.2.1, fun j => ?_⟩
    have hprops := monotoneSteps_props' (μ.scheds j).steps 0 (hμ.1.2.2 j).2
    exact ⟨fun e he => (hμ.1.2.2 j).1 e (hprops.2.1 e he), hprops.2.2.imp fun h => h.1⟩
  have hν_comp : IsRandCompetitive I ν R := by
    refine ⟨hν_valid, fun T hT => ?_⟩
    calc randAlgCost I ν T
        ≤ randPDAlgCost (pdOfMSSR I) μ T :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (algCostAux_le_pdOfMSSR hI T (μ.scheds j).steps 0 0 0 hT.le le_rfl
              (hμ.1.2.2 j).1 (hμ.1.2.2 j).2) (hμ.1.1 j)
      _ ≤ R * pdOptCost (pdOfMSSR I) T := hμ.2 T hT
      _ = R * optCost I T := by rw [hopt_eq T]
  exact csInf_le (cRandInst_bddBelow hI) ⟨ν, hν_comp⟩

/-- **Main Theorem 2 Part A (General Directed (Quasi-Metric) Power-Down Transfer):**
`pdRand n = vRand n` for every `n ≥ 1`. -/
theorem pdRand_eq_vRand {n : ℕ} (hn : 1 ≤ n) : pdRand n = vRand n := by
  have hBddV : BddAbove { r : ℝ | ∃ I : MSSRInstance n, I.Valid ∧ r = cRandInst I } :=
    ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), fun _ ⟨_, hI, h⟩ => h ▸ cRandInst_le_upper hn hI⟩
  have hBddP : BddAbove { r : ℝ | ∃ P : PowerDownInstance n, P.Valid ∧ r = cRandPDInst P } := by
    refine ⟨vRand n, fun r ⟨P, hP, hr⟩ => hr ▸ le_trans (cRandPDInst_le_cRandInst hn hP)
      (le_csSup hBddV ⟨mssrOfPD P, mssrOfPD_valid hP, rfl⟩)⟩
  apply le_antisymm
  · have hne : { r : ℝ | ∃ P : PowerDownInstance n, P.Valid ∧ r = cRandPDInst P }.Nonempty :=
      ⟨cRandPDInst (pdOfMSSR (canonicalMSSRInst n)), pdOfMSSR (canonicalMSSRInst n),
        pdOfMSSR_valid (canonicalMSSRInst_valid n), rfl⟩
    unfold pdRand; apply csSup_le hne
    rintro r ⟨P, hP, rfl⟩
    exact le_trans (cRandPDInst_le_cRandInst hn hP)
      (le_csSup hBddV ⟨mssrOfPD P, mssrOfPD_valid hP, rfl⟩)
  · have hne : { r : ℝ | ∃ I : MSSRInstance n, I.Valid ∧ r = cRandInst I }.Nonempty :=
      ⟨cRandInst (canonicalMSSRInst n), canonicalMSSRInst n, canonicalMSSRInst_valid n, rfl⟩
    unfold vRand; apply csSup_le hne
    rintro r ⟨I, hI, rfl⟩
    exact le_trans (cRandInst_le_cRandPDInst hn hI)
      (le_csSup hBddP ⟨pdOfMSSR I, pdOfMSSR_valid hI, rfl⟩)

end MultislopeSki

end
