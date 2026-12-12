module

public import MultislopeSki.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 2: Strategy 2 Linear-`η` Renewal (`MultislopeSki/RandS2.lean`)

Provides shared exponential helpers, uniform target-schedule utilities, heavy-block cumulative
measure `Φ_B`, pure linear `η(u) = β/4 - β² Φ_B(u)`, forward micro-step recursion `xSeq`,
finite Abel summation, and Strategy 2's constructive bound (`≤ e + (1/4) β²` everywhere and
`≤ e - (1/5) β²` on heavy levels `localCount H y > K`). Imported by `MultislopeSki/RandUpper.lean`.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Elementary Exponential & Uniform Target-Schedule Helpers -/

lemma exp_one_bounds : (2.71 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (2.72 : ℝ) :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

lemma exp_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hb := Real.exp_bound habs (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, div_one, pow_one, zero_add] at hb
  rw [abs_of_nonneg hx0] at hb
  have h1 := (abs_le.1 hb).2
  nlinarith

lemma exp_le_one_add_three_fifths_sq {x : ℝ} (hx : |x| ≤ 1 / 10) :
    Real.exp x ≤ 1 + x + (3 / 5 : ℝ) * x ^ 2 := by
  have habs : |x| ≤ 1 := le_trans hx (by norm_num)
  have hb := Real.exp_bound habs (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, div_one, pow_one, zero_add] at hb
  have h1 := (abs_le.1 hb).2
  have hcube : |x| ^ 3 ≤ (1 / 10 : ℝ) * x ^ 2 := by
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ = |x| * x ^ 2 := by rw [hsq]
      _ ≤ (1 / 10 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
  nlinarith

lemma exp_div_one_add_le {α : ℝ} (hα : |α| ≤ 1 / 10) :
    Real.exp α / (1 + α) ≤ 1 + (2 / 3 : ℝ) * α ^ 2 := by
  have hden : (9 / 10 : ℝ) ≤ 1 + α := by linarith [(abs_le.1 hα).1]
  have hpos : 0 < 1 + α := by linarith
  rw [div_le_iff₀ hpos]
  have hexp := exp_le_one_add_three_fifths_sq hα
  have hcube : (2 / 3 : ℝ) * α ^ 2 * (1 + α) ≥ (3 / 5 : ℝ) * α ^ 2 := by
    nlinarith [sq_nonneg α, (abs_le.1 hα).1]
  linarith

lemma exp_one_mul_le_exp (s : ℝ) : Real.exp 1 * s ≤ Real.exp s := by
  have h := Real.add_one_le_exp (s - 1)
  have h1 : s ≤ Real.exp (s - 1) := by linarith
  have h2 : Real.exp 1 * Real.exp (s - 1) = Real.exp s := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- Build a uniform finite-support `RandSchedule` over `M` target sequences `Z a`. -/
noncomputable def uniformTargetRand {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) (M : ℕ) (q : ℕ)
    (Z : Fin M → Fin (q + 1) → ℝ)
    (p : Fin M → ℕ) (hp : ∀ a, p a ≤ q) : RandSchedule n where
  m := M
  weights := fun _ => (1 : ℝ) / (M : ℝ)
  scheds := fun a => H.targetSchedule hI (Z a) (p a) (hp a)

lemma uniformTargetRand_valid {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {M : ℕ} (hM : 0 < M) {q : ℕ}
    {Z : Fin M → Fin (q + 1) → ℝ} (hZ_mono : ∀ a, StrictMono (Z a))
    (p : Fin M → ℕ) (hp : ∀ a, p a ≤ q) :
    (uniformTargetRand hI H M q Z p hp).Valid := by
  refine ⟨fun _ => by show 0 ≤ (1 : ℝ) / (M : ℝ); positivity, ?_,
    fun a => H.targetSchedule_valid hI (hZ_mono a) (p a) (hp a)⟩
  change ∑ _ : Fin M, (1 : ℝ) / (M : ℝ) = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  field_simp [hMne]

/-- Existence of the first cutoff index `p ≤ q` with `L_last ≤ Z p`. -/
lemma exists_target_cutoff {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {q : ℕ} {Z : Fin (q + 1) → ℝ} (hZ_top : H.L (Fin.last H.len) ≤ Z (Fin.last q)) :
    ∃ p : ℕ, ∃ hp : p ≤ q,
      (∀ j : ℕ, (hj : j < p) → Z ⟨j, by omega⟩ < H.L (Fin.last H.len)) ∧
      H.L (Fin.last H.len) ≤ Z ⟨p, by omega⟩ := by
  let S : Finset (Fin (q + 1)) := Finset.univ.filter (fun k => H.L (Fin.last H.len) ≤ Z k)
  have hSne : S.Nonempty := ⟨Fin.last q, by simp [S, hZ_top]⟩
  let pFin := S.min' hSne
  have hpMem : pFin ∈ S := Finset.min'_mem S hSne
  refine ⟨pFin.val, Fin.is_le pFin, ?_, (Finset.mem_filter.1 hpMem).2⟩
  intro j hj
  by_contra hge
  push Not at hge
  have hjS : (⟨j, by omega⟩ : Fin (q + 1)) ∈ S := by simp [S, hge]
  have hle := Finset.min'_le S ⟨j, by omega⟩ hjS
  have : pFin.val ≤ j := hle
  omega

/-- Existence of the stopping phase `m ≤ p` for any `y = optCost I T`. -/
lemma exists_stopping_phase {q : ℕ} {Z : Fin (q + 1) → ℝ} (_hZ_mono : StrictMono Z)
    (p : ℕ) (hp : p ≤ q) (y : ℝ) :
    ∃ m : ℕ, ∃ hm : m ≤ p,
      (∀ hmp : m < p, y < Z ⟨m, by omega⟩) ∧
      (∀ hm0 : 0 < m, Z ⟨m - 1, by omega⟩ ≤ y) := by
  by_cases hex : ∃ k : Fin p, y < Z ⟨k.val, by omega⟩
  · let S : Finset (Fin p) := Finset.univ.filter (fun k => y < Z ⟨k.val, by omega⟩)
    have hSne : S.Nonempty := by
      rcases hex with ⟨k, hk⟩; exact ⟨k, by simp [S, hk]⟩
    let mFin := S.min' hSne
    have hmMem : mFin ∈ S := Finset.min'_mem S hSne
    refine ⟨mFin.val, mFin.isLt.le, ?_, ?_⟩
    · intro _; exact (Finset.mem_filter.1 hmMem).2
    · intro hm0
      by_contra hlt
      push Not at hlt
      let prev : Fin p := ⟨mFin.val - 1, by omega⟩
      have hprevS : prev ∈ S := by simp [S, prev, hlt]
      have hle := Finset.min'_le S prev hprevS
      have : mFin.val ≤ mFin.val - 1 := hle
      omega
  · push Not at hex
    refine ⟨p, le_rfl, fun h => False.elim (lt_irrefl p h), ?_⟩
    intro hp0
    exact hex ⟨p - 1, by omega⟩

/-- Key `y ≥ L_last` monotonicity helper. -/
lemma tail_ratio_of_last_level {A L y R : ℝ} (_hL : 0 < L) (hLy : L ≤ y) (hR : 1 ≤ R)
    (hAtL : A + L ≤ R * L) : A + y ≤ R * y := by
  nlinarith

/-- Number of essential checkpoints strictly inside `(y, e * y)`. -/
noncomputable def localCount {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I) (y : ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin H.len =>
    y < H.L j.succ ∧ H.L j.succ < Real.exp 1 * y)).card

lemma localCount_le_n {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I) (y : ℝ) :
    localCount H y ≤ n := by
  calc localCount H y ≤ (Finset.univ : Finset (Fin H.len)).card := Finset.card_filter_le _ _
    _ = H.len := by simp
    _ ≤ n := H.hlen_le

/-! ### 2. Heavy Blocks `B_heavy`, Cumulative Measure `Φ_B`, Linear `η`, and Abel Summation -/

/-- Unit-interval clamp `max 0 (min t 1)`. -/
def clamp01 (t : ℝ) : ℝ := max (0 : ℝ) (min t 1)

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left 0 _
lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_right t 1)
lemma clamp01_mono {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : clamp01 t₁ ≤ clamp01 t₂ :=
  max_le_max_left 0 (min_le_min_right 1 h)
lemma clamp01_eq_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01; rw [min_eq_left (le_trans ht zero_le_one), max_eq_left ht]
lemma clamp01_eq_one {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01; rw [min_eq_right ht, max_eq_right zero_le_one]
lemma clamp01_eq_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]

/-- Exact closed form `∑_{b ∈ Icc a c} clamp01 (u - b) = u - a` for `a ≤ u ≤ c + 1`. -/
lemma sum_Icc_clamp01_eq {a c : ℤ} {u : ℝ} (hau : (a : ℝ) ≤ u) (huc : u ≤ (c : ℝ) + 1) :
    ∑ b ∈ Finset.Icc a c, clamp01 (u - (b : ℝ)) = u - (a : ℝ) := by
  have hac : a ≤ c + 1 := by
    have : (a : ℝ) ≤ ((c + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  by_cases hu_top : u = (c : ℝ) + 1
  · subst hu_top
    have hall : ∀ b ∈ Finset.Icc a c, clamp01 ((c : ℝ) + 1 - (b : ℝ)) = 1 := by
      intro b hb
      have hbc' : (b : ℝ) ≤ (c : ℝ) := Int.cast_le.2 (Finset.mem_Icc.1 hb).2
      exact clamp01_eq_one (by linarith)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    have hnn : 0 ≤ c + 1 - a := by omega
    have : ((Int.toNat (c + 1 - a) : ℤ) : ℝ) = ((c + 1 - a : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hnn]
    push_cast at this ⊢; exact this
  · have hu_lt : u < (c : ℝ) + 1 := lt_of_le_of_ne huc hu_top
    let m : ℤ := Int.floor u
    have hm_le : (m : ℝ) ≤ u := Int.floor_le u
    have hm_lt : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
    have ha_le_m : a ≤ m := Int.le_floor.2 hau
    have hm_le_c : m ≤ c := by
      have : m < c + 1 := Int.floor_lt.2 (by push_cast; exact hu_lt)
      omega
    have hsplit : Finset.Icc a c = Finset.Ico a m ∪ ({m} ∪ Finset.Ioc m c) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, Finset.mem_Ioc]; omega
    have hd1 : Disjoint (Finset.Ico a m) ({m} ∪ Finset.Ioc m c) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at h1 h2; omega
    have hd2 : Disjoint ({m} : Finset ℤ) (Finset.Ioc m c) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [Finset.mem_singleton, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    have h1 : ∑ b ∈ Finset.Ico a m, clamp01 (u - (b : ℝ)) = (m : ℝ) - (a : ℝ) := by
      have hall : ∀ b ∈ Finset.Ico a m, clamp01 (u - (b : ℝ)) = 1 := by
        intro b hb
        have hbm : b + 1 ≤ m := by have := (Finset.mem_Ico.1 hb).2; omega
        have hbm' : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hbm
        exact clamp01_eq_one (by linarith)
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ico]
      have hnn : 0 ≤ m - a := by omega
      have : ((Int.toNat (m - a) : ℤ) : ℝ) = ((m - a : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hnn]
      push_cast at this ⊢; exact this
    have h2 : clamp01 (u - (m : ℝ)) = u - (m : ℝ) := clamp01_eq_self (by linarith) (by linarith)
    have h3 : ∑ b ∈ Finset.Ioc m c, clamp01 (u - (b : ℝ)) = 0 := by
      apply Finset.sum_eq_zero; intro b hb
      have hmb : m + 1 ≤ b := by have := (Finset.mem_Ioc.1 hb).1; omega
      have hmb' : (m : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hmb
      exact clamp01_eq_zero (by linarith)
    rw [h1, h2, h3]; ring

/-- Explicit finite-sum cumulative heavy-block measure `Φ_B(u) = ∑_{b ∈ B} clamp01 (u - b)`. -/
def phiBlocks (B : Finset ℤ) (u : ℝ) : ℝ :=
  ∑ b ∈ B, clamp01 (u - (b : ℝ))

lemma phiBlocks_nonneg (B : Finset ℤ) (u : ℝ) : 0 ≤ phiBlocks B u :=
  Finset.sum_nonneg (fun _ _ => clamp01_nonneg _)

lemma phiBlocks_le_card (B : Finset ℤ) (u : ℝ) : phiBlocks B u ≤ (B.card : ℝ) := by
  calc phiBlocks B u ≤ ∑ _b ∈ B, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => clamp01_le_one _)
    _ = (B.card : ℝ) := by simp

lemma phiBlocks_diff_bounds (B : Finset ℤ) {u₁ u₂ : ℝ} (h12 : u₁ ≤ u₂) :
    0 ≤ phiBlocks B u₂ - phiBlocks B u₁ ∧ phiBlocks B u₂ - phiBlocks B u₁ ≤ u₂ - u₁ := by
  have hsub : phiBlocks B u₂ - phiBlocks B u₁ =
      ∑ b ∈ B, (clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ))) := by
    unfold phiBlocks; rw [Finset.sum_sub_distrib]
  have hterm_nn : ∀ b : ℤ, 0 ≤ clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ)) := fun b =>
    sub_nonneg.2 (clamp01_mono (by linarith))
  refine ⟨by rw [hsub]; exact Finset.sum_nonneg (fun b _ => hterm_nn b), ?_⟩
  let a : ℤ := Int.floor u₁
  let c : ℤ := Int.floor u₂
  have ha1 : (a : ℝ) ≤ u₁ := Int.floor_le u₁
  have hc2 : u₂ ≤ (c : ℝ) + 1 := (Int.lt_floor_add_one u₂).le
  have hzero_out : ∀ b : ℤ, b ∉ Finset.Icc a c →
      clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ)) = 0 := by
    intro b hb
    rw [Finset.mem_Icc, not_and_or] at hb
    rcases hb with hlt | hgt
    · have hba : b + 1 ≤ a := by omega
      have hba' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba
      rw [clamp01_eq_one (by linarith), clamp01_eq_one (by linarith), sub_self]
    · have hcb : c + 1 ≤ b := by omega
      have hcb' : (c : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hcb
      rw [clamp01_eq_zero (by linarith), clamp01_eq_zero (by linarith), sub_self]
  have hfilter : ∑ b ∈ B, (clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ))) =
      ∑ b ∈ B ∩ Finset.Icc a c, (clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ))) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro b hb hnot
    exact hzero_out b (fun hmem => hnot (Finset.mem_inter.2 ⟨hb, hmem⟩))
  rw [hsub, hfilter]
  calc ∑ b ∈ B ∩ Finset.Icc a c, (clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ)))
      ≤ ∑ b ∈ Finset.Icc a c, (clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun b _ _ => hterm_nn b)
    _ = (∑ b ∈ Finset.Icc a c, clamp01 (u₂ - (b : ℝ))) -
        (∑ b ∈ Finset.Icc a c, clamp01 (u₁ - (b : ℝ))) := Finset.sum_sub_distrib _ _
    _ = (u₂ - (a : ℝ)) - (u₁ - (a : ℝ)) := by
        rw [sum_Icc_clamp01_eq (le_trans ha1 h12) hc2, sum_Icc_clamp01_eq ha1 (le_trans h12 hc2)]
    _ = u₂ - u₁ := by ring

lemma phiBlocks_diff_eq_of_subset (B : Finset ℤ) {u₁ u₂ : ℝ} (h12 : u₁ ≤ u₂)
    (hsub : Finset.Icc (Int.floor u₁) (Int.floor u₂) ⊆ B) :
    phiBlocks B u₂ - phiBlocks B u₁ = u₂ - u₁ := by
  let a : ℤ := Int.floor u₁
  let c : ℤ := Int.floor u₂
  have ha1 : (a : ℝ) ≤ u₁ := Int.floor_le u₁
  have hc2 : u₂ ≤ (c : ℝ) + 1 := (Int.lt_floor_add_one u₂).le
  have hzero_out : ∀ b : ℤ, b ∉ Finset.Icc a c →
      clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ)) = 0 := by
    intro b hb
    rw [Finset.mem_Icc, not_and_or] at hb
    rcases hb with hlt | hgt
    · have hba : b + 1 ≤ a := by omega
      have hba' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba
      rw [clamp01_eq_one (by linarith), clamp01_eq_one (by linarith), sub_self]
    · have hcb : c + 1 ≤ b := by omega
      have hcb' : (c : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hcb
      rw [clamp01_eq_zero (by linarith), clamp01_eq_zero (by linarith), sub_self]
  unfold phiBlocks
  rw [← Finset.sum_sub_distrib]
  have hEq : ∑ b ∈ B, (clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ))) =
      ∑ b ∈ Finset.Icc a c, (clamp01 (u₂ - (b : ℝ)) - clamp01 (u₁ - (b : ℝ))) := by
    symm; exact Finset.sum_subset hsub (fun b _ hnot => hzero_out b hnot)
  rw [hEq, Finset.sum_sub_distrib, sum_Icc_clamp01_eq (le_trans ha1 h12) hc2,
      sum_Icc_clamp01_eq ha1 (le_trans h12 hc2)]
  ring

/-- Count of essential checkpoints `L_j` (`j ≥ 1`) with `⌊log L_j⌋ = b`. -/
noncomputable def bucketCount {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I) (b : ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin H.len => Int.floor (Real.log (H.L i.succ)) = b)).card

/-- Heavy integer buckets (`2 * bucketCount H j > K`). -/
noncomputable def heavyInts {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I) (K : ℕ) : Finset ℤ :=
  (Finset.univ.image (fun i : Fin H.len => Int.floor (Real.log (H.L i.succ)))).filter
    (fun j => K < 2 * bucketCount H j)

/-- Thickened heavy integer blocks `⋃_{j ∈ heavyInts} [j - 2, j + 2] ⊆ ℤ`. -/
noncomputable def heavyBlocks {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I) (K : ℕ) : Finset ℤ :=
  (heavyInts H K).biUnion (fun j => Finset.Icc (j - 2) (j + 2))

lemma heavyBlocks_card_bound {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {K : ℕ} (hK : 0 < K) :
    ((heavyBlocks H K).card : ℝ) ≤ 10 * (n : ℝ) / (K : ℝ) := by
  have h1 : (heavyBlocks H K).card ≤ 5 * (heavyInts H K).card := by
    calc (heavyBlocks H K).card
        ≤ ∑ j ∈ heavyInts H K, (Finset.Icc (j - 2) (j + 2)).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ heavyInts H K, 5 := by
          apply Finset.sum_congr rfl; intro j _
          rw [Int.card_Icc]
          have h5 : j + 2 + 1 - (j - 2) = 5 := by omega
          rw [h5]; rfl
      _ = 5 * (heavyInts H K).card := by simp [mul_comm]
  have hsum_cnt : ∑ j ∈ heavyInts H K, bucketCount H j ≤ H.len := by
    have hdisj : Set.PairwiseDisjoint (heavyInts H K : Set ℤ)
        (fun j => Finset.univ.filter (fun i : Fin H.len => Int.floor (Real.log (H.L i.succ)) = j)) := by
      intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((Finset.mem_filter.1 hi₁).2.symm.trans (Finset.mem_filter.1 hi₂).2)
    have hcard_eq : ∑ j ∈ heavyInts H K, bucketCount H j =
        ((heavyInts H K).biUnion (fun j => Finset.univ.filter
          (fun i : Fin H.len => Int.floor (Real.log (H.L i.succ)) = j))).card :=
      (Finset.card_biUnion (fun j₁ h1 j₂ h2 hne => hdisj h1 h2 hne)).symm
    rw [hcard_eq]
    calc ((heavyInts H K).biUnion _).card ≤ (Finset.univ : Finset (Fin H.len)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = H.len := by simp
  have hK_mul : (heavyInts H K).card * K ≤ 2 * H.len := by
    have h2 : ∑ _j ∈ heavyInts H K, K ≤ ∑ j ∈ heavyInts H K, 2 * bucketCount H j :=
      Finset.sum_le_sum (fun j hj => le_of_lt (Finset.mem_filter.1 hj).2)
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h2
    exact le_trans h2 (Nat.mul_le_mul_left 2 hsum_cnt)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  rw [le_div_iff₀ hKpos]
  have hnat : (heavyBlocks H K).card * K ≤ 10 * n := by
    have := H.hlen_le
    calc (heavyBlocks H K).card * K
        ≤ (5 * (heavyInts H K).card) * K := Nat.mul_le_mul_right K h1
      _ = 5 * ((heavyInts H K).card * K) := by ring
      _ ≤ 5 * (2 * H.len) := Nat.mul_le_mul_left 5 hK_mul
      _ = 10 * H.len := by ring
      _ ≤ 10 * n := Nat.mul_le_mul_left 10 this
  exact_mod_cast hnat

lemma heavyBlocks_cover_of_heavy {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    {K : ℕ} {y : ℝ} (hy : 0 < y) (hheavy : K < localCount H y) :
    Finset.Icc (Int.floor (Real.log y) - 1) (Int.floor (Real.log y) + 2) ⊆ heavyBlocks H K := by
  let u := Real.log y
  let f : Fin H.len → ℤ := fun i => Int.floor (Real.log (H.L i.succ))
  let Sloc := Finset.univ.filter (fun i : Fin H.len => y < H.L i.succ ∧ H.L i.succ < Real.exp 1 * y)
  have hSsub : Sloc ⊆
      (Finset.univ.filter (fun i : Fin H.len => f i = Int.floor u)) ∪
      (Finset.univ.filter (fun i : Fin H.len => f i = Int.floor u + 1)) := by
    intro i hi
    have ⟨hlo, hhi⟩ := (Finset.mem_filter.1 hi).2
    have hLi_pos : 0 < H.L i.succ := lt_trans hy hlo
    have hlog_lo : u < Real.log (H.L i.succ) := Real.log_lt_log hy hlo
    have hlog_hi : Real.log (H.L i.succ) < u + 1 := by
      have h1 := Real.log_lt_log hLi_pos hhi
      rw [Real.log_mul (Real.exp_pos 1).ne' hy.ne', Real.log_exp] at h1
      dsimp only [u]; linarith
    have hf_ge : Int.floor u ≤ f i := Int.floor_mono hlog_lo.le
    have hf_le : f i ≤ Int.floor u + 1 := by
      have h1 : Real.log (H.L i.succ) < ((Int.floor u + 2 : ℤ) : ℝ) := by
        push_cast; linarith [Int.lt_floor_add_one u]
      have h2 : f i < Int.floor u + 2 := Int.floor_lt.2 h1
      omega
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have : f i = Int.floor u ∨ f i = Int.floor u + 1 := by omega
    rcases this with h | h
    · exact Or.inl ⟨Finset.mem_univ _, h⟩
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have hcnt_le : localCount H y ≤ bucketCount H (Int.floor u) + bucketCount H (Int.floor u + 1) :=
    le_trans (Finset.card_le_card hSsub) (Finset.card_union_le _ _)
  have hor : K < 2 * bucketCount H (Int.floor u) ∨ K < 2 * bucketCount H (Int.floor u + 1) := by omega
  have hmem_heavy : ∀ j : ℤ, K < 2 * bucketCount H j → j ∈ heavyInts H K := by
    intro j hj
    have hpos : 0 < bucketCount H j := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩, hj⟩
  rcases hor with h0 | h1
  · have hj0 : Int.floor u ∈ heavyInts H K := hmem_heavy _ h0
    intro b hb; rw [heavyBlocks, Finset.mem_biUnion]; refine ⟨Int.floor u, hj0, ?_⟩
    rw [Finset.mem_Icc] at hb ⊢; change Int.floor u - 1 ≤ b ∧ b ≤ Int.floor u + 2 at hb; omega
  · have hj1 : Int.floor u + 1 ∈ heavyInts H K := hmem_heavy _ h1
    intro b hb; rw [heavyBlocks, Finset.mem_biUnion]; refine ⟨Int.floor u + 1, hj1, ?_⟩
    rw [Finset.mem_Icc] at hb ⊢; change Int.floor u - 1 ≤ b ∧ b ≤ Int.floor u + 2 at hb; omega

/-- Pure linear `η(u) = β / 4 - β² Φ_B(u)` (`β = 1 / (2 L)`). -/
noncomputable def etaFn (B : Finset ℤ) (L u : ℝ) : ℝ :=
  (1 / (2 * L)) / 4 - (1 / (2 * L)) ^ 2 * phiBlocks B u

/-- Forward micro-step recursion `x_{r+1} = x_r + (1 + η(x_r)) / M`. -/
noncomputable def xSeq (B : Finset ℤ) (L : ℝ) (M : ℕ) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | r + 1 => xSeq B L M x0 r + (1 + etaFn B L (xSeq B L M x0 r)) / (M : ℝ)

/-- Finite Abel summation (summation by parts). -/
lemma abel_sum_diff (c f : ℕ → ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ j ∈ Finset.range N, c j * (f (j + 1) - f j) =
        c (N - 1) * f N - c 0 * f 0 -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * f (j + 1) := by
  intro N hN
  induction N with
  | zero => omega
  | succ d ih =>
    rcases d with _ | d'
    · simp; ring
    · have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      rw [Finset.sum_range_succ, ih', Finset.sum_range_succ]; ring

/-- Exact finite bijection inequality collapsing the `M`-phase sum into `∑_{r < N} f r`. -/
lemma sum_phases_le_micro_sum {M N : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r)
    (mOf : Fin M → ℕ) (hm_lt : ∀ a : Fin M, mOf a * M + a.val < N) :
    ∑ a : Fin M, ∑ j ∈ Finset.range (mOf a + 1), f (j * M + a.val) ≤
      ∑ r ∈ Finset.range N, f r := by
  let g : Fin M → Finset ℕ := fun a => (Finset.range (mOf a + 1)).image (fun j => j * M + a.val)
  have hg_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin M)) g := by
    intro a₁ _ a₂ _ hne; change Disjoint (g a₁) (g a₂); rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_image.1 hr₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.1 hr₂ with ⟨j₂, _, heq⟩
    have hmod1 : (j₁ * M + a₁.val) % M = a₁.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a₁.isLt]
    have hmod2 : (j₂ * M + a₂.val) % M = a₂.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a₂.isLt]
    exact hne (Fin.ext (by rw [← hmod1, ← heq, hmod2]))
  have hg_eq : ∀ a : Fin M, ∑ j ∈ Finset.range (mOf a + 1), f (j * M + a.val) = ∑ r ∈ g a, f r := by
    intro a; symm; apply Finset.sum_image; intro j₁ _ j₂ _ heq; dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hM (Nat.add_right_cancel heq)
  have hg_sub : (Finset.univ.biUnion g) ⊆ Finset.range N := by
    intro r hr
    rcases Finset.mem_biUnion.1 hr with ⟨a, _, ha⟩
    rcases Finset.mem_image.1 ha with ⟨j, hj, rfl⟩
    rw [Finset.mem_range]
    calc j * M + a.val ≤ mOf a * M + a.val :=
          Nat.add_le_add_right (Nat.mul_le_mul_right M (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) _
      _ < N := hm_lt a
  calc ∑ a : Fin M, ∑ j ∈ Finset.range (mOf a + 1), f (j * M + a.val)
      = ∑ a : Fin M, ∑ r ∈ g a, f r := Finset.sum_congr rfl (fun a _ => hg_eq a)
    _ = ∑ r ∈ Finset.univ.biUnion g, f r :=
        (Finset.sum_biUnion (fun a₁ _ a₂ _ hne => hg_disj (Set.mem_univ a₁) (Set.mem_univ a₂) hne)).symm
    _ ≤ ∑ r ∈ Finset.range N, f r :=
        Finset.sum_le_sum_of_subset_of_nonneg hg_sub (fun r _ _ => hf r)

/-! ### 3. Strategy 2 Core Abel-Summation & Backward-Window Estimates -/

lemma etaFn_abs_le {B : Finset ℤ} {L : ℝ} (hL : 20 ≤ L) (hB : (B.card : ℝ) ≤ L) (u : ℝ) :
    |etaFn B L u| ≤ (1 / (2 * L)) / 4 := by
  have hLpos : 0 < L := by linarith
  have hφ0 : 0 ≤ phiBlocks B u := phiBlocks_nonneg B u
  have hφL : phiBlocks B u ≤ L := le_trans (phiBlocks_le_card B u) hB
  set β := 1 / (2 * L) with hβ_def
  have hβ_pos : 0 < β := by positivity
  have hβL : β * L = 1 / 2 := by rw [hβ_def]; field_simp [hLpos.ne']
  unfold etaFn
  rw [← hβ_def, abs_le]
  have h1 : β ^ 2 * phiBlocks B u ≤ β / 2 := by
    calc β ^ 2 * phiBlocks B u ≤ β ^ 2 * L := mul_le_mul_of_nonneg_left hφL (sq_nonneg β)
      _ = β * (β * L) := by ring
      _ = β / 2 := by rw [hβL]; ring
  have h2 : 0 ≤ β ^ 2 * phiBlocks B u := mul_nonneg (sq_nonneg β) hφ0
  constructor <;> linarith

lemma etaFn_sub_bounds (B : Finset ℤ) (L : ℝ) {u₁ u₂ : ℝ} (h12 : u₁ ≤ u₂) :
    0 ≤ etaFn B L u₁ - etaFn B L u₂ ∧
    etaFn B L u₁ - etaFn B L u₂ ≤ (1 / (2 * L)) ^ 2 * (u₂ - u₁) := by
  have hφ := phiBlocks_diff_bounds B h12
  have heq : etaFn B L u₁ - etaFn B L u₂ =
      (1 / (2 * L)) ^ 2 * (phiBlocks B u₂ - phiBlocks B u₁) := by
    unfold etaFn; ring
  rw [heq]
  exact ⟨mul_nonneg (sq_nonneg _) hφ.1, mul_le_mul_of_nonneg_left hφ.2 (sq_nonneg _)⟩

lemma xSeq_step_bounds {B : Finset ℤ} {L : ℝ} (hL : 20 ≤ L) (hB : (B.card : ℝ) ≤ L)
    {M : ℕ} (hM : 0 < M) (x0 : ℝ) (r : ℕ) :
    (1 - (1 / (2 * L)) / 4) / (M : ℝ) ≤ xSeq B L M x0 (r + 1) - xSeq B L M x0 r ∧
    xSeq B L M x0 (r + 1) - xSeq B L M x0 r ≤ (1 + (1 / (2 * L)) / 4) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hη := abs_le.1 (etaFn_abs_le hL hB (xSeq B L M x0 r))
  have hdiff : xSeq B L M x0 (r + 1) - xSeq B L M x0 r =
      (1 + etaFn B L (xSeq B L M x0 r)) / (M : ℝ) := by
    simp only [xSeq]; ring
  rw [hdiff]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hMpos.le,
         div_le_div_of_nonneg_right (by linarith) hMpos.le⟩

lemma xSeq_strictMono {B : Finset ℤ} {L : ℝ} (hL : 20 ≤ L) (hB : (B.card : ℝ) ≤ L)
    {M : ℕ} (hM : 0 < M) (x0 : ℝ) : StrictMono (xSeq B L M x0) := by
  apply strictMono_nat_of_lt_succ
  intro r
  have hstep := (xSeq_step_bounds hL hB hM x0 r).1
  have hβ_le : (1 / (2 * L)) / 4 ≤ 1 / 160 := by
    have : 1 / (2 * L) ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hpos : 0 < (1 - (1 / (2 * L)) / 4) / (M : ℝ) := div_pos (by linarith) hMpos
  linarith

lemma xSeq_diff_bounds {B : Finset ℤ} {L : ℝ} (hL : 20 ≤ L) (hB : (B.card : ℝ) ≤ L)
    {M : ℕ} (hM : 0 < M) (x0 : ℝ) {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) :
    ((r₂ - r₁ : ℕ) : ℝ) * ((1 - (1 / (2 * L)) / 4) / (M : ℝ)) ≤
      xSeq B L M x0 r₂ - xSeq B L M x0 r₁ ∧
    xSeq B L M x0 r₂ - xSeq B L M x0 r₁ ≤
      ((r₂ - r₁ : ℕ) : ℝ) * ((1 + (1 / (2 * L)) / 4) / (M : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ k ih =>
    have hst := xSeq_step_bounds hL hB hM x0 (r₁ + k)
    have hsplit : xSeq B L M x0 (r₁ + (k + 1)) - xSeq B L M x0 r₁ =
        (xSeq B L M x0 (r₁ + k + 1) - xSeq B L M x0 (r₁ + k)) +
        (xSeq B L M x0 (r₁ + k) - xSeq B L M x0 r₁) := by
      rw [← Nat.add_assoc]; ring
    rw [hsplit, Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact ⟨by linarith only [hst.1, ih.1], by linarith only [hst.2, ih.2]⟩

/-- Helper identity for summation by parts on `∑_{k ∈ Ico a (a + m)} (η k - η (a + m - 1))`. -/
lemma sum_tail_diffs_eq (η : ℕ → ℝ) (a : ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Ico a (a + m), (η k - η (a + m - 1)) =
        ∑ j ∈ Finset.Ico a (a + m - 1), ((j + 1 - a : ℕ) : ℝ) * (η j - η (j + 1)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ d ih =>
    rcases d with _ | d'
    · simp
    · have ih' := ih (by omega)
      have hsub1 : a + (d' + 1 + 1) - 1 = a + (d' + 1) := by omega
      have hsub2 : a + (d' + 1) - 1 = a + d' := by omega
      have htop : a + (d' + 1 + 1) = a + (d' + 1) + 1 := by omega
      rw [hsub1, htop]
      rw [hsub2] at ih'
      rw [Finset.sum_Ico_succ_top (by omega : a ≤ a + (d' + 1)), sub_self, add_zero]
      have hsplit : ∑ k ∈ Finset.Ico a (a + (d' + 1)), (η k - η (a + (d' + 1))) =
          (∑ k ∈ Finset.Ico a (a + (d' + 1)), (η k - η (a + d'))) +
          ((d' + 1 : ℕ) : ℝ) * (η (a + d') - η (a + (d' + 1))) := by
        have h1 : ∀ k ∈ Finset.Ico a (a + (d' + 1)),
            η k - η (a + (d' + 1)) = (η k - η (a + d')) + (η (a + d') - η (a + (d' + 1))) :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
          Nat.add_sub_cancel_left, nsmul_eq_mul]
      have htop2 : a + (d' + 1) = a + d' + 1 := by omega
      rw [hsplit, ih', htop2, Finset.sum_Ico_succ_top (by omega : a ≤ a + d')]
      have hidx : a + d' + 1 - a = d' + 1 := by omega
      rw [hidx]

/-- Core Strategy 2 Abel-summation estimate: for any `B` with `|B| ≤ L`, `L ≥ 20`,
`1000 * L^2 ≤ M`, `2 * M ≤ rStar`, and `x_{rStar - 1} ≤ u < x_{rStar}`:
(1) Always `(1 / (M * exp u)) * ∑_{j < rStar + M} exp(x_j) ≤ e + (1 / 4) * β^2`, and
(2) If `Icc (⌊u⌋ - 1) (⌊u⌋ + 2) ⊆ B` (heavy `u`), then `≤ e - (1 / 5) * β^2` (`β = 1 / (2 L)`). -/
lemma strategy2_abel_bound {B : Finset ℤ} {L : ℝ} (hL : 20 ≤ L) (hB : (B.card : ℝ) ≤ L)
    {M : ℕ} (hM_ge : 1000 * L ^ 2 ≤ (M : ℝ)) (x0 : ℝ) {rStar : ℕ} (hr_ge : 2 * M ≤ rStar)
    {u : ℝ} (hu_lo : xSeq B L M x0 (rStar - 1) ≤ u) (hu_hi : u < xSeq B L M x0 rStar) :
    let β := 1 / (2 * L)
    let N := rStar + M
    (1 / ((M : ℝ) * Real.exp u)) * ∑ j ∈ Finset.range N, Real.exp (xSeq B L M x0 j) ≤
      Real.exp 1 + (1 / 4 : ℝ) * β ^ 2 ∧
    (Finset.Icc (Int.floor u - 1) (Int.floor u + 2) ⊆ B →
      (1 / ((M : ℝ) * Real.exp u)) * ∑ j ∈ Finset.range N, Real.exp (xSeq B L M x0 j) ≤
        Real.exp 1 - (1 / 5 : ℝ) * β ^ 2) := by
  intro β N
  have hLpos : 0 < L := by linarith
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hM_ge4e5 : (400000 : ℝ) ≤ (M : ℝ) := by nlinarith only [hL, hM_ge]
  have hMpos_nat : 0 < M := by
    exact_mod_cast (show (0 : ℝ) < (M : ℝ) by linarith only [hM_ge4e5])
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos_nat
  have h1M_le_β2 : 1 / (M : ℝ) ≤ (1 / 250 : ℝ) * β ^ 2 := by
    have h1 : 250 / β ^ 2 = 1000 * L ^ 2 := by dsimp only [β]; field_simp [hLpos.ne']; ring
    have h2 : 250 / β ^ 2 ≤ (M : ℝ) := by linarith only [h1, hM_ge]
    have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_pos
    rw [div_le_iff₀ hMpos]
    have h3 : 250 ≤ (M : ℝ) * β ^ 2 := by rw [div_le_iff₀ hβ2_pos] at h2; linarith only [h2]
    linarith only [h3]
  set x := xSeq B L M x0 with hx_def
  set η : ℕ → ℝ := fun j => etaFn B L (x j) with hη_def
  set c : ℕ → ℝ := fun j => 1 / (1 + η j) with hc_def
  have hx_mono : StrictMono x := xSeq_strictMono hL hB hMpos_nat x0
  have hη_abs : ∀ j, |η j| ≤ β / 4 := fun j => etaFn_abs_le hL hB (x j)
  have h1η_pos : ∀ j, (1 / 2 : ℝ) ≤ 1 + η j := fun j => by
    have := (abs_le.1 (hη_abs j)).1; linarith only [this, hβ_le]
  have hc_pos : ∀ j, 0 < c j := fun j =>
    one_div_pos.2 (by linarith only [h1η_pos j])
  have hη_anti : ∀ {j₁ j₂}, j₁ ≤ j₂ → η j₂ ≤ η j₁ := by
    intro j₁ j₂ h12
    have h := (etaFn_sub_bounds B L (hx_mono.monotone h12)).1
    dsimp only [η]; linarith only [h]
  have hc_mono : ∀ {j₁ j₂}, j₁ ≤ j₂ → c j₁ ≤ c j₂ := by
    intro j₁ j₂ h12
    exact one_div_le_one_div_of_le (by linarith only [h1η_pos j₂]) (by linarith only [hη_anti h12])
  -- Step 1: Bound `(1/M) exp(x_j) ≤ c_j (exp(x_{j+1}) - exp(x_j))` and apply Abel summation.
  have hstep_exp : ∀ j : ℕ, (1 / (M : ℝ)) * Real.exp (x j) ≤
      c j * (Real.exp (x (j + 1)) - Real.exp (x j)) := by
    intro j
    have hdx : x (j + 1) - x j = (1 + η j) / (M : ℝ) := by
      dsimp only [x, η]; simp only [xSeq]; ring
    have hexp_ge : (1 + η j) / (M : ℝ) ≤ Real.exp (x (j + 1) - x j) - 1 := by
      rw [hdx]; linarith only [Real.add_one_le_exp ((1 + η j) / (M : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (x j)).le
    have hdiff_eq : Real.exp (x j) * (Real.exp (x (j + 1) - x j) - 1) =
        Real.exp (x (j + 1)) - Real.exp (x j) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hdiff_eq] at hmul
    have h1pos : 0 < 1 + η j := by linarith only [h1η_pos j]
    have hcmul := mul_le_mul_of_nonneg_left hmul (hc_pos j).le
    have hlhs : c j * (Real.exp (x j) * ((1 + η j) / (M : ℝ))) = (1 / (M : ℝ)) * Real.exp (x j) := by
      dsimp only [c]; field_simp [h1pos.ne', hMpos.ne']
    linarith only [hcmul, hlhs]
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have habel_master : (1 / ((M : ℝ) * Real.exp u)) * ∑ j ∈ Finset.range N, Real.exp (x j) ≤
      c (N - 1) * Real.exp (x N - u) -
      ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * Real.exp (x (j + 1) - u) := by
    have hsum1 : (1 / (M : ℝ)) * ∑ j ∈ Finset.range N, Real.exp (x j) ≤
        ∑ j ∈ Finset.range N, c j * (Real.exp (x (j + 1)) - Real.exp (x j)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => hstep_exp j)
    rw [abel_sum_diff c (fun j => Real.exp (x j)) N hN_pos] at hsum1
    have hc0_nn : 0 ≤ c 0 * Real.exp (x 0) := mul_nonneg (hc_pos 0).le (Real.exp_pos _).le
    have hsum2 : (1 / (M : ℝ)) * ∑ j ∈ Finset.range N, Real.exp (x j) ≤
        c (N - 1) * Real.exp (x N) -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * Real.exp (x (j + 1)) := by
      linarith only [hsum1, hc0_nn]
    have heu_pos : 0 < Real.exp u := Real.exp_pos u
    have hdiv := div_le_div_of_nonneg_right hsum2 heu_pos.le
    have hlhs_eq : ((1 / (M : ℝ)) * ∑ j ∈ Finset.range N, Real.exp (x j)) / Real.exp u =
        (1 / ((M : ℝ) * Real.exp u)) * ∑ j ∈ Finset.range N, Real.exp (x j) := by
      field_simp [hMpos.ne', heu_pos.ne']
    have hrhs_eq : (c (N - 1) * Real.exp (x N) -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * Real.exp (x (j + 1))) / Real.exp u =
        c (N - 1) * Real.exp (x N - u) -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * Real.exp (x (j + 1) - u) := by
      rw [sub_div, mul_div_assoc, ← Real.exp_sub]
      congr 1
      simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
      apply Finset.sum_congr rfl; intro j _
      rw [← div_eq_mul_inv, ← Real.exp_sub]
    rw [hlhs_eq, hrhs_eq] at hdiv; exact hdiv
  have habel_split :
      ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * Real.exp (x (j + 1) - u) =
      (∑ j ∈ Finset.range rStar, (c (j + 1) - c j) * Real.exp (x (j + 1) - u)) +
      (∑ j ∈ Finset.Ico rStar (N - 1), (c (j + 1) - c j) * Real.exp (x (j + 1) - u)) := by
    have hr_le_N1 : rStar ≤ N - 1 := by dsimp only [N]; omega
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        Finset.sum_Ico_consecutive _ (Nat.zero_le rStar) hr_le_N1]
  -- Step 2: Bound leading term `c (N - 1) * exp (x N - u)`.
  let E : ℝ := (1 / (M : ℝ)) * ∑ k ∈ Finset.Ico rStar N, (η k - η (N - 1))
  have hE_eq : E = ∑ j ∈ Finset.Ico rStar (N - 1),
      (((j + 1 - rStar : ℕ) : ℝ) / (M : ℝ)) * (η j - η (j + 1)) := by
    dsimp only [E, N]
    rw [sum_tail_diffs_eq η rStar M hMpos_nat, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun k hk => ?_))
    have hk_le : k ≤ N - 1 := by have := (Finset.mem_Ico.1 hk).2; dsimp only [N] at this ⊢; omega
    linarith only [hη_anti hk_le]
  have hxN_sub_xr : x N - x rStar ≤ 1 + β / 4 := by
    have h1 := (xSeq_diff_bounds hL hB hMpos_nat x0 (show rStar ≤ N by dsimp only [N]; omega)).2
    have hsub : N - rStar = M := by dsimp only [N]; omega
    rw [hsub] at h1
    have hcalc : (M : ℝ) * ((1 + β / 4) / (M : ℝ)) = 1 + β / 4 := by field_simp [hMpos.ne']
    linarith only [h1, hcalc]
  have hη_drop : η rStar - η (N - 1) ≤ (1 + β / 4) * β ^ 2 := by
    have h1 := (etaFn_sub_bounds B L (hx_mono.monotone (show rStar ≤ N - 1 by dsimp only [N]; omega))).2
    have h2 : x (N - 1) ≤ x N := hx_mono.monotone (Nat.sub_le N 1)
    have h3 : x (N - 1) - x rStar ≤ 1 + β / 4 := by linarith only [h2, hxN_sub_xr]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg β)
    dsimp only [η, β] at h1 ⊢
    linarith only [h1, h4]
  have hE_le : E ≤ (1 + β / 4) * β ^ 2 := by
    dsimp only [E]
    have h1 : ∑ k ∈ Finset.Ico rStar N, (η k - η (N - 1)) ≤
        ∑ _k ∈ Finset.Ico rStar N, (η rStar - η (N - 1)) := by
      apply Finset.sum_le_sum; intro k hk
      linarith only [hη_anti (Finset.mem_Ico.1 hk).1]
    rw [Finset.sum_const, Nat.card_Ico, show N - rStar = M by dsimp only [N]; omega, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (M : ℝ) by positivity)
    have hcalc : 1 / (M : ℝ) * ((M : ℝ) * (η rStar - η (N - 1))) = η rStar - η (N - 1) := by
      field_simp [hMpos.ne']
    linarith only [h2, hcalc, hη_drop]
  have hxN_sub_u : x N - u ≤ 1 + η (N - 1) + E + 2 / (M : ℝ) := by
    have hxr_u : x rStar - u ≤ 2 / (M : ℝ) := by
      have hstep := (xSeq_step_bounds hL hB hMpos_nat x0 (rStar - 1)).2
      have hr1 : rStar - 1 + 1 = rStar := by omega
      rw [hr1] at hstep
      have hle2 : (1 + β / 4) / (M : ℝ) ≤ 2 / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hβ_le]) hMpos.le
      linarith only [hu_lo, hstep, hle2]
    have hsum_steps : x N - x rStar = ∑ k ∈ Finset.Ico rStar N, (1 + η k) / (M : ℝ) := by
      have htel : ∀ d : ℕ, x (rStar + d) - x rStar =
          ∑ k ∈ Finset.Ico rStar (rStar + d), (1 + η k) / (M : ℝ) := by
        intro d
        induction d with
        | zero => simp
        | succ e ih =>
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : rStar ≤ rStar + e), ← ih]
          have hst : x (rStar + e + 1) = x (rStar + e) + (1 + η (rStar + e)) / (M : ℝ) := rfl
          linarith only [hst]
      exact htel M
    have hsum_rewrite : ∑ k ∈ Finset.Ico rStar N, (1 + η k) / (M : ℝ) = 1 + η (N - 1) + E := by
      have h1 : ∀ k ∈ Finset.Ico rStar N,
          (1 + η k) / (M : ℝ) = (1 + η (N - 1)) / (M : ℝ) + (1 / (M : ℝ)) * (η k - η (N - 1)) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        show N - rStar = M by dsimp only [N]; omega, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : (M : ℝ) * ((1 + η (N - 1)) / (M : ℝ)) = 1 + η (N - 1) := by field_simp [hMpos.ne']
      dsimp only [E]; linarith only [h2]
    linarith only [hxr_u, hsum_steps, hsum_rewrite]
  have hβ2_nn : 0 ≤ β ^ 2 := sq_nonneg β
  have hβ2_le : β ^ 2 ≤ 1 / 1600 := by nlinarith only [hβ_le, hβ_pos]
  have hβ4_le : β ^ 4 ≤ (1 / 1600 : ℝ) * β ^ 2 := by
    have : β ^ 4 = β ^ 2 * β ^ 2 := by ring
    nlinarith only [this, hβ2_le, hβ2_nn]
  have hlead_bound : c (N - 1) * Real.exp (x N - u) ≤
      Real.exp 1 + (16 / 100 : ℝ) * β ^ 2 + Real.exp 1 * E := by
    have hα_abs : |η (N - 1)| ≤ 1 / 10 := le_trans (hη_abs (N - 1)) (by linarith only [hβ_le])
    have hc_exp1 : c (N - 1) * Real.exp (1 + η (N - 1)) ≤ Real.exp 1 * (1 + (1 / 24 : ℝ) * β ^ 2) := by
      have hdiv := exp_div_one_add_le hα_abs
      have hαsq : (η (N - 1)) ^ 2 ≤ (β / 4) ^ 2 := by
        have h1 := hη_abs (N - 1)
        have h2 := abs_nonneg (η (N - 1))
        nlinarith only [sq_abs (η (N - 1)), h1, h2, hβ_pos]
      have h1 : Real.exp (η (N - 1)) / (1 + η (N - 1)) ≤ 1 + (1 / 24 : ℝ) * β ^ 2 := by
        nlinarith only [hdiv, hαsq]
      have heq : c (N - 1) * Real.exp (1 + η (N - 1)) =
          Real.exp 1 * (Real.exp (η (N - 1)) / (1 + η (N - 1))) := by
        dsimp only [c]; rw [Real.exp_add]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    have hz_nn : 0 ≤ E + 2 / (M : ℝ) := by linarith only [hE_nn, show (0 : ℝ) ≤ 2 / (M : ℝ) by positivity]
    have h2M_le : 2 / (M : ℝ) ≤ (8 / 1000 : ℝ) * β ^ 2 := by
      have : 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
      linarith only [this, h1M_le_β2]
    have hz_le_β2 : E + 2 / (M : ℝ) ≤ (11 / 10 : ℝ) * β ^ 2 := by
      have hβ3_le : (1 + β / 4) * β ^ 2 ≤ (101 / 100 : ℝ) * β ^ 2 := by
        nlinarith only [hβ_le, hβ2_nn]
      linarith only [hE_le, hβ3_le, h2M_le, hβ2_nn]
    have hz_le_half : E + 2 / (M : ℝ) ≤ 1 / 2 := by linarith only [hz_le_β2, hβ2_le, hβ2_nn]
    have hexpz : Real.exp (E + 2 / (M : ℝ)) ≤ 1 + E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2 := by
      linarith only [exp_le_quad hz_nn hz_le_half]
    have hmul_exp : c (N - 1) * Real.exp (x N - u) ≤
        c (N - 1) * Real.exp (1 + η (N - 1)) * (1 + E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) := by
      have h1 : Real.exp (x N - u) ≤ Real.exp (1 + η (N - 1)) * Real.exp (E + 2 / (M : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [hxN_sub_u])
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hexpz (Real.exp_pos _).le)
      calc c (N - 1) * Real.exp (x N - u)
          ≤ c (N - 1) * (Real.exp (1 + η (N - 1)) * (1 + E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (hc_pos (N - 1)).le
        _ = _ := by ring
    have hprod_le : c (N - 1) * Real.exp (1 + η (N - 1)) * (1 + E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) ≤
        Real.exp 1 * (1 + (1 / 24 : ℝ) * β ^ 2) * (1 + E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hc_exp1 (by nlinarith only [hz_nn, sq_nonneg (E + 2 / (M : ℝ))])
    have hzsq_le : (E + 2 / (M : ℝ)) ^ 2 ≤ (2 / 1000 : ℝ) * β ^ 2 := by
      have h1 : (E + 2 / (M : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * β ^ 2) ^ 2 := by
        nlinarith only [hz_nn, hz_le_β2]
      have h2 : ((11 / 10 : ℝ) * β ^ 2) ^ 2 = (121 / 100 : ℝ) * β ^ 4 := by ring
      linarith only [h1, h2, hβ4_le, hβ2_nn]
    have hrest_le : 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) * β ^ 2 := by
      linarith only [h2M_le, hzsq_le]
    have hcross : (1 / 24 : ℝ) * β ^ 2 * (E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) ≤ (1 / 1000 : ℝ) * β ^ 2 := by
      have hsum_z : E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2 ≤ (2 : ℝ) * β ^ 2 := by
        linarith only [hz_le_β2, hzsq_le, hβ2_nn]
      have h1 : (1 / 24 : ℝ) * β ^ 2 * (E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) ≤ (1 / 12 : ℝ) * β ^ 4 := by
        nlinarith only [hsum_z, hβ2_nn]
      linarith only [h1, hβ4_le, hβ2_nn]
    have hexpand : Real.exp 1 * (1 + (1 / 24 : ℝ) * β ^ 2) * (1 + E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) =
        Real.exp 1 + Real.exp 1 * E +
        Real.exp 1 * ((1 / 24 : ℝ) * β ^ 2 + (2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) +
          (1 / 24 : ℝ) * β ^ 2 * (E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2)) := by ring
    have hcoef_sum : (1 / 24 : ℝ) * β ^ 2 + (2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) +
        (1 / 24 : ℝ) * β ^ 2 * (E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) ≤ (55 / 1000 : ℝ) * β ^ 2 := by
      linarith only [hrest_le, hcross, hβ2_nn]
    have hmul_e : Real.exp 1 * ((55 / 1000 : ℝ) * β ^ 2) ≤ (16 / 100 : ℝ) * β ^ 2 := by
      nlinarith only [exp_one_bounds.2, hβ2_nn]
    have hcomb : Real.exp 1 * (1 + (1 / 24 : ℝ) * β ^ 2) * (1 + E + 2 / (M : ℝ) + (E + 2 / (M : ℝ)) ^ 2) ≤
        Real.exp 1 + (16 / 100 : ℝ) * β ^ 2 + Real.exp 1 * E := by
      rw [hexpand]
      have hstep := mul_le_mul_of_nonneg_left hcoef_sum (Real.exp_pos 1).le
      linarith only [hstep, hmul_e]
    exact le_trans (le_trans hmul_exp hprod_le) hcomb
  -- Step 3: Cancel `e * E` against the `[rStar, N - 1)` Abel sum!
  have hcancel : Real.exp 1 * E -
      ∑ j ∈ Finset.Ico rStar (N - 1), (c (j + 1) - c j) * Real.exp (x (j + 1) - u) ≤
      (9 / 100 : ℝ) * β ^ 2 := by
    rw [hE_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ j ∈ Finset.Ico rStar (N - 1),
        Real.exp 1 * ((((j + 1 - rStar : ℕ) : ℝ) / (M : ℝ)) * (η j - η (j + 1))) -
          (c (j + 1) - c j) * Real.exp (x (j + 1) - u) ≤
        Real.exp 1 * β * (η j - η (j + 1)) := by
      intro j hj
      have hj_lo : rStar ≤ j := (Finset.mem_Ico.1 hj).1
      have hj_hi : j < N - 1 := (Finset.mem_Ico.1 hj).2
      have hΔ_nn : 0 ≤ η j - η (j + 1) := by linarith only [hη_anti (Nat.le_succ j)]
      let sj : ℝ := ((j + 1 - rStar : ℕ) : ℝ) / (M : ℝ)
      have hsj_le1 : sj ≤ 1 := by
        dsimp only [sj]; rw [div_le_one hMpos]
        have : j + 1 - rStar ≤ M := by dsimp only [N] at hj_hi; omega
        exact_mod_cast this
      have hc_diff_ge : (1 - (3 / 4 : ℝ) * β) * (η j - η (j + 1)) ≤ c (j + 1) - c j := by
        have h1 : c (j + 1) - c j = (η j - η (j + 1)) / ((1 + η j) * (1 + η (j + 1))) := by
          dsimp only [c]
          have p1 : 1 + η j ≠ 0 := by linarith only [h1η_pos j]
          have p2 : 1 + η (j + 1) ≠ 0 := by linarith only [h1η_pos (j + 1)]
          field_simp [p1, p2]; ring
        have hden_le : (1 + η j) * (1 + η (j + 1)) ≤ (1 + β / 4) ^ 2 := by
          have a1 := (abs_le.1 (hη_abs j)).2
          have a2 := (abs_le.1 (hη_abs (j + 1))).2
          nlinarith only [a1, a2, h1η_pos j, h1η_pos (j + 1)]
        have hden_pos : 0 < (1 + η j) * (1 + η (j + 1)) :=
          mul_pos (by linarith only [h1η_pos j]) (by linarith only [h1η_pos (j + 1)])
        rw [h1, le_div_iff₀ hden_pos]
        have hfac : (1 - (3 / 4 : ℝ) * β) * (1 + β / 4) ^ 2 ≤ 1 := by
          have hcube : β ^ 3 ≤ β ^ 2 := by
            have : β ^ 3 = β * β ^ 2 := by ring
            nlinarith only [this, hβ_le, hβ2_nn]
          nlinarith only [hβ_pos, hβ_le, hβ2_nn, hcube]
        have hmul1 : (1 - (3 / 4 : ℝ) * β) * ((1 + η j) * (1 + η (j + 1))) ≤ 1 := by
          nlinarith only [hden_le, hfac, show (0 : ℝ) ≤ 1 - (3 / 4 : ℝ) * β by linarith only [hβ_le]]
        nlinarith only [hmul1, hΔ_nn]
      have hexp_ge : (1 - β / 4) * Real.exp sj ≤ Real.exp (x (j + 1) - u) := by
        have hx_diff := (xSeq_diff_bounds hL hB hMpos_nat x0 (show rStar ≤ j + 1 by omega)).1
        have h1 : sj - β / 4 ≤ x (j + 1) - u := by
          have h2 : ((j + 1 - rStar : ℕ) : ℝ) * ((1 - β / 4) / (M : ℝ)) = sj - (β / 4) * sj := by
            dsimp only [sj]; ring
          have h3 : (β / 4) * sj ≤ β / 4 := by nlinarith only [hsj_le1, hβ_pos]
          linarith only [hx_diff, h2, h3, hu_hi]
        have h2 : Real.exp (sj - β / 4) ≤ Real.exp (x (j + 1) - u) := Real.exp_le_exp.2 h1
        have h3 : Real.exp (sj - β / 4) = Real.exp (-β / 4) * Real.exp sj := by
          rw [← Real.exp_add]; congr 1; ring
        have h4 : 1 - β / 4 ≤ Real.exp (-β / 4) := by linarith only [Real.add_one_le_exp (-β / 4)]
        rw [h3] at h2
        exact le_trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos sj).le) h2
      have hprod : (1 - β) * (η j - η (j + 1)) * Real.exp sj ≤
          (c (j + 1) - c j) * Real.exp (x (j + 1) - u) := by
        have h1 : 1 - β ≤ (1 - (3 / 4 : ℝ) * β) * (1 - β / 4) := by nlinarith only [hβ2_nn]
        have h2 : (1 - (3 / 4 : ℝ) * β) * (η j - η (j + 1)) * ((1 - β / 4) * Real.exp sj) ≤
            (c (j + 1) - c j) * Real.exp (x (j + 1) - u) :=
          mul_le_mul hc_diff_ge hexp_ge (mul_nonneg (by linarith only [hβ_le]) (Real.exp_pos sj).le)
            (sub_nonneg.2 (hc_mono (Nat.le_succ j)))
        have h3 : (1 - β) * (η j - η (j + 1)) * Real.exp sj ≤
            (1 - (3 / 4 : ℝ) * β) * (η j - η (j + 1)) * ((1 - β / 4) * Real.exp sj) := by
          have hnn : 0 ≤ (η j - η (j + 1)) * Real.exp sj := mul_nonneg hΔ_nn (Real.exp_pos sj).le
          nlinarith only [h1, hnn]
        exact le_trans h3 h2
      have h4 : Real.exp 1 * sj * (η j - η (j + 1)) ≤ Real.exp sj * (η j - η (j + 1)) :=
        mul_le_mul_of_nonneg_right (exp_one_mul_le_exp sj) hΔ_nn
      have h5 : β * Real.exp sj * (η j - η (j + 1)) ≤ Real.exp 1 * β * (η j - η (j + 1)) := by
        have hnn : 0 ≤ β * (η j - η (j + 1)) := mul_nonneg hβ_pos.le hΔ_nn
        nlinarith only [Real.exp_le_exp.2 hsj_le1, hnn]
      linarith only [hprod, h4, h5]
    have hsum_le : ∑ j ∈ Finset.Ico rStar (N - 1),
        (Real.exp 1 * ((((j + 1 - rStar : ℕ) : ℝ) / (M : ℝ)) * (η j - η (j + 1))) -
          (c (j + 1) - c j) * Real.exp (x (j + 1) - u)) ≤
        Real.exp 1 * β * ∑ j ∈ Finset.Ico rStar (N - 1), (η j - η (j + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    have htel_η : ∑ j ∈ Finset.Ico rStar (N - 1), (η j - η (j + 1)) = η rStar - η (N - 1) := by
      have haux : ∀ d : ℕ, ∑ j ∈ Finset.Ico rStar (rStar + d), (η j - η (j + 1)) =
          η rStar - η (rStar + d) := by
        intro d
        induction d with
        | zero => simp
        | succ e ih =>
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : rStar ≤ rStar + e), ih]; ring
      have heq : N - 1 = rStar + (M - 1) := by dsimp only [N]; omega
      rw [heq]; exact haux (M - 1)
    rw [htel_η] at hsum_le
    have hbound : Real.exp 1 * β * (η rStar - η (N - 1)) ≤ (9 / 100 : ℝ) * β ^ 2 := by
      have h1 : Real.exp 1 * β * (η rStar - η (N - 1)) ≤ Real.exp 1 * β * ((1 + β / 4) * β ^ 2) :=
        mul_le_mul_of_nonneg_left hη_drop (mul_nonneg (Real.exp_pos 1).le hβ_pos.le)
      have h2a : Real.exp 1 * β ≤ (272 / 100 : ℝ) * (1 / 40) :=
        mul_le_mul (show Real.exp 1 ≤ 272 / 100 by linarith only [exp_one_bounds.2])
          hβ_le hβ_pos.le (by norm_num)
      have h2b : 1 + β / 4 ≤ 101 / 100 := by linarith only [hβ_le]
      have h2 : Real.exp 1 * β * (1 + β / 4) ≤ 9 / 100 := by
        have hmul := mul_le_mul h2a h2b (by linarith only [hβ_pos]) (by norm_num)
        linarith only [hmul]
      have h3 : Real.exp 1 * β * ((1 + β / 4) * β ^ 2) = (Real.exp 1 * β * (1 + β / 4)) * β ^ 2 := by ring
      rw [h3] at h1
      nlinarith only [h1, h2, hβ2_nn]
    exact le_trans hsum_le hbound
  have hbase_le : (1 / ((M : ℝ) * Real.exp u)) * ∑ j ∈ Finset.range N, Real.exp (x j) ≤
      Real.exp 1 + (1 / 4 : ℝ) * β ^ 2 -
      ∑ j ∈ Finset.range rStar, (c (j + 1) - c j) * Real.exp (x (j + 1) - u) := by
    rw [habel_split] at habel_master
    linarith only [habel_master, hlead_bound, hcancel]
  have hback_nn : 0 ≤ ∑ j ∈ Finset.range rStar, (c (j + 1) - c j) * Real.exp (x (j + 1) - u) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (sub_nonneg.2 (hc_mono (Nat.le_succ j))) (Real.exp_pos _).le)
  refine ⟨by linarith only [hbase_le, hback_nn], ?_⟩
  -- Part (2): heavy backward-window lower bound `≥ (45 / 100) * β^2`.
  intro hheavy_sub
  let M' : ℕ := (4 * M) / 5
  have hM'_ge : (4 / 5 : ℝ) * (M : ℝ) - 1 ≤ (M' : ℝ) := by
    have h1 : 4 * M ≤ 5 * M' + 4 := by dsimp only [M']; omega
    have h2 : (4 : ℝ) * (M : ℝ) ≤ 5 * (M' : ℝ) + 4 := by exact_mod_cast h1
    linarith only [h2]
  have hM'_le : (M' : ℝ) ≤ (4 / 5 : ℝ) * (M : ℝ) := by
    have h1 : 5 * M' ≤ 4 * M := by dsimp only [M']; omega
    have h2 : 5 * (M' : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hM'_lt_rStar : M' + 1 < rStar := by
    have : M' ≤ M := by dsimp only [M']; omega
    omega
  let win : Finset ℕ := Finset.Ico (rStar - 1 - M') (rStar - 1)
  have hwin_sub : win ⊆ Finset.range rStar := by
    intro j hj; rw [Finset.mem_range]; have := (Finset.mem_Ico.1 hj).2; omega
  have hback_ge : ∑ j ∈ win, (c (j + 1) - c j) * Real.exp (x (j + 1) - u) ≤
      ∑ j ∈ Finset.range rStar, (c (j + 1) - c j) * Real.exp (x (j + 1) - u) :=
    Finset.sum_le_sum_of_subset_of_nonneg hwin_sub
      (fun j _ _ => mul_nonneg (sub_nonneg.2 (hc_mono (Nat.le_succ j))) (Real.exp_pos _).le)
  have hwin_term : ∀ j ∈ win,
      (99 / 100 : ℝ) * (β ^ 2 / (M : ℝ)) *
        (1 - (101 / 100 : ℝ) * (((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ))) ≤
      (c (j + 1) - c j) * Real.exp (x (j + 1) - u) := by
    intro j hj
    have hj_lo : rStar - 1 - M' ≤ j := (Finset.mem_Ico.1 hj).1
    have hj_hi : j < rStar - 1 := (Finset.mem_Ico.1 hj).2
    have hdist_rStar : rStar - j ≤ M' + 1 := by omega
    have hxj_ge : u - 1 ≤ x j := by
      have h1 := (xSeq_diff_bounds hL hB hMpos_nat x0 (show j ≤ rStar by omega)).2
      have h2 : ((rStar - j : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * (M : ℝ) + 1 := by
        have : ((rStar - j : ℕ) : ℝ) ≤ (M' : ℝ) + 1 := by exact_mod_cast hdist_rStar
        linarith only [this, hM'_le]
      have h3 : ((rStar - j : ℕ) : ℝ) * ((1 + β / 4) / (M : ℝ)) ≤ 1 := by
        have hstep_le : (1 + β / 4) / (M : ℝ) ≤ (101 / 100 : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hβ_le]) hMpos.le
        have hmul := mul_le_mul h2 hstep_le (by positivity) (by positivity)
        have hcalc : ((4 / 5 : ℝ) * (M : ℝ) + 1) * ((101 / 100 : ℝ) / (M : ℝ)) ≤ 1 := by
          rw [mul_div_assoc', div_le_one hMpos]; linarith only [hM_ge4e5]
        exact le_trans hmul hcalc
      linarith only [hu_hi, h1, h3]
    have hxj1_le : x (j + 1) ≤ u := le_trans (hx_mono.monotone (by omega : j + 1 ≤ rStar - 1)) hu_lo
    have hfl_sub : Finset.Icc (Int.floor (x j)) (Int.floor (x (j + 1))) ⊆ B := by
      intro b hb; apply hheavy_sub; rw [Finset.mem_Icc] at hb ⊢
      have hlo_fl : Int.floor u - 1 ≤ Int.floor (x j) := by
        have h1 : Int.floor (u - ((1 : ℤ) : ℝ)) ≤ Int.floor (x j) :=
          Int.floor_mono (by push_cast; exact hxj_ge)
        rw [Int.floor_sub_intCast] at h1; exact h1
      have hhi_fl : Int.floor (x (j + 1)) ≤ Int.floor u := Int.floor_mono hxj1_le
      omega
    have hφ_exact : phiBlocks B (x (j + 1)) - phiBlocks B (x j) = x (j + 1) - x j :=
      phiBlocks_diff_eq_of_subset B (hx_mono.monotone (Nat.le_succ j)) hfl_sub
    have hdx_eq : x (j + 1) - x j = (1 + η j) / (M : ℝ) := by
      dsimp only [x, η]; simp only [xSeq]; ring
    have hc_diff_exact : c (j + 1) - c j = β ^ 2 / ((M : ℝ) * (1 + η (j + 1))) := by
      have hη_eq : η j - η (j + 1) = β ^ 2 * ((1 + η j) / (M : ℝ)) := by
        have hsub : η j - η (j + 1) = β ^ 2 * (phiBlocks B (x (j + 1)) - phiBlocks B (x j)) := by
          dsimp only [η, etaFn, β]; ring
        rw [hsub, hφ_exact, hdx_eq]
      dsimp only [c]
      have p1 : 1 + η j ≠ 0 := by linarith only [h1η_pos j]
      have p2 : 1 + η (j + 1) ≠ 0 := by linarith only [h1η_pos (j + 1)]
      have hcomb : 1 / (1 + η (j + 1)) - 1 / (1 + η j) = (η j - η (j + 1)) / ((1 + η j) * (1 + η (j + 1))) := by
        field_simp [p1, p2]; ring
      rw [hcomb, hη_eq]; field_simp [p1, p2, hMpos.ne']
    have hc_ge : (99 / 100 : ℝ) * (β ^ 2 / (M : ℝ)) ≤ c (j + 1) - c j := by
      rw [hc_diff_exact]
      have h1 : 1 + η (j + 1) ≤ 100 / 99 := by
        have := (abs_le.1 (hη_abs (j + 1))).2; linarith only [this, hβ_le]
      have hden_pos : 0 < (M : ℝ) * (1 + η (j + 1)) := mul_pos hMpos (by linarith only [h1η_pos (j + 1)])
      rw [le_div_iff₀ hden_pos]
      have h2 : (99 / 100 : ℝ) * (β ^ 2 / (M : ℝ)) * ((M : ℝ) * (1 + η (j + 1))) =
          ((99 / 100 : ℝ) * (1 + η (j + 1))) * β ^ 2 := by field_simp [hMpos.ne']
      rw [h2]; nlinarith only [h1, hβ2_nn]
    have hexp_lo : 1 - (101 / 100 : ℝ) * (((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ)) ≤
        Real.exp (x (j + 1) - u) := by
      have h1 := (xSeq_diff_bounds hL hB hMpos_nat x0 (show j + 1 ≤ rStar by omega)).2
      have hsub_eq : rStar - (j + 1) = rStar - 1 - j := by omega
      rw [hsub_eq] at h1
      have h2 : x (j + 1) - u ≥ -(x rStar - x (j + 1)) := by linarith only [hu_hi]
      have h3 : (1 + β / 4) / (M : ℝ) ≤ (101 / 100 : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hβ_le]) hMpos.le
      have h4 : x rStar - x (j + 1) ≤ (101 / 100 : ℝ) * (((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (rStar - 1 - j))
        have heq : ((rStar - 1 - j : ℕ) : ℝ) * ((101 / 100 : ℝ) / (M : ℝ)) =
            (101 / 100 : ℝ) * (((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ)) := by ring
        linarith only [h1, hmul, heq]
      linarith only [Real.add_one_le_exp (x (j + 1) - u), h2, h4]
    have hexp_nn : 0 ≤ 1 - (101 / 100 : ℝ) * (((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ)) := by
      have hk_le : ((rStar - 1 - j : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * (M : ℝ) := by
        have : rStar - 1 - j ≤ M' := by omega
        exact le_trans (by exact_mod_cast this) hM'_le
      have hdiv : ((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ) ≤ 4 / 5 := by
        rw [div_le_iff₀ hMpos]; linarith only [hk_le]
      linarith only [hdiv]
    exact mul_le_mul hc_ge hexp_lo hexp_nn (sub_nonneg.2 (hc_mono (Nat.le_succ j)))
  have hsum_win : (45 / 100 : ℝ) * β ^ 2 ≤
      ∑ j ∈ win, (c (j + 1) - c j) * Real.exp (x (j + 1) - u) := by
    have h1 := Finset.sum_le_sum hwin_term
    rw [← Finset.mul_sum] at h1
    have hsum_k : ∑ j ∈ win, (1 - (101 / 100 : ℝ) * (((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ))) =
        (M' : ℝ) - (101 / 100 : ℝ) * (((M' : ℝ) * ((M' : ℝ) + 1)) / (2 * (M : ℝ))) := by
      have hbij : ∑ j ∈ win, (((rStar - 1 - j : ℕ) : ℝ) / (M : ℝ)) =
          ∑ k ∈ Finset.range M', (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
        apply Finset.sum_bij (fun j _ => rStar - 2 - j)
        · intro j hj; rw [Finset.mem_range]; have := Finset.mem_Ico.1 hj; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have := Finset.mem_Ico.1 hj₁; have := Finset.mem_Ico.1 hj₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨rStar - 2 - k, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; have := Finset.mem_Ico.1 hj
          have : rStar - 1 - j = (rStar - 2 - j) + 1 := by omega
          rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_const, show win.card = M' by
        dsimp only [win]; rw [Nat.card_Ico]; omega, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hbij]
      congr 1; congr 1
      have hnat_sum : ∀ d : ℕ, (2 : ℝ) * ∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℝ) =
          (d : ℝ) * ((d : ℝ) + 1) := by
        intro d; induction d with
        | zero => simp
        | succ e ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      have hdiv_out : ∑ k ∈ Finset.range M', (((k + 1 : ℕ) : ℝ) / (M : ℝ)) =
          (∑ k ∈ Finset.range M', ((k + 1 : ℕ) : ℝ)) / (M : ℝ) := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
      rw [hdiv_out]
      have hns := hnat_sum M'
      field_simp [hMpos.ne']; linarith only [hns]
    rw [hsum_k] at h1
    have hcoeff_ge : (45 / 100 : ℝ) ≤ (99 / 100 : ℝ) * ((1 / (M : ℝ)) *
        ((M' : ℝ) - (101 / 100 : ℝ) * (((M' : ℝ) * ((M' : ℝ) + 1)) / (2 * (M : ℝ))))) := by
      have hr_lo : (799 / 1000 : ℝ) ≤ (M' : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]; linarith only [hM'_ge, hM_ge4e5]
      have hr_hi : (M' : ℝ) / (M : ℝ) ≤ 4 / 5 := by
        rw [div_le_iff₀ hMpos]; linarith only [hM'_le]
      have h1M_tiny : 1 / (M : ℝ) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ hMpos (by norm_num)]; linarith only [hM_ge4e5]
      have hr1_hi : ((M' : ℝ) + 1) / (M : ℝ) ≤ 801 / 1000 := by
        have : ((M' : ℝ) + 1) / (M : ℝ) = (M' : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by ring
        linarith only [this, hr_hi, h1M_tiny]
      have heq_r : (1 / (M : ℝ)) *
          ((M' : ℝ) - (101 / 100 : ℝ) * (((M' : ℝ) * ((M' : ℝ) + 1)) / (2 * (M : ℝ)))) =
          (M' : ℝ) / (M : ℝ) - (101 / 200 : ℝ) * (((M' : ℝ) / (M : ℝ)) * (((M' : ℝ) + 1) / (M : ℝ))) := by
        field_simp [hMpos.ne']; ring
      rw [heq_r]
      have hprod_hi : ((M' : ℝ) / (M : ℝ)) * (((M' : ℝ) + 1) / (M : ℝ)) ≤ (4 / 5 : ℝ) * (801 / 1000 : ℝ) :=
        mul_le_mul hr_hi hr1_hi (by positivity) (by norm_num)
      linarith only [hr_lo, hprod_hi]
    have hmul_β : (45 / 100 : ℝ) * β ^ 2 ≤
        (99 / 100 : ℝ) * (β ^ 2 / (M : ℝ)) *
          ((M' : ℝ) - (101 / 100 : ℝ) * (((M' : ℝ) * ((M' : ℝ) + 1)) / (2 * (M : ℝ)))) := by
      have heq_f : (99 / 100 : ℝ) * (β ^ 2 / (M : ℝ)) *
          ((M' : ℝ) - (101 / 100 : ℝ) * (((M' : ℝ) * ((M' : ℝ) + 1)) / (2 * (M : ℝ)))) =
          ((99 / 100 : ℝ) * ((1 / (M : ℝ)) *
            ((M' : ℝ) - (101 / 100 : ℝ) * (((M' : ℝ) * ((M' : ℝ) + 1)) / (2 * (M : ℝ)))))) * β ^ 2 := by ring
      rw [heq_f]; exact mul_le_mul_of_nonneg_right hcoeff_ge hβ2_nn
    exact le_trans hmul_β h1
  linarith only [hbase_le, hback_ge, hsum_win]

/-- Helper: given `u < xSeq B L M x0 (q * M)` and `xSeq B L M x0 (2 * M) < u`, there exists a
unique stopping micro-index `rStar` with `2 * M ≤ rStar` and `x_{rStar - 1} ≤ u < x_{rStar}`. -/
private lemma exists_micro_rStar {B : Finset ℤ} {L : ℝ} (hL : 20 ≤ L) (hB : (B.card : ℝ) ≤ L)
    {M : ℕ} (hM : 0 < M) (x0 : ℝ) {q : ℕ} {u : ℝ}
    (hlo : xSeq B L M x0 (2 * M) < u) (hhi : u < xSeq B L M x0 (q * M)) :
    ∃ rStar : ℕ, 2 * M ≤ rStar ∧
      xSeq B L M x0 (rStar - 1) ≤ u ∧ u < xSeq B L M x0 rStar := by
  let x := xSeq B L M x0
  have hx_mono : StrictMono x := xSeq_strictMono hL hB hM x0
  let S : Finset ℕ := (Finset.range (q * M + 1)).filter (fun r => u < x r)
  have hSne : S.Nonempty := ⟨q * M, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), hhi⟩⟩
  let rStar := S.min' hSne
  have hrMem : rStar ∈ S := Finset.min'_mem S hSne
  have hr_hi : u < x rStar := (Finset.mem_filter.1 hrMem).2
  have hr_lt_top : rStar < q * M + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hrMem).1
  have hr_gt : 2 * M < rStar := by
    by_contra hle
    push Not at hle
    have := hx_mono.monotone hle
    linarith only [hlo, hr_hi, this]
  have hr_lo : x (rStar - 1) ≤ u := by
    by_contra hgt
    push Not at hgt
    have hprev : rStar - 1 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hgt⟩
    have hmin := Finset.min'_le S (rStar - 1) hprev
    omega
  exact ⟨rStar, hr_gt.le, hr_lo, hr_hi⟩

/-- Strategy 2 (linear-`η` renewal) full existence and pointwise guarantee on any essential hull
`H`, given `K > 0`, `L ≥ 20` with `10 * n / K ≤ L` (so `|heavyBlocks H K| ≤ L`), and `M` with
`1000 * L^2 ≤ M`. Returns a valid `RandSchedule n` `μ₂` with `β = 1 / (2 * L)` such that for
every `T > 0`:
(1) `randAlgCost I μ₂ T ≤ (e + (1 / 4) * β^2) * optCost I T`, and
(2) if `K < localCount H (optCost I T)` then
    `randAlgCost I μ₂ T ≤ (e - (1 / 5) * β^2) * optCost I T`. -/
theorem strategy2_exists_and_bound {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) {K : ℕ} (hK : 0 < K) {L : ℝ} (hL : 20 ≤ L)
    (hLn : 10 * (n : ℝ) / (K : ℝ) ≤ L) {M : ℕ} (hM_ge : 1000 * L ^ 2 ≤ (M : ℝ)) :
    ∃ μ₂ : RandSchedule n, μ₂.Valid ∧
      (∀ T : ℝ, 0 < T →
        randAlgCost I μ₂ T ≤ (Real.exp 1 + (1 / 4 : ℝ) * (1 / (2 * L)) ^ 2) * optCost I T ∧
        (K < localCount H (optCost I T) →
          randAlgCost I μ₂ T ≤ (Real.exp 1 - (1 / 5 : ℝ) * (1 / (2 * L)) ^ 2) * optCost I T)) := by
  let B : Finset ℤ := heavyBlocks H K
  have hB : (B.card : ℝ) ≤ L := le_trans (heavyBlocks_card_bound H hK) hLn
  have hLpos : 0 < L := by linarith
  let β : ℝ := 1 / (2 * L)
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hM_ge4e5 : (400000 : ℝ) ≤ (M : ℝ) := by nlinarith only [hL, hM_ge]
  have hMpos_nat : 0 < M := by
    exact_mod_cast (show (0 : ℝ) < (M : ℝ) by linarith only [hM_ge4e5])
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos_nat
  let L1 : ℝ := H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩
  let Llast : ℝ := H.L (Fin.last H.len)
  have hL1_pos : 0 < L1 := by
    have h0 : H.L 0 = 0 := H.L_zero
    have hlt : H.L 0 < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ :=
      H.L_strictMono (show (0 : Fin (H.len + 1)) < ⟨1, Nat.succ_le_succ H.hlen_pos⟩ from Nat.zero_lt_one)
    dsimp only [L1]; linarith only [h0, hlt]
  have hL1_le_Llast : L1 ≤ Llast := H.L_strictMono.monotone (by change 1 ≤ H.len; exact H.hlen_pos)
  have hLlast_pos : 0 < Llast := lt_of_lt_of_le hL1_pos hL1_le_Llast
  let x0 : ℝ := Real.log L1 - 10
  let q : ℕ := Nat.ceil (2 * (Real.log Llast - x0)) + 4
  let x : ℕ → ℝ := xSeq B L M x0
  have hx_mono : StrictMono x := xSeq_strictMono hL hB hMpos_nat x0
  let Z : Fin M → Fin (q + 1) → ℝ := fun a k => Real.exp (x (k.val * M + a.val))
  have hZ0_pos : ∀ a : Fin M, 0 < Z a 0 := fun _ => Real.exp_pos _
  have hZ_mono : ∀ a : Fin M, StrictMono (Z a) := by
    intro a k₁ k₂ hk
    apply Real.exp_strictMono; apply hx_mono
    have : k₁.val * M < k₂.val * M := Nat.mul_lt_mul_of_pos_right hk hMpos_nat
    omega
  have hZ0_lt_L1 : ∀ a : Fin M, Z a 0 < L1 := by
    intro a
    have hdiff := (xSeq_diff_bounds hL hB hMpos_nat x0 (Nat.zero_le a.val)).2
    rw [Nat.sub_zero] at hdiff
    have ha_le : (a.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast a.isLt.le
    have hstep_le : (1 + β / 4) / (M : ℝ) ≤ 2 / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hβ_le]) hMpos.le
    have hmul : (a.val : ℝ) * ((1 + β / 4) / (M : ℝ)) ≤ 2 := by
      have h1 := mul_le_mul ha_le hstep_le (by positivity) (by positivity)
      have h2 : (M : ℝ) * (2 / (M : ℝ)) = 2 := by field_simp [hMpos.ne']
      linarith only [h1, h2]
    have hx_lt : x (0 * M + a.val) < Real.log L1 := by
      have hx0 : x 0 = x0 := rfl
      simp only [zero_mul, zero_add]
      dsimp only [x, x0] at hdiff hx0 ⊢
      linarith only [hdiff, hmul, hx0]
    calc Z a 0 = Real.exp (x (0 * M + a.val)) := rfl
      _ < Real.exp (Real.log L1) := Real.exp_strictMono hx_lt
      _ = L1 := Real.exp_log hL1_pos
  have hx_top_gt : Real.log Llast < x (q * M) := by
    have hdiff := (xSeq_diff_bounds hL hB hMpos_nat x0 (Nat.zero_le (q * M))).1
    rw [Nat.sub_zero] at hdiff
    have hstep_ge : (1 / 2 : ℝ) / (M : ℝ) ≤ (1 - β / 4) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hβ_le]) hMpos.le
    have hmul : (q : ℝ) / 2 ≤ ((q * M : ℕ) : ℝ) * ((1 - β / 4) / (M : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hstep_ge (Nat.cast_nonneg (q * M))
      have h2 : ((q * M : ℕ) : ℝ) * ((1 / 2 : ℝ) / (M : ℝ)) = (q : ℝ) / 2 := by
        push_cast; field_simp [hMpos.ne']
      linarith only [h1, h2]
    have hq_ge : 2 * (Real.log Llast - x0) + 4 ≤ (q : ℝ) := by
      have h1 := Nat.le_ceil (2 * (Real.log Llast - x0))
      have h2 : (q : ℝ) = ((Nat.ceil (2 * (Real.log Llast - x0)) : ℕ) : ℝ) + 4 := by
        dsimp only [q]; push_cast; ring
      linarith only [h1, h2]
    have hx0 : x 0 = x0 := rfl
    dsimp only [x] at hdiff hx0 ⊢
    linarith only [hdiff, hmul, hq_ge, hx0]
  have hZ_top : ∀ a : Fin M, Llast ≤ Z a (Fin.last q) := by
    intro a
    have hle : x (q * M) ≤ x (q * M + a.val) := hx_mono.monotone (Nat.le_add_right _ _)
    calc Llast = Real.exp (Real.log Llast) := (Real.exp_log hLlast_pos).symm
      _ ≤ Real.exp (x (q * M + a.val)) := Real.exp_le_exp.2 (le_trans hx_top_gt.le hle)
      _ = Z a (Fin.last q) := rfl
  choose p hp hp_lt hp_top using fun a : Fin M => exists_target_cutoff H (hZ_top a)
  have hp_pos : ∀ a : Fin M, 0 < p a := by
    intro a; by_contra h0; push Not at h0
    have hpa0 : p a = 0 := Nat.eq_zero_of_le_zero h0
    have h1 := hp_top a; simp only [hpa0] at h1
    have h2 : Z a ⟨0, by omega⟩ = Z a 0 := rfl
    linarith only [h1, h2, hZ0_lt_L1 a, hL1_le_Llast]
  let μ₂ : RandSchedule n := uniformTargetRand hI H M q Z p hp
  refine ⟨μ₂, uniformTargetRand_valid hI H hMpos_nat hZ_mono p hp, ?_⟩
  have hR_lo : (1 : ℝ) ≤ Real.exp 1 - (1 / 5 : ℝ) * β ^ 2 := by
    have hβ2_le : β ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := by nlinarith only [hβ_pos, hβ_le]
    linarith only [exp_one_bounds.1, hβ2_le]
  have hR_le : Real.exp 1 - (1 / 5 : ℝ) * β ^ 2 ≤ Real.exp 1 + (1 / 4 : ℝ) * β ^ 2 := by
    nlinarith only [sq_nonneg β]
  have hx2M_lt : x (2 * M) < Real.log L1 - 2 := by
    have hdiff := (xSeq_diff_bounds hL hB hMpos_nat x0 (Nat.zero_le (2 * M))).2
    rw [Nat.sub_zero] at hdiff
    have hstep_le : (1 + β / 4) / (M : ℝ) ≤ 2 / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hβ_le]) hMpos.le
    have hmul : ((2 * M : ℕ) : ℝ) * ((1 + β / 4) / (M : ℝ)) ≤ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hstep_le (Nat.cast_nonneg (2 * M))
      have h2 : ((2 * M : ℕ) : ℝ) * (2 / (M : ℝ)) = 4 := by
        push_cast; field_simp [hMpos.ne']; ring
      linarith only [h1, h2]
    have hx0 : x 0 = x0 := rfl
    dsimp only [x, x0] at hdiff hx0 ⊢
    linarith only [hdiff, hmul, hx0]
  intro T hT
  set y := optCost I T with hy_def
  have hy_pos : 0 < y := optCost_pos hI hT
  -- Case 1: small `y < L1 / e^2` -> exact `randAlgCost = y`.
  by_cases hsmall : y < L1 / Real.exp 2
  · have hy_lt_L1 : y < L1 := by
      have he2_gt1 : (1 : ℝ) < Real.exp 2 := by
        have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith
      have : L1 / Real.exp 2 < L1 := by
        rw [div_lt_iff₀ (Real.exp_pos 2)]; nlinarith only [hL1_pos, he2_gt1]
      linarith only [hsmall, this]
    have hall_eq : ∀ a : Fin M, algCost I (μ₂.scheds a) T = y := by
      intro a
      apply H.algCost_targetSchedule_eq_opt_of_lt_L1 hI (hZ0_pos a) (hZ_mono a) (p a) (hp a)
        (hp_lt a) T hT.le hy_lt_L1
      intro j hj hZj_le
      have hZj_lt : Z a ⟨j, by have := hp a; omega⟩ < L1 / Real.exp 2 := lt_of_le_of_lt hZj_le hsmall
      have hlog_j : x (j * M + a.val) < Real.log L1 - 2 := by
        have h1 := Real.log_lt_log (Real.exp_pos _) hZj_lt
        rw [Real.log_exp, Real.log_div hL1_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
        exact h1
      have hdiff := (xSeq_diff_bounds hL hB hMpos_nat x0
        (show j * M + a.val ≤ (j + 1) * M + a.val by nlinarith)).2
      have hsub : (j + 1) * M + a.val - (j * M + a.val) = M := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hsub] at hdiff
      have hstep_lt : (M : ℝ) * ((1 + β / 4) / (M : ℝ)) < 2 := by
        have heq : (M : ℝ) * ((1 + β / 4) / (M : ℝ)) = 1 + β / 4 := by field_simp [hMpos.ne']
        linarith only [heq, hβ_le]
      have hx_next : x ((j + 1) * M + a.val) < Real.log L1 := by
        dsimp only [x] at hlog_j hdiff ⊢; linarith only [hlog_j, hdiff, hstep_lt]
      calc Z a ⟨j + 1, by have := hp a; omega⟩ = Real.exp (x ((j + 1) * M + a.val)) := rfl
        _ < Real.exp (Real.log L1) := Real.exp_strictMono hx_next
        _ = L1 := Real.exp_log hL1_pos
    have hrand_eq : randAlgCost I μ₂ T = y := by
      unfold randAlgCost
      change ∑ a : Fin M, ((1 : ℝ) / (M : ℝ)) * algCost I (μ₂.scheds a) T = y
      simp_rw [hall_eq, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hMpos.ne']
    rw [hrand_eq]
    have h1 : y ≤ (Real.exp 1 - (1 / 5 : ℝ) * β ^ 2) * y := by nlinarith only [hR_lo, hy_pos]
    have h2 : y ≤ (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2) * y := by nlinarith only [hR_lo, hR_le, hy_pos]
    exact ⟨h2, fun _ => h1⟩
  · push Not at hsmall
    -- Case 2: main regime `L1 / e^2 ≤ y ≤ Llast`.
    by_cases hmid : y ≤ Llast
    · let u := Real.log y
      have hu_ge : Real.log L1 - 2 ≤ u := by
        have h1 := Real.log_le_log (div_pos hL1_pos (Real.exp_pos 2)) hsmall
        rw [Real.log_div hL1_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1; exact h1
      have hu_le : u ≤ Real.log Llast := Real.log_le_log hy_pos hmid
      obtain ⟨rStar, hr_ge, hr_lo, hr_hi⟩ :=
        exists_micro_rStar hL hB hMpos_nat x0 (lt_of_lt_of_le hx2M_lt hu_ge)
          (lt_of_le_of_lt hu_le hx_top_gt)
      choose m hm_le hm_up hm_lo using fun a : Fin M =>
        exists_stopping_phase (hZ_mono a) (p a) (hp a) y
      have hphase_le : ∀ a : Fin M, algCost I (μ₂.scheds a) T ≤
          ∑ j ∈ Finset.range (m a + 1), Real.exp (x (j * M + a.val)) := by
        intro a
        have hcost := H.algCost_targetSchedule_le hI (hZ0_pos a) (hZ_mono a) (hZ0_lt_L1 a)
          (p a) (hp a) (hp_lt a) (hp_top a) T hT.le (m a) (hm_le a) (hm_up a) (hm_lo a)
        rw [Nat.Ico_zero_eq_range] at hcost
        have hsum_eq : (∑ j ∈ Finset.range (m a),
            if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) =
            ∑ j ∈ Finset.range (m a), Real.exp (x (j * M + a.val)) := by
          apply Finset.sum_congr rfl; intro j hj
          have hjq : j ≤ q := by have := Finset.mem_range.1 hj; have := hm_le a; have := hp a; omega
          simp only [hjq, ↓reduceDIte]; rfl
        rw [hsum_eq] at hcost
        have hy_le_Zm : y ≤ Z a ⟨m a, by have := hm_le a; have := hp a; omega⟩ := by
          by_cases hmp : m a < p a
          · exact (hm_up a hmp).le
          · have hmeq : m a = p a := by have := hm_le a; omega
            have h1 := hp_top a
            have h2 : Z a ⟨m a, by have := hm_le a; have := hp a; omega⟩ =
                Z a ⟨p a, by have := hp a; omega⟩ := by congr 1; exact Fin.ext hmeq
            linarith only [hmid, h1, h2]
        have htail_le : (if m a = 0 then y else max y (H.floorLevel (Z a ⟨m a, by have := hm_le a; have := hp a; omega⟩))) ≤
            Real.exp (x (m a * M + a.val)) := by
          split_ifs with hm0
          · exact hy_le_Zm
          · exact max_le hy_le_Zm (H.L_floorIdx_le (Real.exp_pos _).le)
        rw [Finset.sum_range_succ]
        rw [← hy_def] at hcost
        exact le_trans hcost (add_le_add le_rfl htail_le)
      have hm_lt_N : ∀ a : Fin M, m a * M + a.val < rStar + M := by
        intro a
        by_cases hm0 : m a = 0
        · rw [hm0, zero_mul, zero_add]; have := a.isLt; omega
        · have hle_y : Z a ⟨m a - 1, by have := hm_le a; have := hp a; omega⟩ ≤ y :=
            hm_lo a (Nat.pos_of_ne_zero hm0)
          have hlog_le : x ((m a - 1) * M + a.val) ≤ u := by
            have h1 := Real.log_le_log (Real.exp_pos _) hle_y
            rw [Real.log_exp] at h1; exact h1
          have hlt_r : (m a - 1) * M + a.val < rStar := by
            by_contra hge; push Not at hge
            have := hx_mono.monotone hge; linarith only [hlog_le, hr_hi, this]
          have hmul_eq : m a * M = (m a - 1) * M + M := by
            have : m a = (m a - 1) + 1 := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mul, one_mul]
          omega
      have hrand_le : randAlgCost I μ₂ T ≤
          ((1 / ((M : ℝ) * Real.exp u)) * ∑ j ∈ Finset.range (rStar + M), Real.exp (x j)) * y := by
        have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hphase_le a)
        have hmicro := sum_phases_le_micro_sum hMpos_nat (fun r => Real.exp (x r))
          (fun _ => (Real.exp_pos _).le) m hm_lt_N
        have htot : ∑ a : Fin M, algCost I (μ₂.scheds a) T ≤
            ∑ j ∈ Finset.range (rStar + M), Real.exp (x j) := le_trans hsum hmicro
        unfold randAlgCost
        change ∑ a : Fin M, ((1 : ℝ) / (M : ℝ)) * algCost I (μ₂.scheds a) T ≤ _
        rw [← Finset.mul_sum]
        have heu : Real.exp u = y := Real.exp_log hy_pos
        rw [heu]
        set S := ∑ j ∈ Finset.range (rStar + M), Real.exp (x j)
        have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
        have hrhs : (1 / ((M : ℝ) * y)) * S * y = (1 / (M : ℝ)) * S := by
          field_simp [hMpos.ne', hy_pos.ne']
        rw [hrhs]; exact hmul
      have habel := strategy2_abel_bound hL hB hM_ge x0 hr_ge hr_lo hr_hi
      refine ⟨le_trans hrand_le (mul_le_mul_of_nonneg_right habel.1 hy_pos.le), ?_⟩
      intro hheavy
      have hcov := heavyBlocks_cover_of_heavy H hy_pos hheavy
      exact le_trans hrand_le (mul_le_mul_of_nonneg_right (habel.2 hcov) hy_pos.le)
    · -- Case 3: tail `Llast < y` -> `localCount H y = 0` and apply `tail_ratio_of_last_level` at `Llast`.
      push Not at hmid
      have hloc0 : localCount H y = 0 := by
        unfold localCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; push Not; intro hlt
        have hle := H.L_strictMono.monotone (show j.succ ≤ Fin.last H.len from Fin.is_le _)
        linarith only [hlt, hle, hmid]
      let u := Real.log Llast
      have hu_ge : Real.log L1 - 2 ≤ u := by
        have := Real.log_le_log hL1_pos hL1_le_Llast; linarith only [this]
      obtain ⟨rStar, hr_ge, hr_lo, hr_hi⟩ :=
        exists_micro_rStar hL hB hMpos_nat x0 (lt_of_lt_of_le hx2M_lt hu_ge) hx_top_gt
      set A_sum : ℝ := ∑ a : Fin M, ∑ j ∈ Finset.range (p a), Real.exp (x (j * M + a.val))
      let A : ℝ := (1 / (M : ℝ)) * A_sum
      have hrand_tail : randAlgCost I μ₂ T ≤ A + y := by
        have hpt : ∀ a : Fin M, algCost I (μ₂.scheds a) T ≤
            (∑ j ∈ Finset.range (p a), Real.exp (x (j * M + a.val))) + y := by
          intro a
          have hcost := H.algCost_targetSchedule_le hI (hZ0_pos a) (hZ_mono a) (hZ0_lt_L1 a)
            (p a) (hp a) (hp_lt a) (hp_top a) T hT.le (p a) le_rfl
            (fun h => False.elim (lt_irrefl _ h))
            (fun h0 => le_trans (hp_lt a (p a - 1) (by omega)).le hmid.le)
          rw [← hy_def, Nat.Ico_zero_eq_range] at hcost
          have hsum_eq : (∑ j ∈ Finset.range (p a),
              if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) =
              ∑ j ∈ Finset.range (p a), Real.exp (x (j * M + a.val)) := by
            apply Finset.sum_congr rfl; intro j hj
            have hjq : j ≤ q := by have := Finset.mem_range.1 hj; have := hp a; omega
            simp only [hjq, ↓reduceDIte]; rfl
          rw [hsum_eq] at hcost
          have hpne : p a ≠ 0 := (hp_pos a).ne'
          simp only [hpne, ↓reduceIte] at hcost
          have hfl_le : H.floorLevel (Z a ⟨p a, by have := hp a; omega⟩) ≤ Llast :=
            H.L_strictMono.monotone (Fin.is_le _)
          have hmax : max y (H.floorLevel (Z a ⟨p a, by have := hp a; omega⟩)) = y :=
            max_eq_left (le_trans hfl_le hmid.le)
          rw [hmax] at hcost; exact hcost
        unfold randAlgCost
        change ∑ a : Fin M, ((1 : ℝ) / (M : ℝ)) * algCost I (μ₂.scheds a) T ≤ A + y
        rw [← Finset.mul_sum]
        have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpt a)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
        have hrhs : (1 / (M : ℝ)) * (A_sum + (M : ℝ) * y) = A + y := by
          dsimp only [A]; field_simp [hMpos.ne']
        rw [← hrhs]; exact hmul
      have hp_lt_N : ∀ a : Fin M, p a * M + a.val < rStar + M := by
        intro a
        have hlt_L : Z a ⟨p a - 1, by have := hp a; omega⟩ < Llast := hp_lt a (p a - 1) (by have := hp_pos a; omega)
        have hlog_lt : x ((p a - 1) * M + a.val) < u := by
          have h1 := Real.log_lt_log (Real.exp_pos _) hlt_L
          rw [Real.log_exp] at h1; exact h1
        have hlt_r : (p a - 1) * M + a.val < rStar := by
          by_contra hge; push Not at hge
          have := hx_mono.monotone hge; linarith only [hlog_lt, hr_hi, this]
        have hmul_eq : p a * M = (p a - 1) * M + M := by
          have := hp_pos a; have : p a = (p a - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mul, one_mul]
        omega
      have hAtL : A + Llast ≤ (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2) * Llast := by
        have hpt_L : ∀ a : Fin M, (∑ j ∈ Finset.range (p a), Real.exp (x (j * M + a.val))) + Llast ≤
            ∑ j ∈ Finset.range (p a + 1), Real.exp (x (j * M + a.val)) := by
          intro a; rw [Finset.sum_range_succ]; exact add_le_add le_rfl (hp_top a)
        have hsum_L : A_sum + (M : ℝ) * Llast ≤
            ∑ a : Fin M, ∑ j ∈ Finset.range (p a + 1), Real.exp (x (j * M + a.val)) := by
          have h1 := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpt_L a)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at h1
          exact h1
        have hmicro := sum_phases_le_micro_sum hMpos_nat (fun r => Real.exp (x r))
          (fun _ => (Real.exp_pos _).le) p hp_lt_N
        have hAL : A + Llast ≤
            ((1 / ((M : ℝ) * Real.exp u)) * ∑ j ∈ Finset.range (rStar + M), Real.exp (x j)) * Llast := by
          have h1 := le_trans hsum_L hmicro
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
          have heu : Real.exp u = Llast := Real.exp_log hLlast_pos
          rw [heu]
          set S := ∑ j ∈ Finset.range (rStar + M), Real.exp (x j)
          have hlhs : (1 / (M : ℝ)) * (A_sum + (M : ℝ) * Llast) = A + Llast := by
            dsimp only [A]; field_simp [hMpos.ne']
          have hrhs : (1 / ((M : ℝ) * Llast)) * S * Llast = (1 / (M : ℝ)) * S := by
            field_simp [hMpos.ne', hLlast_pos.ne']
          rw [hlhs] at h2; rw [hrhs]; exact h2
        have habel := (strategy2_abel_bound hL hB hM_ge x0 hr_ge hr_lo hr_hi).1
        exact le_trans hAL (mul_le_mul_of_nonneg_right habel hLlast_pos.le)
      have htail_bd := tail_ratio_of_last_level hLlast_pos hmid.le (le_trans hR_lo hR_le) hAtL
      exact ⟨le_trans hrand_tail htail_bd, fun hheavy => by omega⟩

end MultislopeSki

end
