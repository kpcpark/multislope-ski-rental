module

public import MultislopeSki.RandUpper
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 4: Randomized Lower Bound (`MultislopeSki/RandLower.lean`)

Proves the Yao-minimax lower bounds of Main Theorem 1 with explicit constant `c₂ = 60`:
- For every `n ≥ 1`, there exists a valid `OBUniverse n` and probability distribution `p : Fin n → ℝ`
  such that every valid deterministic online-bidding strategy `bids` incurs expected competitive ratio
  `≥ e - 60 * n^{-2/3}`.
- Via the 3-line scale-separated embedding `scaleSep_pointwise_embedding`, there exists a valid
  `MSSRInstance n`, distribution `p`, and positive deadlines `T` such that every valid deterministic
  MSSR schedule `s` incurs expected competitive ratio `≥ e - 60 * n^{-2/3}` (zero `ε` slack).
- Consequently, `e - 60 * n^{-2/3} ≤ obRand n` for all `n ≥ 1`.

Proof architecture (zero `MeasureTheory`, zero `tsum`, zero canonical-subsequence sorting):
1. Quartic dual profile `h(t) = t² (L - t)²` and polynomial antiderivative
   `H(t) = L² t³ / 3 - L t⁴ / 2 + t⁵ / 5`.
2. Elementary step inequality (`C_step = 12`): for `L ≥ 50`, `4 ≤ a < a + Δ ≤ L`,
   `exp(Δ - 1) h(a) + (1/2)(h(a + Δ) - h(a)) - (H(a + Δ) - H(a)) ≥ -12 L² Δ`.
3. Direct structural induction on `bids : List ℝ` using the telescoping identity
   `∑_{k = lo}^{n - 1} w_k / d_k = h(t_lo) / d_lo`.
4. Unimodal Riemann upper bound on `W = ∑_{k < n} w_k` via MVT on `H`, yielding
   `Num / W ≥ e - 41 * n^{-2/3}` for `n ≥ 201` (with `19 * n^{-2/3}` headroom for `scaleSepInst`).
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Exponential Lower Bounds & Quartic Dual Profile `h(t)`, `H(t)` -/

/-- Universal quadratic lower bound `Δ + (1/3)(Δ - 1)² ≤ exp(Δ - 1)` for all `Δ ≥ 0`. -/
lemma exp_sub_one_ge_quad {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Δ + (1 / 3 : ℝ) * (Δ - 1) ^ 2 ≤ Real.exp (Δ - 1) := by
  set u := Δ - 1 with hu_def
  have hu_ge : -1 ≤ u := by linarith only [hΔ, hu_def]
  have hgoal : 1 + u + (1 / 3 : ℝ) * u ^ 2 ≤ Real.exp u := by
    by_cases hu0 : 0 ≤ u
    · have hsum := Real.sum_le_exp_of_nonneg hu0 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, div_one, pow_one, zero_add] at hsum
      norm_num at hsum
      nlinarith only [hsum, sq_nonneg u]
    · push Not at hu0
      have habs : |u| ≤ 1 := abs_le.2 ⟨hu_ge, hu0.le.trans zero_le_one⟩
      have hb := Real.exp_bound habs (n := 5) (by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_ofNat, pow_zero, div_one, pow_one, zero_add] at hb
      have hlo := (abs_le.1 hb).1
      have habs_eq : |u| = -u := abs_of_neg hu0
      rw [habs_eq] at hlo
      have hu4_nn : 0 ≤ u ^ 4 := by positivity
      have hu5_le : (-u) ^ 5 ≤ u ^ 4 := by
        have hneg_le1 : -u ≤ 1 := by linarith only [hu_ge]
        have hpow : (-u) ^ 5 = (-u) * u ^ 4 := by ring
        nlinarith only [hpow, hneg_le1, hu4_nn]
      have h23 : 0 ≤ u ^ 2 * (1 + u) := mul_nonneg (sq_nonneg u) (by linarith only [hu_ge])
      nlinarith only [hlo, hu5_le, hu4_nn, h23]
  linarith only [hgoal, hu_def]

/-- Quartic dual weight profile `h_L(t) = t² (L - t)²`. -/
def quarticH (L t : ℝ) : ℝ := t ^ 2 * (L - t) ^ 2

/-- Polynomial antiderivative `H_L(t) = L² t³ / 3 - L t⁴ / 2 + t⁵ / 5`. -/
noncomputable def quarticAntideriv (L t : ℝ) : ℝ :=
  L ^ 2 * t ^ 3 / 3 - L * t ^ 4 / 2 + t ^ 5 / 5

lemma quarticH_nonneg (L t : ℝ) : 0 ≤ quarticH L t := by
  unfold quarticH; positivity

lemma quarticH_self (L : ℝ) : quarticH L L = 0 := by
  unfold quarticH; ring

lemma quarticAntideriv_self (L : ℝ) : quarticAntideriv L L = L ^ 5 / 30 := by
  unfold quarticAntideriv; ring

lemma quarticH_le_max_on {L t : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L) :
    quarticH L t ≤ L ^ 4 / 16 := by
  unfold quarticH
  have hprod_nn : 0 ≤ t * (L - t) := mul_nonneg ht0 (by linarith only [htL])
  have hprod_le : t * (L - t) ≤ L ^ 2 / 4 := by nlinarith only [sq_nonneg (L - 2 * t)]
  have hsq : (t * (L - t)) ^ 2 ≤ (L ^ 2 / 4) ^ 2 := by nlinarith only [hprod_nn, hprod_le]
  linarith only [hsq, show t ^ 2 * (L - t) ^ 2 = (t * (L - t)) ^ 2 by ring,
    show (L ^ 2 / 4) ^ 2 = L ^ 4 / 16 by ring]

lemma quarticAntideriv_hasDerivAt (L t : ℝ) :
    HasDerivAt (quarticAntideriv L) (quarticH L t) t := by
  have h1 : HasDerivAt (fun x : ℝ => L ^ 2 * x ^ 3 / 3) (L ^ 2 * t ^ 2) t := by
    have hd := ((hasDerivAt_pow 3 t).const_mul (L ^ 2)).div_const 3
    convert hd using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => L * x ^ 4 / 2) (2 * L * t ^ 3) t := by
    have hd := ((hasDerivAt_pow 4 t).const_mul L).div_const 2
    convert hd using 1; ring
  have h3 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (t ^ 4) t := by
    have hd := (hasDerivAt_pow 5 t).div_const 5
    convert hd using 1; ring
  have hall : HasDerivAt (fun x : ℝ => L ^ 2 * x ^ 3 / 3 - L * x ^ 4 / 2 + x ^ 5 / 5)
      (L ^ 2 * t ^ 2 - 2 * L * t ^ 3 + t ^ 4) t := (h1.sub h2).add h3
  have hderiv : L ^ 2 * t ^ 2 - 2 * L * t ^ 3 + t ^ 4 = quarticH L t := by
    unfold quarticH; ring
  rw [← hderiv]
  exact hall

lemma quarticH_mono_left {L a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L / 2) :
    quarticH L a ≤ quarticH L b := by
  unfold quarticH
  have h1 : 0 ≤ a * (L - a) := mul_nonneg ha0 (by linarith only [ha0, hab, hb])
  have h2 : a * (L - a) ≤ b * (L - b) := by
    have hdiff : b * (L - b) - a * (L - a) = (b - a) * (L - a - b) := by ring
    have hnn : 0 ≤ (b - a) * (L - a - b) := mul_nonneg (by linarith only [hab]) (by linarith only [hab, hb])
    linarith only [hdiff, hnn]
  have hsq : (a * (L - a)) ^ 2 ≤ (b * (L - b)) ^ 2 := by nlinarith only [h1, h2]
  linarith only [hsq, show a ^ 2 * (L - a) ^ 2 = (a * (L - a)) ^ 2 by ring,
    show b ^ 2 * (L - b) ^ 2 = (b * (L - b)) ^ 2 by ring]

lemma quarticH_anti_right {L a b : ℝ} (ha : L / 2 ≤ a) (hab : a ≤ b) (hbL : b ≤ L) :
    quarticH L b ≤ quarticH L a := by
  unfold quarticH
  have h1 : 0 ≤ b * (L - b) := mul_nonneg (by linarith only [ha, hab, hbL]) (by linarith only [hbL])
  have h2 : b * (L - b) ≤ a * (L - a) := by
    have hdiff : a * (L - a) - b * (L - b) = (b - a) * (a + b - L) := by ring
    have hnn : 0 ≤ (b - a) * (a + b - L) := mul_nonneg (by linarith only [hab]) (by linarith only [ha, hab])
    linarith only [hdiff, hnn]
  have hsq : (b * (L - b)) ^ 2 ≤ (a * (L - a)) ^ 2 := by nlinarith only [h1, h2]
  linarith only [hsq, show a ^ 2 * (L - a) ^ 2 = (a * (L - a)) ^ 2 by ring,
    show b ^ 2 * (L - b) ^ 2 = (b * (L - b)) ^ 2 by ring]

lemma quarticAntideriv_mono {L a b : ℝ} (hab : a ≤ b) :
    quarticAntideriv L a ≤ quarticAntideriv L b := by
  by_cases heq : a = b
  · rw [heq]
  · have hlt : a < b := lt_of_le_of_ne hab heq
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (quarticAntideriv L) (quarticH L) hlt
      (fun x _ => (quarticAntideriv_hasDerivAt L x).continuousAt.continuousWithinAt)
      (fun x _ => quarticAntideriv_hasDerivAt L x)
    have hpos : 0 < b - a := sub_pos.2 hlt
    have hnn : 0 ≤ (quarticAntideriv L b - quarticAntideriv L a) / (b - a) := by
      rw [← hc]; exact quarticH_nonneg L c
    rw [div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith only [h1]
    · linarith only [h2, hpos]

lemma quarticAntideriv_sub_ge_left {L a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L / 2) :
    (b - a) * quarticH L a ≤ quarticAntideriv L b - quarticAntideriv L a := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope (quarticAntideriv L) (quarticH L) hlt
      (fun x _ => (quarticAntideriv_hasDerivAt L x).continuousAt.continuousWithinAt)
      (fun x _ => quarticAntideriv_hasDerivAt L x)
    have hha : quarticH L a ≤ quarticH L c := quarticH_mono_left ha0 hac.le (le_trans hcb.le hb)
    have hpos : 0 < b - a := sub_pos.2 hlt
    rw [hc, le_div_iff₀ hpos] at hha
    linarith only [hha]

lemma quarticAntideriv_sub_ge_right {L a b : ℝ} (ha : L / 2 ≤ a) (hab : a ≤ b) (hbL : b ≤ L) :
    (b - a) * quarticH L b ≤ quarticAntideriv L b - quarticAntideriv L a := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope (quarticAntideriv L) (quarticH L) hlt
      (fun x _ => (quarticAntideriv_hasDerivAt L x).continuousAt.continuousWithinAt)
      (fun x _ => quarticAntideriv_hasDerivAt L x)
    have hhb : quarticH L b ≤ quarticH L c := quarticH_anti_right (le_trans ha hac.le) hcb.le hbL
    have hpos : 0 < b - a := sub_pos.2 hlt
    rw [hc, le_div_iff₀ hpos] at hhb
    linarith only [hhb]

/-- **Core Quartic Step Inequality (`C_step = 12`):**
For `L ≥ 50`, `4 ≤ a`, `0 < Δ`, and `a + Δ ≤ L`,
`(H(a + Δ) - H(a)) - (1/2) (h(a + Δ) - h(a)) - 12 L² Δ ≤ exp(Δ - 1) h(a)`. -/
lemma quartic_step_ineq {L a Δ : ℝ} (hL : 50 ≤ L) (ha : 4 ≤ a) (hΔ0 : 0 < Δ) (haΔ : a + Δ ≤ L) :
    (quarticAntideriv L (a + Δ) - quarticAntideriv L a) -
      (1 / 2 : ℝ) * (quarticH L (a + Δ) - quarticH L a) - 12 * L ^ 2 * Δ ≤
    Real.exp (Δ - 1) * quarticH L a := by
  set b : ℝ := L - a with hb_def
  have hb_ge : Δ ≤ b := by linarith only [haΔ, hb_def]
  have hb_pos : 0 < b := lt_of_lt_of_le hΔ0 hb_ge
  have ha_pos : 0 < a := by linarith only [ha]
  have hL_eq : L = a + b := by linarith only [hb_def]
  by_cases hbig : 4 ≤ Δ
  · -- Large jump `Δ ≥ 4`: pure polynomial bound `H(a + Δ) - H(a) ≤ (exp(Δ - 1) - 1/2) h(a)`.
    have hpoly_sub :
        (a ^ 2 * Δ + a * Δ ^ 2 + Δ ^ 3 / 3) * b ^ 2 -
          (quarticAntideriv L (a + Δ) - quarticAntideriv L a) =
        a ^ 2 * Δ ^ 2 * (b - Δ / 3) + a * Δ ^ 3 * (4 * b / 3 - Δ / 2) +
          Δ ^ 4 * (b / 2 - Δ / 5) := by
      unfold quarticAntideriv; rw [hL_eq]; ring
    have hdiff_nn : 0 ≤ a ^ 2 * Δ ^ 2 * (b - Δ / 3) + a * Δ ^ 3 * (4 * b / 3 - Δ / 2) +
        Δ ^ 4 * (b / 2 - Δ / 5) := by
      have t1 : 0 ≤ a ^ 2 * Δ ^ 2 * (b - Δ / 3) := mul_nonneg (by positivity) (by linarith only [hb_ge, hΔ0])
      have t2 : 0 ≤ a * Δ ^ 3 * (4 * b / 3 - Δ / 2) := mul_nonneg (by positivity) (by linarith only [hb_ge, hΔ0])
      have t3 : 0 ≤ Δ ^ 4 * (b / 2 - Δ / 5) := mul_nonneg (by positivity) (by linarith only [hb_ge, hΔ0])
      linarith only [t1, t2, t3]
    have hH_le : quarticAntideriv L (a + Δ) - quarticAntideriv L a ≤
        (Δ + Δ ^ 2 / 4 + Δ ^ 3 / 48) * quarticH L a := by
      have h1 : quarticAntideriv L (a + Δ) - quarticAntideriv L a ≤
          (a ^ 2 * Δ + a * Δ ^ 2 + Δ ^ 3 / 3) * b ^ 2 := by linarith only [hpoly_sub, hdiff_nn]
      have h2 : a ^ 2 * Δ + a * Δ ^ 2 + Δ ^ 3 / 3 ≤ a ^ 2 * (Δ + Δ ^ 2 / 4 + Δ ^ 3 / 48) := by
        have hsq : 16 ≤ a ^ 2 := by nlinarith only [ha]
        have hd2 : a * Δ ^ 2 ≤ a ^ 2 * (Δ ^ 2 / 4) := by
          have : 0 ≤ Δ ^ 2 := sq_nonneg Δ
          have : a ≤ a ^ 2 / 4 := by nlinarith only [ha]
          nlinarith only [this, sq_nonneg Δ]
        have hd3 : Δ ^ 3 / 3 ≤ a ^ 2 * (Δ ^ 3 / 48) := by
          have : 0 ≤ Δ ^ 3 := by positivity
          nlinarith only [hsq, this]
        linarith only [hd2, hd3]
      have h3 : (a ^ 2 * Δ + a * Δ ^ 2 + Δ ^ 3 / 3) * b ^ 2 ≤
          (Δ + Δ ^ 2 / 4 + Δ ^ 3 / 48) * quarticH L a := by
        have heq : (Δ + Δ ^ 2 / 4 + Δ ^ 3 / 48) * quarticH L a =
            (a ^ 2 * (Δ + Δ ^ 2 / 4 + Δ ^ 3 / 48)) * b ^ 2 := by
          unfold quarticH; rw [hb_def]; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg b)
      exact le_trans h1 h3
    have hexp_ge : Δ + Δ ^ 2 / 4 + Δ ^ 3 / 48 ≤ Real.exp (Δ - 1) - 1 / 2 := by
      set u := Δ - 1 with hu_def
      have hu3 : 3 ≤ u := by linarith only [hbig, hu_def]
      have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hu3] : 0 ≤ u) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, div_one, pow_one, zero_add] at hsum
      norm_num at hsum
      set v := u - 3 with hv_def
      have hv0 : 0 ≤ v := by linarith only [hu3, hv_def]
      have hpoly : (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 - 1 / 2) -
          (Δ + Δ ^ 2 / 4 + Δ ^ 3 / 48) =
          314 / 48 + (9 : ℝ) * v + (15 / 4 : ℝ) * v ^ 2 + (31 / 48 : ℝ) * v ^ 3 + v ^ 4 / 24 := by
        have hΔeq : Δ = v + 4 := by linarith only [hu_def, hv_def]
        have hueq : u = v + 3 := by linarith only [hv_def]
        rw [hΔeq, hueq]; ring
      have hv_nn : 0 ≤ 314 / 48 + (9 : ℝ) * v + (15 / 4 : ℝ) * v ^ 2 +
          (31 / 48 : ℝ) * v ^ 3 + v ^ 4 / 24 := by positivity
      linarith only [hsum, hpoly, hv_nn]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (quarticH_nonneg L a)
    have hhaΔ_nn : 0 ≤ quarticH L (a + Δ) := quarticH_nonneg L (a + Δ)
    have h12_nn : 0 ≤ 12 * L ^ 2 * Δ := by positivity
    linarith only [hH_le, hmul, hhaΔ_nn, h12_nn]
  · -- Small/medium jump `0 < Δ < 4`: Taylor decomposition + complete the square.
    push Not at hbig
    have hexp := mul_le_mul_of_nonneg_right (exp_sub_one_ge_quad hΔ0.le) (quarticH_nonneg L a)
    let h2 := 2 * (a ^ 2 - 4 * a * b + b ^ 2)
    let h3 := 12 * (a - b)
    have hdecomp :
        (Δ + (1 / 3 : ℝ) * (Δ - 1) ^ 2) * quarticH L a +
          (1 / 2 : ℝ) * (quarticH L (a + Δ) - quarticH L a) -
          (quarticAntideriv L (a + Δ) - quarticAntideriv L a) =
        ((1 / 3 : ℝ) * (a * b * (Δ - 1) - (3 / 2 : ℝ) * (b - a) * Δ) ^ 2 -
          (3 / 4 : ℝ) * (b - a) ^ 2 * Δ ^ 2) +
        h2 * ((1 / 4 : ℝ) * Δ ^ 2 - (1 / 6 : ℝ) * Δ ^ 3) +
        h3 * ((1 / 12 : ℝ) * Δ ^ 3 - (1 / 24 : ℝ) * Δ ^ 4) +
        ((1 / 2 : ℝ) * Δ ^ 4 - (1 / 5 : ℝ) * Δ ^ 5) := by
      unfold quarticH quarticAntideriv
      dsimp only [h2, h3]
      rw [hL_eq]; ring
    have hba_abs : |b - a| ≤ L := abs_le.2 ⟨by linarith only [hL_eq, hb_pos], by linarith only [hL_eq, ha_pos]⟩
    have hba_sq : (b - a) ^ 2 ≤ L ^ 2 := by
      have hsq : |b - a| ^ 2 = (b - a) ^ 2 := sq_abs (b - a)
      nlinarith only [hsq, hba_abs, abs_nonneg (b - a)]
    -- Piece 1: `≥ -3 * L^2 * Δ`.
    have hp1 : -3 * L ^ 2 * Δ ≤
        (1 / 3 : ℝ) * (a * b * (Δ - 1) - (3 / 2 : ℝ) * (b - a) * Δ) ^ 2 -
          (3 / 4 : ℝ) * (b - a) ^ 2 * Δ ^ 2 := by
      have hsq_nn : 0 ≤ (1 / 3 : ℝ) * (a * b * (Δ - 1) - (3 / 2 : ℝ) * (b - a) * Δ) ^ 2 := by positivity
      have hd_le : Δ ^ 2 ≤ 4 * Δ := by nlinarith only [hΔ0, hbig]
      have hprod : (b - a) ^ 2 * Δ ^ 2 ≤ L ^ 2 * (4 * Δ) :=
        mul_le_mul hba_sq hd_le (sq_nonneg Δ) (sq_nonneg L)
      linarith only [hsq_nn, hprod]
    -- Piece 2: `|h2| ≤ 2 * L^2` and `|(1/4) Δ^2 - (1/6) Δ^3| ≤ (5/3) Δ` -> `≥ -(10/3) L^2 Δ`.
    have hp2 : -(10 / 3 : ℝ) * L ^ 2 * Δ ≤ h2 * ((1 / 4 : ℝ) * Δ ^ 2 - (1 / 6 : ℝ) * Δ ^ 3) := by
      have hh2_abs : |h2| ≤ 2 * L ^ 2 := by
        dsimp only [h2]
        rw [abs_le]; constructor
        · have hab_pos : 0 ≤ a * b := mul_nonneg ha_pos.le hb_pos.le
          have h4ab : 4 * a * b ≤ L ^ 2 := by
            have : L ^ 2 - 4 * a * b = (a - b) ^ 2 := by rw [hL_eq]; ring
            nlinarith only [this, sq_nonneg (a - b)]
          have : 2 * (a ^ 2 - 4 * a * b + b ^ 2) = 2 * (a - b) ^ 2 - 4 * a * b := by ring
          nlinarith only [this, sq_nonneg (a - b), h4ab, sq_nonneg L]
        · have : 2 * (a ^ 2 - 4 * a * b + b ^ 2) = 2 * L ^ 2 - 12 * a * b := by rw [hL_eq]; ring
          have hab_nn : 0 ≤ a * b := mul_nonneg ha_pos.le hb_pos.le
          linarith only [this, hab_nn]
      have hfac_abs : |(1 / 4 : ℝ) * Δ ^ 2 - (1 / 6 : ℝ) * Δ ^ 3| ≤ (5 / 3 : ℝ) * Δ := by
        rw [abs_le]; constructor
        · have heq : (1 / 4 : ℝ) * Δ ^ 2 - (1 / 6 : ℝ) * Δ ^ 3 + (5 / 3 : ℝ) * Δ =
              Δ * (4 - Δ) * (4 * Δ + 10) / 24 := by ring
          have hnn : 0 ≤ Δ * (4 - Δ) * (4 * Δ + 10) / 24 := by
            have h1 : 0 ≤ 4 - Δ := by linarith only [hbig]
            have h2' : 0 ≤ 4 * Δ + 10 := by linarith only [hΔ0]
            positivity
          linarith only [heq, hnn]
        · have h1 : (1 / 4 : ℝ) * Δ ^ 2 ≤ Δ := by nlinarith only [hΔ0, hbig]
          have h2' : 0 ≤ (1 / 6 : ℝ) * Δ ^ 3 := by positivity
          linarith only [h1, h2', hΔ0]
      have hmul := mul_le_mul hh2_abs hfac_abs (abs_nonneg _) (by positivity)
      rw [← abs_mul] at hmul
      linarith only [(abs_le.1 hmul).1]
    -- Piece 3: `|h3| ≤ 12 * L` and `|(1/12) Δ^3 - (1/24) Δ^4| ≤ (4/3) Δ` -> `≥ -L^2 Δ`.
    have hp3 : -L ^ 2 * Δ ≤ h3 * ((1 / 12 : ℝ) * Δ ^ 3 - (1 / 24 : ℝ) * Δ ^ 4) := by
      have hh3_abs : |h3| ≤ 12 * L := by
        dsimp only [h3]
        have : |a - b| = |b - a| := abs_sub_comm a b
        have : |12 * (a - b)| = 12 * |a - b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        linarith only [this, abs_sub_comm a b, hba_abs]
      have hfac_abs : |(1 / 12 : ℝ) * Δ ^ 3 - (1 / 24 : ℝ) * Δ ^ 4| ≤ (4 / 3 : ℝ) * Δ := by
        have heq : (1 / 12 : ℝ) * Δ ^ 3 - (1 / 24 : ℝ) * Δ ^ 4 = (Δ ^ 3 / 24) * (2 - Δ) := by ring
        rw [heq, abs_mul, abs_of_pos (by positivity : 0 < Δ ^ 3 / 24)]
        have h2Δ : |2 - Δ| ≤ 2 := abs_le.2 ⟨by linarith only [hbig], by linarith only [hΔ0]⟩
        have hΔ3 : Δ ^ 3 ≤ 16 * Δ := by
          have : Δ ^ 2 ≤ 16 := by nlinarith only [hΔ0, hbig]
          nlinarith only [this, hΔ0, show Δ ^ 3 = Δ * Δ ^ 2 by ring]
        have hmul := mul_le_mul (div_le_div_of_nonneg_right hΔ3 (by norm_num : (0 : ℝ) ≤ 24))
          h2Δ (abs_nonneg _) (by positivity)
        linarith only [hmul]
      have hmul := mul_le_mul hh3_abs hfac_abs (abs_nonneg _) (by positivity)
      rw [← abs_mul] at hmul
      have h16L : 16 * L * Δ ≤ L ^ 2 * Δ := by
        have : 16 * L ≤ L ^ 2 := by nlinarith only [hL]
        exact mul_le_mul_of_nonneg_right this hΔ0.le
      linarith only [(abs_le.1 hmul).1, h16L]
    -- Piece 4: `(1/2) Δ^4 - (1/5) Δ^5 ≥ -20 * Δ ≥ -L^2 * Δ`.
    have hp4 : -L ^ 2 * Δ ≤ (1 / 2 : ℝ) * Δ ^ 4 - (1 / 5 : ℝ) * Δ ^ 5 := by
      have hΔ4 : Δ ^ 4 ≤ 64 * Δ := by
        have h2 : Δ ^ 2 ≤ 16 := by nlinarith only [hΔ0, hbig]
        have h3 : Δ ^ 3 ≤ 64 := by
          have : Δ ^ 3 = Δ * Δ ^ 2 := by ring
          nlinarith only [this, hΔ0, hbig, h2]
        have : Δ ^ 4 = Δ * Δ ^ 3 := by ring
        nlinarith only [this, hΔ0, h3]
      have h1 : (1 / 5 : ℝ) * Δ ^ 5 ≤ (4 / 5 : ℝ) * Δ ^ 4 := by
        have : Δ ^ 5 = Δ * Δ ^ 4 := by ring
        nlinarith only [this, hbig, show (0 : ℝ) ≤ Δ ^ 4 by positivity]
      have h2 : -20 * Δ ≤ (1 / 2 : ℝ) * Δ ^ 4 - (1 / 5 : ℝ) * Δ ^ 5 := by
        linarith only [h1, hΔ4, hΔ0]
      have h20 : 20 * Δ ≤ L ^ 2 * Δ := by
        have : 20 ≤ L ^ 2 := by nlinarith only [hL]
        exact mul_le_mul_of_nonneg_right this hΔ0.le
      linarith only [h2, h20]
    have hL2Δ_nn : 0 ≤ L ^ 2 * Δ := by positivity
    linarith only [hexp, hdecomp, hp1, hp2, hp3, hp4, hL2Δ_nn]

/-! ### 2. Geometric Universe, Dual Weights, and Direct List-Induction OB Lower Bound -/

/-- Geometric online-bidding universe `d_k = exp(k * δ)`. -/
noncomputable def geomUniv (n : ℕ) (δ : ℝ) : OBUniverse n where
  d := fun k => Real.exp ((k.val : ℝ) * δ)

lemma geomUniv_valid (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : (geomUniv n δ).Valid := by
  refine ⟨fun _ => Real.exp_pos _, ?_⟩
  intro i j hij
  apply Real.exp_strictMono
  have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.2 hij
  exact mul_lt_mul_of_pos_right this hδ

/-- Grid points `t_k = (k + k0) * δ` and unnormalized dual weights
`w_k = h_L(t_k) - exp(-δ) h_L(t_{k+1})`. -/
def dualGrid (k0 : ℕ) (δ : ℝ) (k : ℕ) : ℝ := ((k + k0 : ℕ) : ℝ) * δ

noncomputable def dualWeight (L : ℝ) (k0 : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  quarticH L (dualGrid k0 δ k) - Real.exp (-δ) * quarticH L (dualGrid k0 δ (k + 1))

lemma dualWeight_nonneg {L δ : ℝ} {k0 n : ℕ} (hδ : 0 < δ) (ht0 : 4 ≤ dualGrid k0 δ 0)
    (hL_eq : L = dualGrid k0 δ n) {k : ℕ} (hk : k < n) :
    0 ≤ dualWeight L k0 δ k := by
  unfold dualWeight
  set t := dualGrid k0 δ k with ht_def
  have ht1 : dualGrid k0 δ (k + 1) = t + δ := by
    dsimp only [t, dualGrid]; push_cast; ring
  rw [ht1]
  have ht_ge4 : 4 ≤ t := by
    have : dualGrid k0 δ 0 ≤ t := by
      dsimp only [t, dualGrid]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 0 + k0 ≤ k + k0)) hδ.le
    linarith only [ht0, this]
  have ht1_leL : t + δ ≤ L := by
    rw [hL_eq, ← ht1]; dsimp only [dualGrid]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 + k0 ≤ n + k0)) hδ.le
  have hsq_R : (L - (t + δ)) ^ 2 ≤ (L - t) ^ 2 := by
    nlinarith only [ht1_leL, hδ]
  have hexp_t : Real.exp (-δ) * (t + δ) ^ 2 ≤ t ^ 2 := by
    have h1 : t + δ ≤ t * Real.exp (δ / 2) := by
      have h2 : 1 + δ / 2 ≤ Real.exp (δ / 2) := by linarith only [Real.add_one_le_exp (δ / 2)]
      have h3 : t + δ ≤ t * (1 + δ / 2) := by nlinarith only [ht_ge4, hδ]
      exact le_trans h3 (mul_le_mul_of_nonneg_left h2 (by linarith only [ht_ge4]))
    have hsq : (t + δ) ^ 2 ≤ t ^ 2 * Real.exp δ := by
      have hmul := mul_le_mul h1 h1 (by linarith only [ht_ge4, hδ]) (by positivity)
      have heq : (t * Real.exp (δ / 2)) * (t * Real.exp (δ / 2)) = t ^ 2 * Real.exp δ := by
        calc (t * Real.exp (δ / 2)) * (t * Real.exp (δ / 2))
            = t ^ 2 * (Real.exp (δ / 2) * Real.exp (δ / 2)) := by ring
          _ = t ^ 2 * Real.exp (δ / 2 + δ / 2) := by rw [← Real.exp_add]
          _ = t ^ 2 * Real.exp δ := by congr 2; ring
      linarith only [hmul, heq, show (t + δ) ^ 2 = (t + δ) * (t + δ) by ring]
    have hmul2 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-δ)).le
    have hcancel : Real.exp (-δ) * (t ^ 2 * Real.exp δ) = t ^ 2 := by
      calc Real.exp (-δ) * (t ^ 2 * Real.exp δ) = t ^ 2 * (Real.exp (-δ) * Real.exp δ) := by ring
        _ = t ^ 2 * Real.exp (-δ + δ) := by rw [← Real.exp_add]
        _ = t ^ 2 := by simp
    linarith only [hmul2, hcancel]
  unfold quarticH
  rw [sub_nonneg]
  calc Real.exp (-δ) * ((t + δ) ^ 2 * (L - (t + δ)) ^ 2)
      = (Real.exp (-δ) * (t + δ) ^ 2) * (L - (t + δ)) ^ 2 := by ring
    _ ≤ t ^ 2 * (L - t) ^ 2 := mul_le_mul hexp_t hsq_R (sq_nonneg _) (sq_nonneg _)

/-- Exact telescoping identity `∑_{k = lo}^{n - 1} w_k / exp(k * δ) = h_L(t_lo) / exp(lo * δ)`. -/
lemma sum_dualWeight_div_geom {L δ : ℝ} {k0 n : ℕ} (hL_eq : L = dualGrid k0 δ n)
    {lo : ℕ} (hlo : lo ≤ n) :
    ∑ k ∈ Finset.Ico lo n, dualWeight L k0 δ k / Real.exp ((k : ℝ) * δ) =
      quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ) := by
  have hterm : ∀ k : ℕ, dualWeight L k0 δ k / Real.exp ((k : ℝ) * δ) =
      quarticH L (dualGrid k0 δ k) / Real.exp ((k : ℝ) * δ) -
      quarticH L (dualGrid k0 δ (k + 1)) / Real.exp (((k + 1 : ℕ) : ℝ) * δ) := by
    intro k
    unfold dualWeight
    rw [sub_div]
    congr 1
    have heq : Real.exp (((k + 1 : ℕ) : ℝ) * δ) = Real.exp ((k : ℝ) * δ) * Real.exp δ := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [heq, Real.exp_neg]
    field_simp [(Real.exp_pos ((k : ℝ) * δ)).ne', (Real.exp_pos δ).ne']
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  have htel : ∀ d : ℕ, ∑ k ∈ Finset.Ico lo (lo + d),
      (quarticH L (dualGrid k0 δ k) / Real.exp ((k : ℝ) * δ) -
       quarticH L (dualGrid k0 δ (k + 1)) / Real.exp (((k + 1 : ℕ) : ℝ) * δ)) =
      quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ) -
      quarticH L (dualGrid k0 δ (lo + d)) / Real.exp (((lo + d : ℕ) : ℝ) * δ) := by
    intro d
    induction d with
    | zero => simp
    | succ e ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : lo ≤ lo + e), ih]; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
  rw [htel d, ← hL_eq, quarticH_self, zero_div, sub_zero]

/-- **Direct List-Induction OB Dual Lower Bound (zero canonical-subsequence sorting):**
For EVERY bid list `bids` covering `[lo, n)` on `geomUniv n δ`,
`exp(1 - δ) * ((H(L) - H(t_lo)) + (1/2) h(t_lo) - 12 L² (L - t_lo)) ≤ ∑_{k = lo}^{n - 1} w_k * obBidCost / d_k`. -/
lemma geom_ob_dual_lower_aux {L δ : ℝ} {k0 n : ℕ} (hL : 50 ≤ L) (hδ : 0 < δ)
    (ht0 : 4 ≤ dualGrid k0 δ 0) (hL_eq : L = dualGrid k0 δ n) :
    ∀ bids : List ℝ, (∀ x ∈ bids, 0 ≤ x) →
      ∀ lo : ℕ, lo ≤ n →
        (∀ k : ℕ, (hk : lo ≤ k ∧ k < n) → ∃ x ∈ bids, Real.exp ((k : ℝ) * δ) ≤ x) →
        Real.exp (1 - δ) * ((quarticAntideriv L L - quarticAntideriv L (dualGrid k0 δ lo)) +
          (1 / 2 : ℝ) * quarticH L (dualGrid k0 δ lo) - 12 * L ^ 2 * (L - dualGrid k0 δ lo)) ≤
        ∑ k ∈ Finset.Ico lo n,
          dualWeight L k0 δ k * (obBidCost bids (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)) := by
  intro bids
  induction bids with
  | nil =>
    intro _ lo hlo hcov
    by_cases heq : lo = n
    · subst heq; rw [← hL_eq, quarticH_self]; simp
    · exfalso
      obtain ⟨_, hx, _⟩ := hcov lo ⟨le_rfl, by omega⟩
      exact List.not_mem_nil hx
  | cons x xs ih =>
    intro hnn lo hlo hcov
    by_cases heq : lo = n
    · subst heq; rw [← hL_eq, quarticH_self]; simp
    · have hlo_lt : lo < n := by omega
      have hx_nn : 0 ≤ x := hnn x (List.mem_cons_self ..)
      have hxs_nn : ∀ y ∈ xs, 0 ≤ y := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
      have hlo_ge4 : 4 ≤ dualGrid k0 δ lo := by
        have : dualGrid k0 δ 0 ≤ dualGrid k0 δ lo := by
          unfold dualGrid
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 0 + k0 ≤ lo + k0)) hδ.le
        linarith only [ht0, this]
      -- Split at the first index `j ∈ [lo, n]` where `x < exp(j * δ)` (or `j = n` if `x` covers all).
      by_cases hex : ∃ k ∈ Finset.Ico lo n, x < Real.exp ((k : ℝ) * δ)
      · let S := (Finset.Ico lo n).filter (fun k : ℕ => x < Real.exp ((k : ℝ) * δ))
        have hSne : S.Nonempty := by rcases hex with ⟨k, hk1, hk2⟩; exact ⟨k, Finset.mem_filter.2 ⟨hk1, hk2⟩⟩
        let j := S.min' hSne
        have hjMem := Finset.min'_mem S hSne
        have hj_ico := (Finset.mem_filter.1 hjMem).1
        have hj_lo : lo ≤ j := (Finset.mem_Ico.1 hj_ico).1
        have hj_lt : j < n := (Finset.mem_Ico.1 hj_ico).2
        have hx_lt_j : x < Real.exp ((j : ℝ) * δ) := (Finset.mem_filter.1 hjMem).2
        have hle_left : ∀ k ∈ Finset.Ico lo j, Real.exp ((k : ℝ) * δ) ≤ x := by
          intro k hk; by_contra hgt; push Not at hgt
          have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1, by have := (Finset.mem_Ico.1 hk).2; omega⟩, hgt⟩
          have := Finset.min'_le S k hkS; have := (Finset.mem_Ico.1 hk).2; omega
        have hgt_right : ∀ k ∈ Finset.Ico j n, x < Real.exp ((k : ℝ) * δ) := by
          intro k hk
          have hjk : j ≤ k := (Finset.mem_Ico.1 hk).1
          have hle : Real.exp ((j : ℝ) * δ) ≤ Real.exp ((k : ℝ) * δ) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk) hδ.le)
          linarith only [hx_lt_j, hle]
        have hcov_xs : ∀ k : ℕ, (hk : j ≤ k ∧ k < n) → ∃ y ∈ xs, Real.exp ((k : ℝ) * δ) ≤ y := by
          intro k hk
          obtain ⟨y, hy, hky⟩ := hcov k ⟨le_trans hj_lo hk.1, hk.2⟩
          rcases List.mem_cons.1 hy with rfl | hmem
          · exfalso; linarith only [hky, hgt_right k (Finset.mem_Ico.2 hk)]
          · exact ⟨y, hmem, hky⟩
        -- Exact decomposition of the sum: `x * (h(t_lo) / d_lo) + tail_sum xs j`.
        have hsum_eq :
            ∑ k ∈ Finset.Ico lo n,
              dualWeight L k0 δ k * (obBidCost (x :: xs) (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)) =
            x * (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ)) +
            ∑ k ∈ Finset.Ico j n,
              dualWeight L k0 δ k * (obBidCost xs (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)) := by
          rw [← Finset.sum_Ico_consecutive _ hj_lo hj_lt.le]
          have hL_sum : ∑ k ∈ Finset.Ico lo j,
              dualWeight L k0 δ k * (obBidCost (x :: xs) (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)) =
              x * ∑ k ∈ Finset.Ico lo j, dualWeight L k0 δ k / Real.exp ((k : ℝ) * δ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
            have hkx := hle_left k hk
            simp only [obBidCost, hkx, ↓reduceIte]; ring
          have hR_sum : ∑ k ∈ Finset.Ico j n,
              dualWeight L k0 δ k * (obBidCost (x :: xs) (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)) =
              x * (∑ k ∈ Finset.Ico j n, dualWeight L k0 δ k / Real.exp ((k : ℝ) * δ)) +
              ∑ k ∈ Finset.Ico j n,
                dualWeight L k0 δ k * (obBidCost xs (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k hk
            have hkx : ¬ Real.exp ((k : ℝ) * δ) ≤ x := not_le.2 (hgt_right k hk)
            simp only [obBidCost, hkx, ↓reduceIte]; ring
          rw [hL_sum, hR_sum, ← add_assoc, ← mul_add,
            Finset.sum_Ico_consecutive _ hj_lo hj_lt.le, sum_dualWeight_div_geom hL_eq hlo]
        rw [hsum_eq]
        have hih := ih hxs_nn j hj_lt.le hcov_xs
        by_cases hj_eq : j = lo
        · rw [hj_eq] at hih ⊢
          have hx_term_nn : 0 ≤ x * (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ)) :=
            mul_nonneg hx_nn (div_nonneg (quarticH_nonneg _ _) (Real.exp_pos _).le)
          linarith only [hih, hx_term_nn]
        · have hj_gt : lo < j := lt_of_le_of_ne hj_lo (Ne.symm hj_eq)
          have hx_ge : Real.exp (((j - 1 : ℕ) : ℝ) * δ) ≤ x :=
            hle_left (j - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          let Δ : ℝ := dualGrid k0 δ j - dualGrid k0 δ lo
          have hΔ_def : Δ = dualGrid k0 δ j - dualGrid k0 δ lo := rfl
          have hΔ_eq : Δ = ((j - lo : ℕ) : ℝ) * δ := by
            dsimp only [Δ, dualGrid]
            have : (j + k0 : ℕ) = (lo + k0) + (j - lo) := by omega
            have hcast : ((j + k0 : ℕ) : ℝ) = ((lo + k0 : ℕ) : ℝ) + ((j - lo : ℕ) : ℝ) := by exact_mod_cast this
            rw [hcast]; ring
          have hΔ_pos : 0 < Δ := by
            rw [hΔ_eq]; exact mul_pos (Nat.cast_pos.2 (by omega)) hδ
          have ht_add : dualGrid k0 δ lo + Δ = dualGrid k0 δ j := by linarith only [hΔ_def]
          have htj_leL : dualGrid k0 δ lo + Δ ≤ L := by
            rw [ht_add, hL_eq]; unfold dualGrid
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + k0 ≤ n + k0)) hδ.le
          have hstep_exp : Real.exp (1 - δ) * (Real.exp (Δ - 1) * quarticH L (dualGrid k0 δ lo)) ≤
              x * (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ)) := by
            have hmul := mul_le_mul_of_nonneg_right hx_ge
              (div_nonneg (quarticH_nonneg L (dualGrid k0 δ lo)) (Real.exp_pos ((lo : ℝ) * δ)).le)
            have heq_exp : Real.exp (((j - 1 : ℕ) : ℝ) * δ) *
                (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ)) =
                Real.exp (1 - δ) * (Real.exp (Δ - 1) * quarticH L (dualGrid k0 δ lo)) := by
              have hcast1 : ((j - 1 : ℕ) : ℝ) - (lo : ℝ) = ((j - lo : ℕ) : ℝ) - 1 := by
                have : (j - 1 : ℕ) + 1 = lo + (j - lo) := by omega
                have h' : ((j - 1 : ℕ) : ℝ) + 1 = (lo : ℝ) + ((j - lo : ℕ) : ℝ) := by exact_mod_cast this
                linarith only [h']
              have hdiv_eq : Real.exp (((j - 1 : ℕ) : ℝ) * δ) / Real.exp ((lo : ℝ) * δ) =
                  Real.exp (1 - δ) * Real.exp (Δ - 1) := by
                rw [← Real.exp_sub, ← Real.exp_add, hΔ_eq]
                congr 1
                calc ((j - 1 : ℕ) : ℝ) * δ - (lo : ℝ) * δ
                    = (((j - 1 : ℕ) : ℝ) - (lo : ℝ)) * δ := by ring
                  _ = (((j - lo : ℕ) : ℝ) - 1) * δ := by rw [hcast1]
                  _ = 1 - δ + (((j - lo : ℕ) : ℝ) * δ - 1) := by ring
              calc Real.exp (((j - 1 : ℕ) : ℝ) * δ) * (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ))
                  = (Real.exp (((j - 1 : ℕ) : ℝ) * δ) / Real.exp ((lo : ℝ) * δ)) * quarticH L (dualGrid k0 δ lo) := by ring
                _ = (Real.exp (1 - δ) * Real.exp (Δ - 1)) * quarticH L (dualGrid k0 δ lo) := by rw [hdiv_eq]
                _ = _ := by ring
            linarith only [hmul, heq_exp]
          have hqstep := quartic_step_ineq hL hlo_ge4 hΔ_pos htj_leL
          rw [ht_add] at hqstep
          have hqmul := mul_le_mul_of_nonneg_left hqstep (Real.exp_pos (1 - δ)).le
          have htel_alg :
              Real.exp (1 - δ) * ((quarticAntideriv L (dualGrid k0 δ j) - quarticAntideriv L (dualGrid k0 δ lo)) -
                (1 / 2 : ℝ) * (quarticH L (dualGrid k0 δ j) - quarticH L (dualGrid k0 δ lo)) - 12 * L ^ 2 * Δ) +
              Real.exp (1 - δ) * ((quarticAntideriv L L - quarticAntideriv L (dualGrid k0 δ j)) +
                (1 / 2 : ℝ) * quarticH L (dualGrid k0 δ j) - 12 * L ^ 2 * (L - dualGrid k0 δ j)) =
              Real.exp (1 - δ) * ((quarticAntideriv L L - quarticAntideriv L (dualGrid k0 δ lo)) +
                (1 / 2 : ℝ) * quarticH L (dualGrid k0 δ lo) - 12 * L ^ 2 * (L - dualGrid k0 δ lo)) := by
            rw [hΔ_def]; ring
          linarith only [hstep_exp, hqmul, hih, htel_alg]
      · -- `x` covers EVERY `k ∈ [lo, n)` in one jump directly to `L = t_n`!
        push Not at hex
        have hsum_eq :
            ∑ k ∈ Finset.Ico lo n,
              dualWeight L k0 δ k * (obBidCost (x :: xs) (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)) =
            x * (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ)) := by
          rw [← sum_dualWeight_div_geom hL_eq hlo, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k hk
          have hkx := hex k hk
          simp only [obBidCost, hkx, ↓reduceIte]; ring
        rw [hsum_eq]
        have hx_ge : Real.exp (((n - 1 : ℕ) : ℝ) * δ) ≤ x :=
          hex (n - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        set Δ := L - dualGrid k0 δ lo with hΔ_def
        have hΔ_eq : Δ = ((n - lo : ℕ) : ℝ) * δ := by
          dsimp only [Δ]; rw [hL_eq]; unfold dualGrid
          have : (n + k0 : ℕ) = (lo + k0) + (n - lo) := by omega
          have hcast : ((n + k0 : ℕ) : ℝ) = ((lo + k0 : ℕ) : ℝ) + ((n - lo : ℕ) : ℝ) := by exact_mod_cast this
          rw [hcast]; ring
        have hΔ_pos : 0 < Δ := by
          rw [hΔ_eq]; exact mul_pos (Nat.cast_pos.2 (by omega)) hδ
        have ht_add : dualGrid k0 δ lo + Δ = L := by linarith only [hΔ_def]
        have hstep_exp : Real.exp (1 - δ) * (Real.exp (Δ - 1) * quarticH L (dualGrid k0 δ lo)) ≤
            x * (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ)) := by
          have hmul := mul_le_mul_of_nonneg_right hx_ge
            (div_nonneg (quarticH_nonneg L (dualGrid k0 δ lo)) (Real.exp_pos ((lo : ℝ) * δ)).le)
          have heq_exp : Real.exp (((n - 1 : ℕ) : ℝ) * δ) *
              (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ)) =
              Real.exp (1 - δ) * (Real.exp (Δ - 1) * quarticH L (dualGrid k0 δ lo)) := by
            have hcast1 : ((n - 1 : ℕ) : ℝ) - (lo : ℝ) = ((n - lo : ℕ) : ℝ) - 1 := by
              have : (n - 1 : ℕ) + 1 = lo + (n - lo) := by omega
              have h' : ((n - 1 : ℕ) : ℝ) + 1 = (lo : ℝ) + ((n - lo : ℕ) : ℝ) := by exact_mod_cast this
              linarith only [h']
            have hdiv_eq : Real.exp (((n - 1 : ℕ) : ℝ) * δ) / Real.exp ((lo : ℝ) * δ) =
                Real.exp (1 - δ) * Real.exp (Δ - 1) := by
              rw [← Real.exp_sub, ← Real.exp_add, hΔ_eq]
              congr 1
              calc ((n - 1 : ℕ) : ℝ) * δ - (lo : ℝ) * δ
                  = (((n - 1 : ℕ) : ℝ) - (lo : ℝ)) * δ := by ring
                _ = (((n - lo : ℕ) : ℝ) - 1) * δ := by rw [hcast1]
                _ = 1 - δ + (((n - lo : ℕ) : ℝ) * δ - 1) := by ring
            calc Real.exp (((n - 1 : ℕ) : ℝ) * δ) * (quarticH L (dualGrid k0 δ lo) / Real.exp ((lo : ℝ) * δ))
                = (Real.exp (((n - 1 : ℕ) : ℝ) * δ) / Real.exp ((lo : ℝ) * δ)) * quarticH L (dualGrid k0 δ lo) := by ring
              _ = (Real.exp (1 - δ) * Real.exp (Δ - 1)) * quarticH L (dualGrid k0 δ lo) := by rw [hdiv_eq]
              _ = _ := by ring
          linarith only [hmul, heq_exp]
        have hqstep := quartic_step_ineq hL hlo_ge4 hΔ_pos ht_add.le
        rw [ht_add, quarticH_self] at hqstep
        have hqmul := mul_le_mul_of_nonneg_left hqstep (Real.exp_pos (1 - δ)).le
        have halg : (quarticAntideriv L L - quarticAntideriv L (dualGrid k0 δ lo)) -
            (1 / 2 : ℝ) * (0 - quarticH L (dualGrid k0 δ lo)) - 12 * L ^ 2 * Δ =
            (quarticAntideriv L L - quarticAntideriv L (dualGrid k0 δ lo)) +
            (1 / 2 : ℝ) * quarticH L (dualGrid k0 δ lo) - 12 * L ^ 2 * (L - dualGrid k0 δ lo) := by
          rw [hΔ_def]; ring
        rw [halg] at hqmul
        exact le_trans hqmul hstep_exp

/-! ### 3. Unimodal Denominator Bound `W` & Large-`n` (`n ≥ 201`) Dual Ratio -/

/-- Exact upper bound and strict positivity of the dual normalization constant
`W = ∑_{k < n} w_k`:
(1) `quarticH L (t_0) ≤ W` (so `W > 0` whenever `0 < t_0 < L`), and
(2) `W ≤ quarticH L (t_0) + L⁵ / 30 + δ * L⁴ / 8`. -/
lemma sum_dualWeight_bounds {L δ : ℝ} {k0 n : ℕ} (hδ : 0 < δ) (hn : 1 ≤ n)
    (hL_eq : L = dualGrid k0 δ n) :
    quarticH L (dualGrid k0 δ 0) ≤ ∑ k ∈ Finset.range n, dualWeight L k0 δ k ∧
    ∑ k ∈ Finset.range n, dualWeight L k0 δ k ≤
      quarticH L (dualGrid k0 δ 0) + L ^ 5 / 30 + δ * L ^ 4 / 8 := by
  let t : ℕ → ℝ := dualGrid k0 δ
  have ht_succ : ∀ k : ℕ, t (k + 1) = t k + δ := by
    intro k; dsimp only [t, dualGrid]; push_cast; ring
  have ht_nn : ∀ k : ℕ, 0 ≤ t k := fun k => by dsimp only [t, dualGrid]; positivity
  have ht_leL : ∀ k : ℕ, k ≤ n → t k ≤ L := by
    intro k hk; rw [hL_eq]; dsimp only [t, dualGrid]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + k0 ≤ n + k0)) hδ.le
  have htn_eq : t n = L := hL_eq.symm
  have htel_h : ∑ k ∈ Finset.range n, (quarticH L (t k) - quarticH L (t (k + 1))) =
      quarticH L (t 0) := by
    have haux : ∀ d : ℕ, ∑ k ∈ Finset.range d, (quarticH L (t k) - quarticH L (t (k + 1))) =
        quarticH L (t 0) - quarticH L (t d) := by
      intro d; induction d with
      | zero => simp
      | succ e ih => rw [Finset.sum_range_succ, ih]; ring
    rw [haux n, htn_eq, quarticH_self, sub_zero]
  have hW_eq : ∑ k ∈ Finset.range n, dualWeight L k0 δ k =
      quarticH L (t 0) + (1 - Real.exp (-δ)) * ∑ k ∈ Finset.range n, quarticH L (t (k + 1)) := by
    have hpt : ∀ k : ℕ, dualWeight L k0 δ k =
        (quarticH L (t k) - quarticH L (t (k + 1))) + (1 - Real.exp (-δ)) * quarticH L (t (k + 1)) := by
      intro k; unfold dualWeight; dsimp only [t]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, htel_h]
  have h1e_nn : 0 ≤ 1 - Real.exp (-δ) := by
    have : Real.exp (-δ) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith only [hδ])
    rw [Real.exp_zero] at this; linarith only [this]
  have h1e_le : 1 - Real.exp (-δ) ≤ δ := by linarith only [Real.add_one_le_exp (-δ)]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, quarticH L (t (k + 1)) :=
    Finset.sum_nonneg (fun k _ => quarticH_nonneg L _)
  refine ⟨by rw [hW_eq]; nlinarith only [h1e_nn, hsum_nn], ?_⟩
  rw [hW_eq]
  have hshift : ∑ k ∈ Finset.range n, quarticH L (t (k + 1)) =
      ∑ j ∈ Finset.Ico 1 n, quarticH L (t j) := by
    have h1 : ∑ k ∈ Finset.range n, quarticH L (t (k + 1)) =
        ∑ j ∈ Finset.Ico 1 (n + 1), quarticH L (t j) := by
      apply Finset.sum_bij (fun k _ => k + 1)
      · intro k hk; rw [Finset.mem_Ico]; have := Finset.mem_range.1 hk; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [h1, Finset.sum_Ico_succ_top hn, htn_eq, quarticH_self, add_zero]
  -- Partition `Ico 1 n` into left-monotone `A`, right-antitone `B`, and ≤ 2 straddling points `C`.
  let A : Finset ℕ := (Finset.Ico 1 n).filter (fun j => t (j + 1) ≤ L / 2)
  let B : Finset ℕ := (Finset.Ico 1 n).filter (fun j => L / 2 ≤ t (j - 1))
  let C : Finset ℕ := (Finset.Ico 1 n) \ (A ∪ B)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro j hjA hjB
    have h1 : t (j + 1) ≤ L / 2 := (Finset.mem_filter.1 hjA).2
    have h2 : L / 2 ≤ t (j - 1) := (Finset.mem_filter.1 hjB).2
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 (Finset.mem_filter.1 hjA).1).1
    have hlt : t (j - 1) < t (j + 1) := by
      have : j - 1 + 2 = j + 1 := by omega
      have h3 := ht_succ (j - 1); have h4 := ht_succ (j - 1 + 1)
      rw [this] at h4; linarith only [h3, h4, hδ]
    linarith only [h1, h2, hlt]
  have hpart : Finset.Ico 1 n = (A ∪ B) ∪ C := by
    have hsub : A ∪ B ⊆ Finset.Ico 1 n :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact (Finset.union_sdiff_of_subset hsub).symm
  have hC_card : C.card ≤ 2 := by
    by_cases hCne : C.Nonempty
    · let m := C.min' hCne
      have hmC : m ∈ C := Finset.min'_mem C hCne
      have hC_sub : C ⊆ {m, m + 1} := by
        intro j hj
        have hmj : m ≤ j := Finset.min'_le C j hj
        have hm_notA : m ∉ A := fun h => (Finset.mem_sdiff.1 hmC).2 (Finset.mem_union_left B h)
        have hj_notB : j ∉ B := fun h => (Finset.mem_sdiff.1 hj).2 (Finset.mem_union_right A h)
        have hm_ico : m ∈ Finset.Ico 1 n := (Finset.mem_sdiff.1 hmC).1
        have hj_ico : j ∈ Finset.Ico 1 n := (Finset.mem_sdiff.1 hj).1
        have hm_gt : L / 2 < t (m + 1) := by
          by_contra hle; push Not at hle; exact hm_notA (Finset.mem_filter.2 ⟨hm_ico, hle⟩)
        have hj_lt : t (j - 1) < L / 2 := by
          by_contra hge; push Not at hge; exact hj_notB (Finset.mem_filter.2 ⟨hj_ico, hge⟩)
        have hj_le : j ≤ m + 1 := by
          by_contra hgt; push Not at hgt
          have hle : t (m + 1) ≤ t (j - 1) := by
            dsimp only [t, dualGrid]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m + 1 + k0 ≤ j - 1 + k0)) hδ.le
          linarith only [hm_gt, hj_lt, hle]
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc C.card ≤ ({m, m + 1} : Finset ℕ).card := Finset.card_le_card hC_sub
        _ ≤ 2 := by exact le_trans (Finset.card_insert_le _ _) (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hCne]; simp
  let B' : Finset ℕ := B.image (fun j => j - 1)
  have hAB'_disj : Disjoint A B' := by
    rw [Finset.disjoint_left]; intro i hiA hiB'
    rcases Finset.mem_image.1 hiB' with ⟨j, hjB, rfl⟩
    have h1 : t (j - 1 + 1) ≤ L / 2 := (Finset.mem_filter.1 hiA).2
    have h2 : L / 2 ≤ t (j - 1) := (Finset.mem_filter.1 hjB).2
    have h3 := ht_succ (j - 1)
    linarith only [h1, h2, h3, hδ]
  have hA_bound : δ * ∑ j ∈ A, quarticH L (t j) ≤
      ∑ i ∈ A, (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i)) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
    have h1 := quarticAntideriv_sub_ge_left (ht_nn j) (by rw [ht_succ]; linarith only [hδ])
      (Finset.mem_filter.1 hj).2
    have hdiff : t (j + 1) - t j = δ := by rw [ht_succ]; ring
    rw [hdiff] at h1; exact h1
  have hB_bound : δ * ∑ j ∈ B, quarticH L (t j) ≤
      ∑ i ∈ B', (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i)) := by
    have hsum_img : ∑ i ∈ B', (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i)) =
        ∑ j ∈ B, (quarticAntideriv L (t (j - 1 + 1)) - quarticAntideriv L (t (j - 1))) := by
      apply Finset.sum_image; intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj₁).1).1
      have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj₂).1).1
      omega
    rw [hsum_img, Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
    have hj_ico := (Finset.mem_filter.1 hj).1
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj_ico).1
    have hjn : j < n := (Finset.mem_Ico.1 hj_ico).2
    have hj_eq : j - 1 + 1 = j := by omega
    rw [hj_eq]
    have h1 := quarticAntideriv_sub_ge_right (Finset.mem_filter.1 hj).2
      (by have := ht_succ (j - 1); rw [hj_eq] at this; linarith only [this, hδ]) (ht_leL j hjn.le)
    have hdiff : t j - t (j - 1) = δ := by have := ht_succ (j - 1); rw [hj_eq] at this; linarith only [this]
    rw [hdiff] at h1; exact h1
  have hAB'_sub : A ∪ B' ⊆ Finset.range n := by
    intro i hi; rw [Finset.mem_range]
    rcases Finset.mem_union.1 hi with hA | hB'
    · exact (Finset.mem_Ico.1 (Finset.mem_filter.1 hA).1).2
    · rcases Finset.mem_image.1 hB' with ⟨j, hjB, rfl⟩
      have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hjB).1).2; omega
  have htel_H : ∑ i ∈ Finset.range n, (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i)) ≤
      L ^ 5 / 30 := by
    have haux : ∀ d : ℕ, ∑ i ∈ Finset.range d, (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i)) =
        quarticAntideriv L (t d) - quarticAntideriv L (t 0) := by
      intro d; induction d with
      | zero => simp
      | succ e ih => rw [Finset.sum_range_succ, ih]; ring
    rw [haux n, htn_eq, quarticAntideriv_self]
    have hH0 : 0 ≤ quarticAntideriv L (t 0) := by
      have h0 : quarticAntideriv L 0 = 0 := by unfold quarticAntideriv; ring
      rw [← h0]; exact quarticAntideriv_mono (ht_nn 0)
    linarith only [hH0]
  have hC_bound : δ * ∑ j ∈ C, quarticH L (t j) ≤ δ * L ^ 4 / 8 := by
    have h1 : ∑ j ∈ C, quarticH L (t j) ≤ ∑ _j ∈ C, (L ^ 4 / 16) := by
      apply Finset.sum_le_sum; intro j hj
      have hjn := (Finset.mem_Ico.1 (Finset.mem_sdiff.1 hj).1).2
      exact quarticH_le_max_on (ht_nn j) (ht_leL j hjn.le)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (C.card : ℝ) * (L ^ 4 / 16) ≤ 2 * (L ^ 4 / 16) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hC_card) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hδ.le
    linarith only [h3]
  have hAB_tot : δ * ∑ j ∈ A ∪ B, quarticH L (t j) ≤ L ^ 5 / 30 := by
    rw [Finset.sum_union hAB_disj, mul_add]
    calc δ * ∑ j ∈ A, quarticH L (t j) + δ * ∑ j ∈ B, quarticH L (t j)
        ≤ (∑ i ∈ A, (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i))) +
          (∑ i ∈ B', (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i))) :=
          add_le_add hA_bound hB_bound
      _ = ∑ i ∈ A ∪ B', (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i)) :=
          (Finset.sum_union hAB'_disj).symm
      _ ≤ ∑ i ∈ Finset.range n, (quarticAntideriv L (t (i + 1)) - quarticAntideriv L (t i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hAB'_sub (fun i _ _ =>
            sub_nonneg.2 (quarticAntideriv_mono (by rw [ht_succ]; linarith only [hδ])))
      _ ≤ L ^ 5 / 30 := htel_H
  have hIco_tot : δ * ∑ j ∈ Finset.Ico 1 n, quarticH L (t j) ≤ L ^ 5 / 30 + δ * L ^ 4 / 8 := by
    rw [hpart, Finset.sum_union Finset.disjoint_sdiff, mul_add]
    exact add_le_add hAB_tot hC_bound
  have hmul_le : (1 - Real.exp (-δ)) * ∑ k ∈ Finset.range n, quarticH L (t (k + 1)) ≤
      δ * ∑ j ∈ Finset.Ico 1 n, quarticH L (t j) := by
    rw [← hshift]; exact mul_le_mul_of_nonneg_right h1e_le hsum_nn
  linarith only [hmul_le, hIco_tot]

/-- Large-`n` (`n ≥ 201`) tight Yao lower bound `e - 41 * n^{-2/3}` on `geomUniv n δ`
(leaving `19 * n^{-2/3}` headroom below `c₂ = 60` for the zero-`ε` MSSR embedding). -/
theorem mainThm1_lower_ob_large_n {n : ℕ} (hn201 : 201 ≤ n) :
    ∃ U : OBUniverse n, U.Valid ∧
      ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
        ∀ bids : List ℝ, ValidOBBids U bids →
          Real.exp 1 - 41 * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
            ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) := by
  have hn_ge201 : (201 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn201
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let b : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  let a : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hn_pos _
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
  have hb_cube : b ^ 3 = (n : ℝ) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have ha_eq_b2 : a = b ^ 2 := by
    dsimp only [a, b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hab_eq_n : a * b = (n : ℝ) := by rw [ha_eq_b2]; linarith only [hb_cube, show b ^ 2 * b = b ^ 3 by ring]
  have hrpow_inv : (n : ℝ) ^ (-(2 : ℝ) / 3) = a⁻¹ := by
    dsimp only [a]; rw [show (-(2 : ℝ) / 3 : ℝ) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le]
  have hb_gt : (29 / 5 : ℝ) < b := by
    by_contra hle; push Not at hle
    have h1 : b ^ 3 ≤ (29 / 5 : ℝ) ^ 3 := by
      have hsq : b ^ 2 ≤ (29 / 5 : ℝ) ^ 2 := by nlinarith only [hb_pos, hle]
      have : b ^ 3 = b * b ^ 2 := by ring
      nlinarith only [this, hb_pos, hle, hsq]
    linarith only [hb_cube, hn_ge201, h1]
  have ha_gt : (841 / 25 : ℝ) < a := by rw [ha_eq_b2]; nlinarith only [hb_gt]
  have hainv_pos : 0 < a⁻¹ := inv_pos.2 ha_pos
  have hainv_lt : a⁻¹ < 25 / 841 := by
    rw [inv_lt_comm₀ ha_pos (by norm_num)]; linarith only [ha_gt]
  let δ : ℝ := 9 * a⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 3 / 10 := by dsimp only [δ]; linarith only [hainv_lt]
  let k0 : ℕ := Nat.ceil (4 / δ)
  have hk0_ge : 4 / δ ≤ (k0 : ℝ) := Nat.le_ceil _
  have hk0_lt : (k0 : ℝ) < 4 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  let t0 : ℝ := dualGrid k0 δ 0
  have ht0_eq : t0 = (k0 : ℝ) * δ := by dsimp only [t0, dualGrid]; simp
  have ht0_ge4 : 4 ≤ t0 := by rw [ht0_eq]; rw [div_le_iff₀ hδ_pos] at hk0_ge; linarith only [hk0_ge]
  have ht0_lt5 : t0 < 5 := by
    rw [ht0_eq]
    have hmul : (k0 : ℝ) * δ < (4 / δ + 1) * δ := mul_lt_mul_of_pos_right hk0_lt hδ_pos
    have hcalc : (4 / δ + 1) * δ = 4 + δ := by field_simp [hδ_pos.ne']
    linarith only [hmul, hcalc, hδ_lt]
  let L : ℝ := dualGrid k0 δ n
  have hL_split : L = 9 * b + t0 := by
    dsimp only [L, t0, dualGrid]; push_cast
    have hnδ : (n : ℝ) * δ = 9 * b := by
      dsimp only [δ]; rw [← hab_eq_n]; field_simp [ha_pos.ne']
    linarith only [hnδ, show ((n : ℝ) + (k0 : ℝ)) * δ = (n : ℝ) * δ + (k0 : ℝ) * δ by ring]
  have hL_ge50 : 50 ≤ L := by linarith only [hL_split, hb_gt, ht0_ge4]
  have hL_ge9b : 9 * b ≤ L := by linarith only [hL_split, ht0_ge4]
  have hL_pos : 0 < L := by linarith only [hL_ge50]
  let W : ℝ := ∑ k ∈ Finset.range n, dualWeight L k0 δ k
  have hW_bds := sum_dualWeight_bounds (L := L) (k0 := k0) hδ_pos (by omega : 1 ≤ n) rfl
  have hht0_pos : 0 < quarticH L t0 := by
    unfold quarticH; have : 0 < L - t0 := by linarith only [hL_ge50, ht0_lt5]
    positivity
  have hW_pos : 0 < W := lt_of_lt_of_le hht0_pos hW_bds.1
  let U : OBUniverse n := geomUniv n δ
  let p : Fin n → ℝ := fun i => dualWeight L k0 δ i.val / W
  refine ⟨U, geomUniv_valid n hδ_pos, p, ?_, ?_, ?_⟩
  · intro i; exact div_nonneg (dualWeight_nonneg hδ_pos ht0_ge4 rfl i.isLt) hW_pos.le
  · dsimp only [p]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (dualWeight L k0 δ)]
    exact mul_inv_cancel₀ hW_pos.ne'
  · intro bids hbids
    rw [hrpow_inv]
    have hcov : ∀ k : ℕ, (hk : 0 ≤ k ∧ k < n) → ∃ x ∈ bids, Real.exp ((k : ℝ) * δ) ≤ x :=
      fun k hk => hbids.2 ⟨k, hk.2⟩
    have haux := geom_ob_dual_lower_aux hL_ge50 hδ_pos ht0_ge4 rfl bids hbids.1 0 (Nat.zero_le n) hcov
    rw [Nat.Ico_zero_eq_range, quarticAntideriv_self] at haux
    have hsum_fin : ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) =
        (∑ k ∈ Finset.range n,
          dualWeight L k0 δ k * (obBidCost bids (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ))) / W := by
      dsimp only [p, U, geomUniv]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        dualWeight L k0 δ k / W * (obBidCost bids (Real.exp ((k : ℝ) * δ)) / Real.exp ((k : ℝ) * δ)))]
      simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]; rw [← Finset.sum_mul]
    rw [hsum_fin, le_div_iff₀ hW_pos]
    -- Bound Numerator ≥ `e * (L⁵ / 30) * (1 - 14 a⁻¹)` and `W ≤ (L⁵ / 30) * (1 + a⁻¹)`.
    have hL2_ge : 81 * a ≤ L ^ 2 := by
      have : (9 * b) ^ 2 ≤ L ^ 2 := by nlinarith only [hL_ge9b, hb_pos]
      rw [ha_eq_b2]; nlinarith only [this]
    have hHt0_le : quarticAntideriv L t0 ≤ L ^ 3 := by
      unfold quarticAntideriv
      have ht3 : t0 ^ 3 ≤ 125 := by
        have ht2 : t0 ^ 2 ≤ 25 := by nlinarith only [ht0_ge4, ht0_lt5]
        have : t0 ^ 3 = t0 * t0 ^ 2 := by ring
        nlinarith only [this, ht0_ge4, ht0_lt5, ht2]
      have ht5 : t0 ^ 5 ≤ 3125 := by
        have ht2 : t0 ^ 2 ≤ 25 := by nlinarith only [ht0_ge4, ht0_lt5]
        have : t0 ^ 5 = t0 ^ 2 * t0 ^ 3 := by ring
        nlinarith only [this, ht2, ht3, show (0 : ℝ) ≤ t0 ^ 2 by positivity, show (0 : ℝ) ≤ t0 ^ 3 by positivity]
      have hmid_nn : 0 ≤ L * t0 ^ 4 / 2 := by positivity
      have hL2_big : 2500 ≤ L ^ 2 := by nlinarith only [hL_ge50]
      have hL3_big : 50 * L ^ 2 ≤ L ^ 3 := by
        have : L ^ 3 = L * L ^ 2 := by ring
        nlinarith only [this, hL_ge50, sq_nonneg L]
      nlinarith only [ht3, ht5, hmid_nn, hL2_big, hL3_big, sq_nonneg L]
    have h390_le : 13 * L ^ 3 ≤ (L ^ 5 / 30) * (5 * a⁻¹) := by
      have h1 : 390 ≤ 5 * (a⁻¹ * L ^ 2) := by
        have h2 : 81 ≤ a⁻¹ * L ^ 2 := by
          have := mul_le_mul_of_nonneg_left hL2_ge hainv_pos.le
          have hl : a⁻¹ * (81 * a) = 81 := by field_simp [ha_pos.ne']
          linarith only [this, hl]
        linarith only [h2]
      have hL3_nn : 0 ≤ L ^ 3 := by positivity
      have h3 := mul_le_mul_of_nonneg_right h1 hL3_nn
      have h4 : (L ^ 5 / 30) * (5 * a⁻¹) = (5 * (a⁻¹ * L ^ 2)) * L ^ 3 / 30 := by ring
      linarith only [h3, h4]
    have hpoly_ge : (L ^ 5 / 30) * (1 - 5 * a⁻¹) ≤
        L ^ 5 / 30 - quarticAntideriv L t0 + (1 / 2 : ℝ) * quarticH L t0 - 12 * L ^ 2 * (L - t0) := by
      have h1 : 12 * L ^ 2 * (L - t0) ≤ 12 * L ^ 3 := by
        have : 0 ≤ 12 * L ^ 2 * t0 := by positivity
        linarith only [this, show 12 * L ^ 2 * (L - t0) = 12 * L ^ 3 - 12 * L ^ 2 * t0 by ring]
      linarith only [hHt0_le, h390_le, h1, hht0_pos]
    have hexp_ge : Real.exp 1 * (1 - 9 * a⁻¹) ≤ Real.exp (1 - δ) := by
      have heq : Real.exp (1 - δ) = Real.exp 1 * Real.exp (-δ) := by
        rw [sub_eq_add_neg, Real.exp_add]
      rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-δ)]) (Real.exp_pos 1).le
    have hNum_ge : Real.exp 1 * (L ^ 5 / 30) * (1 - 14 * a⁻¹) ≤
        Real.exp (1 - δ) * (L ^ 5 / 30 - quarticAntideriv L t0 + (1 / 2 : ℝ) * quarticH L t0 -
          12 * L ^ 2 * (L - t0)) := by
      have hfac1_nn : 0 ≤ 1 - 5 * a⁻¹ := by linarith only [hainv_lt]
      have hfac2_nn : 0 ≤ 1 - 9 * a⁻¹ := by linarith only [hainv_lt]
      have h1 := mul_le_mul hexp_ge hpoly_ge (by positivity) (Real.exp_pos (1 - δ)).le
      have hprod : 1 - 14 * a⁻¹ ≤ (1 - 9 * a⁻¹) * (1 - 5 * a⁻¹) := by nlinarith only [sq_nonneg a⁻¹]
      have h2 : Real.exp 1 * (L ^ 5 / 30) * (1 - 14 * a⁻¹) ≤
          Real.exp 1 * (1 - 9 * a⁻¹) * ((L ^ 5 / 30) * (1 - 5 * a⁻¹)) := by
        have hpos_c : 0 ≤ Real.exp 1 * (L ^ 5 / 30) := by positivity
        have := mul_le_mul_of_nonneg_left hprod hpos_c
        linarith only [this, show Real.exp 1 * (1 - 9 * a⁻¹) * ((L ^ 5 / 30) * (1 - 5 * a⁻¹)) =
          Real.exp 1 * (L ^ 5 / 30) * ((1 - 9 * a⁻¹) * (1 - 5 * a⁻¹)) by ring]
      exact le_trans h2 h1
    have hW_le : W ≤ (L ^ 5 / 30) * (1 + a⁻¹) := by
      have hht0_le : quarticH L t0 ≤ (L ^ 5 / 30) * ((1 / 5 : ℝ) * a⁻¹) := by
        have h1 : quarticH L t0 ≤ 25 * L ^ 2 := by
          unfold quarticH
          have ht2 : t0 ^ 2 ≤ 25 := by nlinarith only [ht0_ge4, ht0_lt5]
          have hLt2 : (L - t0) ^ 2 ≤ L ^ 2 := by nlinarith only [ht0_ge4, ht0_lt5, hL_ge50]
          exact mul_le_mul ht2 hLt2 (sq_nonneg _) (by norm_num)
        have hL3_ge : 4050 * a ≤ L ^ 3 := by
          have : L ^ 3 = L * L ^ 2 := by ring
          nlinarith only [this, hL_ge50, hL2_ge, ha_pos]
        have h2 : 25 * L ^ 2 ≤ (L ^ 5 / 30) * ((1 / 5 : ℝ) * a⁻¹) := by
          have h3 : 3750 * a ≤ L ^ 3 := by linarith only [hL3_ge, ha_pos]
          have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ L ^ 2 * a⁻¹ by positivity)
          have hl : L ^ 2 * a⁻¹ * (3750 * a) = 3750 * L ^ 2 := by field_simp [ha_pos.ne']
          have hr : L ^ 2 * a⁻¹ * L ^ 3 = L ^ 5 * a⁻¹ := by ring
          linarith only [h4, hl, hr]
        exact le_trans h1 h2
      have hδL4_le : δ * L ^ 4 / 8 ≤ (L ^ 5 / 30) * ((3 / 4 : ℝ) * a⁻¹) := by
        have h1 : δ * 5 ≤ L * a⁻¹ := by
          dsimp only [δ]
          have : 9 * 5 ≤ 9 * b := by linarith only [hb_gt]
          have : 45 ≤ L := by linarith only [this, hL_ge9b]
          have hmul := mul_le_mul_of_nonneg_right this hainv_pos.le
          linarith only [hmul]
        have hL4_nn : 0 ≤ L ^ 4 := by positivity
        have h2 := mul_le_mul_of_nonneg_right h1 hL4_nn
        linarith only [h2, show L * a⁻¹ * L ^ 4 = L ^ 5 * a⁻¹ by ring]
      linarith only [hW_bds.2, hht0_le, hδL4_le, show (0 : ℝ) ≤ (L ^ 5 / 30) * a⁻¹ by positivity]
    have hcoeff : (Real.exp 1 - 41 * a⁻¹) * (1 + a⁻¹) ≤ Real.exp 1 * (1 - 14 * a⁻¹) := by
      have he272 := exp_one_bounds.2
      nlinarith only [he272, hainv_pos, sq_nonneg a⁻¹]
    have hL5_pos : 0 < L ^ 5 / 30 := by positivity
    have hR_pos : 0 ≤ Real.exp 1 - 41 * a⁻¹ := by
      have : 41 * a⁻¹ < 2 := by linarith only [hainv_lt]
      linarith only [exp_one_bounds.1, this]
    calc (Real.exp 1 - 41 * a⁻¹) * W
        ≤ (Real.exp 1 - 41 * a⁻¹) * ((L ^ 5 / 30) * (1 + a⁻¹)) :=
          mul_le_mul_of_nonneg_left hW_le hR_pos
      _ = (L ^ 5 / 30) * ((Real.exp 1 - 41 * a⁻¹) * (1 + a⁻¹)) := by ring
      _ ≤ (L ^ 5 / 30) * (Real.exp 1 * (1 - 14 * a⁻¹)) :=
          mul_le_mul_of_nonneg_left hcoeff hL5_pos.le
      _ = Real.exp 1 * (L ^ 5 / 30) * (1 - 14 * a⁻¹) := by ring
      _ ≤ _ := le_trans hNum_ge haux

/-! ### 4. Small-`n` Cutoff (`1 ≤ n ≤ 200`), Yao OB/MSSR Lower Bounds, and `obRand n` -/

/-- For `1 ≤ n ≤ 200`, `e - 60 * n^{-2/3} ≤ 1`, so trivial 1-point Yao adversaries suffice. -/
lemma exp_sub_c2_le_one_small_n {n : ℕ} (hn1 : 1 ≤ n) (hn200 : n ≤ 200) :
    Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_le200 : (n : ℝ) ≤ 200 := by exact_mod_cast hn200
  let a : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
  have ha_cube : a ^ 3 = (n : ℝ) ^ 2 := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hrpow_inv : (n : ℝ) ^ (-(2 : ℝ) / 3) = a⁻¹ := by
    dsimp only [a]; rw [show (-(2 : ℝ) / 3 : ℝ) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le]
  have ha_le : a ≤ 1500 / 43 := by
    by_contra hgt; push Not at hgt
    have h1 : (1500 / 43 : ℝ) ^ 3 < a ^ 3 := by
      have hsq : (1500 / 43 : ℝ) ^ 2 < a ^ 2 := by nlinarith only [hgt]
      have : a ^ 3 = a * a ^ 2 := by ring
      nlinarith only [this, hgt, hsq]
    have h2 : (n : ℝ) ^ 2 ≤ 40000 := by nlinarith only [hn_pos, hn_le200]
    linarith only [ha_cube, h1, h2]
  have hinv_ge : (43 / 1500 : ℝ) ≤ a⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) ha_pos]; linarith only [ha_le]
  rw [hrpow_inv]; unfold c2Rand
  linarith only [exp_one_bounds.2, hinv_ge]

/-- **Main Theorem 1 (Yao-Form Randomized Online-Bidding Lower Bound — All `n ≥ 1`):** -/
theorem mainThm1_lower_ob_yao {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : OBUniverse n, U.Valid ∧
      ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
        ∀ bids : List ℝ, ValidOBBids U bids →
          Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
            ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) := by
  by_cases h200 : n ≤ 200
  · let U : OBUniverse n := ⟨fun i => (i.val : ℝ) + 1⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let p : Fin n → ℝ := fun i => if i = i0 then 1 else 0
    refine ⟨U, ⟨fun _ => by positivity, fun i j hij => by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.2 hij; linarith⟩, p, ?_, ?_, ?_⟩
    · intro i; dsimp only [p]; split_ifs <;> norm_num
    · dsimp only [p]; simp
    · intro bids hbids
      have hsum : ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) =
          obBidCost bids (U.d i0) / U.d i0 := by
        dsimp only [p]; simp
      rw [hsum]
      have hge1 : 1 ≤ obBidCost bids (U.d i0) / U.d i0 := by
        have hd0 : 0 < U.d i0 := by dsimp only [U]; positivity
        rw [one_le_div hd0]
        exact le_obBidCost_of_exists_ge hbids.1 (hbids.2 i0)
      exact le_trans (exp_sub_c2_le_one_small_n hn h200) hge1
  · obtain ⟨U, hU, p, hp_nn, hp_sum, hyao⟩ := mainThm1_lower_ob_large_n (show 201 ≤ n by omega)
    refine ⟨U, hU, p, hp_nn, hp_sum, fun bids hbids => ?_⟩
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h41 : Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
        Real.exp 1 - 41 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by unfold c2Rand; linarith only [hrpow_nn]
    exact le_trans h41 (hyao bids hbids)

/-- **Main Theorem 1 (Yao-Form Randomized MSSR Lower Bound — All `n ≥ 1`, zero `ε`):** -/
theorem mainThm1_lower_mssr_yao {n : ℕ} (hn : 1 ≤ n) :
    ∃ I : MSSRInstance n, I.Valid ∧
      ∃ (p : Fin n → ℝ) (T : Fin n → ℝ),
        (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧ (∀ i, 0 < T i) ∧
        ∀ s : Schedule n, s.Valid →
          Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
            ∑ i : Fin n, p i * (algCost I s (T i) / optCost I (T i)) := by
  by_cases h200 : n ≤ 200
  · let i0 : Fin n := ⟨0, by omega⟩
    let p : Fin n → ℝ := fun i => if i = i0 then 1 else 0
    refine ⟨canonicalMSSRInst n, canonicalMSSRInst_valid n, p, fun _ => 1, ?_, ?_, fun _ => zero_lt_one, ?_⟩
    · intro i; dsimp only [p]; split_ifs <;> norm_num
    · dsimp only [p]; simp
    · intro s hs
      have hsum : ∑ i : Fin n, p i * (algCost (canonicalMSSRInst n) s 1 / optCost (canonicalMSSRInst n) 1) =
          algCost (canonicalMSSRInst n) s 1 / optCost (canonicalMSSRInst n) 1 := by
        dsimp only [p]; simp
      rw [hsum]
      have hopt_pos : 0 < optCost (canonicalMSSRInst n) 1 :=
        optCost_pos (canonicalMSSRInst_valid n) zero_lt_one
      have hge1 : 1 ≤ algCost (canonicalMSSRInst n) s 1 / optCost (canonicalMSSRInst n) 1 := by
        rw [one_le_div hopt_pos]
        exact optCost_le_algCost (canonicalMSSRInst_valid n) hs zero_le_one
      exact le_trans (exp_sub_c2_le_one_small_n hn h200) hge1
  · have hn201 : 201 ≤ n := by omega
    have hn_pos_nat : 0 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos_nat
    obtain ⟨U, hU, p, hp_nn, hp_sum, hyao⟩ := mainThm1_lower_ob_large_n hn201
    let M : ℝ := 2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn_pos_nat⟩
    have hd0 : 0 < U.d ⟨0, hn_pos_nat⟩ := hU.1 ⟨0, hn_pos_nat⟩
    have hsum_ge : U.d ⟨0, hn_pos_nat⟩ ≤ ∑ j : Fin n, U.d j :=
      Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ _)
    have hM_ge2 : 2 ≤ M := by dsimp only [M]; rw [le_div_iff₀ hd0]; linarith only [hsum_ge]
    have hM_pos : 0 < M := by linarith only [hM_ge2]
    let eps : ℝ := (n : ℝ) ^ (-(2 : ℝ) / 3)
    have heps_pos : 0 < eps := Real.rpow_pos_of_pos hn_pos _
    have heps_lt1 : eps < 1 := by
      dsimp only [eps]
      have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by norm_num)
    let lam : ℝ := eps / M
    have hlam_pos : 0 < lam := div_pos heps_pos hM_pos
    have hlamM_eq : lam * M = eps := by dsimp only [lam]; field_simp [hM_pos.ne']
    have hlamM_lt1 : lam * M < 1 := by rw [hlamM_eq]; exact heps_lt1
    have hlam_lt1 : lam < 1 := by nlinarith only [hM_ge2, hlam_pos, hlamM_lt1]
    let I : MSSRInstance n := scaleSepInst U lam
    have hI : I.Valid := scaleSepInst_valid hU hlam_pos hlam_lt1
    let T : Fin n → ℝ := fun i => M * U.d i / lam ^ i.val
    refine ⟨I, hI, p, T, hp_nn, hp_sum, ?_, ?_⟩
    · intro i; have := hU.1 i; dsimp only [T]; positivity
    · intro s hs
      have hterm : ∀ i : Fin n,
          (1 / (1 + eps)) * (obBidCost (bidsOfSchedule U hn_pos_nat s) (U.d i) / U.d i) ≤
            algCost I s (T i) / optCost I (T i) := by
        intro i
        have hsp := scaleSep_pointwise_embedding hn_pos_nat hU hlam_pos hlamM_lt1 s hs i
        have hopt_pos : 0 < optCost I (T i) := optCost_pos hI hsp.1
        have hdi_pos : 0 < U.d i := hU.1 i
        have h1eps_pos : 0 < 1 + eps := by linarith only [heps_pos]
        have hopt_le : optCost I (T i) ≤ (1 + eps) * U.d i := by
          have h1 : optCost I (T i) ≤ (1 + M * lam) * U.d i := hsp.2.1
          have hml : M * lam = eps := by linarith only [hlamM_eq, show M * lam = lam * M by ring]
          rw [hml] at h1; exact h1
        have hbid_nn : 0 ≤ obBidCost (bidsOfSchedule U hn_pos_nat s) (U.d i) :=
          obBidCost_nonneg (bidsOfSchedule_valid hU hn_pos_nat s).1 _
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (mul_pos h1eps_pos hdi_pos) hopt_pos]
        calc obBidCost (bidsOfSchedule U hn_pos_nat s) (U.d i) * optCost I (T i)
            ≤ obBidCost (bidsOfSchedule U hn_pos_nat s) (U.d i) * ((1 + eps) * U.d i) :=
              mul_le_mul_of_nonneg_left hopt_le hbid_nn
          _ ≤ algCost I s (T i) * ((1 + eps) * U.d i) :=
              mul_le_mul_of_nonneg_right hsp.2.2 (mul_pos h1eps_pos hdi_pos).le
      have hsum_ge_ob : (1 / (1 + eps)) *
          ∑ i : Fin n, p i * (obBidCost (bidsOfSchedule U hn_pos_nat s) (U.d i) / U.d i) ≤
          ∑ i : Fin n, p i * (algCost I s (T i) / optCost I (T i)) := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
        have := mul_le_mul_of_nonneg_left (hterm i) (hp_nn i)
        linarith only [this, show 1 / (1 + eps) * (p i * (obBidCost (bidsOfSchedule U hn_pos_nat s) (U.d i) / U.d i)) =
          p i * (1 / (1 + eps) * (obBidCost (bidsOfSchedule U hn_pos_nat s) (U.d i) / U.d i)) by ring]
      have hob_ge := hyao (bidsOfSchedule U hn_pos_nat s) (bidsOfSchedule_valid hU hn_pos_nat s)
      have h1eps_pos : 0 < 1 + eps := by linarith only [heps_pos]
      have hratio : Real.exp 1 - c2Rand * eps ≤ (1 / (1 + eps)) * (Real.exp 1 - 41 * eps) := by
        rw [one_div_mul_eq_div, le_div_iff₀ h1eps_pos]
        unfold c2Rand
        have he272 := exp_one_bounds.2
        nlinarith only [he272, heps_pos, sq_nonneg eps]
      exact le_trans hratio (le_trans (mul_le_mul_of_nonneg_left hob_ge (by positivity)) hsum_ge_ob)

/-- **Main Theorem 1 (Worst-Case Online-Bidding Lower Bound — All `n ≥ 1`):**
`e - c₂ n^{-2/3} ≤ OB_n^{rand}`. -/
theorem obRand_ge_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ obRand n := by
  obtain ⟨U, hU, p, hp_nn, hp_sum, hyao⟩ := mainThm1_lower_ob_yao hn
  have hn_pos : 0 < n := by omega
  have hU_ge : Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ obRandUniv U := by
    unfold obRandUniv
    apply le_csInf (obRandUniv_nonempty hn_pos hU)
    rintro R ⟨μ, hμ_val, hμ_comp⟩
    have h1 : Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
        ∑ j : Fin μ.m, μ.weights j *
          ∑ i : Fin n, p i * (obBidCost (μ.bids j) (U.d i) / U.d i) := by
      calc Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3)
          = (∑ j : Fin μ.m, μ.weights j) * (Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
            rw [hμ_val.2.1, one_mul]
        _ = ∑ j : Fin μ.m, μ.weights j * (Real.exp 1 - c2Rand * (n : ℝ) ^ (-(2 : ℝ) / 3)) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin μ.m, μ.weights j *
              ∑ i : Fin n, p i * (obBidCost (μ.bids j) (U.d i) / U.d i) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
              (hyao (μ.bids j) (hμ_val.2.2 j)) (hμ_val.1 j))
    have hswap : ∑ j : Fin μ.m, μ.weights j *
          ∑ i : Fin n, p i * (obBidCost (μ.bids j) (U.d i) / U.d i) =
        ∑ i : Fin n, p i * (randOBCost μ (U.d i) / U.d i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      unfold randOBCost
      simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have h2 : ∑ i : Fin n, p i * (randOBCost μ (U.d i) / U.d i) ≤ R := by
      calc ∑ i : Fin n, p i * (randOBCost μ (U.d i) / U.d i)
          ≤ ∑ i : Fin n, p i * R := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left _ (hp_nn i)
            rw [div_le_iff₀ (hU.1 i)]
            exact hμ_comp i
        _ = (∑ i : Fin n, p i) * R := (Finset.sum_mul _ _ _).symm
        _ = R := by rw [hp_sum, one_mul]
    linarith only [h1, hswap, h2]
  exact le_trans hU_ge (le_csSup (obRand_bddAbove hn) ⟨U, hU, rfl⟩)

end MultislopeSki

end
