module

public import MultislopeSki.DetOBSpec
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 10: Universal Deterministic Spectral Structure (`MultislopeSki/DetStructure.lean`)

Proves Main Theorem 4 (`MainTheorem4Spec`), establishing universal deterministic spectral
structure toward Meng's Conjecture 7.1 (`arXiv:2612.13287v1`, §7, p. 25):
1. Tree-depth infrastructure (`catalanDepth`) and `cMatrix` row evaluation (`cAncSum`).
2. Universal tree-depth spectral upper bounds for ALL `m ≥ 1` and ALL Catalan tables `p ∈ T_m`:
   - `spectralRadius (bMatrix m p) ≤ 4 * (Real.cos (Real.pi / (L + 3))) ^ 2`,
   - `1 + spectralRadius (cMatrix m p) ≤ 4 * (Real.cos (Real.pi / (L + 4))) ^ 2`,
   where `L = catalanDepth p (m - 1)`.
3. Primitivity and Wielandt monotone Perron–Frobenius for `cMatrix m p`, unsigned nonnegative
   3-term elimination matrices `mMatrixB m p R` and `mMatrixC m p R` (`m ≥ 2`), monotone positive
   Perron vectors satisfying `x ≤ M_p x`, and `1 ≤ ρ(M_p)` Collatz–Wielandt reductions.
4. Sharp uniform `(1/2) m^{-2/3}` spectral gap `4 - ρ(B_{p_{m,K}}) ≥ (1/2) m^{-2/3}` for every
   constant-lag-`K` table `constLagTable m K` (`m ≥ 1, K ≥ 1`), combining the exponential CW bound
   `4 - ρ ≥ 1 / K` with the universal tree-depth bound.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Tree-Depth Infrastructure (`catalanDepth`) and `cMatrix` Row Evaluation -/

lemma catalanDepthAux_fuel_indep {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∀ (idx fuel₁ fuel₂ : ℕ), idx < m → idx ≤ fuel₁ → idx ≤ fuel₂ →
      catalanDepthAux p fuel₁ idx = catalanDepthAux p fuel₂ idx := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro fuel₁ fuel₂ him hf1 hf2
    cases idx with
    | zero => cases fuel₁ <;> cases fuel₂ <;> simp [catalanDepthAux]
    | succ c =>
      cases fuel₁ with
      | zero => omega
      | succ f1 =>
        cases fuel₂ with
        | zero => omega
        | succ f2 =>
          simp only [catalanDepthAux]
          have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) him
          rw [ih (p (c + 1)) hplt f1 f2 (lt_trans hplt him) (by omega) (by omega)]

lemma catalanDepth_zero (p : ℕ → ℕ) : catalanDepth p 0 = 0 := rfl

lemma catalanDepth_succ {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {idx : ℕ} (h1 : 1 ≤ idx) (him : idx < m) :
    catalanDepth p idx = catalanDepth p (p idx) + 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, idx = c + 1 := ⟨idx - 1, by omega⟩
  unfold catalanDepth
  simp only [catalanDepthAux]
  have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) him
  rw [catalanDepthAux_fuel_indep hp (p (c + 1)) c (p (c + 1)) (lt_trans hplt him) (by omega) le_rfl]

lemma catalanDepth_mono {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∀ (j : ℕ), j < m → ∀ (i : ℕ), i ≤ j →
      catalanDepth p i ≤ catalanDepth p j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm i hij
    cases i with
    | zero => rw [catalanDepth_zero]; exact Nat.zero_le _
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [catalanDepth_succ hp (by omega) (lt_of_le_of_lt hij hjm),
            catalanDepth_succ hp (by omega) hjm]
        have hp_le : p (i' + 1) ≤ p (j' + 1) := hp.2.2.2.2 (i' + 1) (j' + 1) hij hjm.le
        have hpj_lt : p (j' + 1) < j' + 1 := hp.2.2.2.1 (j' + 1) (by omega) hjm
        have hrec := ih (p (j' + 1)) hpj_lt (lt_trans hpj_lt hjm) (p (i' + 1)) hp_le
        omega

lemma catalanDepth_le_last {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {i : ℕ} (hi : i < m) : catalanDepth p i ≤ catalanDepth p (m - 1) :=
  catalanDepth_mono hp (m - 1) (by have := hp.1; omega) i (by omega)

lemma catalanDepth_q_le {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {i : ℕ} (hi : i < m) :
    catalanDepth p (catalanQ p m i - 1) ≤ min (catalanDepth p i + 1) (catalanDepth p (m - 1)) := by
  obtain ⟨hq1, hq2, _, hq4⟩ := catalanQ_spec hp hi
  refine le_min ?_ (catalanDepth_le_last hp (by omega))
  by_cases hqeq : catalanQ p m i - 1 = 0
  · rw [hqeq, catalanDepth_zero]; omega
  · have hqlt : catalanQ p m i - 1 < catalanQ p m i := by omega
    have hple : p (catalanQ p m i - 1) ≤ i := hq4 (catalanQ p m i - 1) (by omega) hqlt
    rw [catalanDepth_succ hp (by omega) (by omega)]
    have := catalanDepth_mono hp i hi (p (catalanQ p m i - 1)) hple
    omega

/-- Ancestor sum on the `y`-block (`r ≥ m`) of a `(2m - 1)`-vector matching `cMatrix m p`. -/
def cAncSum {m : ℕ} (p : ℕ → ℕ) (w : Fin (2 * m - 1) → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, cur =>
    (if h : m + (cur - 1) < 2 * m - 1 then w ⟨m + (cur - 1), h⟩ else 0) +
      cAncSum p w fuel (p cur)

lemma cAncSum_fuel_indep {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    (w : Fin (2 * m - 1) → ℝ) :
    ∀ (cur fuel₁ fuel₂ : ℕ), cur < m → cur ≤ fuel₁ → cur ≤ fuel₂ →
      cAncSum p w fuel₁ cur = cAncSum p w fuel₂ cur := by
  intro cur
  induction cur using Nat.strong_induction_on with
  | ind cur ih =>
    intro fuel₁ fuel₂ hcm hf1 hf2
    cases cur with
    | zero => cases fuel₁ <;> cases fuel₂ <;> simp [cAncSum]
    | succ c =>
      cases fuel₁ with
      | zero => omega
      | succ f1 =>
        cases fuel₂ with
        | zero => omega
        | succ f2 =>
          simp only [cAncSum]
          have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hcm
          rw [ih (p (c + 1)) hplt f1 f2 (lt_trans hplt hcm) (by omega) (by omega)]

lemma cAncSum_zero {m : ℕ} (p : ℕ → ℕ) (w : Fin (2 * m - 1) → ℝ) : cAncSum p w 0 0 = 0 := rfl

lemma cAncSum_succ {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) (w : Fin (2 * m - 1) → ℝ)
    {c : ℕ} (hc : c + 1 < m) :
    cAncSum p w (c + 1) (c + 1) =
      w ⟨m + c, by omega⟩ + cAncSum p w (p (c + 1)) (p (c + 1)) := by
  simp only [cAncSum, Nat.add_sub_cancel, show m + c < 2 * m - 1 by omega, ↓reduceDIte]
  have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hc
  rw [cAncSum_fuel_indep hp w (p (c + 1)) c (p (c + 1)) (lt_trans hplt hc) (by omega) le_rfl]

lemma cAncSum_nonneg {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {w : Fin (2 * m - 1) → ℝ} (hw : ∀ r, 0 ≤ w r) :
    ∀ (cur : ℕ), cur < m → 0 ≤ cAncSum p w cur cur := by
  intro cur
  induction cur using Nat.strong_induction_on with
  | ind cur ih =>
    intro hcm
    cases cur with
    | zero => exact le_rfl
    | succ c =>
      rw [cAncSum_succ hp w hcm]
      have hplt := hp.2.2.2.1 (c + 1) (by omega) hcm
      linarith [hw ⟨m + c, by omega⟩, ih (p (c + 1)) hplt (lt_trans hplt hcm)]

lemma sum_ancestorHit_cMatrix {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    (w : Fin (2 * m - 1) → ℝ) :
    ∀ (cur : ℕ), cur < m →
      ∑ k : Fin (2 * m - 1),
        (if k.val < m then (0 : ℝ) else ancestorHit p (k.val - m) cur cur) * w k =
        cAncSum p w cur cur := by
  intro cur
  induction cur using Nat.strong_induction_on with
  | ind cur ih =>
    intro hcm
    cases cur with
    | zero =>
      rw [cAncSum_zero]
      apply Finset.sum_eq_zero; intro k _; split_ifs <;> simp [ancestorHit]
    | succ c =>
      have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hcm
      rw [cAncSum_succ hp w hcm]
      have hterm : ∀ k : Fin (2 * m - 1),
          (if k.val < m then (0 : ℝ) else ancestorHit p (k.val - m) (c + 1) (c + 1)) * w k =
            (if ¬ k.val < m ∧ c = k.val - m then w k else 0) +
            (if k.val < m then (0 : ℝ)
              else ancestorHit p (k.val - m) (p (c + 1)) (p (c + 1))) * w k := by
        intro k
        by_cases hkm : k.val < m
        · simp [hkm]
        · simp only [hkm, ↓reduceIte, not_false_eq_true, true_and, ancestorHit, Nat.add_sub_cancel]
          rw [ancestorHit_fuel_indep hp (k.val - m) (p (c + 1)) c (p (c + 1))
            (lt_trans hplt hcm) (by omega) le_rfl]
          split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨m + c, by omega⟩]
        · have h1 : ¬ m + c < m := by omega
          have h2 : m + c - m = c := by omega
          simp only [h1, not_false_eq_true, h2, true_and, ↓reduceIte]
        · intro k _ hne
          have hnot : ¬ (¬ k.val < m ∧ c = k.val - m) := by
            rintro ⟨hge, heq⟩
            exact hne (Fin.ext (by change k.val = m + c; omega))
          simp only [hnot, ↓reduceIte]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · exact ih (p (c + 1)) hplt (lt_trans hplt hcm)

lemma cMatrix_nonneg {m : ℕ} (p : ℕ → ℕ) (r k : Fin (2 * m - 1)) : 0 ≤ cMatrix m p r k := by
  unfold cMatrix; simp only [Matrix.of_apply]
  split_ifs
  · norm_num
  · norm_num
  · exact ancestorHit_nonneg p (k.val - m) r.val r.val
  · norm_num
  · norm_num
  · exact ancestorHit_nonneg p (k.val - m) (p (r.val - m + 1)) (p (r.val - m + 1))

/-- Exact top-block row evaluation of `cMatrix m p` (`r.val < m`). -/
lemma cMatrix_mulVec_top {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    (w : Fin (2 * m - 1) → ℝ) (r : Fin (2 * m - 1)) (hr : r.val < m) :
    ((cMatrix m p).mulVec w) r =
      w ⟨catalanQ p m r.val - 1, by
          obtain ⟨h1, h2, _, _⟩ := catalanQ_spec hp hr; omega⟩ +
        cAncSum p w r.val r.val := by
  unfold Matrix.mulVec dotProduct cMatrix
  simp only [Matrix.of_apply, hr, ↓reduceIte]
  have hsplit : ∀ k : Fin (2 * m - 1),
      (if k.val < m then (if catalanQ p m r.val - 1 = k.val then (1 : ℝ) else 0)
        else ancestorHit p (k.val - m) r.val r.val) * w k =
      (if k.val < m ∧ catalanQ p m r.val - 1 = k.val then w k else 0) +
      (if k.val < m then (0 : ℝ) else ancestorHit p (k.val - m) r.val r.val) * w k := by
    intro k; by_cases hkm : k.val < m
    · simp only [hkm, ↓reduceIte, true_and, zero_mul, add_zero]; split_ifs <;> ring
    · simp [hkm]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_ancestorHit_cMatrix hp w r.val hr]
  congr 1
  obtain ⟨h1, h2, _, _⟩ := catalanQ_spec hp hr
  rw [Finset.sum_eq_single ⟨catalanQ p m r.val - 1, by omega⟩]
  · simp [show catalanQ p m r.val - 1 < m by omega]
  · intro k _ hne
    have hnot : ¬ (k.val < m ∧ catalanQ p m r.val - 1 = k.val) := by
      rintro ⟨_, heq⟩; exact hne (Fin.ext (by change k.val = catalanQ p m r.val - 1; omega))
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Exact bottom-block row evaluation of `cMatrix m p` (`m ≤ r.val < 2m - 1`). -/
lemma cMatrix_mulVec_bot {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    (w : Fin (2 * m - 1) → ℝ) (r : Fin (2 * m - 1)) (hr : ¬ r.val < m) :
    ((cMatrix m p).mulVec w) r =
      w ⟨r.val - m, by have := r.isLt; omega⟩ +
        cAncSum p w (p (r.val - m + 1)) (p (r.val - m + 1)) := by
  have hrlt : r.val - m + 1 < m := by have := r.isLt; omega
  have hplt : p (r.val - m + 1) < m :=
    lt_trans (hp.2.2.2.1 (r.val - m + 1) (by omega) hrlt) hrlt
  unfold Matrix.mulVec dotProduct cMatrix
  simp only [Matrix.of_apply, hr, ↓reduceIte]
  have hsplit : ∀ k : Fin (2 * m - 1),
      (if k.val < m then (if r.val - m = k.val then (1 : ℝ) else 0)
        else ancestorHit p (k.val - m) (p (r.val - m + 1)) (p (r.val - m + 1))) * w k =
      (if k.val < m ∧ r.val - m = k.val then w k else 0) +
      (if k.val < m then (0 : ℝ)
        else ancestorHit p (k.val - m) (p (r.val - m + 1)) (p (r.val - m + 1))) * w k := by
    intro k; by_cases hkm : k.val < m
    · simp only [hkm, ↓reduceIte, true_and, zero_mul, add_zero]; split_ifs <;> ring
    · simp [hkm]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_ancestorHit_cMatrix hp w _ hplt]
  congr 1
  rw [Finset.sum_eq_single ⟨r.val - m, by have := r.isLt; omega⟩]
  · simp [show r.val - m < m by omega]
  · intro k _ hne
    have hnot : ¬ (k.val < m ∧ r.val - m = k.val) := by
      rintro ⟨_, heq⟩; exact hne (Fin.ext (by change k.val = r.val - m; omega))
    simp [hnot]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ### 2. Universal Tree-Depth Spectral Upper Bounds for `B_p` and `C_p` -/

private lemma trig_recurrence_step (θ : ℝ) (c : ℝ) (d : ℕ) :
    4 * (Real.cos θ) ^ 2 * ((2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + c) * θ)) +
      (2 * Real.cos θ) ^ (d + 2) * Real.sin (((d : ℝ) + (c + 2)) * θ) =
    4 * (Real.cos θ) ^ 2 * ((2 * Real.cos θ) ^ (d + 1) * Real.sin (((d : ℝ) + (c + 1)) * θ)) := by
  have hsin : Real.sin (((d : ℝ) + c) * θ) + Real.sin (((d : ℝ) + (c + 2)) * θ) =
      2 * Real.cos θ * Real.sin (((d : ℝ) + (c + 1)) * θ) := by
    have h1 : ((d : ℝ) + c) * θ = ((d : ℝ) + (c + 1)) * θ - θ := by ring
    have h2 : ((d : ℝ) + (c + 2)) * θ = ((d : ℝ) + (c + 1)) * θ + θ := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]; ring
  have hlhs : 4 * (Real.cos θ) ^ 2 * ((2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + c) * θ)) +
      (2 * Real.cos θ) ^ (d + 2) * Real.sin (((d : ℝ) + (c + 2)) * θ) =
      4 * (Real.cos θ) ^ 2 * (2 * Real.cos θ) ^ d *
        (Real.sin (((d : ℝ) + c) * θ) + Real.sin (((d : ℝ) + (c + 2)) * θ)) := by
    rw [pow_add]; ring
  rw [hlhs, hsin, pow_succ]; ring

private lemma trig_diff_step (θ : ℝ) (c : ℝ) (d : ℕ) :
    (2 * Real.cos θ) ^ (d + 1) * Real.sin (((d : ℝ) + (c + 1)) * θ) -
      (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + c) * θ) =
    (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + (c + 2)) * θ) := by
  have hsin : 2 * Real.cos θ * Real.sin (((d : ℝ) + (c + 1)) * θ) -
      Real.sin (((d : ℝ) + c) * θ) = Real.sin (((d : ℝ) + (c + 2)) * θ) := by
    have h1 : ((d : ℝ) + c) * θ = ((d : ℝ) + (c + 1)) * θ - θ := by ring
    have h2 : ((d : ℝ) + (c + 2)) * θ = ((d : ℝ) + (c + 1)) * θ + θ := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]; ring
  rw [pow_succ]
  calc (2 * Real.cos θ) ^ d * (2 * Real.cos θ) * Real.sin (((d : ℝ) + (c + 1)) * θ) -
        (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + c) * θ)
      = (2 * Real.cos θ) ^ d *
          (2 * Real.cos θ * Real.sin (((d : ℝ) + (c + 1)) * θ) - Real.sin (((d : ℝ) + c) * θ)) := by ring
    _ = (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + (c + 2)) * θ) := by rw [hsin]

/-- **Universal Tree-Depth Spectral Upper Bound for `B_p`:**
For every `m ≥ 1` and every Catalan table `p ∈ T_m`, with `L = catalanDepth p (m - 1)`,
`spectralRadius (bMatrix m p) ≤ 4 * (Real.cos (Real.pi / (L + 3))) ^ 2`. -/
theorem bMatrix_tree_depth_bound {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    spectralRadius (bMatrix m p) ≤
      4 * (Real.cos (Real.pi / ((catalanDepth p (m - 1) : ℝ) + 3))) ^ 2 := by
  set L := catalanDepth p (m - 1)
  set θ : ℝ := Real.pi / ((L : ℝ) + 3)
  set R : ℝ := 4 * (Real.cos θ) ^ 2
  have hL3_pos : (0 : ℝ) < (L : ℝ) + 3 := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hL3_pos
  have hθ_lt_half : θ < Real.pi / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ hL3_pos zero_lt_two]; nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_half⟩
  have hR_pos : 0 < R := by positivity
  let v : ℕ → ℝ := fun d => (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + 1) * θ)
  have hv_pos : ∀ d ≤ L, 0 < v d := by
    intro d hd
    apply mul_pos (pow_pos (by linarith) _)
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hd_lt : (d : ℝ) + 1 < (L : ℝ) + 3 := by
      have : (d : ℝ) ≤ (L : ℝ) := Nat.cast_le.2 hd; linarith
    dsimp only [θ]; rw [mul_div_assoc', div_lt_iff₀ hL3_pos]; nlinarith [Real.pi_pos]
  have hv_step : ∀ d ≤ L, v d ≤ v (d + 1) := by
    intro d hd
    have hdiff : v (d + 1) - v d = (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + 3) * θ) := by
      dsimp only [v]; rw [Nat.cast_add, Nat.cast_one]
      have := trig_diff_step θ 1 d
      convert this using 2 <;> ring_nf
    have hsin_nn : 0 ≤ Real.sin (((d : ℝ) + 3) * θ) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hd_le : (d : ℝ) + 3 ≤ (L : ℝ) + 3 := by
        have : (d : ℝ) ≤ (L : ℝ) := Nat.cast_le.2 hd; linarith
      dsimp only [θ]; rw [mul_div_assoc', div_le_iff₀ hL3_pos]; nlinarith [Real.pi_pos]
    have hpow_nn : 0 ≤ (2 * Real.cos θ) ^ d := by positivity
    nlinarith
  have hv_mono : ∀ a b, a ≤ b → b ≤ L + 1 → v a ≤ v b := by
    intro a b hab hb
    obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans (ih (by omega) (by omega)) (hv_step (a + k) (by omega))
  have hv_top_eq : v (L + 1) = v L := by
    have hdiff : v (L + 1) - v L = (2 * Real.cos θ) ^ L * Real.sin (((L : ℝ) + 3) * θ) := by
      dsimp only [v]; rw [Nat.cast_add, Nat.cast_one]
      have := trig_diff_step θ 1 L
      convert this using 2 <;> ring_nf
    have hpi : ((L : ℝ) + 3) * θ = Real.pi := mul_div_cancel₀ Real.pi hL3_pos.ne'
    rw [hpi, Real.sin_pi, mul_zero] at hdiff
    linarith
  have hsum_id : ∀ d : ℕ, (∑ r ∈ Finset.range d, v (r + 1)) + v (d + 1) = R * v d := by
    intro d
    induction d with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, Nat.cast_one,
        pow_zero, one_mul, v, R, pow_one]
      have h2 : ((1 : ℝ) + 1) * θ = 2 * θ := by ring
      rw [h2, Real.sin_two_mul]; ring
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have hrec : R * v d + v (d + 2) = R * v (d + 1) := by
        dsimp only [v, R]
        push_cast
        have := trig_recurrence_step θ 1 d
        convert this using 2 <;> ring_nf
      linarith
  let w : Fin m → ℝ := fun i => v (catalanDepth p i.val)
  have hw_pos : ∀ i : Fin m, 0 < w i := fun i => hv_pos _ (catalanDepth_le_last hp i.isLt)
  have hanc_le : ∀ c : ℕ, c < m →
      bAncSum p w c c ≤ ∑ r ∈ Finset.range (catalanDepth p c), v (r + 1) := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro hcm
      cases c with
      | zero => simp [bAncSum_zero, catalanDepth_zero]
      | succ c' =>
        rw [bAncSum_succ hp w hcm, catalanDepth_succ hp (by omega) hcm, Finset.sum_range_succ]
        have hplt := hp.2.2.2.1 (c' + 1) (by omega) hcm
        have hrec := ih (p (c' + 1)) hplt (lt_trans hplt hcm)
        have hdm : catalanDepth p c' ≤ catalanDepth p (c' + 1) :=
          catalanDepth_mono hp (c' + 1) hcm c' (by omega)
        have hdeq : catalanDepth p (c' + 1) = catalanDepth p (p (c' + 1)) + 1 :=
          catalanDepth_succ hp (by omega) hcm
        have hwc : w ⟨c', by omega⟩ ≤ v (catalanDepth p (p (c' + 1)) + 1) := by
          dsimp only [w]
          exact hv_mono _ _ (by omega) (by have := catalanDepth_le_last hp hcm; omega)
        linarith
  refine spectralRadius_le_of_cw hR_pos hw_pos fun i => ?_
  rw [bMatrix_mulVec_eq hp w i]
  have h1 := hanc_le i.val i.isLt
  have hq := catalanDepth_q_le hp i.isLt
  have hdi_le : catalanDepth p i.val ≤ L := catalanDepth_le_last hp i.isLt
  have h2 : w ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ ≤
      v (catalanDepth p i.val + 1) := by
    dsimp only [w]
    by_cases hltL : catalanDepth p i.val < L
    · exact hv_mono _ _ (le_trans hq (min_le_left _ _)) (by omega)
    · have hEqL : catalanDepth p i.val = L := by omega
      rw [hEqL, hv_top_eq]
      exact hv_mono _ _ (le_trans hq (min_le_right _ _)) (by omega)
  have h3 := hsum_id (catalanDepth p i.val)
  dsimp only [w] at h1 h2 ⊢
  linarith

/-- **Universal Tree-Depth Spectral Upper Bound for `C_p`:**
For every `m ≥ 1` and every Catalan table `p ∈ T_m`, with `L = catalanDepth p (m - 1)`,
`1 + spectralRadius (cMatrix m p) ≤ 4 * (Real.cos (Real.pi / (L + 4))) ^ 2`. -/
theorem cMatrix_tree_depth_bound {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    1 + spectralRadius (cMatrix m p) ≤
      4 * (Real.cos (Real.pi / ((catalanDepth p (m - 1) : ℝ) + 4))) ^ 2 := by
  set L := catalanDepth p (m - 1)
  set θ : ℝ := Real.pi / ((L : ℝ) + 4)
  set R : ℝ := 4 * (Real.cos θ) ^ 2
  set lam : ℝ := R - 1
  have hL4_pos : (0 : ℝ) < (L : ℝ) + 4 := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hL4_pos
  have hθ_le_q : θ ≤ Real.pi / 4 := by
    dsimp only [θ]; rw [div_le_div_iff₀ hL4_pos (by norm_num)]; nlinarith [Real.pi_pos]
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
    Real.antitoneOn_cos ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le_q
  have hcos_pos : 0 < Real.cos θ := by
    rw [Real.cos_pi_div_four] at hcos_ge; have : (0 : ℝ) < Real.sqrt 2 := by positivity
    linarith
  have hR_ge2 : 2 ≤ R := by
    rw [Real.cos_pi_div_four] at hcos_ge
    have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.cos θ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    dsimp only [R]; linarith
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  let U : ℕ → ℝ := fun d => (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + 2) * θ)
  have hU_pos : ∀ d ≤ L, 0 < U d := by
    intro d hd
    apply mul_pos (pow_pos (by linarith) _)
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have hd_lt : (d : ℝ) + 2 < (L : ℝ) + 4 := by
      have : (d : ℝ) ≤ (L : ℝ) := Nat.cast_le.2 hd; linarith
    dsimp only [θ]; rw [mul_div_assoc', div_lt_iff₀ hL4_pos]; nlinarith [Real.pi_pos]
  have hU_step : ∀ d ≤ L, U d ≤ U (d + 1) := by
    intro d hd
    have hdiff : U (d + 1) - U d = (2 * Real.cos θ) ^ d * Real.sin (((d : ℝ) + 4) * θ) := by
      dsimp only [U]; rw [Nat.cast_add, Nat.cast_one]
      have := trig_diff_step θ 2 d
      convert this using 2 <;> ring_nf
    have hsin_nn : 0 ≤ Real.sin (((d : ℝ) + 4) * θ) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hd_le : (d : ℝ) + 4 ≤ (L : ℝ) + 4 := by
        have : (d : ℝ) ≤ (L : ℝ) := Nat.cast_le.2 hd; linarith
      dsimp only [θ]; rw [mul_div_assoc', div_le_iff₀ hL4_pos]; nlinarith [Real.pi_pos]
    have hpow_nn : 0 ≤ (2 * Real.cos θ) ^ d := by positivity
    nlinarith
  have hU_mono : ∀ a b, a ≤ b → b ≤ L + 1 → U a ≤ U b := by
    intro a b hab hb
    obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans (ih (by omega) (by omega)) (hU_step (a + k) (by omega))
  have hU_top_eq : U (L + 1) = U L := by
    have hdiff : U (L + 1) - U L = (2 * Real.cos θ) ^ L * Real.sin (((L : ℝ) + 4) * θ) := by
      dsimp only [U]; rw [Nat.cast_add, Nat.cast_one]
      have := trig_diff_step θ 2 L
      convert this using 2 <;> ring_nf
    have hpi : ((L : ℝ) + 4) * θ = Real.pi := mul_div_cancel₀ Real.pi hL4_pos.ne'
    rw [hpi, Real.sin_pi, mul_zero] at hdiff
    linarith
  have hsum_id : ∀ d : ℕ, (∑ r ∈ Finset.range d, U r) + U (d + 1) = lam * U d := by
    intro d
    induction d with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, Nat.cast_one,
        pow_zero, one_mul, U, lam, R, pow_one]
      have h3 : ((1 : ℝ) + 2) * θ = 2 * θ + θ := by ring
      rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      have hsq := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have hrec : R * U d + U (d + 2) = R * U (d + 1) := by
        dsimp only [U, R]
        push_cast
        have := trig_recurrence_step θ 2 d
        convert this using 2 <;> ring_nf
      dsimp only [lam] at ih ⊢
      linarith
  let w : Fin (2 * m - 1) → ℝ := fun r =>
    if r.val < m then U (catalanDepth p r.val)
    else U (catalanDepth p (r.val - m + 1) - 1)
  have hw_pos : ∀ r : Fin (2 * m - 1), 0 < w r := by
    intro r; dsimp only [w]; split_ifs with hr
    · exact hU_pos _ (catalanDepth_le_last hp hr)
    · have hrlt : r.val - m + 1 < m := by have := r.isLt; omega
      exact hU_pos _ (le_trans (Nat.sub_le _ _) (catalanDepth_le_last hp hrlt))
  have hanc_eq : ∀ c : ℕ, c < m → cAncSum p w c c = ∑ r ∈ Finset.range (catalanDepth p c), U r := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro hcm
      cases c with
      | zero => simp [cAncSum_zero, catalanDepth_zero]
      | succ c' =>
        rw [cAncSum_succ hp w hcm, catalanDepth_succ hp (by omega) hcm, Finset.sum_range_succ]
        have hplt := hp.2.2.2.1 (c' + 1) (by omega) hcm
        rw [ih (p (c' + 1)) hplt (lt_trans hplt hcm)]
        have hnotlt : ¬ m + c' < m := by omega
        have hsub : m + c' - m + 1 = c' + 1 := by omega
        have hdeq : catalanDepth p (c' + 1) - 1 = catalanDepth p (p (c' + 1)) := by
          rw [catalanDepth_succ hp (by omega) hcm]; omega
        dsimp only [w]; simp only [hnotlt, ↓reduceIte, hsub, hdeq]
        ring
  have hle_lam : spectralRadius (cMatrix m p) ≤ lam := by
    refine spectralRadius_le_of_cw hlam_pos hw_pos fun r => ?_
    by_cases hr : r.val < m
    · rw [cMatrix_mulVec_top hp w r hr, hanc_eq r.val hr]
      have hq := catalanDepth_q_le hp hr
      have hdi_le : catalanDepth p r.val ≤ L := catalanDepth_le_last hp hr
      have hq_lt_m : catalanQ p m r.val - 1 < m := by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp hr; omega
      have htop_le : w ⟨catalanQ p m r.val - 1, by omega⟩ ≤ U (catalanDepth p r.val + 1) := by
        dsimp only [w]; simp only [hq_lt_m, ↓reduceIte]
        by_cases hltL : catalanDepth p r.val < L
        · exact hU_mono _ _ (le_trans hq (min_le_left _ _)) (by omega)
        · have hEqL : catalanDepth p r.val = L := by omega
          rw [hEqL, hU_top_eq]
          exact hU_mono _ _ (le_trans hq (min_le_right _ _)) (by omega)
      have hwr : w r = U (catalanDepth p r.val) := by dsimp only [w]; simp [hr]
      rw [hwr]
      linarith [hsum_id (catalanDepth p r.val)]
    · rw [cMatrix_mulVec_bot hp w r hr]
      have hrlt : r.val - m + 1 < m := by have := r.isLt; omega
      have hplt : p (r.val - m + 1) < m :=
        lt_trans (hp.2.2.2.1 (r.val - m + 1) (by omega) hrlt) hrlt
      rw [hanc_eq _ hplt]
      set d' := catalanDepth p (p (r.val - m + 1))
      have hd_succ : catalanDepth p (r.val - m + 1) = d' + 1 :=
        catalanDepth_succ hp (by omega) hrlt
      have hdm : catalanDepth p (r.val - m) ≤ d' + 1 := by
        rw [← hd_succ]; exact catalanDepth_mono hp (r.val - m + 1) hrlt (r.val - m) (by omega)
      have hbot_le : w ⟨r.val - m, by have := r.isLt; omega⟩ ≤ U (d' + 1) := by
        dsimp only [w]; simp only [show r.val - m < m by omega, ↓reduceIte]
        exact hU_mono _ _ hdm (by rw [← hd_succ]; exact le_trans (catalanDepth_le_last hp hrlt) (Nat.le_succ _))
      have hwr : w r = U d' := by
        dsimp only [w]; simp only [hr, ↓reduceIte, hd_succ, Nat.add_sub_cancel]
      rw [hwr]
      linarith [hsum_id d']
  dsimp only [lam] at hle_lam
  linarith

/-! ### 3. `cMatrix` Monotone Perron–Frobenius and Unsigned 3-Term Elimination Matrices -/

/-- Block monotonicity on `Fin (2 * m - 1)`: nondecreasing on top (`r < m`) and bottom (`m ≤ r`). -/
def BlockMono (m : ℕ) (w : Fin (2 * m - 1) → ℝ) : Prop :=
  (∀ i j : Fin (2 * m - 1), i.val < m → j.val < m → i.val ≤ j.val → w i ≤ w j) ∧
  (∀ i j : Fin (2 * m - 1), m ≤ i.val → m ≤ j.val → i.val ≤ j.val → w i ≤ w j)

private lemma cAncSum_mono {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {w : Fin (2 * m - 1) → ℝ} (hw_nn : ∀ r, 0 ≤ w r) (hw_bm : BlockMono m w) :
    ∀ (j : ℕ), j < m → ∀ (i : ℕ), i ≤ j → cAncSum p w i i ≤ cAncSum p w j j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm i hij
    cases i with
    | zero => rw [cAncSum_zero]; exact cAncSum_nonneg hp hw_nn j hjm
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [cAncSum_succ hp w (lt_of_le_of_lt hij hjm), cAncSum_succ hp w hjm]
        have hp_le := hp.2.2.2.2 (i' + 1) (j' + 1) hij hjm.le
        have hpj_lt := hp.2.2.2.1 (j' + 1) (by omega) hjm
        have h1 := ih (p (j' + 1)) hpj_lt (lt_trans hpj_lt hjm) (p (i' + 1)) hp_le
        have h2 : w ⟨m + i', by omega⟩ ≤ w ⟨m + j', by omega⟩ :=
          hw_bm.2 ⟨m + i', by omega⟩ ⟨m + j', by omega⟩ (by simp) (by simp) (by simp; omega)
        linarith

private lemma cMatrix_mulVec_blockMono {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {w : Fin (2 * m - 1) → ℝ} (hw_nn : ∀ r, 0 ≤ w r) (hw_bm : BlockMono m w) :
    BlockMono m ((cMatrix m p).mulVec w) := by
  constructor
  · intro i j hi hj hij
    rw [cMatrix_mulVec_top hp w i hi, cMatrix_mulVec_top hp w j hj]
    have h1 := cAncSum_mono hp hw_nn hw_bm j.val hj i.val hij
    have hq := catalanQ_mono hp hij hj
    obtain ⟨_, hqi2, _, _⟩ := catalanQ_spec hp hi
    obtain ⟨_, hqj2, _, _⟩ := catalanQ_spec hp hj
    have h2 : w ⟨catalanQ p m i.val - 1, by omega⟩ ≤ w ⟨catalanQ p m j.val - 1, by omega⟩ :=
      hw_bm.1 ⟨catalanQ p m i.val - 1, by omega⟩ ⟨catalanQ p m j.val - 1, by omega⟩
        (by simp; omega) (by simp; omega) (by simp; omega)
    linarith
  · intro i j hi hj hij
    have hni : ¬ i.val < m := by omega
    have hnj : ¬ j.val < m := by omega
    rw [cMatrix_mulVec_bot hp w i hni, cMatrix_mulVec_bot hp w j hnj]
    have hi1 : i.val - m + 1 < m := by have := i.isLt; omega
    have hj1 : j.val - m + 1 < m := by have := j.isLt; omega
    have hp_le := hp.2.2.2.2 (i.val - m + 1) (j.val - m + 1) (by omega) hj1.le
    have hpj_lt := lt_trans (hp.2.2.2.1 (j.val - m + 1) (by omega) hj1) hj1
    have h1 := cAncSum_mono hp hw_nn hw_bm (p (j.val - m + 1)) hpj_lt (p (i.val - m + 1)) hp_le
    have h2 : w ⟨i.val - m, by omega⟩ ≤ w ⟨j.val - m, by omega⟩ :=
      hw_bm.1 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
    linarith

/-- Primitivity of `cMatrix m p`: every entry of `(cMatrix m p) ^ (3 * m)` is strictly positive. -/
lemma cMatrix_primitive {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∀ r k : Fin (2 * m - 1), 0 < ((cMatrix m p) ^ (3 * m)) r k := by
  let M := cMatrix m p
  have hM_nn : ∀ r k, 0 ≤ M r k := cMatrix_nonneg p
  let top : Fin (2 * m - 1) := ⟨m - 1, by have := hp.1; omega⟩
  have hloop : 1 ≤ M top top := by
    unfold M cMatrix; simp only [Matrix.of_apply, top, show m - 1 < m by have := hp.1; omega, ↓reduceIte]
    rw [catalanQ_last hp]; simp
  have hup_top : ∀ r : Fin (2 * m - 1), r.val + 1 < m →
      ∃ u : Fin (2 * m - 1), u.val < m ∧ r.val + 1 ≤ u.val ∧ 1 ≤ M r u := by
    intro r hr
    obtain ⟨hq1, hq2, _, _⟩ := catalanQ_spec hp (i := r.val) (by omega)
    have hqgt := catalanQ_gt_succ_of_lt hp hr
    refine ⟨⟨catalanQ p m r.val - 1, by omega⟩, by simp; omega, by simp; omega, ?_⟩
    unfold M cMatrix; simp only [Matrix.of_apply, show r.val < m by omega,
      show catalanQ p m r.val - 1 < m by omega, ↓reduceIte]; norm_num
  have hbot_to_top : ∀ r : Fin (2 * m - 1), ¬ r.val < m →
      1 ≤ M r ⟨r.val - m, by have := r.isLt; omega⟩ := by
    intro r hr
    unfold M cMatrix
    simp only [Matrix.of_apply, hr, show r.val - m < m by have := r.isLt; omega, ↓reduceIte]; norm_num
  have htop_to_bot : ∀ j : ℕ, (hj : j + 1 < m) →
      1 ≤ M ⟨j + 1, by omega⟩ ⟨m + j, by omega⟩ := by
    intro j hj
    unfold M cMatrix
    simp only [Matrix.of_apply, show j + 1 < m by omega, show ¬ m + j < m by omega, ↓reduceIte]
    have hsub : m + j - m = j := by omega
    rw [hsub]; simp only [ancestorHit, Nat.add_sub_cancel, ↓reduceIte]
    linarith [ancestorHit_nonneg p j j (p (j + 1))]
  let distTo (r : Fin (2 * m - 1)) : ℕ :=
    if r.val < m then m - 1 - r.val else m - (r.val - m)
  have hreach_top : ∀ (t : ℕ) (r : Fin (2 * m - 1)), distTo r ≤ t → 0 < (M ^ t) r top := by
    intro t; induction t with
    | zero =>
      intro r hr
      have hrt : r = top := by
        apply Fin.ext; dsimp only [distTo, top] at hr ⊢
        split_ifs at hr with h <;> (have := r.isLt; omega)
      subst hrt; simp [pow_zero]
    | succ t ih =>
      intro r hr
      rw [pow_succ', Matrix.mul_apply]
      by_cases hlt : r.val < m
      · by_cases hlt1 : r.val + 1 < m
        · obtain ⟨u, hum, hug, hMru⟩ := hup_top r hlt1
          have hdu : distTo u ≤ t := by dsimp only [distTo] at hr ⊢; simp only [hlt, hum, ↓reduceIte] at hr ⊢; omega
          have hterm : 0 < M r u * (M ^ t) u top := mul_pos (by linarith) (ih u hdu)
          exact lt_of_lt_of_le hterm (Finset.single_le_sum
            (fun s _ => mul_nonneg (hM_nn r s) (matrix_pow_nonneg hM_nn t s top)) (Finset.mem_univ u))
        · have hrt : r = top := Fin.ext (by simp [top]; omega)
          subst hrt
          have hdt : distTo top ≤ t := by dsimp only [distTo, top]; simp [show m - 1 < m by have := hp.1; omega]
          have hterm : 0 < M top top * (M ^ t) top top := mul_pos (by linarith) (ih top hdt)
          exact lt_of_lt_of_le hterm (Finset.single_le_sum
            (fun s _ => mul_nonneg (hM_nn top s) (matrix_pow_nonneg hM_nn t s top)) (Finset.mem_univ top))
      · let u : Fin (2 * m - 1) := ⟨r.val - m, by have := r.isLt; omega⟩
        have hdu : distTo u ≤ t := by
          dsimp only [distTo, u] at hr ⊢
          have hum : r.val - m < m := by have := r.isLt; omega
          simp only [hlt, hum, ↓reduceIte] at hr ⊢; omega
        have hterm : 0 < M r u * (M ^ t) u top := mul_pos (by linarith [hbot_to_top r hlt]) (ih u hdu)
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun s _ => mul_nonneg (hM_nn r s) (matrix_pow_nonneg hM_nn t s top)) (Finset.mem_univ u))
  let distFrom (k : Fin (2 * m - 1)) : ℕ :=
    if k.val < m then 2 * (m - 1 - k.val) else 2 * (m - 1 - (k.val - m)) - 1
  have hfrom_top : ∀ (t : ℕ) (k : Fin (2 * m - 1)), distFrom k ≤ t → 0 < (M ^ t) top k := by
    intro t; induction t with
    | zero =>
      intro k hk
      have hkt : k = top := by
        apply Fin.ext; dsimp only [distFrom, top] at hk ⊢
        split_ifs at hk with h <;> (have := k.isLt; omega)
      subst hkt; simp [pow_zero]
    | succ t ih =>
      intro k hk
      by_cases hle : distFrom k ≤ t
      · rw [pow_succ', Matrix.mul_apply]
        have hterm : 0 < M top top * (M ^ t) top k := mul_pos (by linarith) (ih k hle)
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun s _ => mul_nonneg (hM_nn top s) (matrix_pow_nonneg hM_nn t s k)) (Finset.mem_univ top))
      · rw [pow_succ, Matrix.mul_apply]
        by_cases hkm : k.val < m
        · have hk1 : k.val + 1 < m := by dsimp only [distFrom] at hle; simp only [hkm, ↓reduceIte] at hle; omega
          let pred : Fin (2 * m - 1) := ⟨m + k.val, by omega⟩
          have hdp : distFrom pred ≤ t := by
            dsimp only [distFrom, pred] at hk ⊢
            simp only [hkm, show ¬ m + k.val < m by omega, ↓reduceIte] at hk ⊢; omega
          have hMpk : 1 ≤ M pred k := by
            have h1 := hbot_to_top pred (show ¬ pred.val < m by dsimp only [pred]; omega)
            have heq : (⟨pred.val - m, by have := pred.isLt; omega⟩ : Fin (2 * m - 1)) = k :=
              Fin.ext (by dsimp only [pred]; omega)
            rwa [heq] at h1
          have hterm : 0 < (M ^ t) top pred * M pred k := mul_pos (ih pred hdp) (by linarith)
          exact lt_of_lt_of_le hterm (Finset.single_le_sum
            (fun s _ => mul_nonneg (matrix_pow_nonneg hM_nn t top s) (hM_nn s k)) (Finset.mem_univ pred))
        · have hk1 : k.val - m + 1 < m := by have := k.isLt; omega
          let pred : Fin (2 * m - 1) := ⟨k.val - m + 1, by omega⟩
          have hdp : distFrom pred ≤ t := by
            dsimp only [distFrom, pred] at hk ⊢
            simp only [hkm, hk1, ↓reduceIte] at hk ⊢; omega
          have hMpk : 1 ≤ M pred k := by
            have h1 := htop_to_bot (k.val - m) hk1
            have heq : (⟨m + (k.val - m), by omega⟩ : Fin (2 * m - 1)) = k :=
              Fin.ext (by simp; omega)
            rwa [heq] at h1
          have hterm : 0 < (M ^ t) top pred * M pred k := mul_pos (ih pred hdp) (by linarith)
          exact lt_of_lt_of_le hterm (Finset.single_le_sum
            (fun s _ => mul_nonneg (matrix_pow_nonneg hM_nn t top s) (hM_nn s k)) (Finset.mem_univ pred))
  intro r k
  have hpow : M ^ (3 * m) = M ^ m * M ^ (2 * m) := by rw [show 3 * m = m + 2 * m by omega, pow_add]
  rw [hpow, Matrix.mul_apply]
  have h1 : 0 < (M ^ m) r top := hreach_top m r (by dsimp only [distTo]; split_ifs <;> (have := r.isLt; omega))
  have h2 : 0 < (M ^ (2 * m)) top k := hfrom_top (2 * m) k (by dsimp only [distFrom]; split_ifs <;> (have := k.isLt; omega))
  exact lt_of_lt_of_le (mul_pos h1 h2) (Finset.single_le_sum
    (fun s _ => mul_nonneg (matrix_pow_nonneg hM_nn m r s) (matrix_pow_nonneg hM_nn (2 * m) s k))
    (Finset.mem_univ top))

/-- **Wielandt (1950) Elementary Block-Monotone Perron–Frobenius Theorem for `cMatrix m p`:**
For every `m ≥ 1` and Catalan table `p ∈ T_m`, `cMatrix m p` has a strictly positive,
block-monotone eigenvector `w` with eigenvalue `spectralRadius (cMatrix m p) ≥ 1`. -/
theorem cMatrix_perron_exists {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∃ w : Fin (2 * m - 1) → ℝ, (∀ r, 0 < w r) ∧ BlockMono m w ∧
      (cMatrix m p).mulVec w = (spectralRadius (cMatrix m p)) • w ∧
      1 ≤ spectralRadius (cMatrix m p) := by
  let N := 2 * m - 1
  have hN : 0 < N := by dsimp only [N]; have := hp.1; omega
  let M : Matrix (Fin N) (Fin N) ℝ := cMatrix m p
  have hM_nn : ∀ r k, 0 ≤ M r k := cMatrix_nonneg p
  have hprim : ∀ r k : Fin N, 0 < (M ^ (3 * m)) r k := cMatrix_primitive hp
  let B : ℝ := (∑ r : Fin N, ∑ k : Fin N, M r k) + 1
  have hcont_sum : ∀ (g : Fin N → ((Fin N → ℝ) × ℝ) → ℝ),
      (∀ i, Continuous (g i)) → Continuous (fun a => ∑ i : Fin N, g i a) := by
    intro g hg
    have haux : ∀ s : Finset (Fin N), Continuous (fun a => ∑ i ∈ s, g i a) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons b s hb ih =>
        have heq : (fun a => ∑ i ∈ Finset.cons b s hb, g i a) = fun a => g b a + ∑ i ∈ s, g i a := by
          funext a; exact Finset.sum_cons hb
        rw [heq]; exact (hg b).add ih
    exact haux Finset.univ
  let S : Set ((Fin N → ℝ) × ℝ) :=
    { q | (∀ r, 0 ≤ q.1 r) ∧ (∑ r : Fin N, q.1 r = 1) ∧ BlockMono m q.1 ∧
          0 ≤ q.2 ∧ q.2 ≤ B ∧ ∀ r, q.2 * q.1 r ≤ (M.mulVec q.1) r }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { q : (Fin N → ℝ) × ℝ | ∀ r, 0 ≤ q.1 r } := by
      have heq : { q : (Fin N → ℝ) × ℝ | ∀ r, 0 ≤ q.1 r } = ⋂ r : Fin N, { q | 0 ≤ q.1 r } := by ext; simp
      rw [heq]; exact isClosed_iInter fun r => isClosed_le continuous_const ((continuous_apply r).comp continuous_fst)
    have h2 : IsClosed { q : (Fin N → ℝ) × ℝ | ∑ r : Fin N, q.1 r = 1 } :=
      isClosed_eq (hcont_sum (fun r q => q.1 r) fun r => (continuous_apply r).comp continuous_fst) continuous_const
    have h3a : IsClosed { q : (Fin N → ℝ) × ℝ |
        ∀ i j : Fin N, i.val < m → j.val < m → i.val ≤ j.val → q.1 i ≤ q.1 j } := by
      have heq : { q : (Fin N → ℝ) × ℝ |
          ∀ i j : Fin N, i.val < m → j.val < m → i.val ≤ j.val → q.1 i ≤ q.1 j } =
          ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i.val < m, ⋂ _ : j.val < m, ⋂ _ : i.val ≤ j.val,
            { q | q.1 i ≤ q.1 j } := by ext q; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst)
    have h3b : IsClosed { q : (Fin N → ℝ) × ℝ |
        ∀ i j : Fin N, m ≤ i.val → m ≤ j.val → i.val ≤ j.val → q.1 i ≤ q.1 j } := by
      have heq : { q : (Fin N → ℝ) × ℝ |
          ∀ i j : Fin N, m ≤ i.val → m ≤ j.val → i.val ≤ j.val → q.1 i ≤ q.1 j } =
          ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : m ≤ i.val, ⋂ _ : m ≤ j.val, ⋂ _ : i.val ≤ j.val,
            { q | q.1 i ≤ q.1 j } := by ext q; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst)
    have h3 : IsClosed { q : (Fin N → ℝ) × ℝ | BlockMono m q.1 } := h3a.inter h3b
    have h4 : IsClosed { q : (Fin N → ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ B } :=
      (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const)
    have h5 : IsClosed { q : (Fin N → ℝ) × ℝ | ∀ r, q.2 * q.1 r ≤ (M.mulVec q.1) r } := by
      have heq : { q : (Fin N → ℝ) × ℝ | ∀ r, q.2 * q.1 r ≤ (M.mulVec q.1) r } =
          ⋂ r : Fin N, { q | q.2 * q.1 r ≤ ∑ k : Fin N, M r k * q.1 k } := by
        ext q; simp [Matrix.mulVec, dotProduct]
      rw [heq]; exact isClosed_iInter fun r =>
        isClosed_le (continuous_snd.mul ((continuous_apply r).comp continuous_fst))
          (hcont_sum (fun k q => M r k * q.1 k) fun k =>
            continuous_const.mul ((continuous_apply k).comp continuous_fst))
    have hEq : S = { q | ∀ r, 0 ≤ q.1 r } ∩ ({ q | ∑ r : Fin N, q.1 r = 1 } ∩
        ({ q | BlockMono m q.1 } ∩ ({ q | 0 ≤ q.2 ∧ q.2 ≤ B } ∩
          { q | ∀ r, q.2 * q.1 r ≤ (M.mulVec q.1) r }))) := by
      ext q; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hEq]; exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hS_compact : IsCompact S := by
    refine ((isCompact_Icc (a := (fun _ : Fin N => (0 : ℝ))) (b := (fun _ => (1 : ℝ)))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := B))).of_isClosed_subset hS_closed ?_
    rintro ⟨v, lam⟩ ⟨hv0, hvsum, _, hlam0, hlamB, _⟩
    refine ⟨⟨hv0, fun r => ?_⟩, ⟨hlam0, hlamB⟩⟩
    calc v r ≤ ∑ k : Fin N, v k := Finset.single_le_sum (fun k _ => hv0 k) (Finset.mem_univ r)
      _ = 1 := hvsum
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let v0 : Fin N → ℝ := fun _ => 1 / (N : ℝ)
  have hv0_mem : (v0, 1) ∈ S := by
    refine ⟨fun _ => by dsimp only [v0]; positivity, ?_,
      ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩, zero_le_one, ?_, fun r => ?_⟩
    · simp only [v0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    · have : 0 ≤ ∑ r : Fin N, ∑ k : Fin N, M r k :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun k _ => hM_nn r k
      linarith
    · rw [one_mul]
      by_cases hr : r.val < m
      · rw [cMatrix_mulVec_top hp v0 r hr]
        have hnn := cAncSum_nonneg hp (w := v0) (fun _ => by dsimp only [v0]; positivity) r.val hr
        linarith
      · rw [cMatrix_mulVec_bot hp v0 r hr]
        have hrlt : r.val - m + 1 < m := by have := r.isLt; omega
        have hplt := lt_trans (hp.2.2.2.1 (r.val - m + 1) (by omega) hrlt) hrlt
        have hnn := cAncSum_nonneg hp (w := v0) (fun _ => by dsimp only [v0]; positivity) _ hplt
        linarith
  obtain ⟨⟨w, lam⟩, hwS, hmax⟩ := hS_compact.exists_isMaxOn ⟨(v0, 1), hv0_mem⟩ continuous_snd.continuousOn
  obtain ⟨hw_nn, hw_sum, hw_bm, hlam_nn, hlam_B, hMw_ge⟩ := hwS
  have hlam_ge1 : 1 ≤ lam := hmax hv0_mem
  have hw_ex_pos : ∃ r : Fin N, 0 < w r := by
    by_contra hnot; push Not at hnot
    have h0 : ∑ r : Fin N, w r = 0 := Finset.sum_eq_zero fun r _ => le_antisymm (hnot r) (hw_nn r)
    linarith
  have hpow_bm : ∀ (t : ℕ) (v : Fin N → ℝ), (∀ r, 0 ≤ v r) → BlockMono m v →
      (∀ r, 0 ≤ ((M ^ t).mulVec v) r) ∧ BlockMono m ((M ^ t).mulVec v) := by
    intro t; induction t with
    | zero => intro v hv hvm; simp [pow_zero, hv, hvm]
    | succ t ih =>
      intro v hv hvm
      obtain ⟨h1, h2⟩ := ih v hv hvm
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine ⟨fun r => ?_, cMatrix_mulVec_blockMono hp h1 h2⟩
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hM_nn r k) (h1 k)
  have heig : M.mulVec w = lam • w := by
    by_contra hne
    have hex_strict : ∃ r₀ : Fin N, lam * w r₀ < (M.mulVec w) r₀ := by
      by_contra hall; push Not at hall
      exact hne (funext fun r => le_antisymm (hall r) (hMw_ge r))
    obtain ⟨r₀, hr₀⟩ := hex_strict
    let u := (M ^ (3 * m)).mulVec w
    have hu_pos : ∀ r : Fin N, 0 < u r := by
      intro r; obtain ⟨r₁, hr₁⟩ := hw_ex_pos
      unfold u Matrix.mulVec dotProduct
      exact lt_of_lt_of_le (mul_pos (hprim r r₁) hr₁)
        (Finset.single_le_sum (fun k _ => mul_nonneg (hprim r k).le (hw_nn k)) (Finset.mem_univ r₁))
    have hu_bm : BlockMono m u := (hpow_bm (3 * m) w hw_nn hw_bm).2
    have hMu_gt : ∀ r : Fin N, lam * u r < (M.mulVec u) r := by
      intro r
      have hcomm : M.mulVec u - lam • u = (M ^ (3 * m)).mulVec (M.mulVec w - lam • w) := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, ← pow_succ', pow_succ, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_sub, Matrix.mulVec_smul]
      have hdiff : (M.mulVec u) r - lam * u r = ((M ^ (3 * m)).mulVec (M.mulVec w - lam • w)) r := by
        have := congrFun hcomm r; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this
      have hpos : 0 < ((M ^ (3 * m)).mulVec (M.mulVec w - lam • w)) r := by
        unfold Matrix.mulVec dotProduct
        have hz_nn : ∀ k : Fin N, 0 ≤ (M.mulVec w - lam • w) k := fun k => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hMw_ge k]
        have hz_r0 : 0 < (M.mulVec w - lam • w) r₀ := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
        exact lt_of_lt_of_le (mul_pos (hprim r r₀) hz_r0)
          (Finset.single_le_sum (fun k _ => mul_nonneg (hprim r k).le (hz_nn k)) (Finset.mem_univ r₀))
      linarith
    have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun r => ((M.mulVec u) r - lam * u r) / u r) huniv
    let ε := ((M.mulVec u) i₀ - lam * u i₀) / u i₀
    have hε_pos : 0 < ε := div_pos (by linarith [hMu_gt i₀]) (hu_pos i₀)
    let Usum := ∑ r : Fin N, u r
    have hUsum_pos : 0 < Usum := Finset.sum_pos (fun r _ => hu_pos r) huniv
    let u' : Fin N → ℝ := fun r => u r / Usum
    have hu'_mem : (u', lam + ε) ∈ S := by
      refine ⟨fun r => div_nonneg (hu_pos r).le hUsum_pos.le, ?_,
        ⟨fun a b ha hb hab => div_le_div_of_nonneg_right (hu_bm.1 a b ha hb hab) hUsum_pos.le,
         fun a b ha hb hab => div_le_div_of_nonneg_right (hu_bm.2 a b ha hb hab) hUsum_pos.le⟩,
        by linarith, ?_, fun r => ?_⟩
      · dsimp only [u']
        have heq : ∑ r : Fin N, u r / Usum = Usum / Usum := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => (div_eq_mul_inv _ _).symm
        rw [heq]; exact div_self hUsum_pos.ne'
      · obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ u' huniv
        have hu'm_pos : 0 < u' im := div_pos (hu_pos im) hUsum_pos
        have hMu_le : (M.mulVec u') im ≤ (∑ k : Fin N, M im k) * u' im := by
          unfold Matrix.mulVec dotProduct; rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (him k (Finset.mem_univ k)) (hM_nn im k)
        have hsum_le_B : ∑ k : Fin N, M im k ≤ B := by
          have h1 : ∑ k : Fin N, M im k ≤ ∑ r : Fin N, ∑ k : Fin N, M r k :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun k _ => hM_nn r k) (Finset.mem_univ im)
          linarith
        have hstep : (lam + ε) * u' im ≤ (M.mulVec u') im := by
          have h1 := (le_div_iff₀ (hu_pos im)).1 (hi₀ im (Finset.mem_univ im))
          have hMu' : (M.mulVec u') im = (M.mulVec u) im / Usum := by
            unfold Matrix.mulVec dotProduct; dsimp only [u']
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hMu']; dsimp only [u']
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hUsum_pos]; linarith
        nlinarith
      · have h1 := (le_div_iff₀ (hu_pos r)).1 (hi₀ r (Finset.mem_univ r))
        have hMu' : (M.mulVec u') r = (M.mulVec u) r / Usum := by
          unfold Matrix.mulVec dotProduct; dsimp only [u']
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hMu']; dsimp only [u']
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hUsum_pos]; linarith
    have hle := hmax hu'_mem
    change lam + ε ≤ lam at hle; linarith
  have hpow_eig : ∀ t : ℕ, (M ^ t).mulVec w = (lam ^ t) • w := by
    intro t; induction t with
    | zero => simp [pow_zero]
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, mul_comm, pow_succ']
  have hw_pos : ∀ r : Fin N, 0 < w r := by
    intro r; obtain ⟨r₁, hr₁⟩ := hw_ex_pos
    have hpos : 0 < ((M ^ (3 * m)).mulVec w) r := by
      unfold Matrix.mulVec dotProduct
      exact lt_of_lt_of_le (mul_pos (hprim r r₁) hr₁)
        (Finset.single_le_sum (fun k _ => mul_nonneg (hprim r k).le (hw_nn k)) (Finset.mem_univ r₁))
    rw [hpow_eig (3 * m)] at hpos
    simp only [Pi.smul_apply, smul_eq_mul] at hpos
    have hpow_pos : 0 < lam ^ (3 * m) := pow_pos (by linarith) _
    nlinarith
  have hlam_eq : spectralRadius M = lam := by
    apply le_antisymm
    · exact spectralRadius_le_of_cw (by linarith) hw_pos fun r => by
        rw [heig]; simp [Pi.smul_apply, smul_eq_mul]
    · exact le_spectralRadius_of_cw hN hM_nn hw_nn ⟨⟨0, hN⟩, hw_pos ⟨0, hN⟩⟩ fun r => by
        rw [heig]; simp [Pi.smul_apply, smul_eq_mul]
  exact ⟨w, hw_pos, hw_bm, hlam_eq ▸ heig, hlam_eq ▸ hlam_ge1⟩

lemma catalanQ_parent_gt {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {i : ℕ} (h1 : 1 ≤ i) (him : i < m) : i < catalanQ p m (p i) := by
  have hplt := hp.2.2.2.1 i h1 him
  obtain ⟨_, _, hq3, _⟩ := catalanQ_spec hp (lt_trans hplt him)
  by_contra hle
  have hmono := hp.2.2.2.2 (catalanQ p m (p i)) i (by omega) him.le
  omega

lemma mMatrixB_nonneg {m : ℕ} {p : ℕ → ℕ} {R : ℝ} (hR : 1 < R) (i j : Fin m) :
    0 ≤ mMatrixB m p R i j := by
  unfold mMatrixB; simp only [Matrix.of_apply]
  split_ifs <;> positivity

lemma mMatrixC_nonneg {m : ℕ} {p : ℕ → ℕ} {R : ℝ} (hR : 1 < R) (i j : Fin m) :
    0 ≤ mMatrixC m p R i j := by
  unfold mMatrixC; simp only [Matrix.of_apply]
  have hlam : 0 < R - 1 := by linarith
  have hgam : 0 < 1 / (R - 1) := by positivity
  split_ifs <;> positivity

private lemma sum_ite_eq_val {m : ℕ} (a : ℕ) (ha : a < m) (c : ℝ) (x : Fin m → ℝ) :
    ∑ k : Fin m, (if a = k.val then c else 0) * x k = c * x ⟨a, ha⟩ := by
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro k _ hne
    have : a ≠ k.val := fun h => hne (Fin.ext h.symm)
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma mMatrixB_mulVec_eq {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    (R : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    ((mMatrixB m p R).mulVec x) i =
      if hi0 : i.val = 0 then
        (1 / R) * x ⟨catalanQ p m 0 - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp hp.1; omega⟩
      else if p i.val = 0 then
        (1 / R) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
        (1 / R) * x ⟨i.val - 1, by have := i.isLt; omega⟩
      else
        (1 / (R + 1)) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
        (R / (R + 1)) * x ⟨p i.val, lt_trans (hp.2.2.2.1 i.val (by omega) i.isLt) i.isLt⟩ +
        (1 / (R + 1)) * x ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  unfold Matrix.mulVec dotProduct mMatrixB; simp only [Matrix.of_apply]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte, ↓reduceIte]
    exact sum_ite_eq_val (catalanQ p m 0 - 1)
      (by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp hp.1; omega) (1 / R) x
  · by_cases hpi0 : p i.val = 0
    · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      rw [sum_ite_eq_val _ (by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega),
          sum_ite_eq_val _ (by have := i.isLt; omega)]
    · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      rw [sum_ite_eq_val _ (by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega),
          sum_ite_eq_val _ (lt_trans (hp.2.2.2.1 i.val (by omega) i.isLt) i.isLt),
          sum_ite_eq_val _ (by have := i.isLt; omega)]

private lemma mMatrixC_mulVec_eq {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    (R : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    ((mMatrixC m p R).mulVec x) i =
      if hi0 : i.val = 0 then
        (1 / (R - 1)) * x ⟨catalanQ p m 0 - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp hp.1; omega⟩
      else if p i.val = 0 then
        (1 / (R - 1)) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
        (1 / ((R - 1) * (R - 1))) * x ⟨i.val - 1, by have := i.isLt; omega⟩
      else
        (1 / (R + 1 / (R - 1))) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
        (R / (R + 1 / (R - 1))) * x ⟨p i.val, lt_trans (hp.2.2.2.1 i.val (by omega) i.isLt) i.isLt⟩ +
        (1 / (R - 1) / (R + 1 / (R - 1))) * x ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  unfold Matrix.mulVec dotProduct mMatrixC; simp only [Matrix.of_apply]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte, ↓reduceIte]
    exact sum_ite_eq_val (catalanQ p m 0 - 1)
      (by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp hp.1; omega) (1 / (R - 1)) x
  · by_cases hpi0 : p i.val = 0
    · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      rw [sum_ite_eq_val _ (by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega),
          sum_ite_eq_val _ (by have := i.isLt; omega)]
    · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte, add_mul, Finset.sum_add_distrib]
      rw [sum_ite_eq_val _ (by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega),
          sum_ite_eq_val _ (lt_trans (hp.2.2.2.1 i.val (by omega) i.isLt) i.isLt),
          sum_ite_eq_val _ (by have := i.isLt; omega)]

/-- **3-Term Unsigned Elimination for `B_p` (`m ≥ 2`):**
The monotone positive Perron vector `x` of `bMatrix m p` satisfies `x ≤ M_p^{(B)}(ρ(B_p)) x`,
hence `1 ≤ ρ(M_p^{(B)}(ρ(B_p)))`. -/
theorem mMatrixB_elimination_and_radius {m : ℕ} (hm2 : 2 ≤ m) {p : ℕ → ℕ}
    (hp : IsCatalanTable m p) :
    (∃ x : Fin m → ℝ, (∀ i, 0 < x i) ∧ Monotone x ∧
      (bMatrix m p).mulVec x = (spectralRadius (bMatrix m p)) • x ∧
      ∀ i, x i ≤ ((mMatrixB m p (spectralRadius (bMatrix m p))).mulVec x) i) ∧
    1 ≤ spectralRadius (mMatrixB m p (spectralRadius (bMatrix m p))) := by
  obtain ⟨x, hx_pos, hx_strict, heig, _, hgt1⟩ := bMatrix_perron_exists hp
  set R := spectralRadius (bMatrix m p)
  have hR1 : 1 < R := hgt1 hm2
  have hR_pos : 0 < R := by linarith
  have hR1_pos : 0 < R + 1 := by linarith
  have hle : ∀ i : Fin m, x i ≤ ((mMatrixB m p R).mulVec x) i := by
    intro i
    rw [mMatrixB_mulVec_eq hp R x i]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      have hieq : i = ⟨0, hp.1⟩ := Fin.ext hi0
      rw [hieq]
      have hrow := congrFun heig ⟨0, hp.1⟩
      rw [bMatrix_mulVec_eq hp x ⟨0, hp.1⟩] at hrow
      simp only [bAncSum_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hrow
      rw [one_div_mul_eq_div, le_div_iff₀ hR_pos]
      linarith
    · have hsub1 : (i.val - 1) + 1 = i.val := by omega
      have hanc_eq_arg : ∀ a b : ℕ, a = b → bAncSum p x a a = bAncSum p x b b := by
        intro a b hab; subst hab; rfl
      have hanc_i : bAncSum p x i.val i.val =
          x ⟨i.val - 1, by have := i.isLt; omega⟩ + bAncSum p x (p i.val) (p i.val) := by
        rw [← hanc_eq_arg _ _ hsub1, bAncSum_succ hp x (c := i.val - 1) (by have := i.isLt; omega),
            hanc_eq_arg _ _ (congrArg p hsub1)]
      have hrow := congrFun heig i
      rw [bMatrix_mulVec_eq hp x i, hanc_i] at hrow
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      by_cases hpi0 : p i.val = 0
      · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte]
        rw [hpi0, bAncSum_zero, add_zero] at hrow
        have hsum : (1 / R) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
            (1 / R) * x ⟨i.val - 1, by have := i.isLt; omega⟩ =
            (x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
              x ⟨i.val - 1, by have := i.isLt; omega⟩) / R := by ring
        rw [hsum, le_div_iff₀ hR_pos]; linarith
      · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte]
        have hplt : p i.val < m := lt_trans (hp.2.2.2.1 i.val (by omega) i.isLt) i.isLt
        have hrow_p := congrFun heig ⟨p i.val, hplt⟩
        rw [bMatrix_mulVec_eq hp x ⟨p i.val, hplt⟩] at hrow_p
        simp only [Pi.smul_apply, smul_eq_mul] at hrow_p
        have hqp_gt : i.val < catalanQ p m (p i.val) := catalanQ_parent_gt hp (by omega) i.isLt
        obtain ⟨_, hqp2, _, _⟩ := catalanQ_spec hp hplt
        have hxi_le : x i ≤ x ⟨catalanQ p m (p i.val) - 1, by omega⟩ :=
          hx_strict.monotone (show i ≤ ⟨catalanQ p m (p i.val) - 1, by omega⟩ by
            change i.val ≤ catalanQ p m (p i.val) - 1; omega)
        have hsum : (1 / (R + 1)) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
            (R / (R + 1)) * x ⟨p i.val, hplt⟩ +
            (1 / (R + 1)) * x ⟨i.val - 1, by have := i.isLt; omega⟩ =
            (x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
              R * x ⟨p i.val, hplt⟩ + x ⟨i.val - 1, by have := i.isLt; omega⟩) / (R + 1) := by ring
        rw [hsum, le_div_iff₀ hR1_pos]; linarith
  refine ⟨⟨x, hx_pos, hx_strict.monotone, heig, hle⟩, ?_⟩
  exact le_spectralRadius_of_cw hp.1 (mMatrixB_nonneg hR1) (fun i => (hx_pos i).le)
    ⟨⟨0, hp.1⟩, hx_pos ⟨0, hp.1⟩⟩ (fun i => by simpa using hle i)

/-- **3-Term Unsigned Elimination for `C_p` (`m ≥ 2`):**
The top-block `x` of the block-monotone positive Perron vector of `cMatrix m p` satisfies
`x ≤ M_p^{(C)}(1 + ρ(C_p)) x`, hence `1 ≤ ρ(M_p^{(C)}(1 + ρ(C_p)))`. -/
theorem mMatrixC_elimination_and_radius {m : ℕ} (hm2 : 2 ≤ m) {p : ℕ → ℕ}
    (hp : IsCatalanTable m p) :
    (∃ (w : Fin (2 * m - 1) → ℝ) (x : Fin m → ℝ),
      (∀ r, 0 < w r) ∧
      (cMatrix m p).mulVec w = (spectralRadius (cMatrix m p)) • w ∧
      (∀ (i : Fin m) (h : i.val < 2 * m - 1), x i = w ⟨i.val, h⟩) ∧
      (∀ i, 0 < x i) ∧ Monotone x ∧
      ∀ i, x i ≤ ((mMatrixC m p (1 + spectralRadius (cMatrix m p))).mulVec x) i) ∧
    1 ≤ spectralRadius (mMatrixC m p (1 + spectralRadius (cMatrix m p))) := by
  obtain ⟨w, hw_pos, hw_bm, heig, hlam_ge1⟩ := cMatrix_perron_exists hp
  set lam := spectralRadius (cMatrix m p)
  set R := 1 + lam
  have hlam_pos : 0 < lam := by linarith
  have hR1 : 1 < R := by dsimp only [R]; linarith
  have hRsub : R - 1 = lam := by dsimp only [R]; ring
  let x : Fin m → ℝ := fun i => w ⟨i.val, by have := i.isLt; omega⟩
  have hx_pos : ∀ i : Fin m, 0 < x i := fun i => hw_pos ⟨i.val, by have := i.isLt; omega⟩
  have hx_mono : Monotone x := fun a b hab =>
    hw_bm.1 ⟨a.val, by have := a.isLt; omega⟩ ⟨b.val, by have := b.isLt; omega⟩
      (by simp [a.isLt]) (by simp [b.isLt]) (by simp; exact hab)
  have hle : ∀ i : Fin m, x i ≤ ((mMatrixC m p R).mulVec x) i := by
    intro i
    rw [mMatrixC_mulVec_eq hp R x i, hRsub]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      have hrow := congrFun heig ⟨0, by omega⟩
      rw [cMatrix_mulVec_top hp w ⟨0, by omega⟩ hp.1] at hrow
      simp only [cAncSum_zero, add_zero, Pi.smul_apply, smul_eq_mul] at hrow
      have hxi : x i = w ⟨0, by omega⟩ := by dsimp only [x]; congr 1; exact Fin.ext hi0
      rw [hxi, one_div_mul_eq_div, le_div_iff₀ hlam_pos]
      dsimp only [x]; linarith
    · have hc_lt : (i.val - 1) + 1 < m := by have := i.isLt; omega
      have hsub1 : (i.val - 1) + 1 = i.val := by omega
      have hanc_eq_arg : ∀ a b : ℕ, a = b → cAncSum p w a a = cAncSum p w b b := by
        intro a b hab; subst hab; rfl
      have hanc_i : cAncSum p w i.val i.val =
          w ⟨m + (i.val - 1), by omega⟩ + cAncSum p w (p i.val) (p i.val) := by
        rw [← hanc_eq_arg _ _ hsub1, cAncSum_succ hp w (c := i.val - 1) hc_lt,
            hanc_eq_arg _ _ (congrArg p hsub1)]
      have hrow_top := congrFun heig ⟨i.val, by have := i.isLt; omega⟩
      rw [cMatrix_mulVec_top hp w ⟨i.val, by have := i.isLt; omega⟩ i.isLt] at hrow_top
      simp only [Pi.smul_apply, smul_eq_mul] at hrow_top
      rw [hanc_i] at hrow_top
      have hrow_bot := congrFun heig ⟨m + (i.val - 1), by omega⟩
      rw [cMatrix_mulVec_bot hp w ⟨m + (i.val - 1), by omega⟩ (by simp)] at hrow_bot
      simp only [Pi.smul_apply, smul_eq_mul] at hrow_bot
      have hbot_sub : m + (i.val - 1) - m = i.val - 1 := by omega
      have hbot_p : m + (i.val - 1) - m + 1 = i.val := by omega
      have hbot_w : w ⟨m + (i.val - 1) - m, by omega⟩ = x ⟨i.val - 1, by have := i.isLt; omega⟩ := by
        dsimp only [x]; congr 1; exact Fin.ext hbot_sub
      rw [hbot_w, hanc_eq_arg _ _ (congrArg p hbot_p)] at hrow_bot
      by_cases hpi0 : p i.val = 0
      · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte]
        rw [hpi0, cAncSum_zero, add_zero] at hrow_top hrow_bot
        have hlam2 : 0 < lam * lam := mul_pos hlam_pos hlam_pos
        have hsum : (1 / lam) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
            (1 / (lam * lam)) * x ⟨i.val - 1, by have := i.isLt; omega⟩ =
            (lam * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
              x ⟨i.val - 1, by have := i.isLt; omega⟩) / (lam * lam) := by
          field_simp [hlam_pos.ne']
        rw [hsum, le_div_iff₀ hlam2]
        dsimp only [x] at hrow_bot ⊢
        nlinarith [hrow_top, hrow_bot]
      · simp only [hi0, hpi0, ↓reduceDIte, ↓reduceIte]
        have hplt : p i.val < m := lt_trans (hp.2.2.2.1 i.val (by omega) i.isLt) i.isLt
        have hrow_p := congrFun heig ⟨p i.val, by omega⟩
        rw [cMatrix_mulVec_top hp w ⟨p i.val, by omega⟩ hplt] at hrow_p
        simp only [Pi.smul_apply, smul_eq_mul] at hrow_p
        have hqp_gt : i.val < catalanQ p m (p i.val) := catalanQ_parent_gt hp (by omega) i.isLt
        obtain ⟨_, hqp2, _, _⟩ := catalanQ_spec hp hplt
        have hxi_le : x i ≤ x ⟨catalanQ p m (p i.val) - 1, by omega⟩ :=
          hx_mono (show i ≤ ⟨catalanQ p m (p i.val) - 1, by omega⟩ by
            change i.val ≤ catalanQ p m (p i.val) - 1; omega)
        have hA_le : cAncSum p w (p i.val) (p i.val) ≤ lam * x ⟨p i.val, hplt⟩ - x i := by
          dsimp only [x] at hxi_le ⊢; linarith
        have hpoly : (lam * lam + lam + 1) * x i ≤
            lam * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
            (lam + 1) * lam * x ⟨p i.val, hplt⟩ +
            x ⟨i.val - 1, by have := i.isLt; omega⟩ := by
          have htop' : lam * (lam * x i) =
              lam * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
              lam * w ⟨m + (i.val - 1), by omega⟩ +
              lam * cAncSum p w (p i.val) (p i.val) := by
            dsimp only [x]; rw [← hrow_top]; ring
          have hcomb : lam * (lam * x i) =
              lam * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
              x ⟨i.val - 1, by have := i.isLt; omega⟩ +
              (lam + 1) * cAncSum p w (p i.val) (p i.val) := by linarith
          have hmul : (lam + 1) * cAncSum p w (p i.val) (p i.val) ≤
              (lam + 1) * (lam * x ⟨p i.val, hplt⟩ - x i) :=
            mul_le_mul_of_nonneg_left hA_le (by linarith)
          nlinarith
        have hden_pos : 0 < lam * lam + lam + 1 := by nlinarith
        have hRgam_pos : 0 < R + 1 / lam := by dsimp only [R]; positivity
        have hsum : (1 / (R + 1 / lam)) * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
            (R / (R + 1 / lam)) * x ⟨p i.val, hplt⟩ +
            (1 / lam / (R + 1 / lam)) * x ⟨i.val - 1, by have := i.isLt; omega⟩ =
            (lam * x ⟨catalanQ p m i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ +
              (lam + 1) * lam * x ⟨p i.val, hplt⟩ +
              x ⟨i.val - 1, by have := i.isLt; omega⟩) / (lam * lam + lam + 1) := by
          dsimp only [R]
          field_simp [hlam_pos.ne', hden_pos.ne', hRgam_pos.ne']
          ring
        rw [hsum, le_div_iff₀ hden_pos]; linarith
  refine ⟨⟨w, x, hw_pos, heig, fun _ _ => rfl, hx_pos, hx_mono, hle⟩, ?_⟩
  exact le_spectralRadius_of_cw hp.1 (mMatrixC_nonneg hR1) (fun i => (hx_pos i).le)
    ⟨⟨0, hp.1⟩, hx_pos ⟨0, hp.1⟩⟩ (fun i => by simpa using hle i)

/-! ### 4. Uniform `Ω(m^{-2/3})` Spectral Gap for Constant-Lag-`K` Tables & `MainTheorem4Spec` -/

lemma constLagTable_isCatalan (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    IsCatalanTable m (constLagTable m K) := by
  refine ⟨hm, by simp [constLagTable], by simp [constLagTable, show m ≠ 0 by omega], ?_, ?_⟩
  · intro j hj1 hjm; simp [constLagTable, show j ≠ 0 by omega, hjm]; omega
  · intro i j hij hjm; unfold constLagTable; split_ifs <;> omega

lemma constLagTable_q_le {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) {i : ℕ} (hi : i < m) :
    catalanQ (constLagTable m K) m i ≤ i + K + 1 := by
  have hp := constLagTable_isCatalan m K hm hK
  obtain ⟨h1, h2, h3, h4⟩ := catalanQ_spec hp hi
  by_cases hlt : i + K + 1 < m
  · by_contra hgt
    have hle := h4 (i + K + 1) (by omega) (by omega)
    simp only [constLagTable, show i + K + 1 ≠ 0 by omega, ↓reduceIte, hlt] at hle
    omega
  · omega

lemma constLagTable_depth_le {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) :
    ∀ idx : ℕ, idx < m → catalanDepth (constLagTable m K) idx ≤ (idx + K - 1) / K := by
  have hp := constLagTable_isCatalan m K hm hK
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro him
    cases idx with
    | zero => rw [catalanDepth_zero]; exact Nat.zero_le _
    | succ c =>
      rw [catalanDepth_succ hp (by omega) him]
      have hpval : constLagTable m K (c + 1) = c + 1 - K := by simp [constLagTable, him]
      rw [hpval]
      by_cases hle : c + 1 ≤ K
      · have h0 : c + 1 - K = 0 := by omega
        rw [h0, catalanDepth_zero]
        have : 1 ≤ (c + 1 + K - 1) / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
        omega
      · have hih := ih (c + 1 - K) (by omega) (by omega)
        have hstep : (c + 1 - K + K - 1) / K + 1 = (c + 1 + K - 1) / K := by
          have h1 : c + 1 - K + K - 1 = c := by omega
          have h2 : c + 1 + K - 1 = c + K := by omega
          rw [h1, h2, Nat.add_div_right c hK]
        omega

/-- Exponential Collatz–Wielandt upper bound for constant-lag-`K` tables:
`spectralRadius (bMatrix m (constLagTable m K)) ≤ 4 - 1 / K` for all `m ≥ 1, K ≥ 1`. -/
lemma constLagTable_spectralRadius_le_exp {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) :
    spectralRadius (bMatrix m (constLagTable m K)) ≤ 4 - 1 / (K : ℝ) := by
  have hp := constLagTable_isCatalan m K hm hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hK
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow (by norm_num) (by positivity)
  have hrK : r ^ K = 2 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (1 : ℝ) / (K : ℝ) * (K : ℝ) = 1 := one_div_mul_cancel hK_pos.ne'
    rw [hmul, Real.rpow_one]
  have hr_inv_le : r⁻¹ ≤ 1 - 1 / (2 * (K : ℝ)) := by
    have hsub_nn : 0 ≤ 1 - 1 / (2 * (K : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hber : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (K : ℝ))) ^ K := by
      have h1 : (-2 : ℝ) ≤ -(1 / (2 * (K : ℝ))) := by
        have : 1 / (2 * (K : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have h2 := one_add_mul_le_pow h1 K
      have h3 : 1 + (K : ℝ) * -(1 / (2 * (K : ℝ))) = 1 / 2 := by field_simp [hK_pos.ne']; ring
      have h4 : 1 + -(1 / (2 * (K : ℝ))) = 1 - 1 / (2 * (K : ℝ)) := by ring
      rw [h3, h4] at h2; exact h2
    have hpow : (r⁻¹) ^ K ≤ (1 - 1 / (2 * (K : ℝ))) ^ K := by
      rw [inv_pow, hrK]
      have h2inv : (2 : ℝ)⁻¹ = (1 : ℝ) / 2 := by norm_num
      rw [h2inv]; exact hber
    exact (pow_le_pow_iff_left₀ (inv_nonneg.2 hr_pos.le) hsub_nn (by omega : K ≠ 0)).1 hpow
  let w : Fin m → ℝ := fun j => r ^ j.val
  have hw_pos : ∀ j : Fin m, 0 < w j := fun j => pow_pos hr_pos j.val
  have hanc_le : ∀ c : ℕ, c < m → bAncSum (constLagTable m K) w c c ≤ 2 * r⁻¹ * r ^ c := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro hcm
      cases c with
      | zero => rw [bAncSum_zero]; positivity
      | succ c' =>
        rw [bAncSum_succ hp w hcm]
        have hpval : constLagTable m K (c' + 1) = c' + 1 - K := by simp [constLagTable, hcm]
        rw [hpval]
        have hwc : w ⟨c', by omega⟩ = r⁻¹ * r ^ (c' + 1) := by
          dsimp only [w]; rw [pow_succ]; field_simp [hr_pos.ne']
        by_cases hle : c' + 1 ≤ K
        · have h0 : c' + 1 - K = 0 := by omega
          rw [h0, bAncSum_zero, add_zero, hwc]
          have hnn : 0 ≤ r⁻¹ * r ^ (c' + 1) := by positivity
          linarith
        · have hih := ih (c' + 1 - K) (by omega) (by omega)
          have hpow_eq : r ^ (c' + 1) = r ^ (c' + 1 - K) * r ^ K := by
            rw [← pow_add, show c' + 1 - K + K = c' + 1 by omega]
          have hhalf : 2 * r⁻¹ * r ^ (c' + 1 - K) = r⁻¹ * r ^ (c' + 1) := by
            rw [hpow_eq, hrK]; ring
          linarith
  have hR_pos : 0 < 4 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; exact hK_ge1
    linarith
  refine spectralRadius_le_of_cw hR_pos hw_pos fun i => ?_
  rw [bMatrix_mulVec_eq hp w i]
  have h1 := hanc_le i.val i.isLt
  have hq := constLagTable_q_le hm hK i.isLt
  have h2 : w ⟨catalanQ (constLagTable m K) m i.val - 1, by
      obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ ≤ 2 * r ^ i.val := by
    dsimp only [w]
    calc r ^ (catalanQ (constLagTable m K) m i.val - 1)
        ≤ r ^ (i.val + K) := pow_le_pow_right₀ hr_ge1 (by omega)
      _ = r ^ i.val * r ^ K := pow_add r i.val K
      _ = 2 * r ^ i.val := by rw [hrK]; ring
  have h3 : 2 + 2 * r⁻¹ ≤ 4 - 1 / (K : ℝ) := by
    have : 2 * (1 - 1 / (2 * (K : ℝ))) = 2 - 1 / (K : ℝ) := by field_simp [hK_pos.ne']
    linarith
  have hri_pos : 0 < r ^ i.val := pow_pos hr_pos i.val
  dsimp only [w]
  nlinarith

/-- **Uniform `Ω(m^{-2/3})` Spectral Gap for Constant-Lag-`K` Tables:**
For all `m ≥ 1` and `K ≥ 1`, `4 - ρ(B_{p_{m, K}}) ≥ (1 / 2) m^{-2/3}`. -/
theorem constLagTable_spectral_gap (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    IsCatalanTable m (constLagTable m K) ∧
    (1 : ℝ) / 2 * (m : ℝ) ^ (-(2 : ℝ) / 3) ≤
      4 - spectralRadius (bMatrix m (constLagTable m K)) := by
  have hp := constLagTable_isCatalan m K hm hK
  refine ⟨hp, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  let x : ℝ := (m : ℝ) ^ ((1 : ℝ) / 3)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hm_pos _
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hm_ge1 (by norm_num)
  have hx3 : x ^ 3 = (m : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hm23_eq : (m : ℝ) ^ (-(2 : ℝ) / 3) = (x ^ 2)⁻¹ := by
    dsimp only [x]
    rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hm_pos.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  rw [hm23_eq]
  by_cases hK_le : (K : ℝ) ≤ 2 * x ^ 2
  · have hexp := constLagTable_spectralRadius_le_exp hm hK
    have hinv : (2 * x ^ 2)⁻¹ ≤ (K : ℝ)⁻¹ := inv_anti₀ hK_pos hK_le
    have hlhs : (1 : ℝ) / 2 * (x ^ 2)⁻¹ = (2 * x ^ 2)⁻¹ := by field_simp [hx_pos.ne']
    have hrhs : 1 / (K : ℝ) = (K : ℝ)⁻¹ := one_div _
    linarith
  · push Not at hK_le
    have htd := bMatrix_tree_depth_bound hp
    set L := catalanDepth (constLagTable m K) (m - 1)
    set θ : ℝ := Real.pi / ((L : ℝ) + 3)
    have hL3_pos : (0 : ℝ) < (L : ℝ) + 3 := by positivity
    have hθ_pos : 0 < θ := div_pos Real.pi_pos hL3_pos
    have h4sin : 4 * (Real.sin θ) ^ 2 ≤ 4 - spectralRadius (bMatrix m (constLagTable m K)) := by
      have hsq := Real.sin_sq_add_cos_sq θ
      linarith
    by_cases hm8 : m ≤ 8
    · have hx_le2 : x ≤ 2 := by
        by_contra hgt; push Not at hgt
        have hlt : (8 : ℝ) < x ^ 3 := by nlinarith [sq_nonneg x]
        have hm_le8 : (m : ℝ) ≤ 8 := Nat.cast_le.2 hm8
        linarith
      have hm_lt_K : (m : ℝ) < (K : ℝ) := by nlinarith [sq_nonneg x]
      have hm_lt_K_nat : m < K := Nat.cast_lt.1 hm_lt_K
      have hL_le1 : L ≤ 1 := by
        have h1 := constLagTable_depth_le hm hK (m - 1) (by omega)
        have h2 : (m - 1 + K - 1) / K < 2 := (Nat.div_lt_iff_lt_mul hK).2 (by omega)
        omega
      have hθ_ge : Real.pi / 4 ≤ θ := by
        dsimp only [θ]
        apply div_le_div_of_nonneg_left Real.pi_pos.le hL3_pos
        have : (L : ℝ) ≤ 1 := by exact_mod_cast hL_le1
        linarith
      have hθ_le : θ ≤ Real.pi / 2 := by
        dsimp only [θ]
        rw [div_le_div_iff₀ hL3_pos zero_lt_two]; nlinarith [Real.pi_pos]
      have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_le hθ_ge
      rw [Real.sin_pi_div_four] at hsin_ge
      have hsin_sq : (1 : ℝ) / 2 ≤ (Real.sin θ) ^ 2 := by
        have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.sin θ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
        have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith
      have hinv_le1 : (x ^ 2)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; nlinarith
      linarith
    · have hm9 : 9 ≤ m := by omega
      have hx_gt2 : 2 < x := by
        by_contra hle; push Not at hle
        have hx3_le8 : x ^ 3 ≤ 8 := by nlinarith [sq_nonneg x]
        have hm_ge9 : (9 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.2 hm9
        linarith
      have hL_nat : L * K ≤ m + K := by
        have h1 := constLagTable_depth_le hm hK (m - 1) (by omega)
        have h2 := Nat.div_mul_le_self (m - 1 + K - 1) K
        have h3 : L * K ≤ (m - 1 + K - 1) / K * K := Nat.mul_le_mul_right K h1
        omega
      have hL_real : (L : ℝ) ≤ (m : ℝ) / (K : ℝ) + 1 := by
        have hcast : (L : ℝ) * (K : ℝ) ≤ (m : ℝ) + (K : ℝ) := by exact_mod_cast hL_nat
        rw [div_add_one hK_pos.ne', le_div_iff₀ hK_pos]; exact hcast
      have hmK_lt : (m : ℝ) / (K : ℝ) < x / 2 := by
        rw [div_lt_div_iff₀ hK_pos zero_lt_two]; nlinarith [hx3]
      have hL3_lt : (L : ℝ) + 3 < 5 / 2 * x := by linarith
      have hθ_le_pi3 : θ ≤ Real.pi / 3 := by
        dsimp only [θ]; apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num); linarith
      have hθ_lt : θ < 1.05 := by
        have hpi := Real.pi_lt_d4; linarith
      have hsin_ge : θ / 2 ≤ Real.sin θ := by
        have hcube := Real.sin_gt_sub_cube hθ_pos
        have hsq : θ ^ 2 < 3 := by nlinarith
        nlinarith [mul_lt_mul_of_pos_left hsq hθ_pos]
      have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hθ_gt : 3 / (5 / 2 * x) < θ := by
        dsimp only [θ]
        rw [div_lt_div_iff₀ (by positivity) hL3_pos]
        nlinarith
      have h4sin_gt : (1 : ℝ) / 2 * (x ^ 2)⁻¹ ≤ 4 * (Real.sin θ) ^ 2 := by
        have h1 : θ ^ 2 ≤ 4 * (Real.sin θ) ^ 2 := by nlinarith
        have h2 : (3 / (5 / 2 * x)) ^ 2 ≤ θ ^ 2 := by
          have : 0 < 3 / (5 / 2 * x) := by positivity
          nlinarith
        have h3 : (3 / (5 / 2 * x)) ^ 2 = (36 / 25 : ℝ) * (x ^ 2)⁻¹ := by
          field_simp [hx_pos.ne']; ring
        have hx2_pos : 0 < (x ^ 2)⁻¹ := by positivity
        nlinarith
      linarith

/-- Complete assembly of `MainTheorem4Spec` from `MultislopeSki/DetStructure.lean`. -/
theorem mainTheorem4_proved : MainTheorem4Spec :=
  ⟨fun _ _ _ hp => ⟨bMatrix_tree_depth_bound hp, cMatrix_tree_depth_bound hp⟩,
   fun _ hm2 _ hp =>
     ⟨fun _ hR => ⟨mMatrixB_nonneg hR, mMatrixC_nonneg hR⟩,
      (mMatrixB_elimination_and_radius hm2 hp).1,
      (mMatrixB_elimination_and_radius hm2 hp).2,
      (mMatrixC_elimination_and_radius hm2 hp).1,
      (mMatrixC_elimination_and_radius hm2 hp).2⟩,
   constLagTable_spectral_gap⟩

end MultislopeSki

end
