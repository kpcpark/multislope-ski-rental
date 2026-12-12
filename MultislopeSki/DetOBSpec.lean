module

public import MultislopeSki.RandOBLP
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 8: Deterministic OB Spectral Theorem & Lag-1 Formula (`MultislopeSki/DetOBSpec.lean`)

Proves the structural core of Main Theorem 3 (resolving Meng §7's unproved deterministic
online-bidding spectral theorem):
1. Catalan table (`IsCatalanTable`), `catalanQ`, `ancestorHit`, `bAncSum`, and exact row formula
   `((bMatrix m p).mulVec w) i = bAncSum p w i + w (q(i) - 1)`.
2. Nonnegativity and primitivity (`∀ i j, 0 < ((bMatrix m p) ^ (2 * m)) i j`), Collatz–Wielandt
   upper/lower bounds, and Wielandt's (1950) elementary monotone Perron–Frobenius theorem on the
   compact monotone simplex `Δ_mono`, producing a strictly positive, strictly increasing Perron
   vector `x > 0` with `(bMatrix m p).mulVec x = (spectralRadius (bMatrix m p)) • x`.
3. Strict 1-step spectral monotonicity `∀ p ∈ T_m, ∃ p' ∈ T_{m+1}, ρ(B_p) < ρ(B_{p'})`.
4. Complete proof of Meng §7's unproved spectral formula `obDet n = max_{p ∈ T_n} ρ(B_p)` and
   strict monotonicity `obDet n < obDet (n + 1)` for all `n ≥ 1`.
5. Exact lag-1 spectral formula `ρ(B_{lag-1, m}) = 1 + 2 cos(2π / (m + 3))` via the closed-form
   positive eigenvector `w_k = (2 cos θ)^k sin((k + 2) θ)` (`θ = π / (m + 3)`).

The finite `n ≤ 6` (59 rational CW certs) vs `n ≥ 7` (7 integer CW certs, `OB₁₃ > 3`)
dichotomy is proved in the companion leaf `MultislopeSki/DetOBCerts.lean`.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Catalan Table Infrastructure, `catalanQ`, `ancestorHit`, and `bMatrix` Row Formula -/

private lemma catalanQScan_spec (p : ℕ → ℕ) (m i : ℕ) (hp : IsCatalanTable m p) :
    ∀ (fuel j : ℕ), 1 ≤ j → j + fuel = m + 1 →
      (∀ k, 1 ≤ k → k < j → p k ≤ i) →
      i < m →
      j ≤ catalanQScan p i j fuel ∧ catalanQScan p i j fuel ≤ m ∧
      i < p (catalanQScan p i j fuel) ∧
      (∀ k, 1 ≤ k → k < catalanQScan p i j fuel → p k ≤ i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j hj hsum hle him
    have hjm : j = m + 1 := by omega
    have hm1 : 1 ≤ m := hp.1
    have := hle m hm1 (by omega)
    rw [hp.2.2.1] at this
    omega
  | succ fuel ih =>
    intro j hj hsum hle him
    rw [catalanQScan]
    split_ifs with hlt
    · exact ⟨le_rfl, by omega, hlt, hle⟩
    · have hle' : ∀ k, 1 ≤ k → k < j + 1 → p k ≤ i := by
        intro k hk1 hk2
        by_cases hkj : k < j
        · exact hle k hk1 hkj
        · have heq : k = j := by omega
          subst heq; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) (by omega) (by omega) hle' him
      exact ⟨by omega, h2, h3, h4⟩

/-- Complete specification of `catalanQ p m i` for `p ∈ T_m` and `i < m`. -/
lemma catalanQ_spec {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) {i : ℕ} (hi : i < m) :
    1 ≤ catalanQ p m i ∧ catalanQ p m i ≤ m ∧
    i < p (catalanQ p m i) ∧
    (∀ k, 1 ≤ k → k < catalanQ p m i → p k ≤ i) :=
  catalanQScan_spec p m i hp m 1 le_rfl (by omega) (fun k hk1 hk2 => by omega) hi

lemma catalanQ_gt_self {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) {i : ℕ} (hi : i < m) :
    i < catalanQ p m i := by
  obtain ⟨h1, h2, h3, _⟩ := catalanQ_spec hp hi
  by_cases hqm : catalanQ p m i = m
  · omega
  · have := hp.2.2.2.1 (catalanQ p m i) h1 (by omega); omega

lemma catalanQ_gt_succ_of_lt {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {i : ℕ} (hi : i + 1 < m) : i + 1 < catalanQ p m i := by
  obtain ⟨h1, h2, h3, _⟩ := catalanQ_spec hp (i := i) (by omega)
  by_contra hle
  have hq_le : catalanQ p m i ≤ i + 1 := by omega
  have hlt_m : catalanQ p m i < m := by omega
  have hlt_q := hp.2.2.2.1 (catalanQ p m i) h1 hlt_m
  omega

lemma catalanQ_last {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    catalanQ p m (m - 1) = m := by
  obtain ⟨h1, h2, h3, _⟩ := catalanQ_spec hp (i := m - 1) (by have := hp.1; omega)
  by_contra hne
  have hlt := hp.2.2.2.1 (catalanQ p m (m - 1)) h1 (by omega)
  omega

lemma catalanQ_mono {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (h2 : i₂ < m) :
    catalanQ p m i₁ ≤ catalanQ p m i₂ := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := catalanQ_spec hp (lt_of_le_of_lt h12 h2)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := catalanQ_spec hp h2
  by_contra hgt
  have hlt : catalanQ p m i₂ < catalanQ p m i₁ := by omega
  have hle := ha4 (catalanQ p m i₂) hb1 hlt
  omega

lemma ancestorHit_nonneg (p : ℕ → ℕ) (k : ℕ) :
    ∀ (fuel cur : ℕ), 0 ≤ ancestorHit p k fuel cur
  | 0, _ => le_rfl
  | _ + 1, 0 => le_rfl
  | fuel + 1, cur + 1 => by
    simp only [ancestorHit]
    have h1 : (0 : ℝ) ≤ if cur + 1 - 1 = k then 1 else 0 := by split_ifs <;> norm_num
    linarith [ancestorHit_nonneg p k fuel (p (cur + 1))]

lemma ancestorHit_fuel_indep {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) (k : ℕ) :
    ∀ (cur fuel₁ fuel₂ : ℕ), cur < m → cur ≤ fuel₁ → cur ≤ fuel₂ →
      ancestorHit p k fuel₁ cur = ancestorHit p k fuel₂ cur := by
  intro cur
  induction cur using Nat.strong_induction_on with
  | ind cur ih =>
    intro fuel₁ fuel₂ hcm hf1 hf2
    cases cur with
    | zero =>
      cases fuel₁ <;> cases fuel₂ <;> simp [ancestorHit]
    | succ c =>
      cases fuel₁ with
      | zero => omega
      | succ f1 =>
        cases fuel₂ with
        | zero => omega
        | succ f2 =>
          simp only [ancestorHit]
          have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hcm
          rw [ih (p (c + 1)) hplt f1 f2 (lt_trans hplt hcm) (by omega) (by omega)]

/-- Ancestor sum `bAncSum p w cur` along parent pointers `cur → p(cur) → ... → 0`. -/
def bAncSum {m : ℕ} (p : ℕ → ℕ) (w : Fin m → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, cur =>
    (if h : cur - 1 < m then w ⟨cur - 1, h⟩ else 0) + bAncSum p w fuel (p cur)

lemma bAncSum_fuel_indep {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) (w : Fin m → ℝ) :
    ∀ (cur fuel₁ fuel₂ : ℕ), cur < m → cur ≤ fuel₁ → cur ≤ fuel₂ →
      bAncSum p w fuel₁ cur = bAncSum p w fuel₂ cur := by
  intro cur
  induction cur using Nat.strong_induction_on with
  | ind cur ih =>
    intro fuel₁ fuel₂ hcm hf1 hf2
    cases cur with
    | zero => cases fuel₁ <;> cases fuel₂ <;> simp [bAncSum]
    | succ c =>
      cases fuel₁ with
      | zero => omega
      | succ f1 =>
        cases fuel₂ with
        | zero => omega
        | succ f2 =>
          simp only [bAncSum]
          have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hcm
          rw [ih (p (c + 1)) hplt f1 f2 (lt_trans hplt hcm) (by omega) (by omega)]

lemma bAncSum_zero {m : ℕ} (p : ℕ → ℕ) (w : Fin m → ℝ) : bAncSum p w 0 0 = 0 := rfl

lemma bAncSum_succ {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) (w : Fin m → ℝ)
    {c : ℕ} (hc : c + 1 < m) :
    bAncSum p w (c + 1) (c + 1) = w ⟨c, by omega⟩ + bAncSum p w (p (c + 1)) (p (c + 1)) := by
  simp only [bAncSum, Nat.add_sub_cancel, show c < m by omega, ↓reduceDIte]
  have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hc
  rw [bAncSum_fuel_indep hp w (p (c + 1)) c (p (c + 1)) (lt_trans hplt hc) (by omega) le_rfl]

lemma sum_ancestorHit_mul {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) (w : Fin m → ℝ) :
    ∀ (cur : ℕ), cur < m →
      ∑ k : Fin m, ancestorHit p k.val cur cur * w k = bAncSum p w cur cur := by
  intro cur
  induction cur using Nat.strong_induction_on with
  | ind cur ih =>
    intro hcm
    cases cur with
    | zero => simp [ancestorHit, bAncSum]
    | succ c =>
      have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hcm
      rw [bAncSum_succ hp w hcm]
      have hterm : ∀ k : Fin m,
          ancestorHit p k.val (c + 1) (c + 1) * w k =
            (if c = k.val then w k else 0) + ancestorHit p k.val (p (c + 1)) (p (c + 1)) * w k := by
        intro k
        simp only [ancestorHit, Nat.add_sub_cancel]
        rw [ancestorHit_fuel_indep hp k.val (p (c + 1)) c (p (c + 1)) (lt_trans hplt hcm) (by omega) le_rfl]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨c, by omega⟩]
        · simp
        · intro k _ hne; have : c ≠ k.val := fun h => hne (Fin.ext h.symm); simp [this]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · exact ih (p (c + 1)) hplt (lt_trans hplt hcm)

/-- Exact row evaluation of `bMatrix m p` on any vector `w : Fin m → ℝ`. -/
lemma bMatrix_mulVec_eq {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    (w : Fin m → ℝ) (i : Fin m) :
    ((bMatrix m p).mulVec w) i =
      bAncSum p w i.val i.val +
        w ⟨catalanQ p m i.val - 1, by
          obtain ⟨h1, h2, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ := by
  unfold Matrix.mulVec dotProduct bMatrix
  simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [sum_ancestorHit_mul hp w i.val i.isLt, add_comm]
  congr 1
  obtain ⟨h1, h2, _, _⟩ := catalanQ_spec hp i.isLt
  rw [Finset.sum_eq_single ⟨catalanQ p m i.val - 1, by omega⟩]
  · simp
  · intro k _ hne
    have : catalanQ p m i.val - 1 ≠ k.val := fun h => hne (Fin.ext h.symm)
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma bMatrix_nonneg {m : ℕ} (p : ℕ → ℕ) (i j : Fin m) : 0 ≤ bMatrix m p i j := by
  unfold bMatrix; simp only [Matrix.of_apply]
  have h1 : (0 : ℝ) ≤ if catalanQ p m i.val - 1 = j.val then 1 else 0 := by split_ifs <;> norm_num
  linarith [ancestorHit_nonneg p j.val i.val i.val]

lemma bAncSum_mono {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {w : Fin m → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_mono : Monotone w) :
    ∀ (j : ℕ), j < m → ∀ (i : ℕ), i ≤ j →
      bAncSum p w i i ≤ bAncSum p w j j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm i hij
    have hnn : ∀ c : ℕ, c < m → 0 ≤ bAncSum p w c c := by
      intro c; induction c using Nat.strong_induction_on with
      | ind c ihc =>
        intro hcm; cases c with
        | zero => exact le_rfl
        | succ c' =>
          rw [bAncSum_succ hp w hcm]
          have hplt := hp.2.2.2.1 (c' + 1) (by omega) hcm
          linarith [hw_nn ⟨c', by omega⟩, ihc (p (c' + 1)) hplt (lt_trans hplt hcm)]
    cases i with
    | zero => rw [bAncSum_zero]; exact hnn j hjm
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [bAncSum_succ hp w (lt_of_le_of_lt hij hjm), bAncSum_succ hp w hjm]
        have hp_le : p (i' + 1) ≤ p (j' + 1) := hp.2.2.2.2 (i' + 1) (j' + 1) hij hjm.le
        have hpj_lt : p (j' + 1) < j' + 1 := hp.2.2.2.1 (j' + 1) (by omega) hjm
        have h1 := ih (p (j' + 1)) hpj_lt (lt_trans hpj_lt hjm) (p (i' + 1)) hp_le
        have h2 : w ⟨i', by omega⟩ ≤ w ⟨j', by omega⟩ :=
          hw_mono (show (⟨i', by omega⟩ : Fin m) ≤ ⟨j', by omega⟩ by change i' ≤ j'; omega)
        linarith

lemma bMatrix_mulVec_mono {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p)
    {w : Fin m → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_mono : Monotone w) :
    Monotone ((bMatrix m p).mulVec w) := by
  intro i j hij
  rw [bMatrix_mulVec_eq hp w i, bMatrix_mulVec_eq hp w j]
  have h1 := bAncSum_mono hp hw_nn hw_mono j.val j.isLt i.val hij
  have hq := catalanQ_mono hp hij j.isLt
  have h2 : w ⟨catalanQ p m i.val - 1, by obtain ⟨ha, hb, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ ≤
      w ⟨catalanQ p m j.val - 1, by obtain ⟨ha, hb, _, _⟩ := catalanQ_spec hp j.isLt; omega⟩ :=
    hw_mono (show _ ≤ _ by change catalanQ p m i.val - 1 ≤ catalanQ p m j.val - 1; omega)
  linarith

/-! ### 2. Matrix Primitivity, Collatz–Wielandt Bounds & Wielandt Monotone Perron–Frobenius -/

lemma matrix_pow_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : ∀ (k : ℕ) (i j : Fin m), 0 ≤ (M ^ k) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hM i r) (matrix_pow_nonneg hM k r j)

/-- Primitivity of `bMatrix m p`: every entry of `(bMatrix m p) ^ (2 * m)` is strictly positive. -/
lemma bMatrix_primitive {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∀ i j : Fin m, 0 < ((bMatrix m p) ^ (2 * m)) i j := by
  let M := bMatrix m p
  have hM_nn : ∀ i j, 0 ≤ M i j := bMatrix_nonneg p
  let top : Fin m := ⟨m - 1, by have := hp.1; omega⟩
  have hloop : 1 ≤ M top top := by
    unfold M bMatrix; simp only [Matrix.of_apply, top]
    rw [catalanQ_last hp]
    simp only [↓reduceIte]
    linarith [ancestorHit_nonneg p (m - 1) (m - 1) (m - 1)]
  have hup : ∀ i : Fin m, (hi : i.val + 1 < m) →
      ∃ u : Fin m, i.val + 1 ≤ u.val ∧ 1 ≤ M i u := by
    intro i hi
    obtain ⟨hq1, hq2, _, _⟩ := catalanQ_spec hp i.isLt
    have hqgt := catalanQ_gt_succ_of_lt hp hi
    refine ⟨⟨catalanQ p m i.val - 1, by omega⟩, by change i.val + 1 ≤ catalanQ p m i.val - 1; omega, ?_⟩
    unfold M bMatrix; simp only [Matrix.of_apply, ↓reduceIte]
    linarith [ancestorHit_nonneg p (catalanQ p m i.val - 1) i.val i.val]
  have hdown : ∀ j : Fin m, (hj : j.val + 1 < m) → 1 ≤ M ⟨j.val + 1, hj⟩ j := by
    intro j hj
    unfold M bMatrix; simp only [Matrix.of_apply]
    have h1 : (0 : ℝ) ≤ if catalanQ p m (j.val + 1) - 1 = j.val then 1 else 0 := by split_ifs <;> norm_num
    have hanc : 1 ≤ ancestorHit p j.val (j.val + 1) (j.val + 1) := by
      simp only [ancestorHit, Nat.add_sub_cancel, ↓reduceIte]
      linarith [ancestorHit_nonneg p j.val j.val (p (j.val + 1))]
    linarith
  have hreach_top : ∀ (k : ℕ) (i : Fin m), m - 1 - i.val ≤ k → 0 < (M ^ k) i top := by
    intro k; induction k with
    | zero =>
      intro i hi
      have heq : i = top := Fin.ext (by have := i.isLt; simp [top]; omega)
      subst heq; simp [pow_zero]
    | succ k ih =>
      intro i hi
      rw [pow_succ', Matrix.mul_apply]
      by_cases hlast : i.val + 1 < m
      · obtain ⟨u, hu_ge, hMiu⟩ := hup i hlast
        have hih := ih u (by omega)
        have hterm : 0 < M i u * (M ^ k) u top := mul_pos (by linarith) hih
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun r _ => mul_nonneg (hM_nn i r) (matrix_pow_nonneg hM_nn k r top)) (Finset.mem_univ u))
      · have heq : i = top := Fin.ext (by have := i.isLt; simp [top]; omega)
        subst heq
        have hih := ih top (by simp [top])
        have hterm : 0 < M top top * (M ^ k) top top := mul_pos (by linarith) hih
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun r _ => mul_nonneg (hM_nn top r) (matrix_pow_nonneg hM_nn k r top)) (Finset.mem_univ top))
  have hfrom_top : ∀ (k : ℕ) (j : Fin m), m - 1 - j.val ≤ k → 0 < (M ^ k) top j := by
    intro k; induction k with
    | zero =>
      intro j hj
      have heq : j = top := Fin.ext (by have := j.isLt; simp [top]; omega)
      subst heq; simp [pow_zero]
    | succ k ih =>
      intro j hj
      by_cases hle : m - 1 - j.val ≤ k
      · rw [pow_succ', Matrix.mul_apply]
        have hih := ih j hle
        have hterm : 0 < M top top * (M ^ k) top j := mul_pos (by linarith) hih
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun r _ => mul_nonneg (hM_nn top r) (matrix_pow_nonneg hM_nn k r j)) (Finset.mem_univ top))
      · have hj1 : j.val + 1 < m := by have := j.isLt; omega
        rw [pow_succ, Matrix.mul_apply]
        have hih := ih ⟨j.val + 1, hj1⟩ (by change m - 1 - (j.val + 1) ≤ k; omega)
        have hterm : 0 < (M ^ k) top ⟨j.val + 1, hj1⟩ * M ⟨j.val + 1, hj1⟩ j :=
          mul_pos hih (by linarith [hdown j hj1])
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun r _ => mul_nonneg (matrix_pow_nonneg hM_nn k top r) (hM_nn r j))
          (Finset.mem_univ (⟨j.val + 1, hj1⟩ : Fin m)))
  intro i j
  have hpow : M ^ (2 * m) = M ^ m * M ^ m := by rw [two_mul, pow_add]
  rw [hpow, Matrix.mul_apply]
  have h1 := hreach_top m i (by omega)
  have h2 := hfrom_top m j (by omega)
  have hterm : 0 < (M ^ m) i top * (M ^ m) top j := mul_pos h1 h2
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun r _ => mul_nonneg (matrix_pow_nonneg hM_nn m i r) (matrix_pow_nonneg hM_nn m r j))
    (Finset.mem_univ top))

/-- Collatz–Wielandt upper bound: any `R > 0`, `w > 0` with `M w ≤ R w` gives `ρ(M) ≤ R`. -/
lemma spectralRadius_le_of_cw {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {R : ℝ}
    (hR : 0 < R) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hMw : ∀ i, (M.mulVec w) i ≤ R * w i) :
    spectralRadius M ≤ R :=
  csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hR, w, hw, hMw⟩

/-- Collatz–Wielandt lower bound: for nonnegative `M`, any `v ≥ 0` (nonzero) with `L v ≤ M v`
gives `L ≤ ρ(M)`. -/
lemma le_spectralRadius_of_cw {m : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {L : ℝ} {v : Fin m → ℝ}
    (_hv_nn : ∀ i, 0 ≤ v i) (hv_pos : ∃ i, 0 < v i) (hMv : ∀ i, L * v i ≤ (M.mulVec v) i) :
    L ≤ spectralRadius M := by
  have hne : { R : ℝ | 0 < R ∧ ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (M.mulVec w) i ≤ R * w i }.Nonempty := by
    let B := (∑ i : Fin m, ∑ j : Fin m, M i j) + 1
    refine ⟨B, by
      have : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, M i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i j
      linarith, fun _ => 1, fun _ => zero_lt_one, fun i => ?_⟩
    unfold Matrix.mulVec dotProduct
    simp only [mul_one]
    have hle : ∑ j : Fin m, M i j ≤ ∑ r : Fin m, ∑ j : Fin m, M r j :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun j _ => hM r j) (Finset.mem_univ i)
    linarith
  apply le_csInf hne
  rintro R ⟨hR, w, hw, hMw⟩
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => v i / w i) huniv
  obtain ⟨j₀, hj₀⟩ := hv_pos
  have hα_pos : 0 < v i₀ / w i₀ := lt_of_lt_of_le (div_pos hj₀ (hw j₀)) (hi₀ j₀ (Finset.mem_univ j₀))
  have hv_le : ∀ j : Fin m, v j ≤ (v i₀ / w i₀) * w j := fun j =>
    (div_le_iff₀ (hw j)).1 (hi₀ j (Finset.mem_univ j))
  have hstep : (M.mulVec v) i₀ ≤ (v i₀ / w i₀) * (M.mulVec w) i₀ := by
    unfold Matrix.mulVec dotProduct; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc M i₀ j * v j ≤ M i₀ j * ((v i₀ / w i₀) * w j) :=
          mul_le_mul_of_nonneg_left (hv_le j) (hM i₀ j)
      _ = (v i₀ / w i₀) * (M i₀ j * w j) := by ring
  have h1 := hMv i₀
  have h2 := hMw i₀
  have hv_eq : v i₀ = (v i₀ / w i₀) * w i₀ := (div_mul_cancel₀ (v i₀) (hw i₀).ne').symm
  have hvi0_pos : 0 < v i₀ := by rw [hv_eq]; exact mul_pos hα_pos (hw i₀)
  have hchain : L * v i₀ ≤ R * v i₀ := by
    calc L * v i₀ ≤ (M.mulVec v) i₀ := h1
      _ ≤ (v i₀ / w i₀) * (M.mulVec w) i₀ := hstep
      _ ≤ (v i₀ / w i₀) * (R * w i₀) := mul_le_mul_of_nonneg_left h2 hα_pos.le
      _ = R * ((v i₀ / w i₀) * w i₀) := by ring
      _ = R * v i₀ := by rw [← hv_eq]
  nlinarith

/-- Strict Collatz–Wielandt lower bound: for nonnegative `M`, `v > 0` with `L v < M v`
gives `L < ρ(M)`. -/
lemma lt_spectralRadius_of_cw {m : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {L : ℝ} {v : Fin m → ℝ}
    (hv : ∀ i, 0 < v i) (hMv : ∀ i, L * v i < (M.mulVec v) i) :
    L < spectralRadius M := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i => ((M.mulVec v) i - L * v i) / v i) huniv
  let ε := ((M.mulVec v) i₀ - L * v i₀) / v i₀
  have hε_pos : 0 < ε := div_pos (by linarith [hMv i₀]) (hv i₀)
  have hle : ∀ i : Fin m, (L + ε) * v i ≤ (M.mulVec v) i := by
    intro i
    have h1 : ε ≤ ((M.mulVec v) i - L * v i) / v i := hi₀ i (Finset.mem_univ i)
    have h2 := (le_div_iff₀ (hv i)).1 h1
    linarith
  have hbound := le_spectralRadius_of_cw hm hM (fun i => (hv i).le) ⟨⟨0, hm⟩, hv ⟨0, hm⟩⟩ hle
  linarith

/-- **Wielandt (1950) Elementary Monotone Perron–Frobenius Theorem for `bMatrix m p`:**
For every `m ≥ 1` and Catalan table `p ∈ T_m`, `bMatrix m p` has a strictly positive, strictly
increasing eigenvector `x : Fin m → ℝ` with eigenvalue `ρ = spectralRadius (bMatrix m p) ≥ 1`
(and `1 < ρ` when `m ≥ 2`). -/
theorem bMatrix_perron_exists {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∃ x : Fin m → ℝ, (∀ i, 0 < x i) ∧ StrictMono x ∧
      (bMatrix m p).mulVec x = (spectralRadius (bMatrix m p)) • x ∧
      1 ≤ spectralRadius (bMatrix m p) ∧
      (2 ≤ m → 1 < spectralRadius (bMatrix m p)) := by
  let M := bMatrix m p
  have hm : 0 < m := hp.1
  have hM_nn : ∀ i j, 0 ≤ M i j := bMatrix_nonneg p
  have hprim : ∀ i j : Fin m, 0 < (M ^ (2 * m)) i j := bMatrix_primitive hp
  let B : ℝ := (∑ i : Fin m, ∑ j : Fin m, M i j) + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, M i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM_nn i j
    linarith
  have hcont_sum : ∀ (g : Fin m → ((Fin m → ℝ) × ℝ) → ℝ),
      (∀ i, Continuous (g i)) → Continuous (fun a => ∑ i : Fin m, g i a) := by
    intro g hg
    have haux : ∀ s : Finset (Fin m), Continuous (fun a => ∑ i ∈ s, g i a) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons b s hb ih =>
        have heq : (fun a => ∑ i ∈ Finset.cons b s hb, g i a) = fun a => g b a + ∑ i ∈ s, g i a := by
          funext a; exact Finset.sum_cons hb
        rw [heq]; exact (hg b).add ih
    exact haux Finset.univ
  -- Compact monotone simplex slice `S ⊆ (Fin m → ℝ) × ℝ`
  let S : Set ((Fin m → ℝ) × ℝ) :=
    { q | (∀ i, 0 ≤ q.1 i) ∧ (∑ i : Fin m, q.1 i = 1) ∧ Monotone q.1 ∧
          0 ≤ q.2 ∧ q.2 ≤ B ∧ ∀ i, q.2 * q.1 i ≤ (M.mulVec q.1) i }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { q : (Fin m → ℝ) × ℝ | ∀ i, 0 ≤ q.1 i } := by
      have heq : { q : (Fin m → ℝ) × ℝ | ∀ i, 0 ≤ q.1 i } = ⋂ i : Fin m, { q | 0 ≤ q.1 i } := by ext; simp
      rw [heq]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
    have h2 : IsClosed { q : (Fin m → ℝ) × ℝ | ∑ i : Fin m, q.1 i = 1 } :=
      isClosed_eq (hcont_sum (fun i q => q.1 i) fun i => (continuous_apply i).comp continuous_fst) continuous_const
    have h3 : IsClosed { q : (Fin m → ℝ) × ℝ | Monotone q.1 } := by
      have heq : { q : (Fin m → ℝ) × ℝ | Monotone q.1 } =
          ⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i ≤ j, { q | q.1 i ≤ q.1 j } := by
        ext q; simp [Monotone]
      rw [heq]; exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply i).comp continuous_fst) ((continuous_apply j).comp continuous_fst)
    have h4 : IsClosed { q : (Fin m → ℝ) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ B } :=
      (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const)
    have h5 : IsClosed { q : (Fin m → ℝ) × ℝ | ∀ i, q.2 * q.1 i ≤ (M.mulVec q.1) i } := by
      have heq : { q : (Fin m → ℝ) × ℝ | ∀ i, q.2 * q.1 i ≤ (M.mulVec q.1) i } =
          ⋂ i : Fin m, { q | q.2 * q.1 i ≤ ∑ j : Fin m, M i j * q.1 j } := by
        ext q; simp [Matrix.mulVec, dotProduct]
      rw [heq]; exact isClosed_iInter fun i =>
        isClosed_le (continuous_snd.mul ((continuous_apply i).comp continuous_fst))
          (hcont_sum (fun j q => M i j * q.1 j) fun j =>
            continuous_const.mul ((continuous_apply j).comp continuous_fst))
    have hEq : S = { q | ∀ i, 0 ≤ q.1 i } ∩ ({ q | ∑ i : Fin m, q.1 i = 1 } ∩
        ({ q | Monotone q.1 } ∩ ({ q | 0 ≤ q.2 ∧ q.2 ≤ B } ∩
          { q | ∀ i, q.2 * q.1 i ≤ (M.mulVec q.1) i }))) := by
      ext q; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hEq]; exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hS_compact : IsCompact S := by
    refine ((isCompact_Icc (a := (fun _ : Fin m => (0 : ℝ))) (b := (fun _ => (1 : ℝ)))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := B))).of_isClosed_subset hS_closed ?_
    rintro ⟨v, lam⟩ ⟨hv0, hvsum, _, hlam0, hlamB, _⟩
    refine ⟨⟨hv0, fun i => ?_⟩, ⟨hlam0, hlamB⟩⟩
    calc v i ≤ ∑ j : Fin m, v j := Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
      _ = 1 := hvsum
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let v0 : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  have hv0_mem : (v0, 1) ∈ S := by
    refine ⟨fun _ => by dsimp only [v0]; positivity, ?_, fun _ _ _ => le_rfl,
      zero_le_one, ?_, fun i => ?_⟩
    · simp only [v0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    · have : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, M i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM_nn i j
      linarith
    · rw [one_mul, bMatrix_mulVec_eq hp v0 i]
      have hanc_nn : 0 ≤ bAncSum p v0 i.val i.val := by
        have haux : ∀ c : ℕ, c < m → 0 ≤ bAncSum p v0 c c := by
          intro c; induction c using Nat.strong_induction_on with
          | ind c ihc =>
            intro hcm; cases c with
            | zero => exact le_rfl
            | succ c' =>
              rw [bAncSum_succ hp v0 hcm]
              have hplt := hp.2.2.2.1 (c' + 1) (by omega) hcm
              linarith [show (0 : ℝ) ≤ v0 ⟨c', by omega⟩ by dsimp only [v0]; positivity,
                ihc (p (c' + 1)) hplt (lt_trans hplt hcm)]
        exact haux i.val i.isLt
      simp only [v0] at hanc_nn ⊢; linarith
  obtain ⟨⟨x, ρ⟩, hxS, hmax⟩ := hS_compact.exists_isMaxOn ⟨(v0, 1), hv0_mem⟩ continuous_snd.continuousOn
  obtain ⟨hx_nn, hx_sum, hx_mono, hρ_nn, hρ_B, hMx_ge⟩ := hxS
  have hρ_ge1 : 1 ≤ ρ := hmax hv0_mem
  have hx_ex_pos : ∃ j : Fin m, 0 < x j := by
    by_contra hnot; push Not at hnot
    have h0 : ∑ j : Fin m, x j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hnot j) (hx_nn j)
    linarith
  have hpow_mono : ∀ (k : ℕ) (v : Fin m → ℝ), (∀ i, 0 ≤ v i) → Monotone v →
      (∀ i, 0 ≤ ((M ^ k).mulVec v) i) ∧ Monotone ((M ^ k).mulVec v) := by
    intro k; induction k with
    | zero => intro v hv hvm; simp [pow_zero, hv, hvm]
    | succ k ih =>
      intro v hv hvm
      obtain ⟨h1, h2⟩ := ih v hv hvm
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine ⟨fun i => ?_, bMatrix_mulVec_mono hp h1 h2⟩
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hM_nn i j) (h1 j)
  have heig : M.mulVec x = ρ • x := by
    by_contra hne
    have hex_strict : ∃ j₀ : Fin m, ρ * x j₀ < (M.mulVec x) j₀ := by
      by_contra hall; push Not at hall
      exact hne (funext fun i => le_antisymm (hall i) (hMx_ge i))
    obtain ⟨j₀, hj₀⟩ := hex_strict
    let w := (M ^ (2 * m)).mulVec x
    have hw_pos : ∀ i : Fin m, 0 < w i := by
      intro i; obtain ⟨j₁, hj₁⟩ := hx_ex_pos
      unfold w Matrix.mulVec dotProduct
      exact lt_of_lt_of_le (mul_pos (hprim i j₁) hj₁)
        (Finset.single_le_sum (fun j _ => mul_nonneg (hprim i j).le (hx_nn j)) (Finset.mem_univ j₁))
    have hw_mono : Monotone w := (hpow_mono (2 * m) x hx_nn hx_mono).2
    have hMw_gt : ∀ i : Fin m, ρ * w i < (M.mulVec w) i := by
      intro i
      have hcomm : M.mulVec w - ρ • w = (M ^ (2 * m)).mulVec (M.mulVec x - ρ • x) := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← pow_succ', pow_succ, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_sub, Matrix.mulVec_smul]
      have hdiff : (M.mulVec w) i - ρ * w i = ((M ^ (2 * m)).mulVec (M.mulVec x - ρ • x)) i := by
        have := congrFun hcomm i; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this
      have hpos : 0 < ((M ^ (2 * m)).mulVec (M.mulVec x - ρ • x)) i := by
        unfold Matrix.mulVec dotProduct
        have hz_nn : ∀ j : Fin m, 0 ≤ (M.mulVec x - ρ • x) j := fun j => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hMx_ge j]
        have hz_j0 : 0 < (M.mulVec x - ρ • x) j₀ := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
        exact lt_of_lt_of_le (mul_pos (hprim i j₀) hz_j0)
          (Finset.single_le_sum (fun j _ => mul_nonneg (hprim i j).le (hz_nn j)) (Finset.mem_univ j₀))
      linarith
    have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i => ((M.mulVec w) i - ρ * w i) / w i) huniv
    let ε := ((M.mulVec w) i₀ - ρ * w i₀) / w i₀
    have hε_pos : 0 < ε := div_pos (by linarith [hMw_gt i₀]) (hw_pos i₀)
    let W := ∑ i : Fin m, w i
    have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) huniv
    let w' : Fin m → ℝ := fun i => w i / W
    have hw'_mem : (w', ρ + ε) ∈ S := by
      refine ⟨fun i => div_nonneg (hw_pos i).le hW_pos.le, ?_, fun a b hab =>
        div_le_div_of_nonneg_right (hw_mono hab) hW_pos.le, by linarith, ?_, fun i => ?_⟩
      · dsimp only [w']
        have heq : ∑ i : Fin m, w i / W = W / W := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (div_eq_mul_inv _ _).symm
        rw [heq]; exact div_self hW_pos.ne'
      · obtain ⟨im, _, him⟩ := Finset.exists_max_image Finset.univ w' huniv
        have hw'm_pos : 0 < w' im := div_pos (hw_pos im) hW_pos
        have hMw_le : (M.mulVec w') im ≤ (∑ j : Fin m, M im j) * w' im := by
          unfold Matrix.mulVec dotProduct; rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (him j (Finset.mem_univ j)) (hM_nn im j)
        have hsum_le_B : ∑ j : Fin m, M im j ≤ B := by
          have h1 : ∑ j : Fin m, M im j ≤ ∑ r : Fin m, ∑ j : Fin m, M r j :=
            Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun j _ => hM_nn r j) (Finset.mem_univ im)
          linarith
        have hstep : (ρ + ε) * w' im ≤ (M.mulVec w') im := by
          have h1 : ε ≤ ((M.mulVec w) im - ρ * w im) / w im := hi₀ im (Finset.mem_univ im)
          have h2 := (le_div_iff₀ (hw_pos im)).1 h1
          have hMw' : (M.mulVec w') im = (M.mulVec w) im / W := by
            unfold Matrix.mulVec dotProduct; dsimp only [w']
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hMw']; dsimp only [w']
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hW_pos]; linarith
        nlinarith
      · have h1 : ε ≤ ((M.mulVec w) i - ρ * w i) / w i := hi₀ i (Finset.mem_univ i)
        have h2 := (le_div_iff₀ (hw_pos i)).1 h1
        have hMw' : (M.mulVec w') i = (M.mulVec w) i / W := by
          unfold Matrix.mulVec dotProduct; dsimp only [w']
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hMw']; dsimp only [w']
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hW_pos]; linarith
    have hle := hmax hw'_mem
    change ρ + ε ≤ ρ at hle; linarith
  have hpow_eig : ∀ k : ℕ, (M ^ k).mulVec x = (ρ ^ k) • x := by
    intro k; induction k with
    | zero => simp [pow_zero]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, mul_comm, pow_succ']
  have hx_pos : ∀ i : Fin m, 0 < x i := by
    intro i
    obtain ⟨j₁, hj₁⟩ := hx_ex_pos
    have hpos : 0 < ((M ^ (2 * m)).mulVec x) i := by
      unfold Matrix.mulVec dotProduct
      exact lt_of_lt_of_le (mul_pos (hprim i j₁) hj₁)
        (Finset.single_le_sum (fun j _ => mul_nonneg (hprim i j).le (hx_nn j)) (Finset.mem_univ j₁))
    rw [hpow_eig (2 * m)] at hpos
    simp only [Pi.smul_apply, smul_eq_mul] at hpos
    have hρpow : 0 < ρ ^ (2 * m) := pow_pos (by linarith) _
    nlinarith
  have hρ_eq : spectralRadius M = ρ := by
    apply le_antisymm
    · exact spectralRadius_le_of_cw (by linarith) hx_pos fun i => by
        rw [heig]; simp [Pi.smul_apply, smul_eq_mul]
    · exact le_spectralRadius_of_cw hm hM_nn hx_nn ⟨⟨0, hm⟩, hx_pos ⟨0, hm⟩⟩ fun i => by
        rw [heig]; simp [Pi.smul_apply, smul_eq_mul]
  have hx_step : ∀ (i : ℕ) (hi : i + 1 < m), x ⟨i, by omega⟩ < x ⟨i + 1, hi⟩ := by
    intro i; induction i with
    | zero =>
      intro hi
      have h0 : ρ * x ⟨0, by omega⟩ = x ⟨catalanQ p m 0 - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := 0) (by omega); omega⟩ := by
        have := congrFun heig ⟨0, by omega⟩
        rw [bMatrix_mulVec_eq hp x ⟨0, by omega⟩, bAncSum_zero, zero_add] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this.symm
      have h1 : ρ * x ⟨1, hi⟩ = x ⟨0, by omega⟩ + x ⟨catalanQ p m 1 - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := 1) hi; omega⟩ := by
        have := congrFun heig ⟨1, hi⟩
        rw [bMatrix_mulVec_eq hp x ⟨1, hi⟩, bAncSum_succ hp x hi] at this
        have hp1 : p 1 = 0 := by have := hp.2.2.2.1 1 le_rfl hi; omega
        rw [hp1, bAncSum_zero, add_zero] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this.symm
      have hq := catalanQ_mono hp (Nat.zero_le 1) hi
      have hx_q : x ⟨catalanQ p m 0 - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := 0) (by omega); omega⟩ ≤
          x ⟨catalanQ p m 1 - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := 1) hi; omega⟩ :=
        hx_mono (show _ ≤ _ by change catalanQ p m 0 - 1 ≤ catalanQ p m 1 - 1; omega)
      have hx0 := hx_pos ⟨0, by omega⟩
      nlinarith
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hi1 : ρ * x ⟨i + 1, by omega⟩ =
          x ⟨i, by omega⟩ + bAncSum p x (p (i + 1)) (p (i + 1)) +
          x ⟨catalanQ p m (i + 1) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := i + 1) (by omega); omega⟩ := by
        have := congrFun heig ⟨i + 1, by omega⟩
        rw [bMatrix_mulVec_eq hp x ⟨i + 1, by omega⟩, bAncSum_succ hp x (by omega)] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this.symm
      have hi2 : ρ * x ⟨i + 2, hi⟩ =
          x ⟨i + 1, by omega⟩ + bAncSum p x (p (i + 2)) (p (i + 2)) +
          x ⟨catalanQ p m (i + 2) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := i + 2) hi; omega⟩ := by
        have := congrFun heig ⟨i + 2, hi⟩
        rw [bMatrix_mulVec_eq hp x ⟨i + 2, hi⟩, bAncSum_succ hp x hi] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this.symm
      have hp_le := hp.2.2.2.2 (i + 1) (i + 2) (by omega) hi.le
      have hp2_lt := hp.2.2.2.1 (i + 2) (by omega) hi
      have hanc_le := bAncSum_mono hp hx_nn hx_mono (p (i + 2)) (lt_trans hp2_lt hi) (p (i + 1)) hp_le
      have hq := catalanQ_mono hp (i₁ := i + 1) (i₂ := i + 2) (by omega) hi
      have hx_q : x ⟨catalanQ p m (i + 1) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := i + 1) (by omega); omega⟩ ≤
          x ⟨catalanQ p m (i + 2) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := i + 2) hi; omega⟩ :=
        hx_mono (show _ ≤ _ by change catalanQ p m (i + 1) - 1 ≤ catalanQ p m (i + 2) - 1; omega)
      nlinarith
  have hx_strict : StrictMono x := by
    intro a b hab
    have aux : ∀ d : ℕ, ∀ (a b : Fin m), b.val = a.val + d + 1 → x a < x b := by
      intro d; induction d with
      | zero =>
        intro a b h
        have ha1 : a.val + 1 < m := by have := b.isLt; omega
        have hbeq : b = ⟨a.val + 1, ha1⟩ := Fin.ext (by omega)
        rw [hbeq]; exact hx_step a.val ha1
      | succ d ihd =>
        intro a b h
        have ha1 : a.val + 1 < m := by have := b.isLt; omega
        exact lt_trans (hx_step a.val ha1) (ihd ⟨a.val + 1, ha1⟩ b (by change b.val = (a.val + 1) + d + 1; omega))
    exact aux (b.val - a.val - 1) a b (by have : a.val < b.val := hab; omega)
  have hρ_gt1 : 2 ≤ m → 1 < ρ := by
    intro hm2
    have hlast_eq := congrFun heig ⟨m - 1, by omega⟩
    rw [bMatrix_mulVec_eq hp x ⟨m - 1, by omega⟩] at hlast_eq
    have hqm : catalanQ p m (m - 1) - 1 = m - 1 := by rw [catalanQ_last hp]
    have hanc_pos : 0 < bAncSum p x (m - 1) (m - 1) := by
      have hm1 : (m - 2) + 1 = m - 1 := by omega
      rw [← hm1, bAncSum_succ hp x (by omega)]
      have hplt := hp.2.2.2.1 (m - 2 + 1) (by omega) (by omega)
      have hnn : 0 ≤ bAncSum p x (p (m - 2 + 1)) (p (m - 2 + 1)) :=
        bAncSum_mono hp hx_nn hx_mono (p (m - 2 + 1)) (by omega) 0 (Nat.zero_le _)
      linarith [hx_pos ⟨m - 2, by omega⟩]
    have hfin : (⟨catalanQ p m (m - 1) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := m - 1) (by omega); omega⟩ : Fin m) =
        ⟨m - 1, by omega⟩ := Fin.ext hqm
    rw [hfin] at hlast_eq
    simp only [Pi.smul_apply, smul_eq_mul] at hlast_eq
    have hxm := hx_pos ⟨m - 1, by omega⟩
    nlinarith
  exact ⟨x, hx_pos, hx_strict, hρ_eq ▸ heig, hρ_eq ▸ hρ_ge1, fun hm2 => hρ_eq ▸ hρ_gt1 hm2⟩

/-- **Strict 1-Step Extension Monotonicity:**
Extending any Catalan table `p ∈ T_m` by `p'(m) = m - 1` strictly increases `ρ(B_p)`. -/
theorem exists_catalan_ext_strict {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∃ p' : ℕ → ℕ, IsCatalanTable (m + 1) p' ∧
      spectralRadius (bMatrix m p) < spectralRadius (bMatrix (m + 1) p') := by
  let p' : ℕ → ℕ := fun j => if j < m then p j else if j = m then m - 1 else m + 1
  have hp' : IsCatalanTable (m + 1) p' := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · simp [p', hp.1, hp.2.1]
    · simp [p']
    · intro j hj1 hjm
      dsimp only [p']; split_ifs with h1 h2
      · exact hp.2.2.2.1 j hj1 h1
      · omega
      · omega
    · intro i j hij hjm
      dsimp only [p']; split_ifs with h1 h2 h3 h4 h5 h6
      · exact hp.2.2.2.2 i j hij h2.le
      · by_cases hi0 : i = 0
        · rw [hi0, hp.2.1]; omega
        · have := hp.2.2.2.1 i (by omega) h1; omega
      · have := hp.2.2.2.2 i m h1.le le_rfl; rw [hp.2.2.1] at this; omega
      · omega
      · exact le_rfl
      · omega
      · omega
      · omega
      · exact le_rfl
  refine ⟨p', hp', ?_⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hρ1 : spectralRadius (bMatrix 1 p) ≤ 1 := by
      apply spectralRadius_le_of_cw zero_lt_one (fun _ => zero_lt_one)
      intro i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [bMatrix_mulVec_eq hp (fun _ => 1) 0]; simp only [Fin.val_zero, bAncSum_zero]; norm_num
    let v : Fin 2 → ℝ := fun i => if i = 0 then 2 else 3
    have hlt : 1 < spectralRadius (bMatrix 2 p') := by
      apply lt_spectralRadius_of_cw (by omega) (bMatrix_nonneg p') (v := v)
        (fun i => by fin_cases i <;> norm_num [v])
      intro i; rw [bMatrix_mulVec_eq hp' v i]
      fin_cases i
      · have hq0 : catalanQ p' 2 0 = 2 := by
          obtain ⟨a, b, c, _⟩ := catalanQ_spec hp' (i := 0) (by omega)
          change 1 ≤ catalanQ p' 2 0 at a
          change catalanQ p' 2 0 ≤ 2 at b
          change 0 < p' (catalanQ p' 2 0) at c
          have hp'1 : p' 1 = 0 := by simp [p']
          by_cases h : catalanQ p' 2 0 = 1
          · rw [h, hp'1] at c; omega
          · omega
        simp only [bAncSum_zero, hq0, v]; norm_num
      · have hq1 : catalanQ p' 2 1 = 2 := catalanQ_last hp'
        rw [bAncSum_succ hp' v (by omega)]
        have hp'1 : p' 1 = 0 := by simp [p']
        rw [hp'1, bAncSum_zero]; simp only [hq1, v]; norm_num
    linarith
  · have hm2 : 2 ≤ m := by have := hp.1; omega
    obtain ⟨x, hx_pos, _, heig, _, hρ_gt1⟩ := bMatrix_perron_exists hp
    set ρ := spectralRadius (bMatrix m p)
    have hanc_eq : ∀ c : ℕ, c < m → ∀ (w : Fin (m + 1) → ℝ),
        (∀ i : Fin m, w ⟨i.val, by omega⟩ = x i) →
        bAncSum p' w c c = bAncSum p x c c := by
      intro c; induction c using Nat.strong_induction_on with
      | ind c ihc =>
        intro hcm w hw
        cases c with
        | zero => rfl
        | succ c' =>
          rw [bAncSum_succ hp' w (by omega), bAncSum_succ hp x hcm]
          have hp'_eq : p' (c' + 1) = p (c' + 1) := by simp [p', hcm]
          rw [hp'_eq, hw ⟨c', by omega⟩]
          have hplt := hp.2.2.2.1 (c' + 1) (by omega) hcm
          rw [ihc (p (c' + 1)) hplt (lt_trans hplt hcm) w hw]
    have hq_eq : ∀ i : ℕ, i + 1 < m → catalanQ p' (m + 1) i = catalanQ p m i := by
      intro i hi
      obtain ⟨a1, a2, a3, a4⟩ := catalanQ_spec hp (i := i) (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := catalanQ_spec hp' (i := i) (by omega)
      have hp'_gt : i < p' (catalanQ p m i) := by
        dsimp only [p']; split_ifs with hlt heq
        · exact a3
        · omega
        · omega
      have hle1 : catalanQ p' (m + 1) i ≤ catalanQ p m i := by
        by_contra hgt; have := b4 (catalanQ p m i) a1 (by omega); omega
      have hle2 : catalanQ p m i ≤ catalanQ p' (m + 1) i := by
        by_contra hgt
        have hlt_m : catalanQ p' (m + 1) i < m := by omega
        have hp'_e : p' (catalanQ p' (m + 1) i) = p (catalanQ p' (m + 1) i) := by simp [p', hlt_m]
        have := a4 (catalanQ p' (m + 1) i) b1 (by omega); omega
      omega
    have hq_m1 : catalanQ p' (m + 1) (m - 1) = m + 1 := by
      set q := catalanQ p' (m + 1) (m - 1) with hq_def
      obtain ⟨b1, b2, b3, _⟩ := catalanQ_spec hp' (i := m - 1) (by omega)
      rw [← hq_def] at b1 b2 b3
      by_contra hne
      have hle : q ≤ m := by omega
      have hp'_le : p' q ≤ m - 1 := by
        dsimp only [p']; split_ifs with h1 h2
        · have := hp.2.2.2.1 q b1 h1; omega
        · exact le_rfl
        · omega
      omega
    let xm : ℝ := ρ / (ρ - 1) * x ⟨m - 1, by omega⟩
    let x' : Fin (m + 1) → ℝ := fun i => if h : i.val < m then x ⟨i.val, h⟩ else xm
    have hx'_agree : ∀ i : Fin m, x' ⟨i.val, by omega⟩ = x i := fun i => by simp [x', i.isLt]
    have hxm_gt : x ⟨m - 1, by omega⟩ < xm := by
      have h1 : 1 < ρ / (ρ - 1) := by rw [one_lt_div (by linarith [hρ_gt1 hm2])]; linarith [hρ_gt1 hm2]
      have hx_last := hx_pos ⟨m - 1, by omega⟩
      dsimp only [xm]; nlinarith
    have hx'_pos : ∀ i : Fin (m + 1), 0 < x' i := fun i => by
      dsimp only [x']; split_ifs with h
      · exact hx_pos ⟨i.val, h⟩
      · linarith [hx_pos ⟨m - 1, by omega⟩]
    have hge : ∀ i : Fin (m + 1), ρ * x' i ≤ ((bMatrix (m + 1) p').mulVec x') i := by
      intro i
      rw [bMatrix_mulVec_eq hp' x' i]
      by_cases hi1 : i.val + 1 < m
      · have him : i.val < m := by omega
        rw [hanc_eq i.val him x' hx'_agree]
        have hqi := hq_eq i.val hi1
        obtain ⟨hq1, hq2, _, _⟩ := catalanQ_spec hp (i := i.val) him
        have hql : catalanQ p' (m + 1) i.val - 1 < m := by rw [hqi]; omega
        have hrow := congrFun heig ⟨i.val, him⟩
        rw [bMatrix_mulVec_eq hp x ⟨i.val, him⟩] at hrow
        simp only [x', him, hql, ↓reduceDIte, Pi.smul_apply, smul_eq_mul] at hrow ⊢
        have hfin : (⟨catalanQ p' (m + 1) i.val - 1, hql⟩ : Fin m) = ⟨catalanQ p m i.val - 1, by omega⟩ :=
          Fin.ext (by simp [hqi])
        rw [hfin]; linarith
      · by_cases him : i.val < m
        · have hieq : i.val = m - 1 := by omega
          rw [hanc_eq i.val him x' hx'_agree]
          have hqi : catalanQ p' (m + 1) i.val = m + 1 := by rw [hieq]; exact hq_m1
          have hrow := congrFun heig ⟨m - 1, by omega⟩
          rw [bMatrix_mulVec_eq hp x ⟨m - 1, by omega⟩] at hrow
          have hqm : catalanQ p m (m - 1) - 1 = m - 1 := by rw [catalanQ_last hp]
          have hfin : (⟨catalanQ p m (m - 1) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := m - 1) (by omega); omega⟩ : Fin m) =
              ⟨m - 1, by omega⟩ := Fin.ext hqm
          rw [hfin] at hrow
          simp only [Pi.smul_apply, smul_eq_mul] at hrow
          have hxm_at : x' ⟨catalanQ p' (m + 1) i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp' (i := i.val) i.isLt; omega⟩ = xm := by
            simp [x', hqi]
          have hxi_at : x' i = x ⟨m - 1, by omega⟩ := by
            have : (⟨i.val, him⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hieq
            simp [x', him, this]
          rw [hxm_at, hxi_at, hieq]; linarith
        · have hieq : i.val = m := by have := Fin.is_le i; omega
          have hqm : catalanQ p' (m + 1) m = m + 1 := catalanQ_last hp'
          have hxi : x' i = xm := by simp [x', him]
          have hqval : x' ⟨catalanQ p' (m + 1) i.val - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp' (i := i.val) i.isLt; omega⟩ = xm := by
            simp [x', hieq, hqm]
          have hanc_m : bAncSum p' x' m m = ρ * x ⟨m - 1, by omega⟩ := by
            have hm1' : (m - 1) + 1 = m := by omega
            have hanc_eq_arg : ∀ a b : ℕ, a = b → bAncSum p' x' a a = bAncSum p' x' b b := by
              intro a b hab; subst hab; rfl
            have hsuc : bAncSum p' x' m m =
                x' ⟨m - 1, by omega⟩ + bAncSum p' x' (p' m) (p' m) := by
              rw [← hanc_eq_arg _ _ hm1', bAncSum_succ hp' x' (c := m - 1) (by omega),
                  hanc_eq_arg _ _ (congrArg p' hm1')]
            have hp'm : p' m = m - 1 := by simp [p']
            rw [hsuc, hp'm, hanc_eq (m - 1) (by omega) x' hx'_agree]
            have hxm1 : x' ⟨m - 1, by omega⟩ = x ⟨m - 1, by omega⟩ := hx'_agree ⟨m - 1, by omega⟩
            rw [hxm1]
            have hrow := congrFun heig ⟨m - 1, by omega⟩
            rw [bMatrix_mulVec_eq hp x ⟨m - 1, by omega⟩] at hrow
            have hfin : (⟨catalanQ p m (m - 1) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := m - 1) (by omega); omega⟩ : Fin m) =
                ⟨m - 1, by omega⟩ := Fin.ext (by change catalanQ p m (m - 1) - 1 = m - 1; rw [catalanQ_last hp])
            rw [hfin] at hrow
            simp only [Pi.smul_apply, smul_eq_mul] at hrow; linarith
          rw [hxi, hqval, hieq, hanc_m]
          have hcalc : ρ * x ⟨m - 1, by omega⟩ + xm = ρ * xm := by
            dsimp only [xm]; field_simp [show ρ - 1 ≠ 0 by linarith [hρ_gt1 hm2]]; ring
          linarith
    have hstrict : ρ * x' ⟨m - 1, by omega⟩ < ((bMatrix (m + 1) p').mulVec x') ⟨m - 1, by omega⟩ := by
      rw [bMatrix_mulVec_eq hp' x' ⟨m - 1, by omega⟩, hanc_eq (m - 1) (by omega) x' hx'_agree]
      have hxm_at : x' ⟨catalanQ p' (m + 1) (m - 1) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp' (i := m - 1) (by omega); omega⟩ = xm := by
        simp [x', hq_m1]
      have hxi_at : x' ⟨m - 1, by omega⟩ = x ⟨m - 1, by omega⟩ := hx'_agree ⟨m - 1, by omega⟩
      have hrow := congrFun heig ⟨m - 1, by omega⟩
      rw [bMatrix_mulVec_eq hp x ⟨m - 1, by omega⟩] at hrow
      have hfin : (⟨catalanQ p m (m - 1) - 1, by obtain ⟨a, b, _, _⟩ := catalanQ_spec hp (i := m - 1) (by omega); omega⟩ : Fin m) =
          ⟨m - 1, by omega⟩ := Fin.ext (by change catalanQ p m (m - 1) - 1 = m - 1; rw [catalanQ_last hp])
      rw [hfin] at hrow
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      rw [hxm_at, hxi_at]; linarith
    let M' := bMatrix (m + 1) p'
    have hprim' := bMatrix_primitive hp'
    let w := (M' ^ (2 * (m + 1))).mulVec x'
    apply lt_spectralRadius_of_cw (by omega) (bMatrix_nonneg p') (v := w)
    · intro i
      unfold w Matrix.mulVec dotProduct
      exact lt_of_lt_of_le (mul_pos (hprim' i 0) (hx'_pos 0))
        (Finset.single_le_sum (fun j _ => mul_nonneg (hprim' i j).le (hx'_pos j).le) (Finset.mem_univ 0))
    · intro i
      have hcomm : M'.mulVec w - ρ • w = (M' ^ (2 * (m + 1))).mulVec (M'.mulVec x' - ρ • x') := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← pow_succ', pow_succ, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_sub, Matrix.mulVec_smul]
      have hdiff : (M'.mulVec w) i - ρ * w i = ((M' ^ (2 * (m + 1))).mulVec (M'.mulVec x' - ρ • x')) i := by
        have := congrFun hcomm i; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this
      have hpos : 0 < ((M' ^ (2 * (m + 1))).mulVec (M'.mulVec x' - ρ • x')) i := by
        unfold Matrix.mulVec dotProduct
        have hz_nn : ∀ j : Fin (m + 1), 0 ≤ (M'.mulVec x' - ρ • x') j := fun j => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hge j]
        have hz_m1 : 0 < (M'.mulVec x' - ρ • x') ⟨m - 1, by omega⟩ := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
        exact lt_of_lt_of_le (mul_pos (hprim' i ⟨m - 1, by omega⟩) hz_m1)
          (Finset.single_le_sum (fun j _ => mul_nonneg (hprim' i j).le (hz_nn j))
            (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin (m + 1))))
      linarith

/-! ### 3. Exact Lag-1 Spectral Formula: `ρ(B_{lag-1, m}) = 1 + 2 cos(2π / (m + 3))` -/

lemma lag1Table_isCatalan (m : ℕ) (hm : 1 ≤ m) : IsCatalanTable m (lag1Table m) := by
  refine ⟨hm, by simp [lag1Table], by simp [lag1Table, show m ≠ 0 by omega], ?_, ?_⟩
  · intro j hj1 hjm; simp [lag1Table, show j ≠ 0 by omega, hjm]; omega
  · intro i j hij hjm; unfold lag1Table; split_ifs <;> omega

lemma catalanQ_lag1 {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i < m) :
    catalanQ (lag1Table m) m i = if i + 1 < m then i + 2 else m := by
  have hp := lag1Table_isCatalan m hm
  obtain ⟨h1, h2, h3, h4⟩ := catalanQ_spec hp hi
  split_ifs with hlt
  · have hgt : i < lag1Table m (i + 2) := by
      by_cases hlt2 : i + 2 < m
      · simp only [lag1Table, show i + 2 ≠ 0 by omega, ↓reduceIte, hlt2]; omega
      · simp only [lag1Table, show i + 2 ≠ 0 by omega, ↓reduceIte, hlt2]; omega
    have hle1 : catalanQ (lag1Table m) m i ≤ i + 2 := by
      by_contra h; have := h4 (i + 2) (by omega) (by omega); omega
    have hgt1 := catalanQ_gt_succ_of_lt hp hlt
    omega
  · have hieq : i = m - 1 := by omega
    rw [hieq]; exact catalanQ_last hp

/-- Closed-form positive eigenvector `w_k = (2 cos θ)^k sin((k + 2) θ)` (`θ = π / (m + 3)`)
proving `spectralRadius (bMatrix m (lag1Table m)) = 1 + 2 cos(2π / (m + 3))` for all `m ≥ 1`. -/
theorem lag1_spectral_formula (m : ℕ) (hm : 1 ≤ m) :
    IsCatalanTable m (lag1Table m) ∧
    spectralRadius (bMatrix m (lag1Table m)) =
      1 + 2 * Real.cos (2 * Real.pi / ((m : ℝ) + 3)) := by
  have hp := lag1Table_isCatalan m hm
  refine ⟨hp, ?_⟩
  let θ : ℝ := Real.pi / ((m : ℝ) + 3)
  have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm3_pos
  have hθ_lt_half : θ < Real.pi / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ hm3_pos zero_lt_two]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_half⟩
  have h2θ_eq : 2 * Real.pi / ((m : ℝ) + 3) = 2 * θ := by dsimp only [θ]; ring
  let R : ℝ := 1 + 2 * Real.cos (2 * θ)
  have hR_pos : 0 < R := by
    have h2θ_lt : 2 * θ ≤ Real.pi / 2 := by
      dsimp only [θ]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
      rw [mul_div_assoc', div_le_div_iff₀ hm3_pos zero_lt_two]; nlinarith [Real.pi_pos]
    have hcos2 : 0 ≤ Real.cos (2 * θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2θ_lt⟩
    dsimp only [R]; linarith
  let w : Fin m → ℝ := fun k => (2 * Real.cos θ) ^ k.val * Real.sin (((k.val : ℝ) + 2) * θ)
  have hw_pos : ∀ k : Fin m, 0 < w k := by
    intro k; dsimp only [w]
    apply mul_pos (pow_pos (by linarith) _)
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hk_lt : (k.val : ℝ) + 2 < (m : ℝ) + 3 := by
        have : (k.val : ℝ) < (m : ℝ) := Nat.cast_lt.2 k.isLt; linarith
      dsimp only [θ]; rw [mul_div_assoc', div_lt_iff₀ hm3_pos]; nlinarith [Real.pi_pos]
  -- Telescoping ancestor sum: `bAncSum (lag1Table m) w k k = (2 cos θ)^k sin(k θ)`
  have hanc : ∀ k : ℕ, k < m →
      bAncSum (lag1Table m) w k k = (2 * Real.cos θ) ^ k * Real.sin ((k : ℝ) * θ) := by
    intro k; induction k with
    | zero => intro _; simp [bAncSum_zero]
    | succ k ih =>
      intro hkm
      rw [bAncSum_succ hp w hkm]
      have hpk : lag1Table m (k + 1) = k := by simp [lag1Table, hkm]
      rw [hpk, ih (by omega)]
      dsimp only [w]
      have hsin_sum : Real.sin (((k : ℝ) + 2) * θ) + Real.sin ((k : ℝ) * θ) =
          2 * Real.cos θ * Real.sin (((k : ℝ) + 1) * θ) := by
        have h1 : ((k : ℝ) + 2) * θ = ((k : ℝ) + 1) * θ + θ := by ring
        have h2 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have hfactor : (2 * Real.cos θ) ^ k * Real.sin (((k : ℝ) + 2) * θ) +
          (2 * Real.cos θ) ^ k * Real.sin ((k : ℝ) * θ) =
          (2 * Real.cos θ) ^ k * (Real.sin (((k : ℝ) + 2) * θ) + Real.sin ((k : ℝ) * θ)) := by ring
      rw [hfactor, hsin_sum]; ring
  -- Exact eigenvector identity: `(bMatrix m (lag1Table m)).mulVec w = R • w`
  have heig : ∀ i : Fin m, ((bMatrix m (lag1Table m)).mulVec w) i = R * w i := by
    intro i
    rw [bMatrix_mulVec_eq hp w i, hanc i.val i.isLt]
    have hqi := catalanQ_lag1 hm i.isLt
    by_cases hilt : i.val + 1 < m
    · simp only [hilt, ↓reduceIte] at hqi
      have hfin : (⟨catalanQ (lag1Table m) m i.val - 1, by
          obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ : Fin m) = ⟨i.val + 1, hilt⟩ :=
        Fin.ext (by simp [hqi])
      rw [hfin]; dsimp only [w, R]
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have htrig : Real.sin ((i.val : ℝ) * θ) + 2 * Real.cos θ * Real.sin (((i.val : ℝ) + 1 + 2) * θ) =
          (1 + 2 * Real.cos (2 * θ)) * Real.sin (((i.val : ℝ) + 2) * θ) := by
        have ha : (i.val : ℝ) * θ = ((i.val : ℝ) + 2) * θ - 2 * θ := by ring
        have hb : ((i.val : ℝ) + 1 + 2) * θ = ((i.val : ℝ) + 2) * θ + θ := by ring
        rw [ha, hb, Real.sin_sub, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
        have hsq := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      have hlhs : (2 * Real.cos θ) ^ i.val * Real.sin ((i.val : ℝ) * θ) +
          (2 * Real.cos θ) ^ i.val * (2 * Real.cos θ) * Real.sin (((i.val : ℝ) + 1 + 2) * θ) =
          (2 * Real.cos θ) ^ i.val *
            (Real.sin ((i.val : ℝ) * θ) + 2 * Real.cos θ * Real.sin (((i.val : ℝ) + 1 + 2) * θ)) := by ring
      rw [hlhs, htrig]; ring
    · have hieq : i.val = m - 1 := by have := i.isLt; omega
      simp only [hilt, ↓reduceIte] at hqi
      have hfin : (⟨catalanQ (lag1Table m) m i.val - 1, by
          obtain ⟨a, b, _, _⟩ := catalanQ_spec hp i.isLt; omega⟩ : Fin m) = i :=
        Fin.ext (by change catalanQ (lag1Table m) m i.val - 1 = i.val; rw [hqi, hieq])
      rw [hfin]; dsimp only [w, R]
      have hpi : ((m : ℝ) + 3) * θ = Real.pi := by dsimp only [θ]; exact mul_div_cancel₀ _ hm3_pos.ne'
      have hi_cast : (i.val : ℝ) = (m : ℝ) - 1 := by
        rw [hieq, Nat.cast_sub hm, Nat.cast_one]
      have hsin1 : Real.sin ((i.val : ℝ) * θ) = Real.sin (4 * θ) := by
        have h1 : (i.val : ℝ) * θ = Real.pi - 4 * θ := by rw [hi_cast, ← hpi]; ring
        rw [h1, Real.sin_pi_sub]
      have hsin2 : Real.sin (((i.val : ℝ) + 2) * θ) = Real.sin (2 * θ) := by
        have h1 : ((i.val : ℝ) + 2) * θ = Real.pi - 2 * θ := by rw [hi_cast, ← hpi]; ring
        rw [h1, Real.sin_pi_sub]
      rw [hsin1, hsin2]
      have h4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
        rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
      rw [h4]; ring
  rw [h2θ_eq]
  apply le_antisymm
  · exact spectralRadius_le_of_cw hR_pos hw_pos fun i => (heig i).le
  · exact le_spectralRadius_of_cw hp.1 (bMatrix_nonneg _) (fun i => (hw_pos i).le)
      ⟨⟨0, hp.1⟩, hw_pos ⟨0, hp.1⟩⟩ fun i => (heig i).ge

/-! ### 4. Complete Proof of Meng §7 Spectral Theorem: `OB_n = max_{p ∈ T_n} ρ(B_p)` -/

lemma catalanQ_congr {m : ℕ} {p p' : ℕ → ℕ}
    (hp : IsCatalanTable m p) (hp' : IsCatalanTable m p')
    (h : ∀ j ≤ m, p j = p' j) {i : ℕ} (hi : i < m) :
    catalanQ p m i = catalanQ p' m i := by
  obtain ⟨a1, a2, a3, a4⟩ := catalanQ_spec hp hi
  obtain ⟨b1, b2, b3, b4⟩ := catalanQ_spec hp' hi
  have h1 : catalanQ p m i ≤ catalanQ p' m i := by
    by_contra hgt
    have := a4 (catalanQ p' m i) b1 (by omega)
    rw [h _ b2] at this; omega
  have h2 : catalanQ p' m i ≤ catalanQ p m i := by
    by_contra hgt
    have := b4 (catalanQ p m i) a1 (by omega)
    rw [← h _ a2] at this; omega
  omega

private lemma ancestorHit_congr {m : ℕ} {p p' : ℕ → ℕ}
    (hp : IsCatalanTable m p) (h : ∀ j ≤ m, p j = p' j) (k : ℕ) :
    ∀ (fuel cur : ℕ), cur < m → ancestorHit p k fuel cur = ancestorHit p' k fuel cur := by
  intro fuel
  induction fuel with
  | zero => intro cur _; simp [ancestorHit]
  | succ fuel ih =>
    intro cur hcur
    cases cur with
    | zero => simp [ancestorHit]
    | succ c =>
      simp only [ancestorHit]
      have hplt : p (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hcur
      rw [h (c + 1) (by omega), ih (p' (c + 1)) (by rw [← h (c + 1) (by omega)]; omega)]

/-- Two Catalan tables agreeing on `{0, ..., m}` induce identical `B_p` matrices. -/
lemma bMatrix_congr {m : ℕ} {p p' : ℕ → ℕ}
    (hp : IsCatalanTable m p) (hp' : IsCatalanTable m p')
    (h : ∀ j ≤ m, p j = p' j) : bMatrix m p = bMatrix m p' := by
  ext i k
  unfold bMatrix
  simp only [Matrix.of_apply, catalanQ_congr hp hp' h i.isLt,
    ancestorHit_congr hp h k.val i.val i.val i.isLt]

/-- Existence of a Catalan table `pMax ∈ T_n` maximizing `spectralRadius (bMatrix n p)`. -/
lemma exists_max_catalanTable (n : ℕ) (hn : 1 ≤ n) :
    ∃ pMax : ℕ → ℕ, IsCatalanTable n pMax ∧
      ∀ q : ℕ → ℕ, IsCatalanTable n q →
        spectralRadius (bMatrix n q) ≤ spectralRadius (bMatrix n pMax) := by
  classical
  let ofFin : (Fin (n + 1) → Fin (n + 1)) → ℕ → ℕ :=
    fun f j => if h : j ≤ n then (f ⟨j, by omega⟩).val else n
  let toFin : (q : ℕ → ℕ) → IsCatalanTable n q → (Fin (n + 1) → Fin (n + 1)) :=
    fun q hq j => ⟨q j.val, by
      have hle : q j.val ≤ q n := hq.2.2.2.2 j.val n (by omega) le_rfl
      rw [hq.2.2.1] at hle; omega⟩
  have hagree : ∀ (q : ℕ → ℕ) (hq : IsCatalanTable n q), ∀ j ≤ n, ofFin (toFin q hq) j = q j := by
    intro q hq j hj; simp [ofFin, toFin, hj]
  have hisCat : ∀ (q : ℕ → ℕ) (hq : IsCatalanTable n q), IsCatalanTable n (ofFin (toFin q hq)) := by
    intro q hq
    refine ⟨hq.1, ?_, ?_, ?_, ?_⟩
    · rw [hagree q hq 0 (by omega)]; exact hq.2.1
    · rw [hagree q hq n le_rfl]; exact hq.2.2.1
    · intro j hj1 hjn; rw [hagree q hq j (by omega)]; exact hq.2.2.2.1 j hj1 hjn
    · intro i j hij hjn
      rw [hagree q hq i (le_trans hij hjn), hagree q hq j hjn]
      exact hq.2.2.2.2 i j hij hjn
  let S : Finset (Fin (n + 1) → Fin (n + 1)) :=
    Finset.univ.filter (fun f => IsCatalanTable n (ofFin f))
  have hS_ne : S.Nonempty := by
    have hlag := lag1Table_isCatalan n hn
    exact ⟨toFin (lag1Table n) hlag, Finset.mem_filter.2 ⟨Finset.mem_univ _, hisCat _ hlag⟩⟩
  obtain ⟨fMax, hfMax_mem, hfMax_ge⟩ :=
    Finset.exists_max_image S (fun f => spectralRadius (bMatrix n (ofFin f))) hS_ne
  refine ⟨ofFin fMax, (Finset.mem_filter.1 hfMax_mem).2, fun q hq => ?_⟩
  have hmem : toFin q hq ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hisCat q hq⟩
  have hmat : bMatrix n q = bMatrix n (ofFin (toFin q hq)) :=
    bMatrix_congr hq (hisCat q hq) fun j hj => (hagree q hq j hj).symm
  rw [hmat]; exact hfMax_ge _ hmem

private lemma obBidCost_append_of_exists {l1 l2 : List ℝ} {u : ℝ} (h : ∃ x ∈ l1, u ≤ x) :
    obBidCost (l1 ++ l2) u = obBidCost l1 u := by
  induction l1 with
  | nil => rcases h with ⟨_, hm, _⟩; exact False.elim (List.not_mem_nil hm)
  | cons x xs ih =>
    simp only [List.cons_append, obBidCost]
    split_ifs with hux
    · rfl
    · have hex : ∃ y ∈ xs, u ≤ y := by
        rcases h with ⟨y, hy, huy⟩
        rcases List.mem_cons.1 hy with rfl | hys
        · exact False.elim (hux huy)
        · exact ⟨y, hys, huy⟩
      rw [ih hex]

private lemma obBidCost_append_of_lt {l1 l2 : List ℝ} {u : ℝ} (h : ∀ x ∈ l1, ¬ u ≤ x) :
    obBidCost (l1 ++ l2) u = l1.sum + obBidCost l2 u := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, obBidCost, List.sum_cons]
    have hux : ¬ u ≤ x := h x (List.mem_cons_self ..)
    simp only [hux, ↓reduceIte]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]; ring

private lemma obDetUniv_set_nonempty {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    { R : ℝ | ∃ bids : List ℝ, IsDetOBCompetitive U bids R }.Nonempty := by
  let dLast := U.d ⟨n - 1, by omega⟩
  let dFirst := U.d ⟨0, by omega⟩
  refine ⟨dLast / dFirst, [dLast], ⟨?_, ?_⟩, ?_⟩
  · intro x hx; rcases List.mem_singleton.1 hx with rfl; exact (hU.1 _).le
  · intro i
    exact ⟨dLast, List.mem_singleton.2 rfl, hU.2.monotone (show i ≤ ⟨n - 1, by omega⟩ by
      change i.val ≤ n - 1; have := i.isLt; omega)⟩
  · intro i
    have hle : U.d i ≤ dLast := hU.2.monotone (show i ≤ ⟨n - 1, by omega⟩ by
      change i.val ≤ n - 1; have := i.isLt; omega)
    have hge : dFirst ≤ U.d i := hU.2.monotone (show (⟨0, by omega⟩ : Fin n) ≤ i by
      change 0 ≤ i.val; omega)
    simp only [obBidCost, hle, ↓reduceIte]
    have hpos : 0 < dFirst := hU.1 _
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith [hU.1 ⟨n - 1, by omega⟩]

private lemma obDetUniv_set_bddBelow {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    BddBelow { R : ℝ | ∃ bids : List ℝ, IsDetOBCompetitive U bids R } := by
  refine ⟨0, fun R ⟨bids, hvalid, hcomp⟩ => ?_⟩
  have h0 := hcomp ⟨0, by omega⟩
  have hcost_nn : 0 ≤ obBidCost bids (U.d ⟨0, by omega⟩) := by
    have : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → 0 ≤ obBidCost l (U.d ⟨0, by omega⟩) := by
      intro l; induction l with
      | nil => intro _; simp [obBidCost]
      | cons x xs ih =>
        intro hnn; simp only [obBidCost]
        split_ifs
        · exact hnn x (List.mem_cons_self ..)
        · linarith [hnn x (List.mem_cons_self ..), ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy))]
    exact this bids hvalid.1
  have hpos : 0 < U.d ⟨0, by omega⟩ := hU.1 _
  nlinarith

/-- **Direction 1 (Lower bound):** Every Catalan table `p ∈ T_n` yields an explicit valid universe
`U_p` (its strictly increasing positive Perron vector) with `ρ(B_p) ≤ OB(U_p)`. -/
theorem exists_univ_ge_spectralRadius {n : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable n p) :
    ∃ U : OBUniverse n, U.Valid ∧ spectralRadius (bMatrix n p) ≤ obDetUniv U := by
  obtain ⟨x, hx_pos, hx_strict, heig, _, _⟩ := bMatrix_perron_exists hp
  set ρ := spectralRadius (bMatrix n p)
  let U : OBUniverse n := ⟨x⟩
  have hU : U.Valid := ⟨hx_pos, hx_strict⟩
  refine ⟨U, hU, le_csInf (obDetUniv_set_nonempty hp.1 hU) ?_⟩
  intro R ⟨bids, hvalid, hcomp⟩
  by_contra hlt
  push Not at hlt
  have hcontra : ∀ (l : List ℝ) (cur : ℕ) (acc : ℝ),
      cur < n → bAncSum p x cur cur ≤ acc →
      (∀ z ∈ l, 0 ≤ z) →
      (∀ i : Fin n, cur ≤ i.val → ∃ z ∈ l, U.d i ≤ z) →
      (∀ i : Fin n, cur ≤ i.val → acc + obBidCost l (U.d i) ≤ R * U.d i) →
      False := by
    intro l
    induction l with
    | nil =>
      intro cur acc hcur _ _ hcov _
      rcases hcov ⟨cur, hcur⟩ le_rfl with ⟨_, hmem, _⟩
      exact List.not_mem_nil hmem
    | cons y ys ih =>
      intro cur acc hcur hanc hnn hcov hbd
      have hy_nn : 0 ≤ y := hnn y (List.mem_cons_self ..)
      have hys_nn : ∀ z ∈ ys, 0 ≤ z := fun z hz => hnn z (List.mem_cons_of_mem _ hz)
      let i0 : Fin n := ⟨cur, hcur⟩
      by_cases hy : U.d i0 ≤ y
      · have hcost0 : obBidCost (y :: ys) (U.d i0) = y := by simp [obBidCost, hy]
        have hbd0 := hbd i0 le_rfl
        rw [hcost0] at hbd0
        have hrow := congrFun heig i0
        rw [bMatrix_mulVec_eq hp x i0] at hrow
        simp only [Pi.smul_apply, smul_eq_mul] at hrow
        obtain ⟨hq1, hq2, _, hq4⟩ := catalanQ_spec hp hcur
        set q := catalanQ p n cur
        have hxi0_pos : 0 < x i0 := hx_pos i0
        have hy_lt_xq : y < x ⟨q - 1, by omega⟩ := by
          have : R * x i0 < ρ * x i0 := mul_lt_mul_of_pos_right hlt hxi0_pos
          change acc + y ≤ R * x i0 at hbd0
          linarith
        let cur' := coverCount U y
        have hcur_lt : cur < cur' := (lt_coverCount_iff hU y i0).2 hy
        have hcur'_le : cur' ≤ q - 1 := by
          by_contra hgt
          have hle_y : x ⟨q - 1, by omega⟩ ≤ y :=
            (lt_coverCount_iff hU y ⟨q - 1, by omega⟩).1 (show (⟨q - 1, by omega⟩ : Fin n).val < cur' by
              change q - 1 < cur'; omega)
          linarith
        have hcur'_lt_n : cur' < n := by omega
        have hp_le : p cur' ≤ cur := hq4 cur' (by omega) (by omega)
        have hanc_eq_arg : ∀ a b : ℕ, a = b → bAncSum p x a a = bAncSum p x b b := by
          intro a b hab; subst hab; rfl
        have hsub1 : (cur' - 1) + 1 = cur' := by omega
        have hanc_cur' : bAncSum p x cur' cur' =
            x ⟨cur' - 1, by omega⟩ + bAncSum p x (p cur') (p cur') := by
          rw [← hanc_eq_arg _ _ hsub1, bAncSum_succ hp x (c := cur' - 1) (by omega),
              hanc_eq_arg _ _ (congrArg p hsub1)]
        have hx_prev_le : x ⟨cur' - 1, by omega⟩ ≤ y :=
          (lt_coverCount_iff hU y ⟨cur' - 1, by omega⟩).1 (show (⟨cur' - 1, by omega⟩ : Fin n).val < cur' by
            change cur' - 1 < cur'; omega)
        have hanc_mono : bAncSum p x (p cur') (p cur') ≤ bAncSum p x cur cur :=
          bAncSum_mono hp (fun i => (hx_pos i).le) hx_strict.monotone cur hcur (p cur') hp_le
        refine ih cur' (acc + y) hcur'_lt_n (by linarith) hys_nn ?_ ?_
        · intro i hi
          have hnot_le : ¬ U.d i ≤ y := fun hle => by
            have := (lt_coverCount_iff hU y i).2 hle; omega
          rcases hcov i (by omega) with ⟨z, hz, hiz⟩
          rcases List.mem_cons.1 hz with rfl | hzs
          · exact False.elim (hnot_le hiz)
          · exact ⟨z, hzs, hiz⟩
        · intro i hi
          have hnot_le : ¬ U.d i ≤ y := fun hle => by
            have := (lt_coverCount_iff hU y i).2 hle; omega
          have hbi := hbd i (by omega)
          simp only [obBidCost, hnot_le, ↓reduceIte] at hbi
          linarith
      · refine ih cur (acc + y) hcur (by linarith) hys_nn ?_ ?_
        · intro i hi
          have hnot_le : ¬ U.d i ≤ y := fun hle =>
            hy (le_trans (hx_strict.monotone (show i0 ≤ i from hi)) hle)
          rcases hcov i hi with ⟨z, hz, hiz⟩
          rcases List.mem_cons.1 hz with rfl | hzs
          · exact False.elim (hnot_le hiz)
          · exact ⟨z, hzs, hiz⟩
        · intro i hi
          have hnot_le : ¬ U.d i ≤ y := fun hle =>
            hy (le_trans (hx_strict.monotone (show i0 ≤ i from hi)) hle)
          have hbi := hbd i hi
          simp only [obBidCost, hnot_le, ↓reduceIte] at hbi
          linarith
  exact hcontra bids 0 0 hp.1 (by simp [bAncSum_zero]) hvalid.1
    (fun i _ => hvalid.2 i) (fun i _ => by simpa using hcomp i)

/-- **Direction 2 (Upper bound):** If `M ≥ ρ(B_p)` for all Catalan tables `p` of size `1 ≤ m ≤ n`,
then every valid `n`-element universe satisfies `OB(U) ≤ M`. -/
theorem obDetUniv_le_of_spectral_bound {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {M : ℝ} (hM_pos : 0 ≤ M)
    (hM : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ p : ℕ → ℕ, IsCatalanTable m p →
      spectralRadius (bMatrix m p) ≤ M) :
    obDetUniv U ≤ M := by
  classical
  have hDP : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ (dp : ℕ → ℝ) (par : ℕ → ℕ) (bidsOf : ℕ → List ℝ),
        dp 0 = 0 ∧ par 0 = 0 ∧
        (∀ j, 1 ≤ j → j ≤ m → par j < j) ∧
        (∀ i j, i ≤ j → j ≤ m → par i ≤ par j) ∧
        (∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) (hpl : par j < j),
          dp j = dp (par j) + U.d ⟨j - 1, by omega⟩ ∧
          dp j ≤ M * U.d ⟨par j, by omega⟩ ∧
          ∀ (k : ℕ) (hk : k < par j), M * U.d ⟨k, by omega⟩ < dp k + U.d ⟨j - 1, by omega⟩) ∧
        (∀ j ≤ m, (bidsOf j).sum = dp j) ∧
        (∀ j ≤ m, ∀ x ∈ bidsOf j, ∃ k : Fin n, k.val < j ∧ x = U.d k) ∧
        (∀ j ≤ m, ∀ t : Fin n, t.val < j → ∃ x ∈ bidsOf j, U.d t ≤ x) ∧
        (∀ j ≤ m, ∀ t : Fin n, t.val < j → obBidCost (bidsOf j) (U.d t) ≤ M * U.d t) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => 0, fun _ => [], rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj0; omega
      · intro _ _ _ _; exact le_rfl
      · intro j hj1 hj0 _; omega
      · intro _ _; simp
      · intro _ _ _ hx; exact False.elim (List.not_mem_nil hx)
      · intro j hj0 t ht; omega
      · intro j hj0 t ht; omega
    | succ m ih =>
      intro hm_le
      obtain ⟨dp, par, bidsOf, hdp0, hpar0, hpar_lt, hpar_mono, hpar_opt, hsum, hub, hcov, hbd⟩ :=
        ih (by omega)
      let F : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun i => dp i.val + U.d ⟨m, by omega⟩ ≤ M * U.d ⟨i.val, by omega⟩)
      have hF_ne : F.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hstrict_m : ∀ i : Fin (m + 1), M * U.d ⟨i.val, by omega⟩ < dp i.val + U.d ⟨m, by omega⟩ := by
          intro i
          have hnot : i ∉ F := by rw [hEmpty]; exact Finset.notMem_empty i
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot
        let p : ℕ → ℕ := fun j => if j ≤ m then par j else m + 1
        have hp : IsCatalanTable (m + 1) p := by
          refine ⟨by omega, by simp [p, hpar0], by simp [p], ?_, ?_⟩
          · intro j hj1 hjm; simp only [p, show j ≤ m by omega, ↓reduceIte]; exact hpar_lt j hj1 (by omega)
          · intro i j hij hjm
            dsimp only [p]; split_ifs with hi hj
            · exact hpar_mono i j hij hj
            · have : par i ≤ m := by
                by_cases hi0 : i = 0
                · rw [hi0, hpar0]; omega
                · have := hpar_lt i (by omega) hi; omega
              omega
            · omega
            · exact le_rfl
        let d' : Fin (m + 1) → ℝ := fun i => U.d ⟨i.val, by omega⟩
        have hdp_eq_anc : ∀ j : ℕ, j ≤ m → dp j = bAncSum p d' j j := by
          intro j
          induction j using Nat.strong_induction_on with
          | ind j ihj =>
            intro hjm
            cases j with
            | zero => simp [hdp0, bAncSum_zero]
            | succ j' =>
              have hlt := hpar_lt (j' + 1) (by omega) hjm
              have hopt := (hpar_opt (j' + 1) (by omega) hjm hlt).1
              rw [bAncSum_succ hp d' (c := j') (by omega)]
              have hpj : p (j' + 1) = par (j' + 1) := by simp [p, hjm]
              rw [hpj, hopt, ihj (par (j' + 1)) hlt (by omega)]
              dsimp only [d']; simp only [Nat.add_sub_cancel]; ring
        have hrow_strict : ∀ i : Fin (m + 1), M * d' i < ((bMatrix (m + 1) p).mulVec d') i := by
          intro i
          rw [bMatrix_mulVec_eq hp d' i, ← hdp_eq_anc i.val (by omega)]
          obtain ⟨hq1, hq2, hq3, _⟩ := catalanQ_spec hp i.isLt
          set q := catalanQ p (m + 1) i.val
          by_cases hqm : q ≤ m
          · have hpq : p q = par q := by simp [p, hqm]
            rw [hpq] at hq3
            have hlt_q := (hpar_opt q hq1 hqm (hpar_lt q hq1 hqm)).2.2 i.val hq3
            exact hlt_q
          · have hqe : q = m + 1 := by omega
            have hfin : (⟨q - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by simp [hqe])
            rw [hfin]; exact hstrict_m i
        have hlt_rho : M < spectralRadius (bMatrix (m + 1) p) :=
          lt_spectralRadius_of_cw (by omega) (bMatrix_nonneg p) (fun i => hU.1 ⟨i.val, by omega⟩) hrow_strict
        linarith [hM (m + 1) (by omega) hm_le p hp]
      let iMin : Fin (m + 1) := F.min' hF_ne
      have hiMin_mem : iMin ∈ F := Finset.min'_mem F hF_ne
      have hiMin_feas : dp iMin.val + U.d ⟨m, by omega⟩ ≤ M * U.d ⟨iMin.val, by omega⟩ :=
        (Finset.mem_filter.1 hiMin_mem).2
      have hiMin_min : ∀ (k : ℕ) (hk : k < iMin.val), M * U.d ⟨k, by omega⟩ < dp k + U.d ⟨m, by omega⟩ := by
        intro k hk
        have hnot : (⟨k, by omega⟩ : Fin (m + 1)) ∉ F := fun hmem => by
          have hle := Finset.min'_le F ⟨k, by omega⟩ hmem
          change iMin.val ≤ k at hle; omega
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      let dp' : ℕ → ℝ := fun j => if j = m + 1 then dp iMin.val + U.d ⟨m, by omega⟩ else dp j
      let par' : ℕ → ℕ := fun j => if j = m + 1 then iMin.val else par j
      let bidsOf' : ℕ → List ℝ := fun j =>
        if j = m + 1 then bidsOf iMin.val ++ [U.d ⟨m, by omega⟩] else bidsOf j
      have hiMin_le_m : iMin.val ≤ m := by omega
      refine ⟨dp', par', bidsOf', by simp [dp', hdp0], by simp [par', hpar0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hjm
        dsimp only [par']; split_ifs with hje
        · omega
        · exact hpar_lt j hj1 (by omega)
      · intro i j hij hjm
        dsimp only [par']; split_ifs with hi hj
        · exact le_rfl
        · omega
        · by_cases hi0 : i = 0
          · rw [hi0, hpar0]; omega
          · by_cases hlt : iMin.val < i
            · by_contra hgt
              have hlt_par : iMin.val < par i := by omega
              have hstr := (hpar_opt i (by omega) (by omega) (hpar_lt i (by omega) (by omega))).2.2 iMin.val hlt_par
              have hdm : U.d ⟨i - 1, by omega⟩ ≤ U.d ⟨m, by omega⟩ :=
                hU.2.monotone (show (⟨i - 1, by omega⟩ : Fin n) ≤ ⟨m, by omega⟩ by change i - 1 ≤ m; omega)
              linarith
            · have := hpar_lt i (by omega) (by omega); omega
        · exact hpar_mono i j hij (by omega)
      · intro j hj1 hjm _
        by_cases hje : j = m + 1
        · subst hje
          have hne : iMin.val ≠ m + 1 := by omega
          simp only [dp', par', ↓reduceIte, hne, Nat.add_sub_cancel]
          refine ⟨trivial, hiMin_feas, fun k hk => ?_⟩
          have hkne : k ≠ m + 1 := by omega
          simp only [hkne, ↓reduceIte]
          exact hiMin_min k hk
        · have hjle : j ≤ m := by omega
          have hpl : par j < j := hpar_lt j hj1 hjle
          have hpne : par j ≠ m + 1 := by omega
          simp only [dp', par', hje, hpne, ↓reduceIte]
          refine ⟨(hpar_opt j hj1 hjle hpl).1, (hpar_opt j hj1 hjle hpl).2.1, fun k hk => ?_⟩
          have hkne : k ≠ m + 1 := by omega
          simp only [hkne, ↓reduceIte]
          exact (hpar_opt j hj1 hjle hpl).2.2 k hk
      · intro j hjm
        dsimp only [bidsOf', dp']; split_ifs with hje
        · simp [hsum iMin.val hiMin_le_m]
        · exact hsum j (by omega)
      · intro j hjm x hx
        dsimp only [bidsOf'] at hx; split_ifs at hx with hje
        · rcases List.mem_append.1 hx with hx1 | hx2
          · obtain ⟨k, hk, rfl⟩ := hub iMin.val hiMin_le_m x hx1
            exact ⟨k, by omega, rfl⟩
          · rcases List.mem_singleton.1 hx2 with rfl
            exact ⟨⟨m, by omega⟩, show (⟨m, by omega⟩ : Fin n).val < j by change m < j; omega, rfl⟩
        · exact hub j (by omega) x hx
      · intro j hjm t ht
        dsimp only [bidsOf']; split_ifs with hje
        · refine ⟨U.d ⟨m, by omega⟩, List.mem_append_right _ (List.mem_singleton.2 rfl), ?_⟩
          exact hU.2.monotone (show t ≤ ⟨m, by omega⟩ by change t.val ≤ m; omega)
        · exact hcov j (by omega) t ht
      · intro j hjm t ht
        dsimp only [bidsOf']; split_ifs with hje
        · by_cases hti : t.val < iMin.val
          · rw [obBidCost_append_of_exists (hcov iMin.val hiMin_le_m t hti)]
            exact hbd iMin.val hiMin_le_m t hti
          · have hlt_all : ∀ x ∈ bidsOf iMin.val, ¬ U.d t ≤ x := by
              intro x hx hle
              obtain ⟨k, hk, rfl⟩ := hub iMin.val hiMin_le_m x hx
              have : U.d k < U.d t := hU.2 (show k < t by change k.val < t.val; omega)
              linarith
            rw [obBidCost_append_of_lt hlt_all, hsum iMin.val hiMin_le_m]
            have htm : U.d t ≤ U.d ⟨m, by omega⟩ :=
              hU.2.monotone (show t ≤ ⟨m, by omega⟩ by change t.val ≤ m; omega)
            simp only [obBidCost, htm, ↓reduceIte]
            have hit : U.d ⟨iMin.val, by omega⟩ ≤ U.d t :=
              hU.2.monotone (show (⟨iMin.val, by omega⟩ : Fin n) ≤ t by change iMin.val ≤ t.val; omega)
            nlinarith
        · exact hbd j (by omega) t ht
  obtain ⟨dp, par, bidsOf, _, _, _, _, _, _, hub, hcov, hbd⟩ := hDP n le_rfl
  refine csInf_le (obDetUniv_set_bddBelow hn hU) ⟨bidsOf n, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := hub n le_rfl x hx
    exact (hU.1 k).le
  · intro t; exact hcov n le_rfl t t.isLt
  · intro t; exact hbd n le_rfl t t.isLt

/-- **Main Theorem 3 (Clause 1):** Complete proof of Meng §7's unproved deterministic online bidding
spectral formula `OB_n = max_{p ∈ T_n} ρ(B_p)` and strict monotonicity `OB_n < OB_{n+1}` (`n ≥ 1`). -/
theorem obDet_eq_max_spectralRadius_and_strictMono :
    ∀ n : ℕ, 1 ≤ n →
      (∃ p : ℕ → ℕ, IsCatalanTable n p ∧ obDet n = spectralRadius (bMatrix n p) ∧
        ∀ q : ℕ → ℕ, IsCatalanTable n q → spectralRadius (bMatrix n q) ≤ obDet n) ∧
      obDet n < obDet (n + 1) := by
  have hmain : ∀ n : ℕ, 1 ≤ n →
      ∃ p : ℕ → ℕ, IsCatalanTable n p ∧ obDet n = spectralRadius (bMatrix n p) ∧
        ∀ q : ℕ → ℕ, IsCatalanTable n q → spectralRadius (bMatrix n q) ≤ obDet n := by
    intro n hn
    obtain ⟨pMax, hpMax, hmax⟩ := exists_max_catalanTable n hn
    have hsub : ∀ d : ℕ, ∀ m : ℕ, 1 ≤ m → m + d = n → ∀ q : ℕ → ℕ, IsCatalanTable m q →
        spectralRadius (bMatrix m q) ≤ spectralRadius (bMatrix n pMax) := by
      intro d
      induction d with
      | zero =>
        intro m _ hmn q hq
        have hme : m = n := by omega
        subst hme; exact hmax q hq
      | succ d ih =>
        intro m _ hmn q hq
        obtain ⟨q', hq', hlt⟩ := exists_catalan_ext_strict hq
        exact le_trans hlt.le (ih (m + 1) (by omega) (by omega) q' hq')
    obtain ⟨_, _, _, _, hge1, _⟩ := bMatrix_perron_exists hpMax
    obtain ⟨U0, hU0, hU0_ge⟩ := exists_univ_ge_spectralRadius hpMax
    have hupper : ∀ U : OBUniverse n, U.Valid → obDetUniv U ≤ spectralRadius (bMatrix n pMax) :=
      fun U hU => obDetUniv_le_of_spectral_bound hn hU (by linarith) fun m hm1 hmn q hq =>
        hsub (n - m) m hm1 (by omega) q hq
    have hS_ne : { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = obDetUniv U }.Nonempty :=
      ⟨obDetUniv U0, U0, hU0, rfl⟩
    have hS_bdd : BddAbove { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = obDetUniv U } :=
      ⟨spectralRadius (bMatrix n pMax), fun r ⟨U, hU, hr⟩ => hr ▸ hupper U hU⟩
    have hob_eq : obDet n = spectralRadius (bMatrix n pMax) := by
      apply le_antisymm
      · exact csSup_le hS_ne fun r ⟨U, hU, hr⟩ => hr ▸ hupper U hU
      · exact le_trans hU0_ge (le_csSup hS_bdd ⟨U0, hU0, rfl⟩)
    exact ⟨pMax, hpMax, hob_eq, fun q hq => hob_eq ▸ hmax q hq⟩
  intro n hn
  obtain ⟨p, hp, heq, hmax⟩ := hmain n hn
  refine ⟨⟨p, hp, heq, hmax⟩, ?_⟩
  obtain ⟨_, _, _, hmax'⟩ := hmain (n + 1) (by omega)
  obtain ⟨p', hp', hlt⟩ := exists_catalan_ext_strict hp
  exact lt_of_lt_of_le (heq ▸ hlt) (hmax' p' hp')

lemma spectralRadius_bMatrix_le_obDet {n : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable n p) :
    spectralRadius (bMatrix n p) ≤ obDet n := by
  obtain ⟨⟨_, _, _, hmax⟩, _⟩ := obDet_eq_max_spectralRadius_and_strictMono n hp.1
  exact hmax p hp

lemma obDet_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : obDet m < obDet n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - m - 1, by omega⟩
  induction k with
  | zero => exact (obDet_eq_max_spectralRadius_and_strictMono m hm).2
  | succ k ih =>
    have hlt := (obDet_eq_max_spectralRadius_and_strictMono (m + 1 + k) (by omega)).2
    have heq : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
    rw [heq]; exact lt_trans (ih (by omega)) hlt

end MultislopeSki

end
