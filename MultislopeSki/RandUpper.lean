module

public import MultislopeSki.RandS2
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 3: Randomized Upper Bound (`MultislopeSki/RandUpper.lean`)

Proves the constructive finite-support upper bound of Main Theorem 1:
for every `n ≥ 1` and every valid `I : MSSRInstance n`, there exists a finite-support
randomized schedule `μ : RandSchedule n` with
`IsRandCompetitive I μ (Real.exp 1 - (1 / 10000 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3))`,
hence `vRand n ≤ Real.exp 1 - c1Rand * n^{-2/3}` and `obRand n ≤ vRand n`.

Proof architecture (zero `MeasureTheory`, zero `tsum`, zero backward recursion):
1. **Strategy 1 (Discrete `M`-Phase Rounded `PhaseExp`):** Uniform over `M` phases,
   achieving expected ratio `≤ e - 1 / (2 (m(y) + 1)) + 11 / M` at every level `y ∈ [L₁/e², L_r]`,
   and ratio `= 1` for `y < L₁/e²`. Closes `1 ≤ n ≤ 9` alone.
2. **Strategy 2 (Discrete `M`-Phase Linear-`η` Renewal, `n ≥ 10`):** Heavy-bucket set
   `B_heavy` with `L := max (10 * n / K) 20`, `β := 1 / (2 * L)`, explicit finite-sum
   cumulative measure `Φ(u)`, pure linear `η(u) := β / 4 - β² Φ(u)`, forward recursion
   `x_{r+1} = x_r + (1 + η(x_r)) / M`, exact `Fin M` bijection to `∑_{j < r*+M} exp(x_j)`,
   and finite Abel summation achieving `≤ e + 0.25 β²` everywhere and `≤ e - 0.20 β²` on heavy `y`.
3. **50/50 Convex Mixture:** Balances Strategy 1 and Strategy 2 to beat `e - (1/10000) n^{-2/3}`
   uniformly at every `T > 0`.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. 50/50 Convex-Mixture Helper -/

/-- 50/50 convex mixture of two finite-support randomized schedules. -/
noncomputable def mixHalfSchedule {n : ℕ} (μ₁ μ₂ : RandSchedule n) : RandSchedule n where
  m := μ₁.m + μ₂.m
  weights := fun j =>
    if h : j.val < μ₁.m then (1 / 2 : ℝ) * μ₁.weights ⟨j.val, h⟩
    else (1 / 2 : ℝ) * μ₂.weights ⟨j.val - μ₁.m, by omega⟩
  scheds := fun j =>
    if h : j.val < μ₁.m then μ₁.scheds ⟨j.val, h⟩
    else μ₂.scheds ⟨j.val - μ₁.m, by omega⟩

lemma mixHalfSchedule_valid {n : ℕ} {μ₁ μ₂ : RandSchedule n}
    (h₁ : μ₁.Valid) (h₂ : μ₂.Valid) : (mixHalfSchedule μ₁ μ₂).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp only [mixHalfSchedule]
    split_ifs
    · exact mul_nonneg (by norm_num) (h₁.1 _)
    · exact mul_nonneg (by norm_num) (h₂.1 _)
  · change ∑ j : Fin (μ₁.m + μ₂.m),
      (if h : j.val < μ₁.m then (1 / 2 : ℝ) * μ₁.weights ⟨j.val, h⟩
       else (1 / 2 : ℝ) * μ₂.weights ⟨j.val - μ₁.m, by omega⟩) = 1
    rw [Fin.sum_univ_add]
    have hs1 : ∑ i : Fin μ₁.m, (if h : (Fin.castAdd μ₂.m i).val < μ₁.m then
        (1 / 2 : ℝ) * μ₁.weights ⟨(Fin.castAdd μ₂.m i).val, h⟩
        else (1 / 2 : ℝ) * μ₂.weights ⟨(Fin.castAdd μ₂.m i).val - μ₁.m, by omega⟩) =
        (1 / 2 : ℝ) * ∑ i : Fin μ₁.m, μ₁.weights i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.val < μ₁.m := i.isLt
      simp only [Fin.val_castAdd, hi, ↓reduceDIte, Fin.eta]
    have hs2 : ∑ i : Fin μ₂.m, (if h : (Fin.natAdd μ₁.m i).val < μ₁.m then
        (1 / 2 : ℝ) * μ₁.weights ⟨(Fin.natAdd μ₁.m i).val, h⟩
        else (1 / 2 : ℝ) * μ₂.weights ⟨(Fin.natAdd μ₁.m i).val - μ₁.m, by omega⟩) =
        (1 / 2 : ℝ) * ∑ i : Fin μ₂.m, μ₂.weights i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : ¬ μ₁.m + i.val < μ₁.m := by omega
      simp only [Fin.val_natAdd, hi, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    rw [hs1, hs2, h₁.2.1, h₂.2.1]
    norm_num
  · intro j
    simp only [mixHalfSchedule]
    split_ifs
    · exact h₁.2.2 _
    · exact h₂.2.2 _

lemma randAlgCost_mixHalf {n : ℕ} (I : MSSRInstance n) (μ₁ μ₂ : RandSchedule n) (T : ℝ) :
    randAlgCost I (mixHalfSchedule μ₁ μ₂) T =
      (1 / 2 : ℝ) * randAlgCost I μ₁ T + (1 / 2 : ℝ) * randAlgCost I μ₂ T := by
  change ∑ j : Fin (μ₁.m + μ₂.m),
    (if h : j.val < μ₁.m then (1 / 2 : ℝ) * μ₁.weights ⟨j.val, h⟩
     else (1 / 2 : ℝ) * μ₂.weights ⟨j.val - μ₁.m, by omega⟩) *
    algCost I (if h : j.val < μ₁.m then μ₁.scheds ⟨j.val, h⟩
     else μ₂.scheds ⟨j.val - μ₁.m, by omega⟩) T = _
  rw [Fin.sum_univ_add]
  unfold randAlgCost
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val < μ₁.m := i.isLt
    simp only [Fin.val_castAdd, hi, ↓reduceDIte, Fin.eta, mul_assoc]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ¬ μ₁.m + i.val < μ₁.m := by omega
    simp only [Fin.val_natAdd, hi, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, mul_assoc]

/-! ### 2. Strategy 1: Discrete `M`-Phase Rounded `PhaseExp` -/

/-- Discrete Cauchy–Schwarz gap saving on `[0, 1]` with `m` interior breakpoints:
for any `M ≥ 1`, any `x : Fin M → ℝ` with `a / M < x a ≤ (a + 1) / M`, and any finite set
`pts ⊆ (0, 1)` of size `m`, the average distance `x a - max ({0} ∪ {t ∈ pts | t ≤ x a})`
is at least `1 / (2 * (m + 1)) - 5 / (2 * M)`. -/
lemma discrete_gap_saving {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ)
    (hx_lo : ∀ a : Fin M, (a.val : ℝ) / (M : ℝ) < x a)
    (hx_hi : ∀ a : Fin M, x a ≤ ((a.val : ℝ) + 1) / (M : ℝ))
    (pts : Finset ℝ) (hpts_lo : ∀ t ∈ pts, 0 < t) (hpts_hi : ∀ t ∈ pts, t < 1) :
    let floorPt (u : ℝ) : ℝ :=
      (insert (0 : ℝ) (pts.filter (fun t => t ≤ u))).max'
        ⟨0, Finset.mem_insert_self 0 _⟩
    (1 : ℝ) / (2 * ((pts.card : ℝ) + 1)) - 5 / (2 * (M : ℝ)) ≤
      (1 / (M : ℝ)) * ∑ a : Fin M, (x a - floorPt (x a)) := by
  intro floorPt
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  -- Sort `pts ∪ {0, 1}` into a strictly increasing list `0 = t_0 < t_1 < ... < t_{m+1} = 1`.
  let S : Finset ℝ := insert 0 (insert 1 pts)
  let L := S.sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have h1_mem : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have h0_not : (0 : ℝ) ∉ insert (1 : ℝ) pts := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by norm_num, fun h => lt_irrefl 0 (hpts_lo 0 h)⟩
  have h1_not : (1 : ℝ) ∉ pts := fun h => lt_irrefl 1 (hpts_hi 1 h)
  have hScard : S.card = pts.card + 2 := by
    simp only [S, Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h1_not]
  have hLlen : L.length = pts.card + 2 := by rw [Finset.length_sort, hScard]
  let m := pts.card
  let t : Fin (m + 2) → ℝ := fun k => L[k.val]'(by rw [hLlen]; exact k.isLt)
  have ht_strict : StrictMono t := by
    intro a b hab
    have hle := (List.pairwise_iff_getElem.1 (Finset.pairwise_sort S (· ≤ ·)))
      a.val b.val (by rw [hLlen]; exact a.isLt) (by rw [hLlen]; exact b.isLt) hab
    have hne : t a ≠ t b := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≤ ·))).1 heq
      exact ne_of_lt hab (Fin.ext hidx)
    exact lt_of_le_of_ne hle hne
  have ht_mem : ∀ k : Fin (m + 2), t k ∈ S := fun k =>
    (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)
  have hS_bounds : ∀ z ∈ S, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    simp only [S, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hp
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hpts_lo z hp).le, (hpts_hi z hp).le⟩
  have hmem_t : ∀ z ∈ S, ∃ k : Fin (m + 2), t k = z := by
    intro z hz
    have hLmem : z ∈ L := (Finset.mem_sort (· ≤ ·)).2 hz
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hLmem
    exact ⟨⟨idx, by omega⟩, rfl⟩
  have ht0 : t 0 = 0 := by
    obtain ⟨k0, hk0⟩ := hmem_t 0 h0_mem
    have hle1 : t 0 ≤ t k0 := ht_strict.monotone (Fin.zero_le k0)
    have hle2 : 0 ≤ t 0 := (hS_bounds (t 0) (ht_mem 0)).1
    linarith
  have htLast : t (Fin.last (m + 1)) = 1 := by
    obtain ⟨k1, hk1⟩ := hmem_t 1 h1_mem
    have hle1 : t k1 ≤ t (Fin.last (m + 1)) := ht_strict.monotone (Fin.le_last k1)
    have hle2 : t (Fin.last (m + 1)) ≤ 1 := (hS_bounds _ (ht_mem _)).2
    linarith
  -- Gaps `g k = t (k + 1) - t k > 0` summing to `1`.
  let g : Fin (m + 1) → ℝ := fun k => t k.succ - t k.castSucc
  have hg_pos : ∀ k : Fin (m + 1), 0 < g k := fun k => sub_pos.2 (ht_strict Fin.castSucc_lt_succ)
  have hg_sum : ∑ k : Fin (m + 1), g k = 1 := by
    have htel : ∀ k : ℕ, ∀ f : Fin (k + 1) → ℝ,
        ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ d ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hstep : ∑ i : Fin d, (f i.castSucc.succ - f i.castSucc.castSucc) =
            ∑ i : Fin d, (f i.succ.castSucc - f i.castSucc.castSucc) :=
          Finset.sum_congr rfl (fun _ _ => rfl)
        rw [hstep, ih (fun j => f j.castSucc)]
        have h1 : Fin.last d.succ = (Fin.last d).succ := rfl
        rw [h1, Fin.castSucc_zero]
        ring
    dsimp only [g]
    rw [htel (m + 1) t, htLast, ht0, sub_zero]
  have hcs : (1 : ℝ) / ((m : ℝ) + 1) ≤ ∑ k : Fin (m + 1), (g k) ^ 2 := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let c0 : ℝ := 1 / ((m : ℝ) + 1)
    have hsq_nonneg : 0 ≤ ∑ k : Fin (m + 1), (g k - c0) ^ 2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hexp : ∑ k : Fin (m + 1), (g k - c0) ^ 2 =
        (∑ k : Fin (m + 1), (g k) ^ 2) - 2 * c0 * (∑ k : Fin (m + 1), g k) +
        ((m : ℝ) + 1) * c0 ^ 2 := by
      have h1 : ∀ k : Fin (m + 1), (g k - c0) ^ 2 = (g k) ^ 2 - 2 * c0 * g k + c0 ^ 2 :=
        fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [hexp, hg_sum, mul_one] at hsq_nonneg
    have hc0_sq : ((m : ℝ) + 1) * c0 ^ 2 = c0 := by
      dsimp only [c0]; field_simp [hm1_pos.ne']
    linarith
  -- Disjoint grid buckets `G k` strictly inside `(t k, t (k+1))`.
  let G : Fin (m + 1) → Finset (Fin M) := fun k =>
    Finset.univ.filter (fun a : Fin M =>
      t k.castSucc ≤ (a.val : ℝ) / (M : ℝ) ∧ ((a.val : ℝ) + 1) / (M : ℝ) < t k.succ)
  have hG_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin (m + 1))) G := by
    intro k₁ _ k₂ _ hne
    change Disjoint (G k₁) (G k₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have h1 := (Finset.mem_filter.1 ha₁).2
    have h2 := (Finset.mem_filter.1 ha₂).2
    have ha_lt : (a.val : ℝ) / (M : ℝ) < ((a.val : ℝ) + 1) / (M : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hMpos]; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hts : t k₁.succ ≤ t k₂.castSucc := ht_strict.monotone (by
        change k₁.val + 1 ≤ k₂.val; exact hlt)
      linarith
    · have hts : t k₂.succ ≤ t k₁.castSucc := ht_strict.monotone (by
        change k₂.val + 1 ≤ k₁.val; exact hgt)
      linarith
  have hterm_nonneg : ∀ a : Fin M, 0 ≤ x a - floorPt (x a) := by
    intro a
    have hxa_pos : 0 < x a := lt_of_le_of_lt (by positivity) (hx_lo a)
    have hfl_le : floorPt (x a) ≤ x a := by
      dsimp only [floorPt]
      apply Finset.max'_le
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter] at hz
      rcases hz with rfl | ⟨_, hzx⟩
      · exact hxa_pos.le
      · exact hzx
    linarith
  have hfl_eq : ∀ (k : Fin (m + 1)) (a : Fin M), a ∈ G k → floorPt (x a) ≤ t k.castSucc := by
    intro k a ha
    have hga := (Finset.mem_filter.1 ha).2
    have hxa_lt : x a < t k.succ := lt_of_le_of_lt (hx_hi a) hga.2
    dsimp only [floorPt]
    apply Finset.max'_le
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_filter] at hz
    rcases hz with rfl | ⟨hzpts, hzx⟩
    · exact (hS_bounds _ (ht_mem _)).1
    · have hzS : z ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzpts)
      obtain ⟨j, rfl⟩ := hmem_t z hzS
      have hj_lt : j < k.succ := by
        by_contra hge
        push Not at hge
        have := ht_strict.monotone hge
        linarith
      exact ht_strict.monotone (Nat.le_of_lt_succ hj_lt)
  -- Per-gap discrete lower bound.
  have hgap_bound : ∀ k : Fin (m + 1),
      (g k) ^ 2 / 2 - 5 * g k / (2 * (M : ℝ)) ≤
        (1 / (M : ℝ)) * ∑ a ∈ G k, (x a - floorPt (x a)) := by
    intro k
    have htk0 : 0 ≤ t k.castSucc := (hS_bounds _ (ht_mem _)).1
    have htk1_pos : 0 < t k.succ := lt_of_le_of_lt htk0 (ht_strict Fin.castSucc_lt_succ)
    have htk1_le1 : t k.succ ≤ 1 := (hS_bounds _ (ht_mem _)).2
    let A : ℕ := Nat.ceil ((M : ℝ) * t k.castSucc)
    let B : ℕ := Nat.ceil ((M : ℝ) * t k.succ) - 1
    have hceil1_pos : 1 ≤ Nat.ceil ((M : ℝ) * t k.succ) :=
      Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (mul_pos hMpos htk1_pos)).ne'
    have hceil1_leM : Nat.ceil ((M : ℝ) * t k.succ) ≤ M :=
      Nat.ceil_le.2 (by nlinarith)
    have hB_lt : (B : ℝ) < (M : ℝ) * t k.succ := by
      have h1 : (Nat.ceil ((M : ℝ) * t k.succ) - 1 : ℕ) < Nat.ceil ((M : ℝ) * t k.succ) := by omega
      exact (Nat.lt_ceil).1 h1
    have hB_ge : (M : ℝ) * t k.succ - 1 ≤ (B : ℝ) := by
      have h1 : (M : ℝ) * t k.succ ≤ (Nat.ceil ((M : ℝ) * t k.succ) : ℝ) := Nat.le_ceil _
      have h2 : (B : ℝ) = (Nat.ceil ((M : ℝ) * t k.succ) : ℝ) - 1 := by
        dsimp only [B]; rw [Nat.cast_sub hceil1_pos, Nat.cast_one]
      linarith
    have hA_ge : (M : ℝ) * t k.castSucc ≤ (A : ℝ) := Nat.le_ceil _
    have hA_lt : (A : ℝ) < (M : ℝ) * t k.castSucc + 1 := by
      have := Nat.ceil_lt_add_one (mul_nonneg hMpos.le htk0)
      exact this
    let c : ℕ := B - A
    have hc_ge : (M : ℝ) * g k - 2 ≤ (c : ℝ) := by
      by_cases hAB : A ≤ B
      · have hc_eq : (c : ℝ) = (B : ℝ) - (A : ℝ) := by dsimp only [c]; rw [Nat.cast_sub hAB]
        dsimp only [g]; linarith
      · have hBA : (B : ℝ) < (A : ℝ) := Nat.cast_lt.2 (Nat.lt_of_not_ge hAB)
        have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        dsimp only [g]; linarith
    -- Map `j ∈ range c` injectively into `G k` via `A + j`.
    let emb : Fin c → Fin M := fun j => ⟨A + j.val, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq
      exact Fin.ext (by dsimp only [emb] at hv; omega)
    have hemb_mem : ∀ j : Fin c, emb j ∈ G k := by
      intro j
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      constructor
      · rw [le_div_iff₀ hMpos]
        have h1 : (A : ℝ) ≤ ((A + j.val : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_right _ _)
        linarith
      · rw [div_lt_iff₀ hMpos]
        have h1 : ((A + j.val : ℕ) : ℝ) + 1 ≤ (B : ℝ) := by
          have : A + j.val + 1 ≤ B := by omega
          exact_mod_cast this
        linarith
    have hsum_sub : ∑ j : Fin c, ((j.val : ℝ) / (M : ℝ)) ≤
        ∑ a ∈ G k, (x a - floorPt (x a)) := by
      let img := Finset.univ.image emb
      have himg_sub : img ⊆ G k := by
        intro a ha
        rcases Finset.mem_image.1 ha with ⟨j, _, rfl⟩
        exact hemb_mem j
      calc ∑ j : Fin c, ((j.val : ℝ) / (M : ℝ))
          ≤ ∑ j : Fin c, (x (emb j) - floorPt (x (emb j))) := by
              apply Finset.sum_le_sum
              intro j _
              have hfl := hfl_eq k (emb j) (hemb_mem j)
              have hlo := hx_lo (emb j)
              have hAdiv : t k.castSucc ≤ (A : ℝ) / (M : ℝ) := by rw [le_div_iff₀ hMpos]; linarith
              have heq : ((emb j).val : ℝ) / (M : ℝ) = (A : ℝ) / (M : ℝ) + (j.val : ℝ) / (M : ℝ) := by
                simp only [emb, Nat.cast_add, add_div]
              linarith
        _ = ∑ a ∈ img, (x a - floorPt (x a)) := by
              rw [Finset.sum_image (fun j₁ _ j₂ _ h => hemb_inj h)]
        _ ≤ ∑ a ∈ G k, (x a - floorPt (x a)) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun a _ _ => hterm_nonneg a)
    have htri : (∑ j : Fin c, ((j.val : ℝ) / (M : ℝ))) =
        ((c : ℝ) * ((c : ℝ) - 1)) / (2 * (M : ℝ)) := by
      have hnat : ∀ d : ℕ, (2 : ℝ) * ∑ j ∈ Finset.range d, (j : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        intro d
        induction d with
        | zero => simp
        | succ e ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          push_cast; ring
      have hdiv_pull : (∑ j : Fin c, ((j.val : ℝ) / (M : ℝ))) =
          (∑ j ∈ Finset.range c, (j : ℝ)) / (M : ℝ) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ => (j : ℝ))]
      rw [hdiv_pull]
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      have hnc := hnat c
      field_simp [hMne]
      linarith
    have hquad : (g k) ^ 2 / 2 - 5 * g k / (2 * (M : ℝ)) ≤
        ((c : ℝ) * ((c : ℝ) - 1)) / (2 * (M : ℝ) ^ 2) := by
      have hden_pos : (0 : ℝ) < 2 * (M : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos]
      have h1 : ((g k) ^ 2 / 2 - 5 * g k / (2 * (M : ℝ))) * (2 * (M : ℝ) ^ 2) =
          ((M : ℝ) * g k) ^ 2 - 5 * ((M : ℝ) * g k) := by
        have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
        field_simp [hMne]
      rw [h1]
      by_cases hMg : 3 ≤ (M : ℝ) * g k
      · nlinarith
      · have hMg_pos : 0 ≤ (M : ℝ) * g k := mul_nonneg hMpos.le (hg_pos k).le
        have hc_prod : 0 ≤ (c : ℝ) * ((c : ℝ) - 1) := by
          rcases Nat.eq_zero_or_pos c with hc0 | hc1
          · rw [hc0]; simp
          · have h1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.2 hc1
            nlinarith
        nlinarith
    have hmul : (1 / (M : ℝ)) * (((c : ℝ) * ((c : ℝ) - 1)) / (2 * (M : ℝ))) =
        ((c : ℝ) * ((c : ℝ) - 1)) / (2 * (M : ℝ) ^ 2) := by
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      field_simp [hMne]
    calc (g k) ^ 2 / 2 - 5 * g k / (2 * (M : ℝ))
        ≤ ((c : ℝ) * ((c : ℝ) - 1)) / (2 * (M : ℝ) ^ 2) := hquad
      _ = (1 / (M : ℝ)) * ∑ j : Fin c, ((j.val : ℝ) / (M : ℝ)) := by rw [htri, hmul]
      _ ≤ (1 / (M : ℝ)) * ∑ a ∈ G k, (x a - floorPt (x a)) :=
          mul_le_mul_of_nonneg_left hsum_sub (by positivity)
  -- Sum over all `k : Fin (m + 1)`.
  have hbi : (Finset.univ.biUnion G) ⊆ (Finset.univ : Finset (Fin M)) := Finset.subset_univ _
  have hsum_all : ∑ k : Fin (m + 1), ∑ a ∈ G k, (x a - floorPt (x a)) ≤
      ∑ a : Fin M, (x a - floorPt (x a)) := by
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne => hG_disj (Set.mem_univ k₁) (Set.mem_univ k₂) hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi (fun a _ _ => hterm_nonneg a)
  have hsum_gaps : ∑ k : Fin (m + 1), ((g k) ^ 2 / 2 - 5 * g k / (2 * (M : ℝ))) ≤
      (1 / (M : ℝ)) * ∑ a : Fin M, (x a - floorPt (x a)) := by
    calc ∑ k : Fin (m + 1), ((g k) ^ 2 / 2 - 5 * g k / (2 * (M : ℝ)))
        ≤ ∑ k : Fin (m + 1), ((1 / (M : ℝ)) * ∑ a ∈ G k, (x a - floorPt (x a))) :=
          Finset.sum_le_sum (fun k _ => hgap_bound k)
      _ = (1 / (M : ℝ)) * ∑ k : Fin (m + 1), ∑ a ∈ G k, (x a - floorPt (x a)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / (M : ℝ)) * ∑ a : Fin M, (x a - floorPt (x a)) :=
          mul_le_mul_of_nonneg_left hsum_all (by positivity)
  have hlhs : ∑ k : Fin (m + 1), ((g k) ^ 2 / 2 - 5 * g k / (2 * (M : ℝ))) =
      (∑ k : Fin (m + 1), (g k) ^ 2) / 2 - 5 / (2 * (M : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin (m + 1), (g k) ^ 2 / 2 = (∑ k : Fin (m + 1), (g k) ^ 2) / 2 := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    have h2 : ∑ k : Fin (m + 1), 5 * g k / (2 * (M : ℝ)) = 5 / (2 * (M : ℝ)) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hg_sum, mul_one]
    rw [h1, h2]
  rw [hlhs] at hsum_gaps
  have hdiv2 : (1 : ℝ) / (2 * ((m : ℝ) + 1)) ≤ (∑ k : Fin (m + 1), (g k) ^ 2) / 2 := by
    have hm1ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (1 : ℝ) / (2 * ((m : ℝ) + 1)) = ((1 : ℝ) / ((m : ℝ) + 1)) / 2 := by
      field_simp [hm1ne]
    rw [h1]
    linarith
  linarith

/-- Helper: cyclic shift bijection `t ↦ (k0 + 1 + t) % M` on `Fin M`. -/
private def cyclicShiftEquiv (M : ℕ) (hM : 0 < M) (s : ℕ) : Fin M ≃ Fin M where
  toFun := fun t => ⟨(s + t.val) % M, Nat.mod_lt _ hM⟩
  invFun := fun a => ⟨(a.val + M - s % M) % M, Nat.mod_lt _ hM⟩
  left_inv := fun t => by
    apply Fin.ext
    have hlt : t.val < M := t.isLt
    have hmod : s % M < M := Nat.mod_lt _ hM
    show ((s + t.val) % M + M - s % M) % M = t.val
    have h2 : (s + t.val) % M = (s % M + t.val) % M := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
    rw [h2]
    by_cases hsum : s % M + t.val < M
    · rw [Nat.mod_eq_of_lt hsum]
      have h3 : s % M + t.val + M - s % M = t.val + M := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · have hsub : (s % M + t.val) % M = s % M + t.val - M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have h3 : s % M + t.val - M + M - s % M = t.val := by omega
      rw [h3, Nat.mod_eq_of_lt hlt]
  right_inv := fun a => by
    apply Fin.ext
    have hlt : a.val < M := a.isLt
    have hmod : s % M < M := Nat.mod_lt _ hM
    show (s + (a.val + M - s % M) % M) % M = a.val
    have h3 : s % M + (a.val + M - s % M) = a.val + M := by omega
    calc (s + (a.val + M - s % M) % M) % M
        = (s % M + ((a.val + M - s % M) % M) % M) % M := Nat.add_mod _ _ _
      _ = (s % M + (a.val + M - s % M) % M) % M := by rw [Nat.mod_mod]
      _ = ((s % M) % M + (a.val + M - s % M) % M) % M := by rw [Nat.mod_mod]
      _ = (s % M + (a.val + M - s % M)) % M := (Nat.add_mod _ _ _).symm
      _ = (a.val + M) % M := by rw [h3]
      _ = a.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Helper: unrounded exponential grid average `(1/M) ∑ exp(x t) ≤ exp(1/M) * (e - 1)`. -/
private lemma exp_grid_avg_le {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ)
    (hx_hi : ∀ t : Fin M, x t ≤ ((t.val : ℝ) + 1) / (M : ℝ)) :
    (1 / (M : ℝ)) * ∑ t : Fin M, Real.exp (x t) ≤
      Real.exp (1 / (M : ℝ)) * (Real.exp 1 - 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have h1 : ∑ t : Fin M, Real.exp (x t) ≤
      Real.exp (1 / (M : ℝ)) * ∑ t : Fin M, (Real.exp (1 / (M : ℝ))) ^ t.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hhi := hx_hi t
    have heq : 1 / (M : ℝ) + (t.val : ℝ) * (1 / (M : ℝ)) = ((t.val : ℝ) + 1) / (M : ℝ) := by ring
    linarith
  have hr_gt1 : (1 : ℝ) < Real.exp (1 / (M : ℝ)) := by
    have := Real.add_one_le_exp (1 / (M : ℝ))
    have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith
  have hgeom := geom_sum_eq (ne_of_gt hr_gt1) M
  have hsum_fin : ∑ t : Fin M, (Real.exp (1 / (M : ℝ))) ^ t.val =
      ((Real.exp (1 / (M : ℝ))) ^ M - 1) / (Real.exp (1 / (M : ℝ)) - 1) := by
    rw [Fin.sum_univ_eq_sum_range, hgeom]
  have hpowM : (Real.exp (1 / (M : ℝ))) ^ M = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    field_simp [hMne]
  rw [hsum_fin, hpowM] at h1
  have hden_ge : 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) - 1 := by
    linarith [Real.add_one_le_exp (1 / (M : ℝ))]
  have hfrac_le : (1 / (M : ℝ)) * ((Real.exp 1 - 1) / (Real.exp (1 / (M : ℝ)) - 1)) ≤
      Real.exp 1 - 1 := by
    have hpos_d : 0 < Real.exp (1 / (M : ℝ)) - 1 := by linarith
    have he_pos : 0 ≤ Real.exp 1 - 1 := by linarith [exp_one_bounds.1]
    rw [mul_div_assoc', div_le_iff₀ hpos_d]
    nlinarith
  calc (1 / (M : ℝ)) * ∑ t : Fin M, Real.exp (x t)
      ≤ (1 / (M : ℝ)) * (Real.exp (1 / (M : ℝ)) *
          ((Real.exp 1 - 1) / (Real.exp (1 / (M : ℝ)) - 1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Real.exp (1 / (M : ℝ)) *
        ((1 / (M : ℝ)) * ((Real.exp 1 - 1) / (Real.exp (1 / (M : ℝ)) - 1))) := by ring
    _ ≤ Real.exp (1 / (M : ℝ)) * (Real.exp 1 - 1) :=
        mul_le_mul_of_nonneg_left hfrac_le (Real.exp_pos _).le

/-- Core evaluation helper for Strategy 1 at any level `y ∈ [L₁ / e², L_last]`. -/
private lemma strategy1_core_bound {n : ℕ} {I : MSSRInstance n} (H : EssentialHull I)
    (M : ℕ) (hM : 10 ≤ M) (q : ℕ)
    (u0 : ℝ) (hu0_def : u0 = Real.log (H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩) - 4)
    (hq_ge : Real.log (H.L (Fin.last H.len)) - u0 + 2 ≤ (q : ℝ))
    (Z : Fin M → Fin (q + 1) → ℝ)
    (hZ_def : ∀ a k, Z a k = Real.exp (u0 + (a.val : ℝ) / (M : ℝ) + (k.val : ℝ)))
    (hZ_mono : ∀ a, StrictMono (Z a))
    (p : Fin M → ℕ) (hp_le : ∀ a, p a ≤ q)
    (y : ℝ) (hy_lo : H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2 ≤ y)
    (hy_hi : y ≤ H.L (Fin.last H.len)) :
    (1 / (M : ℝ)) * ∑ a : Fin M,
      (let m_a := Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) y)
       have hm_le_q : m_a ≤ q := le_trans (Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) y)).1 (hp_le a)
       (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
       (if m_a = 0 then y else max y (H.floorLevel (Z a ⟨m_a, Nat.lt_succ_of_le hm_le_q⟩)))) ≤
      (Real.exp 1 - 1 / (2 * ((localCount H y : ℝ) + 1)) + 11 / (M : ℝ)) * y := by
  have hMpos_nat : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos_nat
  have hL1_pos : 0 < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
    rw [← H.L_zero]
    exact H.L_strictMono (show (0 : Fin (H.len + 1)) < ⟨1, Nat.succ_le_succ H.hlen_pos⟩ from Nat.one_pos)
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hL1_pos (Real.exp_pos 2)) hy_lo
  let u := Real.log y
  have hu_eq : Real.exp u = y := Real.exp_log hy_pos
  have hu_ge : u0 + 2 ≤ u := by
    have h1 : Real.log (H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2) ≤ Real.log y :=
      Real.log_le_log (div_pos hL1_pos (Real.exp_pos 2)) hy_lo
    rw [Real.log_div hL1_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
    dsimp only [u]; linarith
  let mOf : Fin M → ℕ := fun a =>
    Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) y)
  have hm_le_p : ∀ a : Fin M, mOf a ≤ p a :=
    fun a => (Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) y)).1
  have hm_le_q : ∀ a : Fin M, mOf a ≤ q := fun a => le_trans (hm_le_p a) (hp_le a)
  have hm_lower : ∀ a : Fin M, ∀ hm0 : 0 < mOf a,
      Z a ⟨mOf a - 1, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_le (hm_le_q a))⟩ ≤ y :=
    fun a => (Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) y)).2.2
  have hMu_pos : 2 * (M : ℝ) ≤ (M : ℝ) * (u - u0) := by nlinarith
  let k0 : ℕ := Nat.floor ((M : ℝ) * (u - u0))
  have hk0_le : (k0 : ℝ) ≤ (M : ℝ) * (u - u0) := Nat.floor_le (by linarith)
  have hk0_gt : (M : ℝ) * (u - u0) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk0_geM : M ≤ k0 := by
    have : (2 * M : ℕ) ≤ k0 := Nat.le_floor (by push_cast; linarith)
    omega
  let σ : Fin M ≃ Fin M := cyclicShiftEquiv M hMpos_nat (k0 + 1)
  let x : Fin M → ℝ := fun t => ((k0 : ℝ) + 1 + (t.val : ℝ)) / (M : ℝ) - (u - u0)
  have hx_lo : ∀ t : Fin M, (t.val : ℝ) / (M : ℝ) < x t := by
    intro t; dsimp only [x]
    have h2 : (u - u0) < ((k0 : ℝ) + 1) / (M : ℝ) := by rw [lt_div_iff₀ hMpos]; linarith
    have h3 : ((k0 : ℝ) + 1 + (t.val : ℝ)) / (M : ℝ) =
        ((k0 : ℝ) + 1) / (M : ℝ) + (t.val : ℝ) / (M : ℝ) := by ring
    linarith
  have hx_hi : ∀ t : Fin M, x t ≤ ((t.val : ℝ) + 1) / (M : ℝ) := by
    intro t; dsimp only [x]
    have h2 : ((k0 : ℝ) / (M : ℝ)) ≤ u - u0 := by rw [div_le_iff₀ hMpos]; linarith
    have h3 : ((k0 : ℝ) + 1 + (t.val : ℝ)) / (M : ℝ) =
        (k0 : ℝ) / (M : ℝ) + ((t.val : ℝ) + 1) / (M : ℝ) := by ring
    linarith
  have hm_bound : ∀ t : Fin M,
      let a := σ t
      let m_a := mOf a
      (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
      (if m_a = 0 then y else max y (H.floorLevel (Z a ⟨m_a, Nat.lt_succ_of_le (hm_le_q a)⟩))) ≤
      (Real.exp (x t) / (Real.exp 1 - 1)) * y +
      max y (H.floorLevel (Real.exp (u + x t))) := by
    intro t a m_a
    let K_t : ℕ := k0 + 1 + t.val
    let mq : ℕ := K_t / M
    have hK_eq : K_t = mq * M + a.val := by
      have hdm := Nat.div_add_mod K_t M
      rw [mul_comm] at hdm
      exact hdm.symm
    have hux_eq : u0 + (a.val : ℝ) / (M : ℝ) + (mq : ℝ) = u + x t := by
      dsimp only [x]
      have hKr : (K_t : ℝ) = (mq : ℝ) * (M : ℝ) + (a.val : ℝ) := by exact_mod_cast hK_eq
      have hKr2 : (K_t : ℝ) = (k0 : ℝ) + 1 + (t.val : ℝ) := by dsimp only [K_t]; push_cast; ring
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      field_simp [hMne]
      linarith
    have hmq_le_q : mq ≤ q := by
      have h1 : u0 + (a.val : ℝ) / (M : ℝ) + (mq : ℝ) ≤ Real.log (H.L (Fin.last H.len)) + 1 := by
        rw [hux_eq]
        have hlog : u ≤ Real.log (H.L (Fin.last H.len)) := Real.log_le_log hy_pos hy_hi
        have hxt : x t ≤ 1 := le_trans (hx_hi t) (by
          rw [div_le_one hMpos]; exact_mod_cast t.isLt)
        linarith
      have h2 : (mq : ℝ) ≤ Real.log (H.L (Fin.last H.len)) - u0 + 1 := by
        have : 0 ≤ (a.val : ℝ) / (M : ℝ) := by positivity
        linarith
      have h4 : (mq : ℝ) ≤ (q : ℝ) := by linarith
      exact_mod_cast h4
    have hZ_mq : Z a ⟨mq, Nat.lt_succ_of_le hmq_le_q⟩ = Real.exp (u + x t) := by
      rw [hZ_def, hux_eq]
    have hZ_mq_gt : y < Z a ⟨mq, Nat.lt_succ_of_le hmq_le_q⟩ := by
      rw [hZ_mq, ← hu_eq]
      apply Real.exp_lt_exp.2
      have : 0 < x t := lt_of_le_of_lt (by positivity) (hx_lo t)
      linarith
    have hm_le_mq : m_a ≤ mq := by
      by_contra hgt
      push Not at hgt
      have hm_gt : mq < m_a := hgt
      have hm_pos : 0 < mOf a := Nat.lt_of_le_of_lt (Nat.zero_le mq) hm_gt
      have h1 := hm_lower a hm_pos
      have h2 : Z a ⟨mq, Nat.lt_succ_of_le hmq_le_q⟩ ≤
          Z a ⟨m_a - 1, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_le (hm_le_q a))⟩ :=
        (hZ_mono a).monotone (show (⟨mq, _⟩ : Fin (q + 1)) ≤ ⟨m_a - 1, _⟩ from Nat.le_sub_one_of_lt hm_gt)
      linarith only [hZ_mq_gt, h1, h2]
    have hgeom : (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) ≤
        (Real.exp (x t) / (Real.exp 1 - 1)) * y := by
      have hsub_sum :
          (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) ≤
          (∑ j ∈ Finset.Ico 0 mq, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hm_le_mq)
          (fun j _ _ => by split_ifs; rw [hZ_def]; exact (Real.exp_pos _).le; exact le_rfl)
      have heq_geom :
          (∑ j ∈ Finset.Ico 0 mq, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) =
          Real.exp (u0 + (a.val : ℝ) / (M : ℝ)) * ∑ j ∈ Finset.range mq, (Real.exp 1) ^ j := by
        rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj_lt : j < mq := Finset.mem_range.1 hj
        have hj_le : j ≤ q := le_trans hj_lt.le hmq_le_q
        simp only [hj_le, ↓reduceDIte]
        rw [hZ_def, Real.exp_add, ← Real.exp_nat_mul, mul_one]
      have he_gt1 : (1 : ℝ) < Real.exp 1 := by linarith [exp_one_bounds.1]
      have hgeom_sum : ∑ j ∈ Finset.range mq, (Real.exp 1) ^ j =
          ((Real.exp 1) ^ mq - 1) / (Real.exp 1 - 1) :=
        geom_sum_eq (ne_of_gt he_gt1) mq
      rw [heq_geom, hgeom_sum] at hsub_sum
      have hpow_eq : Real.exp (u0 + (a.val : ℝ) / (M : ℝ)) * (Real.exp 1) ^ mq =
          Real.exp (x t) * y := by
        rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add, hux_eq, Real.exp_add, hu_eq, mul_comm]
      have hnum_le : Real.exp (u0 + (a.val : ℝ) / (M : ℝ)) * ((Real.exp 1) ^ mq - 1) ≤
          Real.exp (x t) * y := by
        have hpos0 : 0 < Real.exp (u0 + (a.val : ℝ) / (M : ℝ)) := Real.exp_pos _
        linarith
      have hdiv_le : Real.exp (u0 + (a.val : ℝ) / (M : ℝ)) *
          (((Real.exp 1) ^ mq - 1) / (Real.exp 1 - 1)) ≤
          (Real.exp (x t) / (Real.exp 1 - 1)) * y := by
        rw [← mul_div_assoc, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hnum_le (by linarith)
      exact le_trans hsub_sum hdiv_le
    have hact : (if m_a = 0 then y else max y (H.floorLevel (Z a ⟨m_a, Nat.lt_succ_of_le (hm_le_q a)⟩))) ≤
        max y (H.floorLevel (Real.exp (u + x t))) := by
      split_ifs
      · exact le_max_left _ _
      · apply max_le_max_left y
        have hZle : Z a ⟨m_a, Nat.lt_succ_of_le (hm_le_q a)⟩ ≤ Real.exp (u + x t) := by
          rw [← hZ_mq]
          exact (hZ_mono a).monotone (show (⟨m_a, _⟩ : Fin (q + 1)) ≤ ⟨mq, _⟩ from hm_le_mq)
        have hZpos : 0 ≤ Z a ⟨m_a, Nat.lt_succ_of_le (hm_le_q a)⟩ := by rw [hZ_def]; exact (Real.exp_pos _).le
        exact H.L_strictMono.monotone (H.floorIdx_mono hZpos hZle)
    linarith
  have hsum_reidx : (1 / (M : ℝ)) * ∑ a : Fin M,
      (let m_a := mOf a
       (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
       (if m_a = 0 then y else max y (H.floorLevel (Z a ⟨m_a, Nat.lt_succ_of_le (hm_le_q a)⟩)))) ≤
      (1 / (M : ℝ)) * ∑ t : Fin M,
        ((Real.exp (x t) / (Real.exp 1 - 1)) * y + max y (H.floorLevel (Real.exp (u + x t)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_le_sum (fun t _ => hm_bound t)
  have hexp_avg := exp_grid_avg_le hMpos_nat x hx_hi
  let ptsFin := Finset.univ.filter (fun j : Fin H.len =>
    y < H.L j.succ ∧ H.L j.succ < Real.exp 1 * y)
  let pts : Finset ℝ := ptsFin.image (fun j => Real.log (H.L j.succ) - u)
  have hpts_card : pts.card ≤ localCount H y := Finset.card_image_le
  have hpts_lo : ∀ s ∈ pts, 0 < s := by
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨j, hj, rfl⟩
    have h1 := (Finset.mem_filter.1 hj).2.1
    have h2 := Real.log_lt_log hy_pos h1
    dsimp only [u]; linarith
  have hpts_hi : ∀ s ∈ pts, s < 1 := by
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨j, hj, rfl⟩
    have h1 := (Finset.mem_filter.1 hj).2.2
    have hLpos : 0 < H.L j.succ := lt_trans hy_pos (Finset.mem_filter.1 hj).2.1
    have h2 := Real.log_lt_log hLpos h1
    rw [Real.log_mul (Real.exp_pos 1).ne' hy_pos.ne', Real.log_exp] at h2
    dsimp only [u]; linarith
  let floorPt (v : ℝ) : ℝ :=
    (insert (0 : ℝ) (pts.filter (fun s => s ≤ v))).max' ⟨0, Finset.mem_insert_self 0 _⟩
  have hround_pt : ∀ t : Fin M,
      max y (H.floorLevel (Real.exp (u + x t))) ≤
        (Real.exp (x t) - (x t - floorPt (x t)) +
          if t.val + 1 = M then (1 : ℝ) else 0) * y := by
    intro t
    have hfl_nonneg : 0 ≤ floorPt (x t) := Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)
    have hfl_le_xt : floorPt (x t) ≤ x t := by
      dsimp only [floorPt]
      apply Finset.max'_le
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter] at hz
      rcases hz with rfl | ⟨_, hzx⟩
      · exact (lt_of_le_of_lt (by positivity) (hx_lo t)).le
      · exact hzx
    have hxt_le1 : x t ≤ 1 := le_trans (hx_hi t) (by
      rw [div_le_one hMpos]; exact_mod_cast t.isLt)
    by_cases ht_last : t.val + 1 = M
    · simp only [ht_last, ↓reduceIte]
      have hmax_le : max y (H.floorLevel (Real.exp (u + x t))) ≤ Real.exp (x t) * y := by
        apply max_le
        · have : 1 ≤ Real.exp (x t) := Real.one_le_exp (lt_of_le_of_lt (by positivity) (hx_lo t)).le
          nlinarith
        · calc H.floorLevel (Real.exp (u + x t)) ≤ Real.exp (u + x t) := H.L_floorIdx_le (Real.exp_pos _).le
            _ = Real.exp (x t) * y := by rw [Real.exp_add, hu_eq, mul_comm]
      have hcoef : Real.exp (x t) ≤ Real.exp (x t) - (x t - floorPt (x t)) + 1 := by linarith
      exact le_trans hmax_le (mul_le_mul_of_nonneg_right hcoef hy_pos.le)
    · simp only [ht_last, ↓reduceIte, add_zero]
      have hxt_lt1 : x t < 1 := by
        have ht_lt : t.val + 1 < M := by omega
        have hcast : ((t.val : ℝ) + 1) / (M : ℝ) < 1 := by
          rw [div_lt_one hMpos]; exact_mod_cast ht_lt
        exact lt_of_le_of_lt (hx_hi t) hcast
      have hexp_gap : Real.exp (floorPt (x t)) ≤ Real.exp (x t) - (x t - floorPt (x t)) := by
        have h1 : x t - floorPt (x t) ≤ Real.exp (x t - floorPt (x t)) - 1 := by
          linarith [Real.add_one_le_exp (x t - floorPt (x t))]
        have h2 : 1 ≤ Real.exp (floorPt (x t)) := Real.one_le_exp hfl_nonneg
        have h3 : Real.exp (floorPt (x t)) * (Real.exp (x t - floorPt (x t)) - 1) =
            Real.exp (x t) - Real.exp (floorPt (x t)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        nlinarith
      suffices hmax_le : max y (H.floorLevel (Real.exp (u + x t))) ≤ Real.exp (floorPt (x t)) * y by
        exact le_trans hmax_le (mul_le_mul_of_nonneg_right hexp_gap hy_pos.le)
      apply max_le
      · have : 1 ≤ Real.exp (floorPt (x t)) := Real.one_le_exp hfl_nonneg
        nlinarith
      · by_cases hle_y : H.floorLevel (Real.exp (u + x t)) ≤ y
        · have : 1 ≤ Real.exp (floorPt (x t)) := Real.one_le_exp hfl_nonneg
          nlinarith
        · push Not at hle_y
          set jf := H.floorIdx (Real.exp (u + x t)) with hjf_def
          have hjf_pos : 0 < jf.val := by
            by_contra h0
            have hjeq : jf = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            have : H.floorLevel (Real.exp (u + x t)) = 0 := by
              unfold EssentialHull.floorLevel; rw [← hjf_def, hjeq, H.L_zero]
            linarith
          have hjf_le : jf.val ≤ H.len := Fin.is_le jf
          let j' : Fin H.len := ⟨jf.val - 1, by omega⟩
          have hj'eq : j'.succ = jf := Fin.ext (by simp only [Fin.val_succ, j']; omega)
          have hL_eq_fl : H.L j'.succ = H.floorLevel (Real.exp (u + x t)) := by
            unfold EssentialHull.floorLevel; rw [hj'eq]
          have hL_le_exp : H.L j'.succ ≤ Real.exp (u + x t) := by
            rw [hL_eq_fl]; exact H.L_floorIdx_le (Real.exp_pos _).le
          have hL_lt_ey : H.L j'.succ < Real.exp 1 * y := by
            calc H.L j'.succ ≤ Real.exp (u + x t) := hL_le_exp
              _ = Real.exp (x t) * y := by rw [Real.exp_add, hu_eq, mul_comm]
              _ < Real.exp 1 * y := mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 hxt_lt1) hy_pos
          have hj'mem : j' ∈ ptsFin := Finset.mem_filter.2 ⟨Finset.mem_univ _, hL_eq_fl.symm ▸ hle_y, hL_lt_ey⟩
          have hs_mem : Real.log (H.L j'.succ) - u ∈ pts :=
            Finset.mem_image.2 ⟨j', hj'mem, rfl⟩
          have hs_le : Real.log (H.L j'.succ) - u ≤ x t := by
            have h1 := Real.log_le_log (lt_trans hy_pos (hL_eq_fl.symm ▸ hle_y)) hL_le_exp
            rw [Real.log_exp] at h1; linarith
          have hs_fl : Real.log (H.L j'.succ) - u ≤ floorPt (x t) :=
            Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs_mem, hs_le⟩))
          have hexp_le := Real.exp_le_exp.2 hs_fl
          rw [Real.exp_sub, Real.exp_log (lt_trans hy_pos (hL_eq_fl.symm ▸ hle_y)), hu_eq,
              div_le_iff₀ hy_pos] at hexp_le
          linarith
  have hgap := discrete_gap_saving hMpos_nat x hx_lo hx_hi pts hpts_lo hpts_hi
  have hgap_cnt : (1 : ℝ) / (2 * ((localCount H y : ℝ) + 1)) - 5 / (2 * (M : ℝ)) ≤
      (1 / (M : ℝ)) * ∑ t : Fin M, (x t - floorPt (x t)) := by
    have hle_c : (pts.card : ℝ) ≤ (localCount H y : ℝ) := Nat.cast_le.2 hpts_card
    have hinv : (1 : ℝ) / (2 * ((localCount H y : ℝ) + 1)) ≤ (1 : ℝ) / (2 * ((pts.card : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hlast_sum : (∑ t : Fin M, if t.val + 1 = M then (1 : ℝ) else 0) = 1 := by
    have h1 : ∀ t : Fin M, (if t.val + 1 = M then (1 : ℝ) else 0) =
        (if t = ⟨M - 1, by omega⟩ then (1 : ℝ) else 0) := by
      intro t
      by_cases ht : t.val + 1 = M
      · have heq : t = ⟨M - 1, by omega⟩ := Fin.ext (by show t.val = M - 1; omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true heq)]
      · have hne : t ≠ ⟨M - 1, by omega⟩ := by
          intro h; apply ht; have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false hne)]
    rw [Finset.sum_congr rfl (fun t _ => h1 t)]
    simp
  have hsum_step : (1 / (M : ℝ)) * ∑ t : Fin M,
      ((Real.exp (x t) / (Real.exp 1 - 1)) * y + max y (H.floorLevel (Real.exp (u + x t)))) ≤
      ((Real.exp 1 / (Real.exp 1 - 1)) * ((1 / (M : ℝ)) * ∑ t : Fin M, Real.exp (x t)) -
       (1 / (M : ℝ)) * ∑ t : Fin M, (x t - floorPt (x t)) + 1 / (M : ℝ)) * y := by
    have hpt_sum : ∑ t : Fin M,
        ((Real.exp (x t) / (Real.exp 1 - 1)) * y + max y (H.floorLevel (Real.exp (u + x t)))) ≤
        ∑ t : Fin M,
        ((Real.exp (x t) / (Real.exp 1 - 1) + Real.exp (x t) - (x t - floorPt (x t)) +
          if t.val + 1 = M then (1 : ℝ) else 0) * y) := by
      apply Finset.sum_le_sum
      intro t _
      have hr := hround_pt t
      linarith
    have hfactor : ∑ t : Fin M,
        ((Real.exp (x t) / (Real.exp 1 - 1) + Real.exp (x t) - (x t - floorPt (x t)) +
          if t.val + 1 = M then (1 : ℝ) else 0) * y) =
        ((Real.exp 1 / (Real.exp 1 - 1)) * (∑ t : Fin M, Real.exp (x t)) -
         (∑ t : Fin M, (x t - floorPt (x t))) + 1) * y := by
      rw [← Finset.sum_mul]
      congr 1
      have he_ne : Real.exp 1 - 1 ≠ 0 := by linarith [exp_one_bounds.1]
      have hcomb : ∀ t : Fin M,
          Real.exp (x t) / (Real.exp 1 - 1) + Real.exp (x t) =
          (Real.exp 1 / (Real.exp 1 - 1)) * Real.exp (x t) := by
        intro t; field_simp [he_ne]; ring
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hlast_sum]
      congr 1; congr 1
      rw [Finset.sum_congr rfl (fun t _ => hcomb t), ← Finset.mul_sum]
    calc (1 / (M : ℝ)) * ∑ t : Fin M, _
        ≤ (1 / (M : ℝ)) * (((Real.exp 1 / (Real.exp 1 - 1)) * (∑ t : Fin M, Real.exp (x t)) -
            (∑ t : Fin M, (x t - floorPt (x t))) + 1) * y) :=
          mul_le_mul_of_nonneg_left (hfactor ▸ hpt_sum) (by positivity)
      _ = ((Real.exp 1 / (Real.exp 1 - 1)) * ((1 / (M : ℝ)) * ∑ t : Fin M, Real.exp (x t)) -
          (1 / (M : ℝ)) * ∑ t : Fin M, (x t - floorPt (x t)) + 1 / (M : ℝ)) * y := by ring
  have he_e1M : (Real.exp 1 / (Real.exp 1 - 1)) * ((1 / (M : ℝ)) * ∑ t : Fin M, Real.exp (x t)) ≤
      Real.exp 1 + 4 / (M : ℝ) := by
    have he_sub_pos : 0 < Real.exp 1 - 1 := by linarith [exp_one_bounds.1]
    have hfac_nonneg : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hexp_avg hfac_nonneg
    have h2 : (Real.exp 1 / (Real.exp 1 - 1)) * (Real.exp (1 / (M : ℝ)) * (Real.exp 1 - 1)) =
        Real.exp 1 * Real.exp (1 / (M : ℝ)) := by
      field_simp [he_sub_pos.ne']
    rw [h2] at h1
    have h1M_le : 1 / (M : ℝ) ≤ 1 / 2 := by
      have hM10 : (10 : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 hM
      rw [div_le_div_iff₀ hMpos (by norm_num)]; linarith
    have hexp1M := exp_le_quad (by positivity) h1M_le
    have hsq_le : (1 / (M : ℝ)) ^ 2 ≤ (1 / 10 : ℝ) * (1 / (M : ℝ)) := by
      have hM10 : (10 : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 hM
      have hinv10 : 1 / (M : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hM10
      have h1M_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      calc (1 / (M : ℝ)) ^ 2 = (1 / (M : ℝ)) * (1 / (M : ℝ)) := sq _
        _ ≤ (1 / 10 : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right hinv10 h1M_nn
    have h272 := exp_one_bounds.2
    have h3 : Real.exp (1 / (M : ℝ)) ≤ 1 + (11 / 10 : ℝ) * (1 / (M : ℝ)) := by
      linarith only [hexp1M, hsq_le]
    have h4 : Real.exp 1 * Real.exp (1 / (M : ℝ)) ≤
        Real.exp 1 * (1 + (11 / 10 : ℝ) * (1 / (M : ℝ))) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le
    have h5 : Real.exp 1 * ((11 / 10 : ℝ) * (1 / (M : ℝ))) ≤ 4 / (M : ℝ) := by
      have h1M_pos : 0 ≤ 1 / (M : ℝ) := by positivity
      have h6 : Real.exp 1 * (11 / 10 : ℝ) ≤ 4 := by linarith only [h272]
      calc Real.exp 1 * ((11 / 10 : ℝ) * (1 / (M : ℝ)))
          = (Real.exp 1 * (11 / 10 : ℝ)) * (1 / (M : ℝ)) := by ring
        _ ≤ 4 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right h6 h1M_pos
        _ = 4 / (M : ℝ) := by ring
    have h6 : Real.exp 1 * Real.exp (1 / (M : ℝ)) ≤ Real.exp 1 + 4 / (M : ℝ) := by
      linarith only [h4, h5]
    exact le_trans h1 h6
  have hfinal_coef :
      (Real.exp 1 / (Real.exp 1 - 1)) * ((1 / (M : ℝ)) * ∑ t : Fin M, Real.exp (x t)) -
      (1 / (M : ℝ)) * ∑ t : Fin M, (x t - floorPt (x t)) + 1 / (M : ℝ) ≤
      Real.exp 1 - 1 / (2 * ((localCount H y : ℝ) + 1)) + 11 / (M : ℝ) := by
    have hdiv_eq : 5 / (2 * (M : ℝ)) = (5 / 2 : ℝ) * (1 / (M : ℝ)) := by ring
    have h4_eq : 4 / (M : ℝ) = 4 * (1 / (M : ℝ)) := by ring
    have h11_eq : 11 / (M : ℝ) = 11 * (1 / (M : ℝ)) := by ring
    have h1M_pos : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith only [he_e1M, hgap_cnt, hdiv_eq, h4_eq, h11_eq, h1M_pos]
  exact le_trans (le_trans hsum_reidx hsum_step) (mul_le_mul_of_nonneg_right hfinal_coef hy_pos.le)

/-- Discrete `M`-phase rounded `PhaseExp` (Strategy 1) on an essential hull `H`. -/
theorem strategy1_exists_and_bound {n : ℕ} {I : MSSRInstance n} (hI : I.Valid)
    (H : EssentialHull I) (M : ℕ) (hM : 10 ≤ M) :
    ∃ μ : RandSchedule n, μ.Valid ∧
      (∀ T : ℝ, 0 < T → optCost I T < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2 →
        randAlgCost I μ T = optCost I T) ∧
      (∀ T : ℝ, 0 < T →
        H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2 ≤ optCost I T →
        optCost I T ≤ H.L (Fin.last H.len) →
        randAlgCost I μ T ≤
          (Real.exp 1 - 1 / (2 * ((localCount H (optCost I T) : ℝ) + 1)) + 11 / (M : ℝ)) *
            optCost I T) ∧
      (∀ T : ℝ, 0 < T → H.L (Fin.last H.len) ≤ optCost I T →
        randAlgCost I μ T ≤
          (Real.exp 1 - 1 / (2 * ((localCount H (H.L (Fin.last H.len)) : ℝ) + 1)) + 11 / (M : ℝ)) *
            optCost I T) := by
  have hMpos_nat : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos_nat
  have hL1_pos : 0 < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
    rw [← H.L_zero]
    exact H.L_strictMono (show (0 : Fin (H.len + 1)) < ⟨1, Nat.succ_le_succ H.hlen_pos⟩ from Nat.one_pos)
  have hL1_le_Llast : H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ ≤ H.L (Fin.last H.len) :=
    H.L_strictMono.monotone (Fin.le_last _)
  have hLlast_pos : 0 < H.L (Fin.last H.len) := lt_of_lt_of_le hL1_pos hL1_le_Llast
  let u0 : ℝ := Real.log (H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩) - 4
  let q : ℕ := Nat.ceil (Real.log (H.L (Fin.last H.len)) - u0) + 2
  have hq_ge : Real.log (H.L (Fin.last H.len)) - u0 + 2 ≤ (q : ℝ) := by
    dsimp only [q]; push_cast; linarith [Nat.le_ceil (Real.log (H.L (Fin.last H.len)) - u0)]
  let Z : Fin M → Fin (q + 1) → ℝ := fun a k =>
    Real.exp (u0 + (a.val : ℝ) / (M : ℝ) + (k.val : ℝ))
  have hZ_mono : ∀ a, StrictMono (Z a) := by
    intro a k₁ k₂ h12
    apply Real.exp_lt_exp.2
    have : (k₁.val : ℝ) < (k₂.val : ℝ) := Nat.cast_lt.2 h12
    linarith
  have hZ0_pos : ∀ a, 0 < Z a 0 := fun a => Real.exp_pos _
  have hZ0_lt_L1 : ∀ a, Z a 0 < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
    intro a
    rw [← Real.exp_log hL1_pos]
    apply Real.exp_lt_exp.2
    have ha_lt1 : (a.val : ℝ) / (M : ℝ) < 1 := by
      rw [div_lt_one hMpos]; exact Nat.cast_lt.2 a.isLt
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, u0]
    linarith
  have hZ_top : ∀ a, H.L (Fin.last H.len) ≤ Z a (Fin.last q) := by
    intro a
    rw [← Real.exp_log hLlast_pos]
    apply Real.exp_le_exp.2
    have ha_nonneg : 0 ≤ (a.val : ℝ) / (M : ℝ) := by positivity
    simp only [Fin.val_last]
    linarith
  have hcut : ∀ a : Fin M, ∃ p : ℕ, ∃ hp : p ≤ q,
      (∀ j : ℕ, (hj : j < p) → Z a ⟨j, by omega⟩ < H.L (Fin.last H.len)) ∧
      H.L (Fin.last H.len) ≤ Z a ⟨p, by omega⟩ :=
    fun a => exists_target_cutoff H (hZ_top a)
  let p : Fin M → ℕ := fun a => Classical.choose (hcut a)
  have hp_le : ∀ a, p a ≤ q := fun a => (Classical.choose_spec (hcut a)).1
  have hp_lt : ∀ a j, (hj : j < p a) → Z a ⟨j, lt_of_lt_of_le hj (Nat.le_succ_of_le (hp_le a))⟩ < H.L (Fin.last H.len) :=
    fun a => (Classical.choose_spec (hcut a)).2.1
  have hp_top : ∀ a, H.L (Fin.last H.len) ≤ Z a ⟨p a, Nat.lt_succ_of_le (hp_le a)⟩ :=
    fun a => (Classical.choose_spec (hcut a)).2.2
  let μ := uniformTargetRand hI H M q Z p hp_le
  have hμ_valid : μ.Valid := uniformTargetRand_valid hI H hMpos_nat hZ_mono p hp_le
  have hcore := fun y hy_lo hy_hi =>
    strategy1_core_bound H M hM q u0 rfl hq_ge Z (fun _ _ => rfl) hZ_mono p hp_le y hy_lo hy_hi
  -- Package the 3 regimes (`y < L₁ / e²`, `L₁ / e² ≤ y ≤ L_last`, `L_last ≤ y`).
  refine ⟨μ, hμ_valid, ?_, ?_, ?_⟩
  · intro T hT hsmall
    have hL1_lt_L1 : optCost I T < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
      have he2 : (1 : ℝ) < Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      have : H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2 < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
        rw [div_lt_iff₀ (Real.exp_pos 2)]; nlinarith
      linarith
    have hall : ∀ a : Fin M, algCost I (μ.scheds a) T = optCost I T := by
      intro a
      apply H.algCost_targetSchedule_eq_opt_of_lt_L1 hI (hZ0_pos a) (hZ_mono a) (p a) (hp_le a)
        (hp_lt a) T hT.le hL1_lt_L1
      intro j hj hZj
      have hnext : Z a ⟨j + 1, by have := hp_le a; omega⟩ = Real.exp 1 * Z a ⟨j, by have := hp_le a; omega⟩ := by
        simp only [Z, Nat.cast_add, Nat.cast_one]
        rw [← Real.exp_add]; congr 1; ring
      rw [hnext]
      have he1_le_e2 : Real.exp 1 * (H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2) <
          H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
        have hcalc : Real.exp 1 * (H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2) =
            H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 1 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]; field_simp [(Real.exp_pos 1).ne']
        rw [hcalc, div_lt_iff₀ (Real.exp_pos 1)]
        have : (1 : ℝ) < Real.exp 1 := by linarith [exp_one_bounds.1]
        nlinarith
      have hmul : Real.exp 1 * Z a ⟨j, by have := hp_le a; omega⟩ <
          Real.exp 1 * (H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hZj hsmall) (Real.exp_pos 1)
      linarith
    change ∑ a : Fin M, (1 : ℝ) / (M : ℝ) * algCost I (μ.scheds a) T = optCost I T
    simp_rw [hall, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    field_simp [hMne]
  · intro T hT hy_lo hy_hi
    change ∑ a : Fin M, (1 : ℝ) / (M : ℝ) * algCost I (μ.scheds a) T ≤ _
    rw [← Finset.mul_sum]
    have hstep : ∑ a : Fin M, algCost I (μ.scheds a) T ≤
        ∑ a : Fin M,
          (let m_a := Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (optCost I T))
           have hm_le_q : m_a ≤ q := le_trans (Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (optCost I T))).1 (hp_le a)
           (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
           (if m_a = 0 then optCost I T else max (optCost I T) (H.floorLevel (Z a ⟨m_a, Nat.lt_succ_of_le hm_le_q⟩)))) := by
      apply Finset.sum_le_sum
      intro a _
      let m_a := Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (optCost I T))
      have hm_sp := Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (optCost I T))
      exact H.algCost_targetSchedule_le hI (hZ0_pos a) (hZ_mono a) (hZ0_lt_L1 a) (p a) (hp_le a)
        (hp_lt a) (hp_top a) T hT.le m_a hm_sp.1 hm_sp.2.1 hm_sp.2.2
    exact le_trans (mul_le_mul_of_nonneg_left hstep (by positivity)) (hcore (optCost I T) hy_lo hy_hi)
  · intro T hT hy_ge
    -- Since `optCost I T ≥ L_last`, every phase `a` stops at `m_a = p a` with `floorLevel (Z a (p a)) = L_last`.
    change ∑ a : Fin M, (1 : ℝ) / (M : ℝ) * algCost I (μ.scheds a) T ≤ _
    rw [← Finset.mul_sum]
    let A_sum : ℝ := (1 / (M : ℝ)) * ∑ a : Fin M,
      ∑ j ∈ Finset.Ico 0 (p a), if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0
    have hbound_T : (1 / (M : ℝ)) * ∑ a : Fin M, algCost I (μ.scheds a) T ≤ A_sum + optCost I T := by
      have h1 : ∀ a : Fin M, algCost I (μ.scheds a) T ≤
          (∑ j ∈ Finset.Ico 0 (p a), if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) + optCost I T := by
        intro a
        have hp_pos : 0 < p a := by
          by_contra h0
          have hp0 : p a = 0 := by omega
          have h1 := hp_top a
          have h2 : Z a ⟨0, Nat.lt_succ_of_le (Nat.zero_le q)⟩ = Z a 0 := rfl
          have h3 := hZ0_lt_L1 a
          simp only [hp0] at h1
          linarith
        have hle := H.algCost_targetSchedule_le hI (hZ0_pos a) (hZ_mono a) (hZ0_lt_L1 a) (p a) (hp_le a)
          (hp_lt a) (hp_top a) T hT.le (p a) le_rfl (fun h => False.elim (lt_irrefl _ h))
          (fun _ => le_trans (hp_lt a (p a - 1) (by omega)).le hy_ge)
        have hp_ne0 : p a ≠ 0 := hp_pos.ne'
        have hfl_last : H.floorLevel (Z a ⟨p a, Nat.lt_succ_of_le (hp_le a)⟩) = H.L (Fin.last H.len) := by
          unfold EssentialHull.floorLevel; rw [H.floorIdx_eq_last (hp_top a)]
        simp only [hp_ne0, ↓reduceIte, hfl_last, max_eq_left hy_ge] at hle
        exact hle
      have hsum_le : ∑ a : Fin M, algCost I (μ.scheds a) T ≤
          (∑ a : Fin M, ∑ j ∈ Finset.Ico 0 (p a), if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
          (M : ℝ) * optCost I T := by
        calc ∑ a : Fin M, algCost I (μ.scheds a) T
            ≤ ∑ a : Fin M, ((∑ j ∈ Finset.Ico 0 (p a), if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) + optCost I T) :=
              Finset.sum_le_sum (fun a _ => h1 a)
          _ = (∑ a : Fin M, ∑ j ∈ Finset.Ico 0 (p a), if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
              (M : ℝ) * optCost I T := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      calc (1 / (M : ℝ)) * ∑ a : Fin M, algCost I (μ.scheds a) T
          ≤ (1 / (M : ℝ)) * ((∑ a : Fin M, ∑ j ∈ Finset.Ico 0 (p a), if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
              (M : ℝ) * optCost I T) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = A_sum + optCost I T := by dsimp only [A_sum]; field_simp [hMne]
    have hLlast_lo : H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2 ≤ H.L (Fin.last H.len) := by
      have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hdiv : H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2 ≤ H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ := by
        rw [div_le_iff₀ (Real.exp_pos 2)]; nlinarith
      exact le_trans hdiv hL1_le_Llast
    have hat_last : A_sum + H.L (Fin.last H.len) ≤
        (Real.exp 1 - 1 / (2 * ((localCount H (H.L (Fin.last H.len)) : ℝ) + 1)) + 11 / (M : ℝ)) *
          H.L (Fin.last H.len) := by
      have hc := hcore (H.L (Fin.last H.len)) hLlast_lo le_rfl
      have hEq_at_L : A_sum + H.L (Fin.last H.len) =
          (1 / (M : ℝ)) * ∑ a : Fin M,
            (let m_a := Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (H.L (Fin.last H.len)))
             have hm_le_q : m_a ≤ q := le_trans (Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (H.L (Fin.last H.len)))).1 (hp_le a)
             (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
             (if m_a = 0 then H.L (Fin.last H.len) else max (H.L (Fin.last H.len)) (H.floorLevel (Z a ⟨m_a, Nat.lt_succ_of_le hm_le_q⟩)))) := by
        have hm_eq_p : ∀ a : Fin M,
            Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (H.L (Fin.last H.len))) = p a := by
          intro a
          have hm_sp := Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (H.L (Fin.last H.len)))
          by_contra hne
          have hlt : Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (H.L (Fin.last H.len))) < p a :=
            lt_of_le_of_ne hm_sp.1 hne
          have h1 := hm_sp.2.1 hlt
          have h2 := hp_lt a _ hlt
          linarith
        have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
        dsimp only [A_sum]
        have hterm : ∀ a : Fin M,
            (let m_a := Classical.choose (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (H.L (Fin.last H.len)))
             have hm_le_q : m_a ≤ q := le_trans (Classical.choose_spec (exists_stopping_phase (hZ_mono a) (p a) (hp_le a) (H.L (Fin.last H.len)))).1 (hp_le a)
             (∑ j ∈ Finset.Ico 0 m_a, if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
             (if m_a = 0 then H.L (Fin.last H.len) else max (H.L (Fin.last H.len)) (H.floorLevel (Z a ⟨m_a, Nat.lt_succ_of_le hm_le_q⟩)))) =
            (∑ j ∈ Finset.Ico 0 (p a), if hj : j ≤ q then Z a ⟨j, Nat.lt_succ_of_le hj⟩ else 0) +
              H.L (Fin.last H.len) := by
          intro a
          have heq := hm_eq_p a
          have hp_pos : 0 < p a := by
            by_contra h0
            have hp0 : p a = 0 := by omega
            have h1 := hp_top a
            have h3 := hZ0_lt_L1 a
            have h0fin : (⟨0, Nat.lt_succ_of_le (Nat.zero_le q)⟩ : Fin (q + 1)) = 0 := rfl
            simp only [hp0, h0fin] at h1
            linarith
          have hp_ne0 : p a ≠ 0 := hp_pos.ne'
          simp only [heq, hp_ne0, ↓reduceIte]
          have hfl_last : H.floorLevel (Z a ⟨p a, Nat.lt_succ_of_le (hp_le a)⟩) = H.L (Fin.last H.len) := by
            unfold EssentialHull.floorLevel; rw [H.floorIdx_eq_last (hp_top a)]
          rw [hfl_last, max_self]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hMne]
      rw [hEq_at_L]; exact hc
    have hR_ge1 : (1 : ℝ) ≤ Real.exp 1 - 1 / (2 * ((localCount H (H.L (Fin.last H.len)) : ℝ) + 1)) + 11 / (M : ℝ) := by
      have h1 : (1 : ℝ) / (2 * ((localCount H (H.L (Fin.last H.len)) : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ (localCount H (H.L (Fin.last H.len)) : ℝ) := Nat.cast_nonneg _
        linarith
      have : (0 : ℝ) ≤ 11 / (M : ℝ) := by positivity
      linarith [exp_one_bounds.1]
    exact le_trans hbound_T (tail_ratio_of_last_level hLlast_pos hy_ge hR_ge1 hat_last)

/-- Strategy 1 alone closes all `1 ≤ n ≤ 9` with `c₁ = 1 / 10000`. -/
theorem mainThm1_upper_small_n {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9)
    {I : MSSRInstance n} (hI : I.Valid) :
    ∃ μ : RandSchedule n,
      IsRandCompetitive I μ (Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
  obtain ⟨H⟩ := EssentialHull.exists hn1 hI
  obtain ⟨μ, hμ_val, hsmall, hmid, htail⟩ := strategy1_exists_and_bound hI H 1000 (by omega)
  refine ⟨μ, hμ_val, ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn1
  have hrpow_le1 : (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
  have hc1_le : c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 10000 := by
    unfold c1Rand; nlinarith
  have h1_le_R : 1 ≤ Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    linarith [exp_one_bounds.1]
  have hcnt_bound : ∀ y : ℝ,
      Real.exp 1 - 1 / (2 * ((localCount H y : ℝ) + 1)) + 11 / (1000 : ℝ) ≤
      Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    intro y
    have hc : (localCount H y : ℝ) ≤ 9 := Nat.cast_le.2 (le_trans (localCount_le_n H y) hn9)
    have hinv : (1 : ℝ) / 20 ≤ 1 / (2 * ((localCount H y : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  intro T hT
  have hopt_pos : 0 < optCost I T := optCost_pos hI hT
  by_cases h1 : optCost I T < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2
  · rw [hsmall T hT h1]
    nlinarith
  · push Not at h1
    by_cases h2 : optCost I T ≤ H.L (Fin.last H.len)
    · exact le_trans (hmid T hT h1 h2) (mul_le_mul_of_nonneg_right (hcnt_bound _) hopt_pos.le)
    · push Not at h2
      exact le_trans (htail T hT h2.le) (mul_le_mul_of_nonneg_right (hcnt_bound _) hopt_pos.le)

/-! ### 3. 50/50 Mixture (`n ≥ 10`) & Main Theorem 1 Upper Bounds -/

/-- For `n ≥ 10`, the 50/50 convex mixture of Strategy 1 and Strategy 2 achieves
expected competitive ratio `≤ e - (1/10000) * n^{-2/3}` uniformly at every `T > 0`. -/
theorem mainThm1_upper_large_n {n : ℕ} (hn10 : 10 ≤ n)
    {I : MSSRInstance n} (hI : I.Valid) :
    ∃ μ : RandSchedule n,
      IsRandCompetitive I μ (Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
  obtain ⟨H⟩ := EssentialHull.exists (by omega : 1 ≤ n) hI
  have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let b : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  let a : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hn_pos _
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
  have hb_cube : b ^ 3 = (n : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have ha_eq_b2 : a = b ^ 2 := by
    dsimp only [a, b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hab_eq_n : a * b = (n : ℝ) := by rw [ha_eq_b2]; linarith only [hb_cube, show b ^ 2 * b = b ^ 3 by ring]
  have hrpow_inv : (n : ℝ) ^ (-(2 : ℝ) / 3) = a⁻¹ := by
    dsimp only [a]
    rw [show (-(2 : ℝ) / 3 : ℝ) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hn_pos.le]
  have hb_gt2 : 2 < b := by
    by_contra hle; push Not at hle
    have h1 : b ^ 3 ≤ 8 := by
      have hsq : b ^ 2 ≤ 4 := by nlinarith only [hb_pos, hle]
      have : b ^ 3 = b * b ^ 2 := by ring
      nlinarith only [this, hb_pos, hle, hsq]
    linarith only [hb_cube, hn_ge10, h1]
  have ha_gt4 : 4 < a := by rw [ha_eq_b2]; nlinarith only [hb_gt2]
  let K : ℕ := Nat.ceil a
  have hK_ge : a ≤ (K : ℝ) := Nat.le_ceil a
  have hK_lt : (K : ℝ) < a + 1 := Nat.ceil_lt_add_one ha_pos.le
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le ha_pos hK_ge
  have hK_pos : 0 < K := by exact_mod_cast hK_pos_r
  have hK_lt_54 : (K : ℝ) < (5 / 4 : ℝ) * a := by linarith only [hK_lt, ha_gt4]
  have hK1_lt_32 : (K : ℝ) + 1 < (3 / 2 : ℝ) * a := by linarith only [hK_lt, ha_gt4]
  let L : ℝ := max (10 * (n : ℝ) / (K : ℝ)) 20
  have hL_ge20 : 20 ≤ L := le_max_right _ _
  have hL_ge_nK : 10 * (n : ℝ) / (K : ℝ) ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith only [hL_ge20]
  have hL_le_10b : L ≤ 10 * b := by
    apply max_le
    · rw [div_le_iff₀ hK_pos_r]
      have h1 : 10 * (n : ℝ) = (10 * b) * a := by linarith only [hab_eq_n]
      have h2 := mul_le_mul_of_nonneg_left hK_ge (show (0 : ℝ) ≤ 10 * b by positivity)
      linarith only [h1, h2]
    · linarith only [hb_gt2]
  have hL_ge_8b : 8 * b ≤ L := by
    have h1 : 8 * b ≤ 10 * (n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos_r]
      have h2 : (8 * b) * ((5 / 4 : ℝ) * a) = 10 * (n : ℝ) := by
        have : (8 * b) * ((5 / 4 : ℝ) * a) = 10 * (a * b) := by ring
        rw [this, hab_eq_n]
      have h3 := mul_le_mul_of_nonneg_left hK_lt_54.le (show (0 : ℝ) ≤ 8 * b by positivity)
      linarith only [h2, h3]
    exact le_trans h1 hL_ge_nK
  let β : ℝ := 1 / (2 * L)
  have hβ_pos : 0 < β := by positivity
  have hβ_ge : 1 / (20 * b) ≤ β := one_div_le_one_div_of_le (by positivity) (by linarith only [hL_le_10b])
  have hβ_le : β ≤ 1 / (16 * b) := one_div_le_one_div_of_le (by positivity) (by linarith only [hL_ge_8b])
  have hβ2_ge : (1 / 400 : ℝ) * a⁻¹ ≤ β ^ 2 := by
    have hsq : (1 / (20 * b)) ^ 2 ≤ β ^ 2 := by
      nlinarith only [hβ_ge, show (0 : ℝ) ≤ 1 / (20 * b) by positivity]
    have heq : (1 / (20 * b)) ^ 2 = (1 / 400 : ℝ) * a⁻¹ := by
      rw [ha_eq_b2]; field_simp [hb_pos.ne']; ring
    linarith only [hsq, heq]
  have hβ2_le : β ^ 2 ≤ (1 / 256 : ℝ) * a⁻¹ := by
    have hsq : β ^ 2 ≤ (1 / (16 * b)) ^ 2 := by
      nlinarith only [hβ_pos, hβ_le]
    have heq : (1 / (16 * b)) ^ 2 = (1 / 256 : ℝ) * a⁻¹ := by
      rw [ha_eq_b2]; field_simp [hb_pos.ne']; ring
    linarith only [hsq, heq]
  let M : ℕ := Nat.ceil (1000 * L ^ 2)
  have hM_ge : 1000 * L ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hM_ge4e5 : (400000 : ℝ) ≤ (M : ℝ) := by nlinarith only [hL_ge20, hM_ge]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge4e5]
  have hM_ge10 : 10 ≤ M := by
    exact_mod_cast (show (10 : ℝ) ≤ (M : ℝ) by linarith only [hM_ge4e5])
  have h11M_le : 11 / (M : ℝ) ≤ (11 / 250 : ℝ) * β ^ 2 := by
    have h1 : 1000 * L ^ 2 = 250 / β ^ 2 := by dsimp only [β]; field_simp [hL_pos.ne']; ring
    have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_pos
    have h2 : 250 ≤ (M : ℝ) * β ^ 2 := by
      have : 250 / β ^ 2 ≤ (M : ℝ) := by linarith only [h1, hM_ge]
      rw [div_le_iff₀ hβ2_pos] at this; exact this
    rw [div_le_iff₀ hM_pos]
    linarith only [h2]
  obtain ⟨μ₁, hμ₁_val, h1_small, h1_mid, h1_tail⟩ := strategy1_exists_and_bound hI H M hM_ge10
  obtain ⟨μ₂, hμ₂_val, h2_all⟩ := strategy2_exists_and_bound hI H hK_pos hL_ge20 hL_ge_nK hM_ge
  let μ : RandSchedule n := mixHalfSchedule μ₁ μ₂
  refine ⟨μ, mixHalfSchedule_valid hμ₁_val hμ₂_val, ?_⟩
  intro T hT
  rw [randAlgCost_mixHalf, hrpow_inv]
  set y := optCost I T with hy_def
  have hy_pos : 0 < y := optCost_pos hI hT
  have hainv_pos : 0 < a⁻¹ := inv_pos.2 ha_pos
  have hainv_lt : a⁻¹ < 1 / 4 := by
    rw [inv_lt_comm₀ ha_pos (by norm_num)]; linarith only [ha_gt4]
  have h2_T := h2_all T hT
  rw [← hy_def] at h2_T
  change randAlgCost I μ₂ T ≤ (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2) * y ∧
      (K < localCount H y → randAlgCost I μ₂ T ≤ (Real.exp 1 - (1 / 5 : ℝ) * β ^ 2) * y) at h2_T
  -- Case 1: small `y < L₁ / e²` -> Strategy 1 gives `= y`, Strategy 2 gives `≤ (e + (1/4) β^2) y`.
  by_cases hsm : y < H.L ⟨1, Nat.succ_le_succ H.hlen_pos⟩ / Real.exp 2
  · have h1eq : randAlgCost I μ₁ T = y := by rw [hy_def]; exact h1_small T hT hsm
    have hβ2_tiny : β ^ 2 ≤ 1 / 1000 := by linarith only [hβ2_le, hainv_lt]
    have havg : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2) ≤
        Real.exp 1 - c1Rand * a⁻¹ := by
      unfold c1Rand; linarith only [exp_one_bounds.1, hβ2_tiny, hainv_lt]
    have hcomb : (1 / 2 : ℝ) * randAlgCost I μ₁ T + (1 / 2 : ℝ) * randAlgCost I μ₂ T ≤
        ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2)) * y := by
      rw [h1eq]; linarith only [h2_T.1]
    exact le_trans hcomb (mul_le_mul_of_nonneg_right havg hy_pos.le)
  · push Not at hsm
    -- Case 2: main regime `L₁ / e² ≤ y ≤ L_last`.
    by_cases hmd : y ≤ H.L (Fin.last H.len)
    · have h1m : randAlgCost I μ₁ T ≤
          (Real.exp 1 - 1 / (2 * ((localCount H y : ℝ) + 1)) + 11 / (M : ℝ)) * y := by
        rw [hy_def]; exact h1_mid T hT hsm hmd
      by_cases hlight : localCount H y ≤ K
      · -- Light: Strategy 1 saves `≥ (1/3) a⁻¹`, beating Strategy 2's `(1/4) β^2 + 11/M`.
        have hgap_ge : (1 / 3 : ℝ) * a⁻¹ ≤ 1 / (2 * ((localCount H y : ℝ) + 1)) := by
          have hle1 : (localCount H y : ℝ) + 1 ≤ (K : ℝ) + 1 := by
            have : (localCount H y : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hlight
            linarith only [this]
          have hle2 : 2 * ((localCount H y : ℝ) + 1) ≤ 3 * a := by linarith only [hle1, hK1_lt_32]
          have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * ((localCount H y : ℝ) + 1)) hle2
          have heq : 1 / (3 * a) = (1 / 3 : ℝ) * a⁻¹ := by field_simp [ha_pos.ne']
          linarith only [hdiv, heq]
        have havg : (1 / 2 : ℝ) * (Real.exp 1 - 1 / (2 * ((localCount H y : ℝ) + 1)) + 11 / (M : ℝ)) +
            (1 / 2 : ℝ) * (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2) ≤
            Real.exp 1 - c1Rand * a⁻¹ := by
          unfold c1Rand; linarith only [hgap_ge, h11M_le, hβ2_le, hainv_pos]
        have hcomb : (1 / 2 : ℝ) * randAlgCost I μ₁ T + (1 / 2 : ℝ) * randAlgCost I μ₂ T ≤
            ((1 / 2 : ℝ) * (Real.exp 1 - 1 / (2 * ((localCount H y : ℝ) + 1)) + 11 / (M : ℝ)) +
              (1 / 2 : ℝ) * (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2)) * y := by
          linarith only [h1m, h2_T.1]
        exact le_trans hcomb (mul_le_mul_of_nonneg_right havg hy_pos.le)
      · -- Heavy: Strategy 2 saves `(1/5) β^2`, beating Strategy 1's `11 / M ≤ (11/250) β^2`.
        push Not at hlight
        have h2h := h2_T.2 hlight
        have hgap_nn : (0 : ℝ) ≤ 1 / (2 * ((localCount H y : ℝ) + 1)) := by positivity
        have h1h : randAlgCost I μ₁ T ≤ (Real.exp 1 + 11 / (M : ℝ)) * y :=
          le_trans h1m (mul_le_mul_of_nonneg_right (by linarith only [hgap_nn]) hy_pos.le)
        have havg : (1 / 2 : ℝ) * (Real.exp 1 + 11 / (M : ℝ)) +
            (1 / 2 : ℝ) * (Real.exp 1 - (1 / 5 : ℝ) * β ^ 2) ≤
            Real.exp 1 - c1Rand * a⁻¹ := by
          unfold c1Rand; linarith only [h11M_le, hβ2_ge, hainv_pos]
        have hcomb : (1 / 2 : ℝ) * randAlgCost I μ₁ T + (1 / 2 : ℝ) * randAlgCost I μ₂ T ≤
            ((1 / 2 : ℝ) * (Real.exp 1 + 11 / (M : ℝ)) +
              (1 / 2 : ℝ) * (Real.exp 1 - (1 / 5 : ℝ) * β ^ 2)) * y := by
          linarith only [h1h, h2h]
        exact le_trans hcomb (mul_le_mul_of_nonneg_right havg hy_pos.le)
    · -- Case 3: tail `L_last < y` -> `localCount H L_last = 0`, so Strategy 1 saves `1 / 2`!
      push Not at hmd
      have h1t : randAlgCost I μ₁ T ≤
          (Real.exp 1 - 1 / (2 * ((localCount H (H.L (Fin.last H.len)) : ℝ) + 1)) + 11 / (M : ℝ)) * y := by
        rw [hy_def]; exact h1_tail T hT hmd.le
      have hloc_last : localCount H (H.L (Fin.last H.len)) = 0 := by
        unfold localCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; push Not; intro hlt
        have hle := H.L_strictMono.monotone (show j.succ ≤ Fin.last H.len from Fin.is_le _)
        linarith only [hlt, hle]
      rw [hloc_last, Nat.cast_zero] at h1t
      have hβ2_tiny : β ^ 2 ≤ 1 / 1000 := by linarith only [hβ2_le, hainv_lt]
      have havg : (1 / 2 : ℝ) * (Real.exp 1 - 1 / (2 * ((0 : ℝ) + 1)) + 11 / (M : ℝ)) +
          (1 / 2 : ℝ) * (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2) ≤
          Real.exp 1 - c1Rand * a⁻¹ := by
        unfold c1Rand; linarith only [h11M_le, hβ2_tiny, hainv_lt]
      have hcomb : (1 / 2 : ℝ) * randAlgCost I μ₁ T + (1 / 2 : ℝ) * randAlgCost I μ₂ T ≤
          ((1 / 2 : ℝ) * (Real.exp 1 - 1 / (2 * ((0 : ℝ) + 1)) + 11 / (M : ℝ)) +
            (1 / 2 : ℝ) * (Real.exp 1 + (1 / 4 : ℝ) * β ^ 2)) * y := by
        linarith only [h1t, h2_T.1]
      exact le_trans hcomb (mul_le_mul_of_nonneg_right havg hy_pos.le)

/-- **Main Theorem 1 (Constructive Finite-Support Upper Bound — All `n ≥ 1`):**
For every `n ≥ 1` and every valid `n+1`-option MSSR instance `I`, there exists a finite-support
randomized schedule `μ` achieving competitive ratio `≤ e - (1/10000) * n^{-2/3}`. -/
theorem mainThm1_upper_pointwise {n : ℕ} (hn : 1 ≤ n)
    {I : MSSRInstance n} (hI : I.Valid) :
    ∃ μ : RandSchedule n,
      IsRandCompetitive I μ (Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by
  by_cases h9 : n ≤ 9
  · exact mainThm1_upper_small_n hn h9 hI
  · exact mainThm1_upper_large_n (by omega) hI

/-- Instance-level consequence: `cRandInst I ≤ e - c₁ n^{-2/3}` for every valid `I`. -/
theorem cRandInst_le_upper {n : ℕ} (hn : 1 ≤ n) {I : MSSRInstance n} (hI : I.Valid) :
    cRandInst I ≤ Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  obtain ⟨μ, hμ⟩ := mainThm1_upper_pointwise hn hI
  exact csInf_le (cRandInst_bddBelow hI) ⟨μ, hμ⟩

/-- **Main Theorem 1 (Worst-Case MSSR Upper Bound):**
`v_{n+1}^{rand} ≤ e - c₁ n^{-2/3}` for all `n ≥ 1`. -/
theorem vRand_le_upper {n : ℕ} (hn : 1 ≤ n) :
    vRand n ≤ Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  unfold vRand
  apply csSup_le
  · exact ⟨cRandInst (canonicalMSSRInst n), canonicalMSSRInst n, canonicalMSSRInst_valid n, rfl⟩
  · rintro c ⟨I, hI, rfl⟩
    exact cRandInst_le_upper hn hI

/-- **Main Theorem 1 (Universal OB-to-MSSR Ordering):**
`OB_n^{rand} ≤ v_{n+1}^{rand}` for all `n ≥ 1`. -/
theorem obRand_le_vRand {n : ℕ} (hn : 1 ≤ n) : obRand n ≤ vRand n := by
  apply obRand_le_vRand_of_bddAbove hn
  · intro I hI
    exact ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), mainThm1_upper_pointwise hn hI⟩
  · refine ⟨Real.exp 1 - c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3), ?_⟩
    rintro c ⟨I, hI, rfl⟩
    exact cRandInst_le_upper hn hI

/-- `obRandUniv` is uniformly bounded above over all valid `n`-element universes (`n ≥ 1`). -/
lemma obRand_bddAbove {n : ℕ} (hn : 1 ≤ n) :
    BddAbove { r : ℝ | ∃ U : OBUniverse n, U.Valid ∧ r = obRandUniv U } := by
  refine ⟨2 * Real.exp 1, ?_⟩
  rintro r ⟨U, hU, rfl⟩
  have hn_pos : 0 < n := by omega
  let M : ℝ := 2 * (∑ j : Fin n, U.d j) / U.d ⟨0, hn_pos⟩
  have hd0 : 0 < U.d ⟨0, hn_pos⟩ := hU.1 ⟨0, hn_pos⟩
  have hsum_ge : U.d ⟨0, hn_pos⟩ ≤ ∑ j : Fin n, U.d j :=
    Finset.single_le_sum (fun j _ => (hU.1 j).le) (Finset.mem_univ _)
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; rw [le_div_iff₀ hd0]; linarith only [hsum_ge]
  have hM_pos : 0 < M := by linarith only [hM_ge2]
  let lam : ℝ := 1 / (2 * M)
  have hlam_pos : 0 < lam := by positivity
  have hlamM : lam * M < 1 := by
    have : lam * M = 1 / 2 := by dsimp only [lam]; field_simp [hM_pos.ne']
    linarith only [this]
  have hlam1 : lam < 1 := by nlinarith only [hM_ge2, hlam_pos, hlamM]
  have hI : (scaleSepInst U lam).Valid := scaleSepInst_valid hU hlam_pos hlam1
  have hne : { R : ℝ | ∃ μ : RandSchedule n, IsRandCompetitive (scaleSepInst U lam) μ R }.Nonempty :=
    ⟨_, mainThm1_upper_pointwise hn hI⟩
  have hle1 := obRandUniv_le_scaleSep_cRandInst hn_pos hU hlam_pos hlamM hne
  have hle2 : cRandInst (scaleSepInst U lam) ≤ Real.exp 1 := by
    have hup := cRandInst_le_upper hn hI
    have hnn : 0 ≤ c1Rand * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      unfold c1Rand; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith only [hup, hnn]
  have hMlam : M * lam = 1 / 2 := by dsimp only [lam]; field_simp [hM_pos.ne']
  have hfac : 1 + M * lam ≤ 2 := by linarith only [hMlam]
  have hcr_nn : 0 ≤ cRandInst (scaleSepInst U lam) := by
    have h1 : 1 ≤ cRandInst (scaleSepInst U lam) :=
      le_csInf hne (fun _ ⟨_, hR⟩ => one_le_of_isRandCompetitive hI hR)
    linarith only [h1]
  calc obRandUniv U ≤ (1 + M * lam) * cRandInst (scaleSepInst U lam) := hle1
    _ ≤ 2 * Real.exp 1 := mul_le_mul hfac hle2 hcr_nn (by norm_num)

end MultislopeSki


end
