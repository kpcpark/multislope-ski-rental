module

public import MultislopeSki.RandUpper
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 7: Exact `O(n²)` DAG Unit-Flow LP & Small-`n` Values (`MultislopeSki/RandOBLP.lean`)

Proves Main Theorem 2 Part B:
1. Exact equivalence `obRandUniv U = obDAGLPVal U` between finite-support randomized online
   bidding strategies and `O(n²)` DAG unit flows (`canonPathFlow` rounding + backward Markov
   chain realization with 8-line sum-swap identity `V 0 t = dagFlowCost U f t`).
2. Exact strong LP duality `obDAGLPVal U = obDAGDualVal U` via compactness of the DAG unit-flow
   polytope and `geometric_hahn_banach_closed_compact` on `Fin n → ℝ`.
3. Exact closed-form small-`n` randomized online bidding values:
   - `obRand 1 = 1`
   - `∀ U : OBUniverse 2, U.Valid → obRandUniv U = a² / (a² - a + 1)` (`a = d₁ / d₀`) and `obRand 2 = 4 / 3`
   - `obRandUniv univGeom3 = 3 / 2` (`{1, 2, 4}`)
   - `obRandUniv univNonGeom3 = 102 / 67 > 3 / 2` (`{1, 12/5, 102/25}`) and `102 / 67 ≤ obRand 3`.
-/

@[expose] public section

namespace MultislopeSki

open Finset

/-! ### 1. Weak Duality & Exact DAG Unit-Flow Equivalence (`obRandUniv U = obDAGLPVal U`) -/

/-- Weak duality: every dual adversary distribution lower-bounds every randomized OB strategy. -/
lemma obDAGDualVal_le_obRandUniv {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    obDAGDualVal U ≤ obRandUniv U := by
  have hne_dual : { v : ℝ | ∃ p : Fin n → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
      ∀ bids : List ℝ, ValidOBBids U bids →
        v ≤ ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) }.Nonempty := by
    let p0 : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0
    refine ⟨1, p0, fun i => by dsimp only [p0]; split_ifs <;> norm_num, ?_, ?_⟩
    · dsimp only [p0]
      have h0 : (Finset.univ.filter (fun i : Fin n => i.val = 0)) = {⟨0, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [← Finset.sum_filter, h0, Finset.sum_singleton]
    · intro bids hbids
      have h0 : (Finset.univ.filter (fun i : Fin n => i.val = 0)) = {⟨0, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      have hsum : ∑ i : Fin n, p0 i * (obBidCost bids (U.d i) / U.d i) =
          obBidCost bids (U.d ⟨0, by omega⟩) / U.d ⟨0, by omega⟩ := by
        have h1 : ∀ i : Fin n, p0 i * (obBidCost bids (U.d i) / U.d i) =
            if i.val = 0 then obBidCost bids (U.d i) / U.d i else 0 := by
          intro i; dsimp only [p0]; split_ifs <;> ring
        simp_rw [h1, ← Finset.sum_filter, h0, Finset.sum_singleton]
      rw [hsum, one_le_div (hU.1 ⟨0, by omega⟩)]
      exact le_obBidCost_of_exists_ge hbids.1 (hbids.2 ⟨0, by omega⟩)
  unfold obDAGDualVal
  apply csSup_le hne_dual
  rintro v ⟨p, hp_nn, hp_sum, hp_lb⟩
  apply le_csInf (obRandUniv_nonempty (by omega) hU)
  rintro R ⟨μ, hμ⟩
  calc v = ∑ j : Fin μ.m, μ.weights j * v := by rw [← Finset.sum_mul, hμ.1.2.1, one_mul]
    _ ≤ ∑ j : Fin μ.m, μ.weights j * ∑ i : Fin n, p i * (obBidCost (μ.bids j) (U.d i) / U.d i) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hp_lb (μ.bids j) (hμ.1.2.2 j)) (hμ.1.1 j)
    _ = ∑ i : Fin n, p i * (randOBCost μ (U.d i) / U.d i) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold randOBCost; rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i : Fin n, p i * R := by
      apply Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hU.1 i)).2 (hμ.2 i)) (hp_nn i)
    _ = R := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Number of thresholds in `U` covered by bid `x` (`0..n`). -/
noncomputable def coverCount {n : ℕ} (U : OBUniverse n) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => U.d i ≤ x)).card

lemma coverCount_le {n : ℕ} (U : OBUniverse n) (x : ℝ) : coverCount U x ≤ n := by
  unfold coverCount
  calc (Finset.univ.filter (fun i : Fin n => U.d i ≤ x)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

lemma lt_coverCount_iff {n : ℕ} {U : OBUniverse n} (hU : U.Valid) (x : ℝ) (i : Fin n) :
    i.val < coverCount U x ↔ U.d i ≤ x := by
  let S := Finset.univ.filter (fun j : Fin n => U.d j ≤ x)
  have hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact le_trans (hU.2.monotone hab) hb
  have hS_eq : S = Finset.univ.filter (fun j : Fin n => j.val < S.card) := by
    by_cases hne : S.Nonempty
    · let m := S.max' hne
      have hm : m ∈ S := Finset.max'_mem S hne
      have hS_le : S = Finset.univ.filter (fun j : Fin n => j.val ≤ m.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hj => Finset.le_max' S j hj, fun hj => hdown j m hj hm⟩
      have hcard : S.card = m.val + 1 := by
        rw [hS_le]
        have hbij : (Finset.univ.filter (fun j : Fin n => j.val ≤ m.val)).card =
            (Finset.range (m.val + 1)).card := by
          apply Finset.card_bij (fun j _ => j.val)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Finset.mem_range]; omega
          · intro a _ b _ h; exact Fin.ext h
          · intro k hk; simp only [Finset.mem_range] at hk
            refine ⟨⟨k, by have := m.isLt; omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hbij, Finset.card_range]
      rw [hcard, hS_le]; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]; ext j; simp
  have hmem : i ∈ S ↔ U.d i ≤ x := by simp [S]
  rw [← hmem, hS_eq]; simp [coverCount, S]

/-- Canonical strictly increasing vertex list `(v₁, ..., v_L)` extracted from a bid list. -/
noncomputable def canonVertsAux {n : ℕ} (U : OBUniverse n) (cur : ℕ) : List ℝ → List ℕ
  | [] => []
  | x :: xs =>
    let nxt := coverCount U x
    if cur < nxt then nxt :: canonVertsAux U nxt xs else canonVertsAux U cur xs

/-- Indicator DAG flow along a vertex chain `cur :: rest`. -/
def chainFlow {n : ℕ} : ℕ → List ℕ → Fin (n + 1) → Fin (n + 1) → ℝ
  | _, [], _, _ => 0
  | cur, v :: rest, i, j =>
    (if i.val = cur ∧ j.val = v then (1 : ℝ) else 0) + chainFlow v rest i j

/-- Strictly increasing chain starting from `cur`. -/
def strictChain : ℕ → List ℕ → Prop
  | _, [] => True
  | cur, v :: rest => cur < v ∧ strictChain v rest

private lemma chainFlow_isDAGUnitFlow {n : ℕ} :
    ∀ (rest : List ℕ) (cur : ℕ),
      cur ≤ n → (∀ v ∈ rest, v ≤ n) →
      strictChain cur rest →
      (cur :: rest).getLast (List.cons_ne_nil _ _) = n →
      (∀ i j, 0 ≤ chainFlow (n := n) cur rest i j) ∧
      (∀ i j, ¬ i < j → chainFlow (n := n) cur rest i j = 0) ∧
      (∀ k : Fin (n + 1),
        (∑ j : Fin (n + 1), chainFlow (n := n) cur rest k j) -
        (∑ i : Fin (n + 1), chainFlow (n := n) cur rest i k) =
          (if k.val = cur then (1 : ℝ) else 0) - (if k.val = n then 1 else 0)) := by
  intro rest
  induction rest with
  | nil =>
    intro cur _ _ _ hlast
    simp only [List.getLast_singleton] at hlast
    subst hlast
    refine ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun k => ?_⟩
    simp [chainFlow]
  | cons v tl ih =>
    intro cur hcur hle hch hlast
    have hv_le : v ≤ n := hle v (List.mem_cons_self ..)
    have hlast' : (v :: tl).getLast (List.cons_ne_nil _ _) = n := by
      simpa using hlast
    obtain ⟨hnn, hup, hbal⟩ := ih v hv_le (fun w hw => hle w (List.mem_cons_of_mem _ hw)) hch.2 hlast'
    refine ⟨fun i j => ?_, fun i j hnot => ?_, fun k => ?_⟩
    · simp only [chainFlow]
      have h1 : (0 : ℝ) ≤ if i.val = cur ∧ j.val = v then 1 else 0 := by split_ifs <;> norm_num
      linarith [hnn i j]
    · simp only [chainFlow]
      have h0 : ¬ (i.val = cur ∧ j.val = v) := by
        rintro ⟨rfl, rfl⟩; exact hnot hch.1
      simp only [h0, ↓reduceIte, zero_add, hup i j hnot]
    · simp only [chainFlow, Finset.sum_add_distrib]
      have hout : ∑ j : Fin (n + 1), (if k.val = cur ∧ j.val = v then (1 : ℝ) else 0) =
          if k.val = cur then 1 else 0 := by
        by_cases hk : k.val = cur
        · simp only [hk, true_and, ↓reduceIte]
          have hv_fin : (⟨v, by omega⟩ : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨v, by omega⟩]
          · simp
          · intro j _ hne; simp [Fin.ext_iff] at hne; simp [hne]
          · intro h; exact False.elim (h hv_fin)
        · simp [hk]
      have hin : ∑ i : Fin (n + 1), (if i.val = cur ∧ k.val = v then (1 : ℝ) else 0) =
          if k.val = v then 1 else 0 := by
        by_cases hk : k.val = v
        · simp only [hk, and_true, ↓reduceIte]
          have hc_fin : (⟨cur, by omega⟩ : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨cur, by omega⟩]
          · simp
          · intro i _ hne; simp [Fin.ext_iff] at hne; simp [hne]
          · intro h; exact False.elim (h hc_fin)
        · simp [hk]
      rw [hout, hin]
      linarith [hbal k]

private lemma chainFlow_dagFlowCost_le {n : ℕ} {U : OBUniverse n} (hU : U.Valid) (t : Fin n) :
    ∀ (bids : List ℝ) (cur : ℕ),
      cur ≤ n → (∀ x ∈ bids, 0 ≤ x) →
      (∃ x ∈ bids, U.d t ≤ x) →
      (cur ≤ t.val →
        dagFlowCost U (chainFlow cur (canonVertsAux U cur bids)) t ≤ obBidCost bids (U.d t)) ∧
      (t.val < cur →
        dagFlowCost U (chainFlow cur (canonVertsAux U cur bids)) t = 0) := by
  intro bids
  induction bids with
  | nil => intro cur _ _ hex; rcases hex with ⟨_, h, _⟩; exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    intro cur hcur hnn hex
    have hx_nn : 0 ≤ x := hnn x (List.mem_cons_self ..)
    have hxs_nn : ∀ y ∈ xs, 0 ≤ y := fun y hy => hnn y (List.mem_cons_of_mem _ hy)
    let nxt := coverCount U x
    have hnxt_le : nxt ≤ n := coverCount_le U x
    have hcost_add : ∀ (f1 f2 : Fin (n + 1) → Fin (n + 1) → ℝ),
        dagFlowCost U (fun i j => f1 i j + f2 i j) t =
          dagFlowCost U f1 t + dagFlowCost U f2 t := by
      intro f1 f2; unfold dagFlowCost
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hedge_cost : ∀ (u v : ℕ) (huv : u < v) (hvn : v ≤ n),
        dagFlowCost U (fun i j => if i.val = u ∧ j.val = v then 1 else 0) t =
          if u ≤ t.val then U.d ⟨v - 1, by omega⟩ else 0 := by
      intro u v huv hvn
      unfold dagFlowCost
      rw [Finset.sum_eq_single ⟨u, by omega⟩]
      · rw [Finset.sum_eq_single ⟨v, by omega⟩]
        · have huv_fin : (⟨u, by omega⟩ : Fin (n + 1)) < ⟨v, by omega⟩ := huv
          by_cases hut : u ≤ t.val
          · simp [hut, huv_fin]
          · simp [hut]
        · intro j _ hne
          by_cases hcond : (⟨u, by omega⟩ : Fin (n + 1)).val ≤ t.val ∧ (⟨u, by omega⟩ : Fin (n + 1)) < j
          · simp only [hcond]
            have hjne : j.val ≠ v := fun h => hne (Fin.ext h)
            simp [hjne]
          · simp [hcond]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro i _ hne
        apply Finset.sum_eq_zero fun j _ => ?_
        by_cases hcond : i.val ≤ t.val ∧ i < j
        · simp only [hcond]
          have hine : i.val ≠ u := fun h => hne (Fin.ext h)
          simp [hine]
        · simp [hcond]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hchain_zero : ∀ (c : ℕ) (l : List ℕ), t.val < c → strictChain c l →
        dagFlowCost U (chainFlow c l) t = 0 := by
      intro c l
      induction l generalizing c with
      | nil => intro _ _; unfold dagFlowCost chainFlow; simp
      | cons v rest ihl =>
        intro htc hch
        have hstep : dagFlowCost U (chainFlow c (v :: rest)) t =
            dagFlowCost U (fun i j => if i.val = c ∧ j.val = v then 1 else 0) t +
            dagFlowCost U (chainFlow v rest) t := hcost_add _ _
        rw [hstep, ihl v (lt_trans htc hch.1) hch.2, add_zero]
        unfold dagFlowCost
        apply Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hcond : i.val ≤ t.val ∧ i < j
        · simp only [hcond]
          have hine : i.val ≠ c := by omega
          simp [hine]
        · simp [hcond]
    have hcanon_chain : ∀ (l : List ℝ) (c : ℕ), strictChain c (canonVertsAux U c l) := by
      intro l
      induction l with
      | nil => intro c; trivial
      | cons y ys ihl =>
        intro c; simp only [canonVertsAux]
        split_ifs with hlt
        · exact ⟨hlt, ihl _⟩
        · exact ihl c
    refine ⟨fun hct => ?_, fun htc => hchain_zero cur _ htc (hcanon_chain (x :: xs) cur)⟩
    simp only [obBidCost, canonVertsAux]
    by_cases htx : U.d t ≤ x
    · have ht_lt_nxt : t.val < nxt := (lt_coverCount_iff hU x t).2 htx
      have hcur_lt_nxt : cur < nxt := lt_of_le_of_lt hct ht_lt_nxt
      change dagFlowCost U (chainFlow cur (if cur < nxt then nxt :: canonVertsAux U nxt xs else canonVertsAux U cur xs)) t ≤
        if U.d t ≤ x then x else x + obBidCost xs (U.d t)
      simp only [htx, hcur_lt_nxt, ↓reduceIte]
      have hsplit : dagFlowCost U (chainFlow cur (nxt :: canonVertsAux U nxt xs)) t =
          dagFlowCost U (fun i j => if i.val = cur ∧ j.val = nxt then 1 else 0) t +
          dagFlowCost U (chainFlow nxt (canonVertsAux U nxt xs)) t := hcost_add _ _
      rw [hsplit, hedge_cost cur nxt hcur_lt_nxt hnxt_le,
          hchain_zero nxt _ ht_lt_nxt (hcanon_chain xs nxt), add_zero]
      simp only [hct, ↓reduceIte]
      exact (lt_coverCount_iff hU x ⟨nxt - 1, by omega⟩).1 (by simp; omega)
    · have hex_xs : ∃ y ∈ xs, U.d t ≤ y := by
        rcases hex with ⟨y, hy, hty⟩
        rcases List.mem_cons.1 hy with rfl | hm
        · exact False.elim (htx hty)
        · exact ⟨y, hm, hty⟩
      have hnxt_le_t : nxt ≤ t.val := Nat.le_of_not_lt fun h => htx ((lt_coverCount_iff hU x t).1 h)
      change dagFlowCost U (chainFlow cur (if cur < nxt then nxt :: canonVertsAux U nxt xs else canonVertsAux U cur xs)) t ≤
        if U.d t ≤ x then x else x + obBidCost xs (U.d t)
      simp only [htx, ↓reduceIte]
      split_ifs with hcur_lt
      · have hsplit : dagFlowCost U (chainFlow cur (nxt :: canonVertsAux U nxt xs)) t =
            dagFlowCost U (fun i j => if i.val = cur ∧ j.val = nxt then 1 else 0) t +
            dagFlowCost U (chainFlow nxt (canonVertsAux U nxt xs)) t := hcost_add _ _
        rw [hsplit, hedge_cost cur nxt hcur_lt hnxt_le]
        simp only [hct, ↓reduceIte]
        have hdnxt : U.d ⟨nxt - 1, by omega⟩ ≤ x :=
          (lt_coverCount_iff hU x ⟨nxt - 1, by omega⟩).1 (by simp; omega)
        have hih := (ih nxt hnxt_le hxs_nn hex_xs).1 hnxt_le_t
        linarith
      · have hih := (ih cur hcur hxs_nn hex_xs).1 hct
        linarith

private lemma canonVertsAux_props {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    ∀ (bids : List ℝ) (cur : ℕ),
      cur ≤ n → (∀ i : Fin n, ∃ x ∈ bids, U.d i ≤ x) →
      (∀ v ∈ canonVertsAux U cur bids, v ≤ n) ∧
      strictChain cur (canonVertsAux U cur bids) ∧
      (cur :: canonVertsAux U cur bids).getLast (List.cons_ne_nil _ _) = n := by
  intro bids
  induction bids with
  | nil =>
    intro cur _ hex
    rcases hex ⟨0, by omega⟩ with ⟨_, h, _⟩
    exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    intro cur hcur hex
    have hchain_all : ∀ (l : List ℝ) (c : ℕ),
        (∀ v ∈ canonVertsAux U c l, v ≤ n) ∧ strictChain c (canonVertsAux U c l) := by
      intro l
      induction l with
      | nil => intro c; exact ⟨by simp [canonVertsAux], trivial⟩
      | cons y ys ihl =>
        intro c; simp only [canonVertsAux]
        split_ifs with hlt
        · obtain ⟨h1, h2⟩ := ihl (coverCount U y)
          refine ⟨fun v hv => ?_, ⟨hlt, h2⟩⟩
          rcases List.mem_cons.1 hv with rfl | hm
          · exact coverCount_le U y
          · exact h1 v hm
        · exact ihl c
    have hlast_eq : ∀ (l : List ℝ) (c : ℕ), c ≤ n →
        (c = n ∨ ∃ y ∈ l, U.d ⟨n - 1, by omega⟩ ≤ y) →
        (c :: canonVertsAux U c l).getLast (List.cons_ne_nil _ _) = n := by
      intro l
      induction l with
      | nil =>
        intro c _ hcn
        rcases hcn with rfl | ⟨_, h, _⟩
        · simp [canonVertsAux]
        · exact False.elim (List.not_mem_nil h)
      | cons y ys ihl =>
        intro c hc hcn
        simp only [canonVertsAux]
        split_ifs with hlt
        · have hdisj : coverCount U y = n ∨ ∃ z ∈ ys, U.d ⟨n - 1, by omega⟩ ≤ z := by
            rcases hcn with hceq | ⟨z, hz, hdz⟩
            · have := coverCount_le U y; omega
            · rcases List.mem_cons.1 hz with hzy | hm
              · left
                rw [hzy] at hdz
                have h1 : n - 1 < coverCount U y := (lt_coverCount_iff hU y ⟨n - 1, by omega⟩).2 hdz
                have h2 := coverCount_le U y; omega
              · right; exact ⟨z, hm, hdz⟩
          simpa using ihl (coverCount U y) (coverCount_le U y) hdisj
        · have hdisj : c = n ∨ ∃ z ∈ ys, U.d ⟨n - 1, by omega⟩ ≤ z := by
            rcases hcn with hceq | ⟨z, hz, hdz⟩
            · left; exact hceq
            · rcases List.mem_cons.1 hz with hzy | hm
              · left
                rw [hzy] at hdz
                have h1 : n - 1 < coverCount U y := (lt_coverCount_iff hU y ⟨n - 1, by omega⟩).2 hdz
                have h2 := coverCount_le U y; omega
              · right; exact ⟨z, hm, hdz⟩
          exact ihl c hc hdisj
    exact ⟨(hchain_all (x :: xs) cur).1, (hchain_all (x :: xs) cur).2,
      hlast_eq (x :: xs) cur hcur (Or.inr (hex ⟨n - 1, by omega⟩))⟩

/-- Any valid deterministic bid sequence induces a DAG unit flow dominating its cost at every `t`. -/
lemma canonPathFlow_valid_and_le {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {bids : List ℝ} (hbids : ValidOBBids U bids) :
    let f := chainFlow (n := n) 0 (canonVertsAux U 0 bids)
    IsDAGUnitFlow n f ∧ ∀ t : Fin n, dagFlowCost U f t ≤ obBidCost bids (U.d t) := by
  intro f
  obtain ⟨hle, hch, hlast⟩ := canonVertsAux_props hn hU bids 0 (Nat.zero_le n) hbids.2
  obtain ⟨hnn, hup, hbal⟩ := chainFlow_isDAGUnitFlow (canonVertsAux U 0 bids) 0 (Nat.zero_le n) hle hch hlast
  refine ⟨⟨hnn, hup, ?_, ?_⟩, fun t => (chainFlow_dagFlowCost_le hU t bids 0 (Nat.zero_le n) hbids.1 (hbids.2 t)).1 (Nat.zero_le _)⟩
  · have h0 := hbal 0
    have hin0 : ∑ i : Fin (n + 1), f i 0 = 0 :=
      Finset.sum_eq_zero fun i _ => hup i 0 (not_lt_of_ge (Fin.zero_le i))
    have h0ne : (0 : ℕ) ≠ n := by omega
    simp only [Fin.val_zero, ↓reduceIte, h0ne, sub_zero] at h0
    linarith
  · intro k hk0 hkn
    have hk := hbal k
    have h1 : k.val ≠ 0 := by omega
    have h2 : k.val ≠ n := by omega
    simp only [h1, h2, ↓reduceIte, sub_self] at hk
    linarith

/-- Forward LP bound: `obDAGLPVal U ≤ obRandUniv U`. -/
lemma obDAGLPVal_le_obRandUniv {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    obDAGLPVal U ≤ obRandUniv U := by
  have hBdd : BddBelow { R : ℝ | ∃ f : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsDAGUnitFlow n f ∧ ∀ t : Fin n, dagFlowCost U f t ≤ R * U.d t } := by
    refine ⟨0, fun R ⟨f, hf, hR⟩ => ?_⟩
    have hcost_nn : 0 ≤ dagFlowCost U f ⟨0, by omega⟩ := by
      unfold dagFlowCost
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact mul_nonneg (hf.1 i j) (hU.1 _).le
        · exact le_rfl
    have h1 := hR ⟨0, by omega⟩
    have hd0 := hU.1 ⟨0, by omega⟩
    nlinarith
  apply le_csInf (obRandUniv_nonempty (by omega) hU)
  rintro R ⟨μ, hμ⟩
  let fi : Fin μ.m → Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun k => chainFlow 0 (canonVertsAux U 0 (μ.bids k))
  let f : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => ∑ k : Fin μ.m, μ.weights k * fi k i j
  have hfi : ∀ k : Fin μ.m, IsDAGUnitFlow n (fi k) ∧
      ∀ t : Fin n, dagFlowCost U (fi k) t ≤ obBidCost (μ.bids k) (U.d t) :=
    fun k => canonPathFlow_valid_and_le hn hU (hμ.1.2.2 k)
  have hf_valid : IsDAGUnitFlow n f := by
    refine ⟨fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hμ.1.1 k) ((hfi k).1.1 i j),
      fun i j hnot => Finset.sum_eq_zero fun k _ => by rw [(hfi k).1.2.1 i j hnot, mul_zero], ?_, ?_⟩
    · dsimp only [f]; rw [Finset.sum_comm]
      have h1 : ∀ k : Fin μ.m, ∑ j : Fin (n + 1), μ.weights k * fi k 0 j = μ.weights k := by
        intro k; rw [← Finset.mul_sum, (hfi k).1.2.2.1, mul_one]
      simp_rw [h1]; exact hμ.1.2.1
    · intro k hk0 hkn; dsimp only [f]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, (hfi m).1.2.2.2 k hk0 hkn]
  have hf_cost : ∀ t : Fin n, dagFlowCost U f t ≤ R * U.d t := by
    intro t
    have hlin : dagFlowCost U f t = ∑ k : Fin μ.m, μ.weights k * dagFlowCost U (fi k) t := by
      unfold dagFlowCost; dsimp only [f]
      simp_rw [Finset.mul_sum]
      calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (if h : i.val ≤ t.val ∧ i < j then
                (∑ k : Fin μ.m, μ.weights k * fi k i j) *
                  U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩
              else 0)
          = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin μ.m,
              μ.weights k * (if h : i.val ≤ t.val ∧ i < j then
                fi k i j * U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩
              else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
            · simp
        _ = ∑ i : Fin (n + 1), ∑ k : Fin μ.m, ∑ j : Fin (n + 1),
              μ.weights k * (if h : i.val ≤ t.val ∧ i < j then
                fi k i j * U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩
              else 0) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin μ.m, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              μ.weights k * (if h : i.val ≤ t.val ∧ i < j then
                fi k i j * U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩
              else 0) := Finset.sum_comm
    rw [hlin]
    calc ∑ k : Fin μ.m, μ.weights k * dagFlowCost U (fi k) t
        ≤ ∑ k : Fin μ.m, μ.weights k * obBidCost (μ.bids k) (U.d t) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((hfi k).2 t) (hμ.1.1 k)
      _ = randOBCost μ (U.d t) := rfl
      _ ≤ R * U.d t := hμ.2 t
  exact csInf_le hBdd ⟨f, hf_valid, hf_cost⟩

/-! ### 2. Backward Markov Realization (`obRandUniv U ≤ obDAGLPVal U`) & Strong LP Duality -/

/-- Out-flow at vertex `k : Fin (n + 1)`. -/
noncomputable def dagOutFlow {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ j : Fin (n + 1), f k j

/-- Markov transition probability `P k j` along DAG flow `f` (`0` for `¬ k < j`). -/
noncomputable def dagTransProb {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) (k j : Fin (n + 1)) : ℝ :=
  if k < j then
    if dagOutFlow f k = 0 then (if j = Fin.last n then 1 else 0)
    else f k j / dagOutFlow f k
  else 0

private lemma dagTransProb_props {n : ℕ} {f : Fin (n + 1) → Fin (n + 1) → ℝ} (hf : IsDAGUnitFlow n f)
    (k : Fin (n + 1)) (hkn : k.val < n) :
    (∀ j, 0 ≤ dagTransProb f k j) ∧
    (∑ j : Fin (n + 1), dagTransProb f k j = 1) ∧
    (∀ j, dagOutFlow f k * dagTransProb f k j = f k j) := by
  have hout_nn : 0 ≤ dagOutFlow f k := Finset.sum_nonneg fun j _ => hf.1 k j
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · unfold dagTransProb
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (hf.1 k j) hout_nn
    · exact le_rfl
  · by_cases h0 : dagOutFlow f k = 0
    · have hlt_last : k < Fin.last n := Fin.lt_def.2 (by simp [Fin.val_last]; omega)
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [dagTransProb, hlt_last, h0]
      · intro j _ hne; simp [dagTransProb, h0, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hsum : ∑ j : Fin (n + 1), dagTransProb f k j =
          (∑ j : Fin (n + 1), f k j) / dagOutFlow f k := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold dagTransProb
        by_cases hkj : k < j
        · simp [hkj, h0, div_eq_mul_inv]
        · simp [hkj, hf.2.1 k j hkj]
      rw [hsum]; exact div_self h0
  · by_cases hkj : k < j
    · unfold dagTransProb; simp only [hkj, ↓reduceIte]
      by_cases h0 : dagOutFlow f k = 0
      · rw [h0, zero_mul]
        have hf0 : f k j = 0 := by
          have hle : f k j ≤ dagOutFlow f k :=
            Finset.single_le_sum (fun m _ => hf.1 k m) (Finset.mem_univ j)
          linarith [hf.1 k j]
        exact hf0.symm
      · simp only [h0, ↓reduceIte]; exact mul_div_cancel₀ _ h0
    · unfold dagTransProb; simp only [hkj, ↓reduceIte, mul_zero]; exact (hf.2.1 k j hkj).symm

/-- Combine a `Fin (n + 1)`-indexed family of randomized OB strategies weighted by `p : Fin (n + 1) → ℝ`
and prepending bid `b j` to every bid list of `μ j`. -/
noncomputable def mixPrependOB {n : ℕ} (p : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℝ)
    (μ : Fin (n + 1) → RandOBStrat) : RandOBStrat :=
  let eqv := (Fintype.equivFin (Σ j : Fin (n + 1), Fin (μ j).m)).symm
  { m := Fintype.card (Σ j : Fin (n + 1), Fin (μ j).m)
    weights := fun idx => let s := eqv idx; p s.1 * (μ s.1).weights s.2
    bids := fun idx => let s := eqv idx; b s.1 :: (μ s.1).bids s.2 }

private lemma mixPrependOB_sum_weights {n : ℕ} (p b : Fin (n + 1) → ℝ) (μ : Fin (n + 1) → RandOBStrat) :
    ∑ idx : Fin (mixPrependOB p b μ).m, (mixPrependOB p b μ).weights idx =
      ∑ j : Fin (n + 1), p j * ∑ r : Fin (μ j).m, (μ j).weights r := by
  let e := (Fintype.equivFin (Σ j : Fin (n + 1), Fin (μ j).m)).symm
  change ∑ idx : Fin (Fintype.card (Σ j : Fin (n + 1), Fin (μ j).m)),
      p (e idx).1 * (μ (e idx).1).weights (e idx).2 = _
  rw [Equiv.sum_comp e (fun s => p s.1 * (μ s.1).weights s.2), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only; rw [Finset.mul_sum]

private lemma mixPrependOB_cost {n : ℕ} (p b : Fin (n + 1) → ℝ) (μ : Fin (n + 1) → RandOBStrat)
    (u : ℝ) :
    randOBCost (mixPrependOB p b μ) u =
      ∑ j : Fin (n + 1), p j *
        (if u ≤ b j then b j * ∑ r : Fin (μ j).m, (μ j).weights r
         else b j * (∑ r : Fin (μ j).m, (μ j).weights r) + randOBCost (μ j) u) := by
  let e := (Fintype.equivFin (Σ j : Fin (n + 1), Fin (μ j).m)).symm
  change ∑ idx : Fin (Fintype.card (Σ j : Fin (n + 1), Fin (μ j).m)),
      (p (e idx).1 * (μ (e idx).1).weights (e idx).2) *
        obBidCost (b (e idx).1 :: (μ (e idx).1).bids (e idx).2) u = _
  rw [Equiv.sum_comp e (fun s => (p s.1 * (μ s.1).weights s.2) *
      obBidCost (b s.1 :: (μ s.1).bids s.2) u), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold randOBCost
  simp only [obBidCost]
  split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring

/-- Backward value function `V k t` of the Markov chain induced by DAG flow `f`. -/
noncomputable def dagMarkovVal {n : ℕ} (U : OBUniverse n) (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (t : Fin n) : ℕ → ℝ
  | k =>
    if hk : k ≤ t.val then
      ∑ j : Fin (n + 1),
        if hlt : k < j.val then
          dagTransProb f ⟨k, by omega⟩ j *
            (U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (by omega) j.isLt⟩ +
             dagMarkovVal U f t j.val)
        else 0
    else 0
termination_by k => n - k

private lemma dagMarkovVal_realized {n : ℕ} {U : OBUniverse n} (hU : U.Valid)
    {f : Fin (n + 1) → Fin (n + 1) → ℝ} (hf : IsDAGUnitFlow n f) :
    ∀ (rem : ℕ) (k : Fin (n + 1)), n - k.val ≤ rem →
      ∃ μ : RandOBStrat,
        (∀ r, 0 ≤ μ.weights r) ∧ (∑ r : Fin μ.m, μ.weights r = 1) ∧
        (∀ r, ∀ x ∈ μ.bids r, 0 ≤ x) ∧
        (∀ r, ∀ t : Fin n, k.val ≤ t.val → ∃ x ∈ μ.bids r, U.d t ≤ x) ∧
        (∀ t : Fin n, k.val ≤ t.val → randOBCost μ (U.d t) = dagMarkovVal U f t k.val) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hkn : k.val = n := by have := Fin.is_le k; omega
    refine ⟨⟨1, fun _ => 1, fun _ => []⟩, fun _ => zero_le_one, by simp, by simp,
      fun _ t ht => by have := t.isLt; omega, fun t ht => by have := t.isLt; omega⟩
  | succ rem ih =>
    intro k hk
    by_cases hkn : k.val = n
    · refine ⟨⟨1, fun _ => 1, fun _ => []⟩, fun _ => zero_le_one, by simp, by simp,
        fun _ t ht => by have := t.isLt; omega, fun t ht => by have := t.isLt; omega⟩
    · have hklt : k.val < n := by have := Fin.is_le k; omega
      have hex : ∀ j : Fin (n + 1), ∃ μ : RandOBStrat,
          (∀ r, 0 ≤ μ.weights r) ∧ (∑ r : Fin μ.m, μ.weights r = 1) ∧
          (∀ r, ∀ x ∈ μ.bids r, 0 ≤ x) ∧
          (k < j → (∀ r, ∀ t : Fin n, j.val ≤ t.val → ∃ x ∈ μ.bids r, U.d t ≤ x) ∧
            (∀ t : Fin n, j.val ≤ t.val → randOBCost μ (U.d t) = dagMarkovVal U f t j.val)) := by
        intro j
        by_cases hkj : k < j
        · obtain ⟨μ, h1, h2, h3, h4, h5⟩ := ih j (by have : k.val < j.val := hkj; omega)
          exact ⟨μ, h1, h2, h3, fun _ => ⟨h4, h5⟩⟩
        · exact ⟨⟨1, fun _ => 1, fun _ => []⟩, fun _ => zero_le_one, by simp, by simp, fun h => absurd h hkj⟩
      choose μj hμ_nn hμ_sum hμ_bnn hμ_prop using hex
      let b : Fin (n + 1) → ℝ := fun j =>
        if h : k < j then
          U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (lt_of_le_of_lt (Nat.zero_le _) h) j.isLt⟩
        else U.d ⟨n - 1, by omega⟩
      let μ := mixPrependOB (dagTransProb f k) b μj
      obtain ⟨hP_nn, hP_sum, _⟩ := dagTransProb_props hf k hklt
      refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
      · intro idx; dsimp only [μ, mixPrependOB]; exact mul_nonneg (hP_nn _) (hμ_nn _ _)
      · rw [mixPrependOB_sum_weights]; simp_rw [hμ_sum, mul_one]; exact hP_sum
      · intro idx x hx; dsimp only [μ, mixPrependOB] at hx
        rcases List.mem_cons.1 hx with rfl | hm
        · dsimp only [b]; split_ifs <;> exact (hU.1 _).le
        · exact hμ_bnn _ _ x hm
      · intro idx t ht
        dsimp only [μ, mixPrependOB]
        set s := (Fintype.equivFin (Σ j : Fin (n + 1), Fin (μj j).m)).symm idx
        by_cases hks : k < s.1
        · by_cases hts : s.1.val ≤ t.val
          · obtain ⟨x, hx, hdx⟩ := (hμ_prop s.1 hks).1 s.2 t hts
            exact ⟨x, List.mem_cons_of_mem _ hx, hdx⟩
          · refine ⟨b s.1, List.mem_cons_self .., ?_⟩
            simp only [b, hks, ↓reduceDIte]
            exact hU.2.monotone (show t ≤ ⟨s.1.val - 1, _⟩ by change t.val ≤ s.1.val - 1; omega)
        · refine ⟨b s.1, List.mem_cons_self .., ?_⟩
          simp only [b, hks, ↓reduceDIte]
          exact hU.2.monotone (Nat.le_sub_one_of_lt t.isLt)
      · intro t ht
        rw [mixPrependOB_cost, dagMarkovVal]
        simp only [ht, ↓reduceDIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hkj : k < j
        · have hkj_val : k.val < j.val := hkj
          have hfin : (⟨k.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
          simp only [hkj_val, ↓reduceDIte, hfin, hμ_sum j, mul_one, b, hkj]
          by_cases hjt : j.val ≤ t.val
          · have hnot : ¬ U.d t ≤ U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (lt_of_le_of_lt (Nat.zero_le _) hkj) j.isLt⟩ := by
              apply not_le_of_gt
              exact hU.2 (show (⟨j.val - 1, _⟩ : Fin n) < t by change j.val - 1 < t.val; omega)
            simp only [hnot, ↓reduceIte, (hμ_prop j hkj).2 t hjt]
          · have hle : U.d t ≤ U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (lt_of_le_of_lt (Nat.zero_le _) hkj) j.isLt⟩ :=
              hU.2.monotone (show t ≤ ⟨j.val - 1, _⟩ by change t.val ≤ j.val - 1; omega)
            have hval0 : dagMarkovVal U f t j.val = 0 := by rw [dagMarkovVal]; simp [hjt]
            simp only [hle, ↓reduceIte, hval0, add_zero]
        · have hkj_val : ¬ k.val < j.val := hkj
          have hP0 : dagTransProb f k j = 0 := by unfold dagTransProb; simp [hkj]
          simp [hkj_val, hP0]

/-- 8-line sum-swap identity: `dagMarkovVal U f t 0 = dagFlowCost U f t`. -/
private lemma dagMarkovVal_zero_eq_dagFlowCost {n : ℕ} {U : OBUniverse n}
    {f : Fin (n + 1) → Fin (n + 1) → ℝ} (hf : IsDAGUnitFlow n f) (t : Fin n) :
    dagMarkovVal U f t 0 = dagFlowCost U f t := by
  have hterm : ∀ k : Fin (n + 1),
      dagOutFlow f k * dagMarkovVal U f t k.val =
        ∑ j : Fin (n + 1),
          if h : k.val ≤ t.val ∧ k < j then
            f k j * (U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩ +
              dagMarkovVal U f t j.val)
          else 0 := by
    intro k
    by_cases hkt : k.val ≤ t.val
    · have hkn : k.val < n := lt_of_le_of_lt hkt t.isLt
      have hV : dagMarkovVal U f t k.val =
          ∑ j : Fin (n + 1), if hlt : k.val < j.val then
            dagTransProb f k j *
              (U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (by omega) j.isLt⟩ +
               dagMarkovVal U f t j.val)
          else 0 := by
        rw [dagMarkovVal]; simp only [hkt, ↓reduceDIte]
      rw [hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hkj : k < j
      · have hkj_v : k.val < j.val := hkj
        simp only [hkj_v, hkt, hkj, and_self, ↓reduceDIte]
        rw [← mul_assoc, (dagTransProb_props hf k hkn).2.2 j]
      · have hkj_v : ¬ k.val < j.val := hkj
        simp [hkj_v, hkj]
    · have hV : dagMarkovVal U f t k.val = 0 := by rw [dagMarkovVal]; simp [hkt]
      rw [hV, mul_zero]
      symm; apply Finset.sum_eq_zero fun j _ => by simp [hkt]
  have hsum_all : ∑ k : Fin (n + 1), dagOutFlow f k * dagMarkovVal U f t k.val =
      dagFlowCost U f t +
        ∑ j : Fin (n + 1), (∑ k : Fin (n + 1), f k j) * dagMarkovVal U f t j.val := by
    simp_rw [hterm]
    have hsplit : ∀ k : Fin (n + 1),
        (∑ j : Fin (n + 1),
          if h : k.val ≤ t.val ∧ k < j then
            f k j * (U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩ +
              dagMarkovVal U f t j.val)
          else 0) =
        (∑ j : Fin (n + 1),
          if h : k.val ≤ t.val ∧ k < j then
            f k j * U.d ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (lt_of_le_of_lt (Nat.zero_le _) h.2) j.isLt⟩
          else 0) +
        (∑ j : Fin (n + 1), f k j * dagMarkovVal U f t j.val) := by
      intro k; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hkj : k < j
      · by_cases hkt : k.val ≤ t.val
        · simp only [hkt, hkj, and_self, ↓reduceDIte]; ring
        · have hjt : ¬ j.val ≤ t.val := by have : k.val < j.val := hkj; omega
          have hVj : dagMarkovVal U f t j.val = 0 := by rw [dagMarkovVal]; simp [hjt]
          simp [hkt, hVj]
      · simp [hkj, hf.2.1 k j hkj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have htail : ∑ j : Fin (n + 1), (∑ k : Fin (n + 1), f k j) * dagMarkovVal U f t j.val =
      (∑ j : Fin (n + 1), dagOutFlow f j * dagMarkovVal U f t j.val) -
        dagOutFlow f 0 * dagMarkovVal U f t 0 := by
    have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ 0
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ (fun j => dagOutFlow f j * dagMarkovVal U f t j.val) h0_mem]
    have hin0 : ∑ k : Fin (n + 1), f k 0 = 0 :=
      Finset.sum_eq_zero fun k _ => hf.2.1 k 0 (not_lt_of_ge (Fin.zero_le k))
    rw [hin0, zero_mul, zero_add]
    simp only [Fin.val_zero]
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
    by_cases hjt : j.val ≤ t.val
    · have hjn : j.val < n := lt_of_le_of_lt hjt t.isLt
      rw [hf.2.2.2 j hj0 hjn]; rfl
    · have hVj : dagMarkovVal U f t j.val = 0 := by rw [dagMarkovVal]; simp [hjt]
      simp [hVj]
  have hout0 : dagOutFlow f 0 = 1 := hf.2.2.1
  rw [hout0, one_mul] at htail
  linarith

/-- Reverse LP bound: `obRandUniv U ≤ obDAGLPVal U`. -/
lemma obRandUniv_le_obDAGLPVal {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    obRandUniv U ≤ obDAGLPVal U := by
  have hne : { R : ℝ | ∃ f : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsDAGUnitFlow n f ∧ ∀ t : Fin n, dagFlowCost U f t ≤ R * U.d t }.Nonempty := by
    let f0 := chainFlow (n := n) 0 [n]
    have h0_valid : IsDAGUnitFlow n f0 := by
      have hbal := chainFlow_isDAGUnitFlow (n := n) [n] 0 (Nat.zero_le n) (by simp) ⟨by omega, trivial⟩ (by simp)
      refine ⟨hbal.1, hbal.2.1, ?_, ?_⟩
      · have h0 := hbal.2.2 0
        have hin0 : ∑ i : Fin (n + 1), f0 i 0 = 0 :=
          Finset.sum_eq_zero fun i _ => hbal.2.1 i 0 (not_lt_of_ge (Fin.zero_le i))
        have h0ne : (0 : ℕ) ≠ n := by omega
        simp only [Fin.val_zero, ↓reduceIte, h0ne, sub_zero] at h0; linarith
      · intro k hk0 hkn
        have hk := hbal.2.2 k; simp only [show k.val ≠ 0 by omega, show k.val ≠ n by omega, ↓reduceIte, sub_self] at hk
        linarith
    let C := (∑ t : Fin n, dagFlowCost U f0 t) / U.d ⟨0, by omega⟩ + 1
    refine ⟨C, f0, h0_valid, fun t => ?_⟩
    have hnn : ∀ s : Fin n, 0 ≤ dagFlowCost U f0 s := fun s => by
      unfold dagFlowCost; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs; exact mul_nonneg (h0_valid.1 i j) (hU.1 _).le; exact le_rfl
    have hle_sum : dagFlowCost U f0 t ≤ ∑ s : Fin n, dagFlowCost U f0 s :=
      Finset.single_le_sum (fun s _ => hnn s) (Finset.mem_univ t)
    have hd0_le : U.d ⟨0, by omega⟩ ≤ U.d t := hU.2.monotone (Nat.zero_le t.val)
    have hd0_pos : 0 < U.d ⟨0, by omega⟩ := hU.1 ⟨0, by omega⟩
    have hsum_nn : 0 ≤ ∑ s : Fin n, dagFlowCost U f0 s := Finset.sum_nonneg fun s _ => hnn s
    dsimp only [C]
    have h1 : (∑ s : Fin n, dagFlowCost U f0 s) / U.d ⟨0, by omega⟩ * U.d ⟨0, by omega⟩ =
        ∑ s : Fin n, dagFlowCost U f0 s := div_mul_cancel₀ _ hd0_pos.ne'
    have h2 : (∑ s : Fin n, dagFlowCost U f0 s) / U.d ⟨0, by omega⟩ * U.d ⟨0, by omega⟩ ≤
        (∑ s : Fin n, dagFlowCost U f0 s) / U.d ⟨0, by omega⟩ * U.d t :=
      mul_le_mul_of_nonneg_left hd0_le (div_nonneg hsum_nn hd0_pos.le)
    nlinarith [hU.1 t]
  apply le_csInf hne
  rintro R ⟨f, hf, hR⟩
  obtain ⟨μ, hnn, hsum, hbnn, hcov, hcost⟩ := dagMarkovVal_realized hU hf n 0 (by simp)
  have hμ_comp : IsRandOBCompetitive U μ R := by
    refine ⟨⟨hnn, hsum, fun r => ⟨hbnn r, fun t => hcov r t (Nat.zero_le _)⟩⟩, fun t => ?_⟩
    rw [hcost t (Nat.zero_le _)]
    simp only [Fin.val_zero]
    rw [dagMarkovVal_zero_eq_dagFlowCost hf t]
    exact hR t
  exact csInf_le (obRandUniv_bddBelow (by omega) hU) ⟨μ, hμ_comp⟩

/-- Every DAG unit flow satisfies `f i j ≤ 1` (cut conservation). -/
private lemma dagUnitFlow_le_one {n : ℕ} {f : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hf : IsDAGUnitFlow n f) (i j : Fin (n + 1)) : f i j ≤ 1 := by
  have hcut : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (if a.val < m ∧ m ≤ b.val then f a b else 0) = 1 := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · have h0 : ∀ b : Fin (n + 1), (if (0 : Fin (n + 1)).val < 1 ∧ 1 ≤ b.val then f 0 b else 0) = f 0 b := by
            intro b
            by_cases hb : 1 ≤ b.val
            · simp [hb]
            · have hb0 : b = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              subst hb0; simp [hf.2.1 0 0 (lt_irrefl 0)]
          simp_rw [h0]; exact hf.2.2.1
        · intro a _ ha0
          apply Finset.sum_eq_zero fun b _ => ?_
          have hnot : ¬ a.val < 1 := by have : a.val ≠ 0 := fun h => ha0 (Fin.ext h); omega
          simp [hnot]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have hm1 : 1 ≤ m := by omega
        have hih := ih hm1 (by omega)
        let mFin : Fin (n + 1) := ⟨m, by omega⟩
        have hdiff :
            (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (if a.val < m + 1 ∧ m + 1 ≤ b.val then f a b else 0)) -
            (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (if a.val < m ∧ m ≤ b.val then f a b else 0)) =
            (∑ b : Fin (n + 1), f mFin b) - (∑ a : Fin (n + 1), f a mFin) := by
          have hlhs :
              (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (if a.val < m + 1 ∧ m + 1 ≤ b.val then f a b else 0)) -
              (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (if a.val < m ∧ m ≤ b.val then f a b else 0)) =
              ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
                ((if a.val < m + 1 ∧ m + 1 ≤ b.val then f a b else 0) -
                 (if a.val < m ∧ m ≤ b.val then f a b else 0)) := by
            simp_rw [← Finset.sum_sub_distrib]
          rw [hlhs]
          have hterm : ∀ a b : Fin (n + 1),
              (if a.val < m + 1 ∧ m + 1 ≤ b.val then f a b else 0) -
              (if a.val < m ∧ m ≤ b.val then f a b else 0) =
              (if a = mFin then f mFin b else 0) - (if b = mFin then f a mFin else 0) := by
            intro a b
            by_cases ha : a = mFin
            · subst ha
              by_cases hb : b = mFin
              · subst hb; simp [hf.2.1 mFin mFin (lt_irrefl _)]
              · by_cases hbm : m + 1 ≤ b.val
                · simp [mFin, hbm, hb]
                · have hnotlt : ¬ mFin < b := by
                    have : b.val ≠ m := fun h => hb (Fin.ext h)
                    show ¬ m < b.val; omega
                  simp [mFin, hbm, hb, hf.2.1 mFin b hnotlt]
            · by_cases hb : b = mFin
              · subst hb
                by_cases ham : a.val < m
                · simp [mFin, ham, ha]
                · have hnotlt : ¬ a < mFin := by
                    have : a.val ≠ m := fun h => ha (Fin.ext h)
                    show ¬ a.val < m; omega
                  simp [mFin, ham, ha, hf.2.1 a mFin hnotlt]
              · have ha_ne : a.val ≠ m := fun h => ha (Fin.ext h)
                have hb_ne : b.val ≠ m := fun h => hb (Fin.ext h)
                have hiff : (a.val < m + 1 ∧ m + 1 ≤ b.val) ↔ (a.val < m ∧ m ≤ b.val) := by omega
                rw [if_congr hiff rfl rfl]
                simp [ha, hb]
          simp_rw [hterm, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single mFin]
            · simp
            · intro a _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · rw [Finset.sum_comm, Finset.sum_eq_single mFin]
            · simp
            · intro b _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
        have hcons := hf.2.2.2 mFin (by change 0 < m; omega) (by change m < n; omega)
        linarith
  by_cases hij : i < j
  · have hj1 : 1 ≤ j.val := by have : i.val < j.val := hij; omega
    have hjn : j.val ≤ n := Fin.is_le j
    have hc := hcut j.val hj1 hjn
    have hle1 : f i j ≤ ∑ b : Fin (n + 1), (if i.val < j.val ∧ j.val ≤ b.val then f i b else 0) := by
      have hterm : f i j = (if i.val < j.val ∧ j.val ≤ j.val then f i j else 0) := by
        have : i.val < j.val := hij; simp [this]
      rw [hterm]
      exact Finset.single_le_sum (f := fun b : Fin (n + 1) => if i.val < j.val ∧ j.val ≤ b.val then f i b else 0)
        (fun b _ => by split_ifs; exact hf.1 i b; exact le_rfl) (Finset.mem_univ j)
    have hle2 : (∑ b : Fin (n + 1), (if i.val < j.val ∧ j.val ≤ b.val then f i b else 0)) ≤
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (if a.val < j.val ∧ j.val ≤ b.val then f a b else 0) :=
      Finset.single_le_sum
        (f := fun a : Fin (n + 1) => ∑ b : Fin (n + 1), if a.val < j.val ∧ j.val ≤ b.val then f a b else 0)
        (fun a _ => Finset.sum_nonneg fun b _ => by split_ifs; exact hf.1 a b; exact le_rfl)
        (Finset.mem_univ i)
    linarith
  · rw [hf.2.1 i j hij]; exact zero_le_one

/-- **Strong LP Duality (`obDAGLPVal U ≤ obDAGDualVal U`)** via `geometric_hahn_banach_closed_compact`. -/
lemma obDAGLPVal_le_obDAGDualVal {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    obDAGLPVal U ≤ obDAGDualVal U := by
  let F : Set (Fin (n + 1) → Fin (n + 1) → ℝ) := { f | IsDAGUnitFlow n f }
  have hF_convex : Convex ℝ F := by
    intro f₁ hf₁ f₂ hf₂ a b ha hb hab
    refine ⟨fun i j => by
        change 0 ≤ a * f₁ i j + b * f₂ i j; nlinarith [hf₁.1 i j, hf₂.1 i j],
      fun i j hnot => by simp [hf₁.2.1 i j hnot, hf₂.2.1 i j hnot], ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hf₁.2.2.1, hf₂.2.2.1]; linarith
    · intro k hk0 hkn
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hf₁.2.2.2 k hk0 hkn, hf₂.2.2.2 k hk0 hkn]
  have hF_closed : IsClosed F := by
    have hcont_sum : ∀ (g : Fin (n + 1) → (Fin (n + 1) → Fin (n + 1) → ℝ) → ℝ),
        (∀ i, Continuous (g i)) → Continuous (fun a => ∑ i : Fin (n + 1), g i a) := by
      intro g hg
      have haux : ∀ s : Finset (Fin (n + 1)), Continuous (fun a => ∑ i ∈ s, g i a) := by
        intro s; induction s using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons b s hb ih =>
          have heq : (fun a => ∑ i ∈ Finset.cons b s hb, g i a) = fun a => g b a + ∑ i ∈ s, g i a := by
            funext a; exact Finset.sum_cons hb
          rw [heq]; exact (hg b).add ih
      exact haux Finset.univ
    have h1 : IsClosed { f : Fin (n + 1) → Fin (n + 1) → ℝ | ∀ i j, 0 ≤ f i j } := by
      have heq : { f : Fin (n + 1) → Fin (n + 1) → ℝ | ∀ i j, 0 ≤ f i j } =
          ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), { f | 0 ≤ f i j } := by ext; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed { f : Fin (n + 1) → Fin (n + 1) → ℝ | ∀ i j, ¬ i < j → f i j = 0 } := by
      have heq : { f : Fin (n + 1) → Fin (n + 1) → ℝ | ∀ i j, ¬ i < j → f i j = 0 } =
          ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1), ⋂ _ : ¬ i < j, { f | f i j = 0 } := by ext; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
    have h3 : IsClosed { f : Fin (n + 1) → Fin (n + 1) → ℝ | ∑ j : Fin (n + 1), f 0 j = 1 } :=
      isClosed_eq (hcont_sum (fun j (f : Fin (n + 1) → Fin (n + 1) → ℝ) => f 0 j)
        fun j => (continuous_apply j).comp (continuous_apply 0)) continuous_const
    have h4 : IsClosed { f : Fin (n + 1) → Fin (n + 1) → ℝ |
        ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∑ i, f i k = ∑ j, f k j } := by
      have heq : { f : Fin (n + 1) → Fin (n + 1) → ℝ |
          ∀ k : Fin (n + 1), 0 < k.val → k.val < n → ∑ i, f i k = ∑ j, f k j } =
          ⋂ k : Fin (n + 1), ⋂ _ : 0 < k.val, ⋂ _ : k.val < n, { f | ∑ i, f i k = ∑ j, f k j } := by ext; simp
      rw [heq]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (hcont_sum (fun i (f : Fin (n + 1) → Fin (n + 1) → ℝ) => f i k)
            fun i => (continuous_apply k).comp (continuous_apply i))
          (hcont_sum (fun j (f : Fin (n + 1) → Fin (n + 1) → ℝ) => f k j)
            fun j => (continuous_apply j).comp (continuous_apply k))
    exact h1.inter (h2.inter (h3.inter h4))
  have hF_compact : IsCompact F :=
    (isCompact_Icc (a := (fun _ _ => (0 : ℝ))) (b := (fun _ _ => (1 : ℝ)))).of_isClosed_subset hF_closed
      fun f hf => ⟨fun i j => hf.1 i j, fun i j => dagUnitFlow_le_one hf i j⟩
  let Φ : (Fin (n + 1) → Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f t => dagFlowCost U f t / U.d t
      map_add' := fun f₁ f₂ => by
        funext t; simp only [Pi.add_apply]; unfold dagFlowCost
        rw [← add_div, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · simp only [Pi.add_apply]; ring
        · ring
      map_smul' := fun c f => by
        funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        unfold dagFlowCost; rw [mul_div_assoc', Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · simp only [Pi.smul_apply, smul_eq_mul]; ring
        · ring }
  have hΦ_cont : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hS_convex : Convex ℝ (Φ '' F) := hF_convex.linear_image Φ
  have hS_compact : IsCompact (Φ '' F) := hF_compact.image hΦ_cont
  have hF_ne : F.Nonempty := by
    let f0 := chainFlow (n := n) 0 [n]
    have hbal := chainFlow_isDAGUnitFlow (n := n) [n] 0 (Nat.zero_le n) (by simp) ⟨by omega, trivial⟩ (by simp)
    refine ⟨f0, hbal.1, hbal.2.1, ?_, ?_⟩
    · have h0 := hbal.2.2 0
      have hin0 : ∑ i : Fin (n + 1), f0 i 0 = 0 :=
        Finset.sum_eq_zero fun i _ => hbal.2.1 i 0 (not_lt_of_ge (Fin.zero_le i))
      have h0ne : (0 : ℕ) ≠ n := by omega
      simp only [Fin.val_zero, ↓reduceIte, h0ne, sub_zero] at h0; linarith
    · intro k hk0 hkn
      have hk := hbal.2.2 k
      simp only [show k.val ≠ 0 by omega, show k.val ≠ n by omega, ↓reduceIte, sub_self] at hk
      linarith
  have hDual_bdd : BddAbove { v : ℝ | ∃ p : Fin n → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∑ i : Fin n, p i = 1) ∧
      ∀ bids : List ℝ, ValidOBBids U bids →
        v ≤ ∑ i : Fin n, p i * (obBidCost bids (U.d i) / U.d i) } := by
    refine ⟨obRandUniv U, fun v ⟨p, hp_nn, hp_sum, hp_lb⟩ => ?_⟩
    apply le_csInf (obRandUniv_nonempty (by omega) hU)
    rintro R ⟨μ, hμ⟩
    calc v = ∑ j : Fin μ.m, μ.weights j * v := by rw [← Finset.sum_mul, hμ.1.2.1, one_mul]
      _ ≤ ∑ j : Fin μ.m, μ.weights j * ∑ i : Fin n, p i * (obBidCost (μ.bids j) (U.d i) / U.d i) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hp_lb (μ.bids j) (hμ.1.2.2 j)) (hμ.1.1 j)
      _ = ∑ i : Fin n, p i * (randOBCost μ (U.d i) / U.d i) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold randOBCost; rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin n, p i * R :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((div_le_iff₀ (hU.1 i)).2 (hμ.2 i)) (hp_nn i)
      _ = R := by rw [← Finset.sum_mul, hp_sum, one_mul]
  by_contra hlt; push Not at hlt
  set v := (obDAGDualVal U + obDAGLPVal U) / 2 with hv_def
  have hv_lt : v < obDAGLPVal U := by rw [hv_def]; linarith
  have hv_gt : obDAGDualVal U < v := by rw [hv_def]; linarith
  let T : Set (Fin n → ℝ) := { y | ∀ t : Fin n, y t ≤ v }
  have hT_convex : Convex ℝ T := fun y₁ hy₁ y₂ hy₂ a b ha hb hab t => by
    have h1 := hy₁ t; have h2 := hy₂ t
    change a * y₁ t + b * y₂ t ≤ v
    have h3 : a * y₁ t + b * y₂ t ≤ (a + b) * v := by nlinarith
    rw [hab, one_mul] at h3; exact h3
  have hT_closed : IsClosed T := by
    have heq : T = ⋂ t : Fin n, { y : Fin n → ℝ | y t ≤ v } := by ext; simp [T]
    rw [heq]
    exact isClosed_iInter fun t => isClosed_le (continuous_apply t) continuous_const
  have hdisj : Disjoint T (Φ '' F) := by
    rw [Set.disjoint_left]
    rintro y hyT ⟨f, hfF, rfl⟩
    have hcost : ∀ t : Fin n, dagFlowCost U f t ≤ v * U.d t := fun t =>
      (div_le_iff₀ (hU.1 t)).1 (hyT t)
    have hBddLP : BddBelow { R : ℝ | ∃ f : Fin (n + 1) → Fin (n + 1) → ℝ,
        IsDAGUnitFlow n f ∧ ∀ t : Fin n, dagFlowCost U f t ≤ R * U.d t } := by
      refine ⟨0, fun R ⟨g, hg, hR⟩ => ?_⟩
      have hnn : 0 ≤ dagFlowCost U g ⟨0, by omega⟩ := by
        unfold dagFlowCost; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs; exact mul_nonneg (hg.1 i j) (hU.1 _).le; exact le_rfl
      nlinarith [hR ⟨0, by omega⟩, hU.1 ⟨0, by omega⟩]
    have hle : obDAGLPVal U ≤ v := csInf_le hBddLP ⟨f, hfF, hcost⟩
    linarith
  obtain ⟨L, u₁, u₂, hLT, hu12, hLS⟩ :=
    geometric_hahn_banach_closed_compact hT_convex hT_closed hS_convex hS_compact hdisj
  let w : Fin n → ℝ := fun t => L (Pi.single t 1)
  have hL_eq : ∀ y : Fin n → ℝ, L y = ∑ t : Fin n, w t * y t := by
    intro y
    have hy : y = ∑ t : Fin n, y t • Pi.single t (1 : ℝ) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [map_smul]; dsimp only [w]; ring
  have hw_nn : ∀ t : Fin n, 0 ≤ w t := by
    intro t; by_contra hneg; push Not at hneg
    let c := (|L (fun _ => v)| + |u₁| + 1) / (-w t)
    have hc_pos : 0 < c := div_pos (by positivity) (by linarith)
    let y : Fin n → ℝ := (fun _ => v) - c • Pi.single t 1
    have hyT : y ∈ T := by
      intro s; dsimp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_apply]; split_ifs <;> linarith
    have h1 := hLT y hyT
    have hLy : L y = L (fun _ => v) - c * w t := by
      dsimp only [y, w]; rw [map_sub, map_smul]; ring
    have hcw : c * w t = -(|L (fun _ => v)| + |u₁| + 1) := by
      dsimp only [c]; field_simp [show w t ≠ 0 by linarith]
    linarith [neg_abs_le (L (fun _ => v)), le_abs_self u₁]
  obtain ⟨f₀, hf₀⟩ := hF_ne
  have hW_pos : 0 < ∑ t : Fin n, w t := by
    have hnn : 0 ≤ ∑ t : Fin n, w t := Finset.sum_nonneg fun t _ => hw_nn t
    rcases lt_or_eq_of_le hnn with hpos | h0
    · exact hpos
    · exfalso
      have hw0 : ∀ t : Fin n, w t = 0 := fun t =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hw_nn s)).1 h0.symm t (Finset.mem_univ t)
      have hLv : L (fun _ => v) = 0 := by rw [hL_eq]; simp [hw0]
      have hLf : L (Φ f₀) = 0 := by rw [hL_eq]; simp [hw0]
      have h1 := hLT (fun _ => v) (fun _ => le_rfl)
      have h2 := hLS (Φ f₀) ⟨f₀, hf₀, rfl⟩
      linarith
  let W := ∑ t : Fin n, w t
  let p : Fin n → ℝ := fun t => w t / W
  have hp_nn : ∀ t : Fin n, 0 ≤ p t := fun t => div_nonneg (hw_nn t) hW_pos.le
  have hp_sum : ∑ t : Fin n, p t = 1 := by
    dsimp only [p]
    have heq : ∑ t : Fin n, w t / W = (∑ t : Fin n, w t) / W := by
      rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => (div_eq_mul_inv _ _).symm
    rw [heq]; exact div_self hW_pos.ne'
  have hv_mem : ∀ bids : List ℝ, ValidOBBids U bids →
      v ≤ ∑ t : Fin n, p t * (obBidCost bids (U.d t) / U.d t) := by
    intro bids hbids
    obtain ⟨hf_b, hle_b⟩ := canonPathFlow_valid_and_le hn hU hbids
    let fb := chainFlow (n := n) 0 (canonVertsAux U 0 bids)
    have h1 := hLT (fun _ => v) (fun _ => le_rfl)
    have h2 := hLS (Φ fb) ⟨fb, hf_b, rfl⟩
    rw [hL_eq] at h1 h2
    have hLv : ∑ t : Fin n, w t * v = W * v := by rw [← Finset.sum_mul]
    have h2' : u₂ < ∑ t : Fin n, w t * (dagFlowCost U fb t / U.d t) := h2
    have hdiv : v < ∑ t : Fin n, p t * (dagFlowCost U fb t / U.d t) := by
      have h3 : W * v < ∑ t : Fin n, w t * (dagFlowCost U fb t / U.d t) := by linarith
      have h4 : ∑ t : Fin n, p t * (dagFlowCost U fb t / U.d t) =
          (∑ t : Fin n, w t * (dagFlowCost U fb t / U.d t)) / W := by
        dsimp only [p]; rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h4, lt_div_iff₀ hW_pos]; linarith
    have hmono : ∑ t : Fin n, p t * (dagFlowCost U fb t / U.d t) ≤
        ∑ t : Fin n, p t * (obBidCost bids (U.d t) / U.d t) :=
      Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hle_b t) (hU.1 t).le) (hp_nn t)
    linarith
  have hv_le_dual : v ≤ obDAGDualVal U := le_csSup hDual_bdd ⟨p, hp_nn, hp_sum, hv_mem⟩
  linarith

/-- **Main Theorem 2 Part B (Exact `O(n²)` DAG Unit-Flow LP Equivalence & Strong Duality):**
For every `n ≥ 1` and every valid `n`-element universe `U`,
`OB^{rand}(U) = obDAGLPVal U = obDAGDualVal U`. -/
theorem obRandUniv_eq_dagLP_and_dual {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid) :
    obRandUniv U = obDAGLPVal U ∧ obDAGLPVal U = obDAGDualVal U := by
  have h1 := obDAGDualVal_le_obRandUniv hn hU
  have h2 := obDAGLPVal_le_obRandUniv hn hU
  have h3 := obRandUniv_le_obDAGLPVal hn hU
  have h4 := obDAGLPVal_le_obDAGDualVal hn hU
  exact ⟨le_antisymm h3 h2, le_antisymm h4 (le_trans h1 h3)⟩

/-! ### 3. Exact Small-`n` Randomized Online Bidding Values (`n = 1, 2, 3`) -/

/-- Helper: any dual probability vector `p` certifying `v ≤ ∑ p_t (dagFlowCost U f t / U.d t)`
for all DAG unit flows `f` certifies `v ≤ obRandUniv U`. -/
private lemma le_obRandUniv_of_dag_dual {n : ℕ} (hn : 1 ≤ n) {U : OBUniverse n} (hU : U.Valid)
    {p : Fin n → ℝ} (hp_nn : ∀ t, 0 ≤ p t) (hp_sum : ∑ t : Fin n, p t = 1) {v : ℝ}
    (hflow : ∀ f : Fin (n + 1) → Fin (n + 1) → ℝ, IsDAGUnitFlow n f →
      v ≤ ∑ t : Fin n, p t * (dagFlowCost U f t / U.d t)) :
    v ≤ obRandUniv U := by
  rw [(obRandUniv_eq_dagLP_and_dual hn hU).1]
  have hne : { R : ℝ | ∃ f : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsDAGUnitFlow n f ∧ ∀ t : Fin n, dagFlowCost U f t ≤ R * U.d t }.Nonempty := by
    obtain ⟨R, μ, hμ⟩ := obRandUniv_nonempty (by omega) hU
    -- Use `obRandUniv_le_obDAGLPVal` style singleton flow
    let f0 := chainFlow (n := n) 0 [n]
    have hbal := chainFlow_isDAGUnitFlow (n := n) [n] 0 (Nat.zero_le n) (by simp) ⟨by omega, trivial⟩ (by simp)
    have hf0 : IsDAGUnitFlow n f0 := by
      refine ⟨hbal.1, hbal.2.1, ?_, ?_⟩
      · have h0 := hbal.2.2 0
        have hin0 : ∑ i : Fin (n + 1), f0 i 0 = 0 :=
          Finset.sum_eq_zero fun i _ => hbal.2.1 i 0 (not_lt_of_ge (Fin.zero_le i))
        have h0ne : (0 : ℕ) ≠ n := by omega
        simp only [Fin.val_zero, ↓reduceIte, h0ne, sub_zero] at h0; linarith
      · intro k hk0 hkn
        have hk := hbal.2.2 k
        simp only [show k.val ≠ 0 by omega, show k.val ≠ n by omega, ↓reduceIte, sub_self] at hk
        linarith
    refine ⟨(∑ s : Fin n, dagFlowCost U f0 s) / U.d ⟨0, by omega⟩ + 1, f0, hf0, fun t => ?_⟩
    have hnn : ∀ s : Fin n, 0 ≤ dagFlowCost U f0 s := fun s => by
      unfold dagFlowCost; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs; exact mul_nonneg (hf0.1 i j) (hU.1 _).le; exact le_rfl
    have hle_sum : dagFlowCost U f0 t ≤ ∑ s : Fin n, dagFlowCost U f0 s :=
      Finset.single_le_sum (fun s _ => hnn s) (Finset.mem_univ t)
    have hd0_le : U.d ⟨0, by omega⟩ ≤ U.d t := hU.2.monotone (Nat.zero_le t.val)
    have hd0_pos : 0 < U.d ⟨0, by omega⟩ := hU.1 ⟨0, by omega⟩
    have hsum_nn : 0 ≤ ∑ s : Fin n, dagFlowCost U f0 s := Finset.sum_nonneg fun s _ => hnn s
    have h1 : (∑ s : Fin n, dagFlowCost U f0 s) / U.d ⟨0, by omega⟩ * U.d ⟨0, by omega⟩ =
        ∑ s : Fin n, dagFlowCost U f0 s := div_mul_cancel₀ _ hd0_pos.ne'
    have h2 : (∑ s : Fin n, dagFlowCost U f0 s) / U.d ⟨0, by omega⟩ * U.d ⟨0, by omega⟩ ≤
        (∑ s : Fin n, dagFlowCost U f0 s) / U.d ⟨0, by omega⟩ * U.d t :=
      mul_le_mul_of_nonneg_left hd0_le (div_nonneg hsum_nn hd0_pos.le)
    nlinarith [hU.1 t]
  apply le_csInf hne
  rintro R ⟨f, hf, hR⟩
  calc v ≤ ∑ t : Fin n, p t * (dagFlowCost U f t / U.d t) := hflow f hf
    _ ≤ ∑ t : Fin n, p t * R :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ((div_le_iff₀ (hU.1 t)).2 (hR t)) (hp_nn t)
    _ = R := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Exact 1-threshold randomized online bidding ratio: `OB₁^{rand} = 1`. -/
theorem obRand_one : obRand 1 = 1 := by
  have h1 : ∀ U : OBUniverse 1, U.Valid → obRandUniv U = 1 := by
    intro U hU
    apply le_antisymm
    · let μ : RandOBStrat := ⟨1, fun _ => 1, fun _ => [U.d 0]⟩
      have hμ : IsRandOBCompetitive U μ 1 := by
        refine ⟨⟨fun _ => zero_le_one, by simp [μ], fun _ => ⟨?_, fun i => ?_⟩⟩, fun i => ?_⟩
        · intro x hx; simp only [μ, List.mem_singleton] at hx; rw [hx]; exact (hU.1 0).le
        · have hi : i = 0 := Subsingleton.elim i 0; subst hi
          exact ⟨U.d 0, by simp [μ], le_rfl⟩
        · have hi : i = 0 := Subsingleton.elim i 0; subst hi
          simp [randOBCost, μ, obBidCost]
      exact csInf_le (obRandUniv_bddBelow (by omega) hU) ⟨μ, hμ⟩
    · exact le_csInf (obRandUniv_nonempty (by omega) hU)
        fun _ ⟨_, hR⟩ => one_le_of_isRandOBCompetitive (by omega) hU hR
  let U0 : OBUniverse 1 := ⟨fun _ => 1⟩
  have hU0 : U0.Valid := ⟨fun _ => zero_lt_one, fun a b hab =>
    False.elim (not_lt_of_ge (le_of_eq (Subsingleton.elim b a)) hab)⟩
  apply le_antisymm
  · have hne : { r : ℝ | ∃ U : OBUniverse 1, U.Valid ∧ r = obRandUniv U }.Nonempty :=
      ⟨obRandUniv U0, U0, hU0, rfl⟩
    unfold obRand; apply csSup_le hne
    rintro r ⟨U, hU, rfl⟩; exact (h1 U hU).le
  · have hle : obRandUniv U0 ≤ obRand 1 := le_csSup (obRand_bddAbove (by omega)) ⟨U0, hU0, rfl⟩
    rw [h1 U0 hU0] at hle; exact hle

/-- Exact 2-threshold formula: `OB^{rand}({d₀, d₁}) = a² / (a² - a + 1)` where `a = d₁ / d₀`. -/
theorem obRandUniv_two_eq (U : OBUniverse 2) (hU : U.Valid) :
    obRandUniv U = (U.d 1 / U.d 0) ^ 2 / ((U.d 1 / U.d 0) ^ 2 - (U.d 1 / U.d 0) + 1) := by
  set d0 := U.d 0; set d1 := U.d 1
  have hd0 : 0 < d0 := hU.1 0
  have hd1 : 0 < d1 := hU.1 1
  have h01 : d0 < d1 := hU.2 (show (0 : Fin 2) < 1 by decide)
  set a := d1 / d0
  have ha1 : 1 < a := (one_lt_div hd0).2 h01
  set D := a ^ 2 - a + 1
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith [sq_nonneg (a - 1 / 2)]
  have hd1_eq : d1 = a * d0 := (div_mul_cancel₀ d1 hd0.ne').symm
  apply le_antisymm
  · -- Primal: `w₀ = 1/D` on `[d1]`, `w₁ = (a^2 - a)/D` on `[d0, d1]`.
    let μ : RandOBStrat :=
      ⟨2, fun j => if j = 0 then 1 / D else (a ^ 2 - a) / D,
          fun j => if j = 0 then [d1] else [d0, d1]⟩
    have hμ : IsRandOBCompetitive U μ (a ^ 2 / D) := by
      refine ⟨⟨fun j => ?_, ?_, fun j => ?_⟩, fun i => ?_⟩
      · dsimp only [μ]; split_ifs
        · exact div_nonneg zero_le_one hD_pos.le
        · exact div_nonneg (by nlinarith) hD_pos.le
      · simp only [μ, Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        dsimp only [D]; field_simp [hD_pos.ne']; ring
      · dsimp only [μ]; split_ifs
        · refine ⟨fun x hx => by simp at hx; rw [hx]; exact hd1.le, fun i => ?_⟩
          fin_cases i
          · exact ⟨d1, by simp, h01.le⟩
          · exact ⟨d1, by simp, le_rfl⟩
        · refine ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> linarith, fun i => ?_⟩
          fin_cases i
          · exact ⟨d0, by simp, le_rfl⟩
          · exact ⟨d1, by simp, le_rfl⟩
      · fin_cases i
        · change randOBCost μ d0 ≤ a ^ 2 / D * d0
          unfold randOBCost; simp only [μ, Fin.sum_univ_two, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide, obBidCost, h01.le, le_rfl]
          rw [hd1_eq]; apply le_of_eq; field_simp [hD_pos.ne']; ring
        · change randOBCost μ d1 ≤ a ^ 2 / D * d1
          unfold randOBCost; simp only [μ, Fin.sum_univ_two, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide, obBidCost, le_rfl, not_le_of_gt h01]
          rw [hd1_eq]; apply le_of_eq; field_simp [hD_pos.ne']; ring
    exact csInf_le (obRandUniv_bddBelow (by omega) hU) ⟨μ, hμ⟩
  · -- Dual on DAG unit flows: `p = (1/D, (a^2 - a)/D)`.
    let p : Fin 2 → ℝ := fun t => if t = 0 then 1 / D else (a ^ 2 - a) / D
    apply le_obRandUniv_of_dag_dual (by omega) hU (p := p)
    · intro t; dsimp only [p]; split_ifs
      · exact div_nonneg zero_le_one hD_pos.le
      · exact div_nonneg (by nlinarith) hD_pos.le
    · simp only [p, Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      dsimp only [D]; field_simp [hD_pos.ne']; ring
    · intro f hf
      have hsum0 : f 0 1 + f 0 2 = 1 := by
        have h := hf.2.2.1; rw [Fin.sum_univ_three] at h
        rw [hf.2.1 0 0 (lt_irrefl 0), zero_add] at h; exact h
      have hcons1 : f 0 1 = f 1 2 := by
        have h := hf.2.2.2 1 (by decide) (by decide)
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
        rw [hf.2.1 1 1 (lt_irrefl 1), hf.2.1 2 1 (by decide), hf.2.1 1 0 (by decide)] at h
        linarith
      have hc0 : dagFlowCost U f 0 = f 0 1 * d0 + f 0 2 * d1 := by
        unfold dagFlowCost
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        simp [d0, d1]
      have hc1 : dagFlowCost U f 1 = f 0 1 * d0 + f 0 2 * d1 + f 1 2 * d1 := by
        unfold dagFlowCost
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        simp [d0, d1]
      rw [Fin.sum_univ_two]
      simp only [p, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hc0, hc1]
      change a ^ 2 / D ≤ 1 / D * ((f 0 1 * d0 + f 0 2 * d1) / d0) +
        (a ^ 2 - a) / D * ((f 0 1 * d0 + f 0 2 * d1 + f 1 2 * d1) / d1)
      have hEq : 1 / D * ((f 0 1 * d0 + f 0 2 * d1) / d0) +
          (a ^ 2 - a) / D * ((f 0 1 * d0 + f 0 2 * d1 + f 1 2 * d1) / d1) =
          a ^ 2 / D := by
        have h02_eq : f 0 2 = 1 - f 0 1 := by linarith
        rw [h02_eq, ← hcons1, hd1_eq]
        field_simp [hD_pos.ne', hd0.ne', (show a ≠ 0 by linarith)]; ring
      linarith

/-- Exact 2-threshold worst-case ratio: `OB₂^{rand} = 4 / 3`. -/
theorem obRand_two : obRand 2 = (4 : ℝ) / 3 := by
  have huv12 : univ12.Valid := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · fin_cases i <;> simp [univ12]
    · fin_cases a <;> fin_cases b <;> simp_all [univ12]
  have hval12 : obRandUniv univ12 = (4 : ℝ) / 3 := by
    rw [obRandUniv_two_eq univ12 huv12]; simp [univ12]; norm_num
  apply le_antisymm
  · have hne : { r : ℝ | ∃ U : OBUniverse 2, U.Valid ∧ r = obRandUniv U }.Nonempty :=
      ⟨obRandUniv univ12, univ12, huv12, rfl⟩
    unfold obRand; apply csSup_le hne
    rintro r ⟨U, hU, rfl⟩
    rw [obRandUniv_two_eq U hU]
    set a := U.d 1 / U.d 0
    have hD : 0 < a ^ 2 - a + 1 := by nlinarith [sq_nonneg (a - 1 / 2)]
    rw [div_le_iff₀ hD]
    nlinarith [sq_nonneg (a - 2)]
  · have hle : obRandUniv univ12 ≤ obRand 2 := le_csSup (obRand_bddAbove (by omega)) ⟨univ12, huv12, rfl⟩
    linarith

/-- Exact 3-threshold geometric benchmark: `OB^{rand}({1, 2, 4}) = 3 / 2`. -/
theorem univGeom3_valid_and_eq : univGeom3.Valid ∧ obRandUniv univGeom3 = (3 : ℝ) / 2 := by
  have hV : univGeom3.Valid := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · fin_cases i <;> simp [univGeom3]
    · fin_cases a <;> fin_cases b <;> simp_all [univGeom3] <;> norm_num
  refine ⟨hV, le_antisymm ?_ ?_⟩
  · -- Primal: `(1/4 on [1, 4], 1/2 on [2, 4], 1/4 on [1, 2, 4])`
    let μ : RandOBStrat :=
      ⟨3, fun j => match j.val with | 0 => 1 / 4 | 1 => 1 / 2 | _ => 1 / 4,
          fun j => match j.val with | 0 => [1, 4] | 1 => [2, 4] | _ => [1, 2, 4]⟩
    have hμ : IsRandOBCompetitive univGeom3 μ ((3 : ℝ) / 2) := by
      refine ⟨⟨fun j => by fin_cases j <;> norm_num [μ],
        by simp [μ, Fin.sum_univ_three]; norm_num, fun j => ?_⟩, fun i => ?_⟩
      · fin_cases j <;> refine ⟨fun x hx => ?_, fun i => ?_⟩
        · simp [μ] at hx; rcases hx with rfl | rfl <;> norm_num
        · fin_cases i <;> exact ⟨4, by simp [μ], by simp [univGeom3] <;> norm_num⟩
        · simp [μ] at hx; rcases hx with rfl | rfl <;> norm_num
        · fin_cases i <;> exact ⟨4, by simp [μ], by simp [univGeom3] <;> norm_num⟩
        · simp [μ] at hx; rcases hx with rfl | rfl | rfl <;> norm_num
        · fin_cases i <;> exact ⟨4, by simp [μ], by simp [univGeom3] <;> norm_num⟩
      · fin_cases i <;>
          (unfold randOBCost; simp [μ, Fin.sum_univ_three, univGeom3, obBidCost]; norm_num)
    exact csInf_le (obRandUniv_bddBelow (by omega) hV) ⟨μ, hμ⟩
  · -- Dual: `p = (1/4, 1/4, 1/2)`
    let p : Fin 3 → ℝ := fun t => match t.val with | 0 => 1 / 4 | 1 => 1 / 4 | _ => 1 / 2
    apply le_obRandUniv_of_dag_dual (by omega) hV (p := p)
      (fun t => by fin_cases t <;> norm_num [p])
      (by simp [p, Fin.sum_univ_three]; norm_num)
    intro f hf
    have hsum0 : f 0 1 + f 0 2 + f 0 3 = 1 := by
      have h := hf.2.2.1; rw [Fin.sum_univ_four] at h
      rw [hf.2.1 0 0 (lt_irrefl 0), zero_add] at h; exact h
    have hc1 : f 0 1 = f 1 2 + f 1 3 := by
      have h := hf.2.2.2 1 (by decide) (by decide)
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
      rw [hf.2.1 1 1 (lt_irrefl 1), hf.2.1 2 1 (by decide), hf.2.1 3 1 (by decide),
          hf.2.1 1 0 (by decide)] at h; linarith
    have hc2 : f 0 2 + f 1 2 = f 2 3 := by
      have h := hf.2.2.2 2 (by decide) (by decide)
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
      rw [hf.2.1 2 2 (lt_irrefl 2), hf.2.1 3 2 (by decide),
          hf.2.1 2 0 (by decide), hf.2.1 2 1 (by decide)] at h; linarith
    have h03 : 0 ≤ f 0 3 := hf.1 0 3
    rw [Fin.sum_univ_three]
    simp only [p, dagFlowCost, univGeom3, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hlt01 : (0 : Fin 4) < 1 := by decide
    have hlt02 : (0 : Fin 4) < 2 := by decide
    have hlt03 : (0 : Fin 4) < 3 := by decide
    have hlt12 : (1 : Fin 4) < 2 := by decide
    have hlt13 : (1 : Fin 4) < 3 := by decide
    have hlt23 : (2 : Fin 4) < 3 := by decide
    norm_num [hlt01, hlt02, hlt03, hlt12, hlt13, hlt23]
    linarith

/-- Exact 3-threshold non-geometric separation: `OB^{rand}({1, 12/5, 102/25}) = 102/67 > 3/2`. -/
theorem univNonGeom3_valid_and_eq :
    univNonGeom3.Valid ∧ obRandUniv univNonGeom3 = (102 : ℝ) / 67 ∧
    (3 : ℝ) / 2 < (102 : ℝ) / 67 ∧ (102 : ℝ) / 67 ≤ obRand 3 := by
  have hV : univNonGeom3.Valid := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · fin_cases i <;> simp [univNonGeom3] <;> norm_num
    · fin_cases a <;> fin_cases b <;> simp_all [univNonGeom3] <;> norm_num
  have heq : obRandUniv univNonGeom3 = (102 : ℝ) / 67 := by
    apply le_antisymm
    · -- Primal: `(25/67 on [1, 102/25], 25/67 on [12/5, 102/25], 17/67 on [1, 12/5, 102/25])`
      let μ : RandOBStrat :=
        ⟨3, fun j => match j.val with | 0 => 25 / 67 | 1 => 25 / 67 | _ => 17 / 67,
            fun j => match j.val with
              | 0 => [1, 102 / 25] | 1 => [12 / 5, 102 / 25] | _ => [1, 12 / 5, 102 / 25]⟩
      have hμ : IsRandOBCompetitive univNonGeom3 μ ((102 : ℝ) / 67) := by
        refine ⟨⟨fun j => by fin_cases j <;> norm_num [μ],
          by simp [μ, Fin.sum_univ_three]; norm_num, fun j => ?_⟩, fun i => ?_⟩
        · fin_cases j <;> refine ⟨fun x hx => ?_, fun i => ?_⟩
          · simp [μ] at hx; rcases hx with rfl | rfl <;> norm_num
          · fin_cases i <;> exact ⟨102 / 25, by simp [μ], by simp [univNonGeom3] <;> norm_num⟩
          · simp [μ] at hx; rcases hx with rfl | rfl <;> norm_num
          · fin_cases i <;> exact ⟨102 / 25, by simp [μ], by simp [univNonGeom3] <;> norm_num⟩
          · simp [μ] at hx; rcases hx with rfl | rfl | rfl <;> norm_num
          · fin_cases i <;> exact ⟨102 / 25, by simp [μ], by simp [univNonGeom3] <;> norm_num⟩
        · fin_cases i <;>
            (unfold randOBCost; simp [μ, Fin.sum_univ_three, univNonGeom3, obBidCost]; norm_num)
      exact csInf_le (obRandUniv_bddBelow (by omega) hV) ⟨μ, hμ⟩
    · -- Dual: `p = (2125/11323, 4200/11323, 4998/11323)`
      let p : Fin 3 → ℝ := fun t =>
        match t.val with | 0 => 2125 / 11323 | 1 => 4200 / 11323 | _ => 4998 / 11323
      apply le_obRandUniv_of_dag_dual (by omega) hV (p := p)
        (fun t => by fin_cases t <;> norm_num [p])
        (by simp [p, Fin.sum_univ_three]; norm_num)
      intro f hf
      have hsum0 : f 0 1 + f 0 2 + f 0 3 = 1 := by
        have h := hf.2.2.1; rw [Fin.sum_univ_four] at h
        rw [hf.2.1 0 0 (lt_irrefl 0), zero_add] at h; exact h
      have hc1 : f 0 1 = f 1 2 + f 1 3 := by
        have h := hf.2.2.2 1 (by decide) (by decide)
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
        rw [hf.2.1 1 1 (lt_irrefl 1), hf.2.1 2 1 (by decide), hf.2.1 3 1 (by decide),
            hf.2.1 1 0 (by decide)] at h; linarith
      have hc2 : f 0 2 + f 1 2 = f 2 3 := by
        have h := hf.2.2.2 2 (by decide) (by decide)
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
        rw [hf.2.1 2 2 (lt_irrefl 2), hf.2.1 3 2 (by decide),
            hf.2.1 2 0 (by decide), hf.2.1 2 1 (by decide)] at h; linarith
      have h03 : 0 ≤ f 0 3 := hf.1 0 3
      rw [Fin.sum_univ_three]
      simp only [p, dagFlowCost, univNonGeom3, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have hlt01 : (0 : Fin 4) < 1 := by decide
      have hlt02 : (0 : Fin 4) < 2 := by decide
      have hlt03 : (0 : Fin 4) < 3 := by decide
      have hlt12 : (1 : Fin 4) < 2 := by decide
      have hlt13 : (1 : Fin 4) < 3 := by decide
      have hlt23 : (2 : Fin 4) < 3 := by decide
      norm_num [hlt01, hlt02, hlt03, hlt12, hlt13, hlt23]
      linarith
  refine ⟨hV, heq, by norm_num, ?_⟩
  have hle : obRandUniv univNonGeom3 ≤ obRand 3 :=
    le_csSup (obRand_bddAbove (by omega)) ⟨univNonGeom3, hV, rfl⟩
  linarith

end MultislopeSki

end
