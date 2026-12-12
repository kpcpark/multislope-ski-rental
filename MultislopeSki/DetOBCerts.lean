module

public import MultislopeSki.DetOBSpec
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Multislope Ski Rental and Online Bidding — Module 9: Deterministic OB Exact Dichotomy Certificates (`MultislopeSki/DetOBCerts.lean`)

Companion certificate leaf for Main Theorem 3:
1. Elementary 4th/6th-order Taylor bounds on `Real.cos x` (`x ≥ 0`) via `monotoneOn_of_deriv_nonneg`
   combined with Mathlib's `Real.pi_gt_d4` (`3.1415 < π`) and `Real.pi_lt_d4` (`π < 3.1416`).
2. Pure computable `ℕ` Collatz–Wielandt upper/lower verifiers, Catalan-table enumerator, and
   soundness/completeness proofs (zero `native_decide`; pure kernel `decide`).
3. Exact `1 ≤ n ≤ 6` equality `obDet n = 1 + 2 cos(2π / (n + 3))` via 59 compact integer CW upper
   certificates (`m = 3`: 1, `m = 4`: 4, `m = 5`: 13, `m = 6`: 41).
4. Strict failure `∀ n ≥ 7, 1 + 2 cos(2π / (n + 3)) < obDet n` and `3 < obDet 13` via 7 integer CW
   lower certificates (`n = 7..13`) and strict monotonicity of `obDet`.
-/

@[expose] public section

namespace MultislopeSki

/-! ### 1. Elementary Cosine Taylor Bounds and `1 + 2 cos(2π / (m + 3))` Enclosures -/

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  rcases hx.eq_or_lt with rfl | hpos
  · norm_num
  · exact (Real.sin_gt_sub_cube hpos).le

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 : ℕ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun u : ℝ => u ^ 4 / 24) ((4 : ℕ) * t ^ (4 - 1) / 24) t :=
      (hasDerivAt_pow 4 t).div_const 24
    have h4 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    convert ((h1.sub h2).add h3).sub h4 using 1
    norm_num; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := by
          have : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
          exact this
        linarith [sin_ge_sub_cube ht0])
  have h0x : f 0 ≤ f x := hmono (Set.mem_Ici.2 le_rfl) hx hx
  dsimp only [f] at h0x
  rw [Real.cos_zero] at h0x
  norm_num at h0x
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) ((3 : ℕ) * t ^ (3 - 1) / 6) t :=
      (hasDerivAt_pow 3 t).div_const 6
    have h3 : HasDerivAt (fun u : ℝ => u ^ 5 / 120) ((5 : ℕ) * t ^ (5 - 1) / 120) t :=
      (hasDerivAt_pow 5 t).div_const 120
    have h4 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    convert ((h1.sub h2).add h3).sub h4 using 1
    norm_num; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := interior_subset ht
        linarith [cos_le_taylor4 ht0])
  have h0x : f 0 ≤ f x := hmono (Set.mem_Ici.2 le_rfl) hx hx
  dsimp only [f] at h0x
  rw [Real.sin_zero] at h0x
  norm_num at h0x
  linarith

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Real.sin t + t - t ^ 3 / 6 + t ^ 5 / 120) t := by
    intro t
    have h0 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) ((2 : ℕ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun u : ℝ => u ^ 4 / 24) ((4 : ℕ) * t ^ (4 - 1) / 24) t :=
      (hasDerivAt_pow 4 t).div_const 24
    have h4 : HasDerivAt (fun u : ℝ => u ^ 6 / 720) ((6 : ℕ) * t ^ (6 - 1) / 720) t :=
      (hasDerivAt_pow 6 t).div_const 720
    convert h0.sub (((h1.sub h2).add h3).sub h4) using 1
    norm_num; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := interior_subset ht
        linarith [sin_le_taylor5 ht0])
  have h0x : f 0 ≤ f x := hmono (Set.mem_Ici.2 le_rfl) hx hx
  dsimp only [f] at h0x
  rw [Real.cos_zero] at h0x
  norm_num at h0x
  linarith

private lemma lag1_ge_of_taylor6 {m : ℕ} (hm : 3 ≤ m) {r : ℝ}
    (hr : r ≤ 1 + 2 * (1 - (2 * (3.1416 : ℝ) / ((m : ℝ) + 3)) ^ 2 / 2 +
      (2 * (3.1416 : ℝ) / ((m : ℝ) + 3)) ^ 4 / 24 -
      (2 * (3.1416 : ℝ) / ((m : ℝ) + 3)) ^ 6 / 720)) :
    r ≤ 1 + 2 * Real.cos (2 * Real.pi / ((m : ℝ) + 3)) := by
  have hm3 : (6 : ℝ) ≤ (m : ℝ) + 3 := by
    have : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.2 hm; linarith
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  set x := 2 * Real.pi / ((m : ℝ) + 3)
  set xhi := 2 * (3.1416 : ℝ) / ((m : ℝ) + 3)
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ xhi := div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hxhi_le_pi : xhi ≤ Real.pi := by
    dsimp only [xhi]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hcos_ge : Real.cos xhi ≤ Real.cos x :=
    Real.antitoneOn_cos ⟨hx_nn, le_trans hx_le hxhi_le_pi⟩ ⟨by positivity, hxhi_le_pi⟩ hx_le
  have htay := taylor6_le_cos (show 0 ≤ xhi by positivity)
  linarith

private lemma lag1_lt_of_taylor4 {n : ℕ} (hn : 7 ≤ n) {r : ℝ}
    (hr : 1 + 2 * (1 - (2 * (3.1415 : ℝ) / ((n : ℝ) + 3)) ^ 2 / 2 +
      (2 * (3.1415 : ℝ) / ((n : ℝ) + 3)) ^ 4 / 24) < r) :
    1 + 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 3)) < r := by
  have hn3 : (10 : ℝ) ≤ (n : ℝ) + 3 := by
    have : (7 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 hn; linarith
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  set x := 2 * Real.pi / ((n : ℝ) + 3)
  set xlo := 2 * (3.1415 : ℝ) / ((n : ℝ) + 3)
  have hxlo_nn : 0 ≤ xlo := by positivity
  have hxlo_le : xlo ≤ x := div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hx_le_pi : x ≤ Real.pi := by
    dsimp only [x]; rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hcos_le : Real.cos x ≤ Real.cos xlo :=
    Real.antitoneOn_cos ⟨hxlo_nn, le_trans hxlo_le hx_le_pi⟩ ⟨le_trans hxlo_nn hxlo_le, hx_le_pi⟩ hxlo_le
  have htay := cos_le_taylor4 hxlo_nn
  linarith

private lemma lag1_lt_three {n : ℕ} (hn : 1 ≤ n) :
    1 + 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 3)) < 3 := by
  have hn3 : (4 : ℝ) ≤ (n : ℝ) + 3 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn; linarith
  set x := 2 * Real.pi / ((n : ℝ) + 3)
  have hx_pos : 0 < x := div_pos (by positivity) (by linarith)
  have hx_le_pi : x ≤ Real.pi := by
    dsimp only [x]; rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos x < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx_pos.le, hx_le_pi⟩ hx_pos
  linarith

/-! ### 2. Pure Computable `ℕ` Collatz–Wielandt Engine & Exhaustiveness for `n ≤ 6` -/

/-- Interpret a `List ℕ` of length `m + 1` as a table `ℕ → ℕ` (defaulting to `m` outside). -/
def listToTable (m : ℕ) (pL : List ℕ) (j : ℕ) : ℕ := pL.getD j m

/-- Interpret a `List ℕ` of length `m` as a real vector `Fin m → ℝ`. -/
def listToVec (m : ℕ) (wL : List ℕ) (i : Fin m) : ℝ := ((wL.getD i.val 0 : ℕ) : ℝ)

/-- Serialize `p : ℕ → ℕ` on `{0, ..., m}` to a `List ℕ`. -/
def toTableList (m : ℕ) (p : ℕ → ℕ) : List ℕ := (List.range (m + 1)).map p

/-- Pure computable `ℕ` ancestor sum matching `bAncSum`. -/
def bAncSumNat (m : ℕ) (pL wL : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, cur => wL.getD (cur - 1) 0 + bAncSumNat m pL wL fuel (pL.getD cur m)

/-- Pure computable `ℕ` row evaluation matching `(bMatrix m (listToTable m pL)).mulVec (listToVec m wL)`. -/
def bRowNat (m : ℕ) (pL wL : List ℕ) (i : ℕ) : ℕ :=
  bAncSumNat m pL wL i i + wL.getD (catalanQ (listToTable m pL) m i - 1) 0

/-- Pure computable `ℕ` Collatz–Wielandt upper-bound checker (`ρ(B_p) ≤ num / den`). -/
def checkCWUpperNat (m num den : ℕ) (pL wL : List ℕ) : Bool :=
  (List.range m).all fun i => 0 < wL.getD i 0 && den * bRowNat m pL wL i ≤ num * wL.getD i 0

/-- Pure computable `ℕ` strict Collatz–Wielandt lower-bound checker (`num / den < ρ(B_p)`). -/
def checkCWLowerNat (m num den : ℕ) (pL wL : List ℕ) : Bool :=
  (List.range m).all fun i => 0 < wL.getD i 0 && num * wL.getD i 0 < den * bRowNat m pL wL i

/-- Pure computable `ℕ` verifier for `IsCatalanTable m (listToTable m pL)`. -/
def checkIsCatalanNat (m : ℕ) (pL : List ℕ) : Bool :=
  decide (0 < m) && (pL.length == m + 1) && (pL.getD 0 m == 0) && (pL.getD m m == m) &&
  ((List.range m).all fun j => (j == 0) || decide (pL.getD j m < j)) &&
  ((List.range m).all fun j => decide (pL.getD j m ≤ pL.getD (j + 1) m))

/-- Pure computable enumerator of all Catalan tables of size `m` (as length-`(m+1)` lists). -/
def enumCatalanAux (m : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[m]]
  | fuel + 1, j, prev =>
    (List.range (j - prev)).flatMap fun d =>
      (enumCatalanAux m fuel (j + 1) (prev + d)).map fun rest => (prev + d) :: rest

def enumCatalan (m : ℕ) : List (List ℕ) :=
  if m ≤ 1 then [[0, 1]] else (enumCatalanAux m (m - 1) 1 0).map fun rest => 0 :: rest

/-- Exhaustive verifier: every Catalan table in `enumCatalan m` is either `lag1Table m` or
certified `≤ num / den` by an entry in `certs`. -/
def checkAllNonLag1 (m num den : ℕ) (certs : List (List ℕ × List ℕ)) : Bool :=
  (enumCatalan m).all fun pL =>
    (pL == toTableList m (lag1Table m)) ||
    certs.any fun cw => (cw.1 == pL) && checkCWUpperNat m num den pL cw.2

private lemma listToTable_toTableList {m : ℕ} (p : ℕ → ℕ) {j : ℕ} (hj : j ≤ m) :
    listToTable m (toTableList m p) j = p j := by
  unfold listToTable toTableList
  have hlen : j < ((List.range (m + 1)).map p).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

private lemma bAncSumNat_eq {m : ℕ} {pL wL : List ℕ}
    (hp : IsCatalanTable m (listToTable m pL)) :
    ∀ (fuel cur : ℕ), cur < m →
      ((bAncSumNat m pL wL fuel cur : ℕ) : ℝ) =
        bAncSum (listToTable m pL) (listToVec m wL) fuel cur := by
  intro fuel
  induction fuel with
  | zero => intro cur _; simp [bAncSumNat, bAncSum]
  | succ fuel ih =>
    intro cur hcm
    cases cur with
    | zero => simp [bAncSumNat, bAncSum]
    | succ c =>
      have hplt : listToTable m pL (c + 1) < c + 1 := hp.2.2.2.1 (c + 1) (by omega) hcm
      simp only [bAncSumNat, bAncSum, Nat.add_sub_cancel, show c < m by omega, ↓reduceDIte,
        Nat.cast_add, listToVec]
      congr 1
      exact ih (pL.getD (c + 1) m) (lt_trans hplt hcm)

private lemma bRowNat_eq {m : ℕ} {pL wL : List ℕ}
    (hp : IsCatalanTable m (listToTable m pL)) (i : Fin m) :
    ((bRowNat m pL wL i.val : ℕ) : ℝ) =
      ((bMatrix m (listToTable m pL)).mulVec (listToVec m wL)) i := by
  rw [bMatrix_mulVec_eq hp (listToVec m wL) i]
  simp only [bRowNat, Nat.cast_add, bAncSumNat_eq hp i.val i.val i.isLt, listToVec]

lemma spectralRadius_le_of_checkCWUpperNat {m num den : ℕ} {pL wL : List ℕ}
    (hp : IsCatalanTable m (listToTable m pL)) (hnum : 0 < num) (hden : 0 < den)
    (hchk : checkCWUpperNat m num den pL wL = true) :
    spectralRadius (bMatrix m (listToTable m pL)) ≤ (num : ℝ) / (den : ℝ) := by
  have hR_pos : (0 : ℝ) < (num : ℝ) / (den : ℝ) := div_pos (Nat.cast_pos.2 hnum) (Nat.cast_pos.2 hden)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.2 hden
  have hall := List.all_eq_true.1 hchk
  refine spectralRadius_le_of_cw hR_pos (w := listToVec m wL) ?_ ?_
  · intro i
    have hi := hall i.val (List.mem_range.2 i.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact Nat.cast_pos.2 hi.1
  · intro i
    have hi := hall i.val (List.mem_range.2 i.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    rw [← bRowNat_eq hp i]
    have hcast : (den : ℝ) * ((bRowNat m pL wL i.val : ℕ) : ℝ) ≤ (num : ℝ) * listToVec m wL i := by
      unfold listToVec; exact_mod_cast hi.2
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith

lemma lt_spectralRadius_of_checkCWLowerNat {m num den : ℕ} {pL wL : List ℕ}
    (hp : IsCatalanTable m (listToTable m pL)) (hden : 0 < den)
    (hchk : checkCWLowerNat m num den pL wL = true) :
    (num : ℝ) / (den : ℝ) < spectralRadius (bMatrix m (listToTable m pL)) := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.2 hden
  have hall := List.all_eq_true.1 hchk
  refine lt_spectralRadius_of_cw hp.1 (bMatrix_nonneg _) (v := listToVec m wL) ?_ ?_
  · intro i
    have hi := hall i.val (List.mem_range.2 i.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact Nat.cast_pos.2 hi.1
  · intro i
    have hi := hall i.val (List.mem_range.2 i.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    rw [← bRowNat_eq hp i]
    have hcast : (num : ℝ) * listToVec m wL i < (den : ℝ) * ((bRowNat m pL wL i.val : ℕ) : ℝ) := by
      unfold listToVec; exact_mod_cast hi.2
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith

lemma isCatalanTable_of_checkIsCatalanNat {m : ℕ} {pL : List ℕ}
    (hchk : checkIsCatalanNat m pL = true) :
    IsCatalanTable m (listToTable m pL) := by
  unfold checkIsCatalanNat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hm, _⟩, hp0⟩, hpm⟩, hlt⟩, hstep⟩ := hchk
  refine ⟨hm, hp0, hpm, ?_, ?_⟩
  · intro j hj1 hjm
    rcases hlt j hjm with h0 | hltj
    · omega
    · exact hltj
  · intro i j hij hjm
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact le_trans (ih (by omega) (by omega)) (hstep (i + d) (by omega))

private lemma enumCatalanAux_complete {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    ∀ (fuel j prev : ℕ), 1 ≤ j → j + fuel = m → prev ≤ p j →
      (List.range (fuel + 1)).map (fun k => p (j + k)) ∈ enumCatalanAux m fuel j prev := by
  intro fuel
  induction fuel with
  | zero =>
    intro j prev _ hjm _
    have hj : j = m := by omega
    subst hj
    simp [enumCatalanAux, hp.2.2.1]
  | succ fuel ih =>
    intro j prev hj1 hjm hprev
    simp only [enumCatalanAux, List.mem_flatMap, List.mem_range, List.mem_map]
    have hpj_lt : p j < j := hp.2.2.2.1 j hj1 (by omega)
    refine ⟨p j - prev, by omega, (List.range (fuel + 1)).map (fun k => p (j + 1 + k)), ?_, ?_⟩
    · have hadd : prev + (p j - prev) = p j := by omega
      rw [hadd]
      exact ih (j + 1) (p j) (by omega) (by omega) (hp.2.2.2.2 j (j + 1) (by omega) (by omega))
    · have hadd : prev + (p j - prev) = p j := by omega
      rw [hadd]
      symm
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      exact congrArg p (by omega)

private lemma toTableList_mem_enumCatalan {m : ℕ} {p : ℕ → ℕ} (hp : IsCatalanTable m p) :
    toTableList m p ∈ enumCatalan m := by
  unfold enumCatalan toTableList
  split_ifs with hm1
  · have hm : m = 1 := by have := hp.1; omega
    subst hm
    simp [List.range_succ, hp.2.1, hp.2.2.1]
  · simp only [List.mem_map]
    refine ⟨(List.range m).map (fun k => p (1 + k)), ?_, ?_⟩
    · have hmem := enumCatalanAux_complete hp (m - 1) 1 0 le_rfl (by omega) (Nat.zero_le _)
      have heq : m - 1 + 1 = m := by omega
      rwa [heq] at hmem
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map, hp.2.1]
      congr 1
      apply List.map_congr_left; intro k _; simp [Function.comp, Nat.add_comm]

private lemma obDet_eq_lag1_of_check {m num den : ℕ} (hm : 3 ≤ m) (hnum : 0 < num) (hden : 0 < den)
    (certs : List (List ℕ × List ℕ))
    (hchk : checkAllNonLag1 m num den certs = true)
    (hbound : (num : ℝ) / (den : ℝ) ≤ 1 + 2 * Real.cos (2 * Real.pi / ((m : ℝ) + 3))) :
    obDet m = 1 + 2 * Real.cos (2 * Real.pi / ((m : ℝ) + 3)) := by
  obtain ⟨⟨pMax, hpMax, hob_eq, hmax⟩, _⟩ := obDet_eq_max_spectralRadius_and_strictMono m (by omega)
  obtain ⟨hlag_cat, hlag_eq⟩ := lag1_spectral_formula m (by omega)
  apply le_antisymm
  · rw [hob_eq]
    have hmem : toTableList m pMax ∈ enumCatalan m := toTableList_mem_enumCatalan hpMax
    have hall := List.all_eq_true.1 hchk (toTableList m pMax) hmem
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hall
    rcases hall with hlag_list | ⟨⟨cP, cW⟩, _, _, hcw⟩
    · have hagree : ∀ j ≤ m, pMax j = lag1Table m j := fun j hj => by
        have h1 := listToTable_toTableList pMax hj
        have h2 := listToTable_toTableList (lag1Table m) hj
        rw [← h1, hlag_list, h2]
      rw [bMatrix_congr hpMax hlag_cat hagree, hlag_eq]
    · have hpL_cat : IsCatalanTable m (listToTable m (toTableList m pMax)) := by
        refine ⟨hpMax.1, ?_, ?_, ?_, ?_⟩
        · rw [listToTable_toTableList pMax (Nat.zero_le _)]; exact hpMax.2.1
        · rw [listToTable_toTableList pMax le_rfl]; exact hpMax.2.2.1
        · intro j hj1 hjm; rw [listToTable_toTableList pMax (by omega)]; exact hpMax.2.2.2.1 j hj1 hjm
        · intro i j hij hjm
          rw [listToTable_toTableList pMax (le_trans hij hjm), listToTable_toTableList pMax hjm]
          exact hpMax.2.2.2.2 i j hij hjm
      have hcongr : bMatrix m pMax = bMatrix m (listToTable m (toTableList m pMax)) :=
        bMatrix_congr hpMax hpL_cat fun j hj => (listToTable_toTableList pMax hj).symm
      rw [hcongr]
      exact le_trans (spectralRadius_le_of_checkCWUpperNat hpL_cat hnum hden hcw) hbound
  · rw [← hlag_eq]; exact hmax (lag1Table m) hlag_cat

/-! ### 3. Exact `1 ≤ n ≤ 6` Equality via 59 Compact Integer CW Upper Certificates -/

private def upperCerts3 : List (List ℕ × List ℕ) := [
  ([0, 0, 0, 3], [5, 8, 9])
]

private def upperCerts4 : List (List ℕ × List ℕ) := [
  ([0, 0, 0, 0, 4], [5, 8, 9, 10]),
  ([0, 0, 0, 1, 4], [5, 9, 11, 14]),
  ([0, 0, 0, 2, 4], [10, 15, 21, 31]),
  ([0, 0, 1, 1, 4], [5, 11, 16, 18])
]

private def upperCerts5 : List (List ℕ × List ℕ) := [
  ([0, 0, 0, 0, 0, 5], [5, 8, 9, 9, 10]),
  ([0, 0, 0, 0, 1, 5], [5, 9, 10, 11, 14]),
  ([0, 0, 0, 0, 2, 5], [5, 7, 10, 11, 15]),
  ([0, 0, 0, 0, 3, 5], [5, 7, 8, 11, 16]),
  ([0, 0, 0, 1, 1, 5], [5, 9, 11, 14, 16]),
  ([0, 0, 0, 1, 2, 5], [5, 9, 12, 15, 18]),
  ([0, 0, 0, 1, 3, 5], [5, 10, 12, 18, 26]),
  ([0, 0, 0, 2, 2, 5], [5, 7, 11, 16, 19]),
  ([0, 0, 0, 2, 3, 5], [10, 14, 23, 41, 58]),
  ([0, 0, 1, 1, 1, 5], [5, 11, 16, 18, 19]),
  ([0, 0, 1, 1, 2, 5], [10, 24, 39, 46, 58]),
  ([0, 0, 1, 1, 3, 5], [5, 12, 17, 23, 33]),
  ([0, 0, 1, 2, 2, 5], [5, 12, 23, 32, 36])
]

private def upperCerts6 : List (List ℕ × List ℕ) := [
  ([0, 0, 0, 0, 0, 0, 6], [5, 8, 9, 9, 10, 10]),
  ([0, 0, 0, 0, 0, 1, 6], [5, 8, 10, 11, 11, 13]),
  ([0, 0, 0, 0, 0, 2, 6], [5, 7, 10, 11, 11, 15]),
  ([0, 0, 0, 0, 0, 3, 6], [5, 7, 8, 10, 11, 15]),
  ([0, 0, 0, 0, 0, 4, 6], [5, 7, 8, 9, 11, 16]),
  ([0, 0, 0, 0, 1, 1, 6], [5, 9, 11, 11, 14, 15]),
  ([0, 0, 0, 0, 1, 2, 6], [5, 8, 11, 12, 14, 17]),
  ([0, 0, 0, 0, 1, 3, 6], [5, 8, 10, 12, 15, 18]),
  ([0, 0, 0, 0, 1, 4, 6], [5, 9, 11, 12, 17, 25]),
  ([0, 0, 0, 0, 2, 2, 6], [5, 7, 10, 12, 15, 17]),
  ([0, 0, 0, 0, 2, 3, 6], [5, 7, 10, 12, 16, 19]),
  ([0, 0, 0, 0, 2, 4, 6], [5, 7, 11, 12, 19, 27]),
  ([0, 0, 0, 0, 3, 3, 6], [5, 7, 8, 12, 17, 19]),
  ([0, 0, 0, 0, 3, 4, 6], [5, 7, 8, 12, 21, 29]),
  ([0, 0, 0, 1, 1, 1, 6], [5, 9, 11, 14, 16, 16]),
  ([0, 0, 0, 1, 1, 2, 6], [5, 9, 12, 15, 16, 19]),
  ([0, 0, 0, 1, 1, 3, 6], [5, 10, 12, 18, 20, 26]),
  ([0, 0, 0, 1, 1, 4, 6], [5, 10, 12, 15, 20, 28]),
  ([0, 0, 0, 1, 2, 2, 6], [5, 9, 12, 15, 18, 20]),
  ([0, 0, 0, 1, 2, 3, 6], [10, 18, 25, 35, 43, 53]),
  ([0, 0, 0, 1, 2, 4, 6], [10, 17, 25, 32, 45, 63]),
  ([0, 0, 0, 1, 3, 3, 6], [5, 10, 12, 20, 28, 31]),
  ([0, 0, 0, 1, 3, 4, 6], [10, 21, 25, 42, 70, 98]),
  ([0, 0, 0, 2, 2, 2, 6], [5, 7, 12, 17, 19, 20]),
  ([0, 0, 0, 2, 2, 3, 6], [5, 7, 12, 20, 23, 29]),
  ([0, 0, 0, 2, 2, 4, 6], [5, 7, 12, 17, 23, 33]),
  ([0, 0, 0, 2, 3, 3, 6], [5, 7, 12, 23, 32, 36]),
  ([0, 0, 0, 2, 3, 4, 6], [10, 14, 25, 48, 80, 112]),
  ([0, 0, 1, 1, 1, 1, 6], [5, 11, 16, 18, 19, 20]),
  ([0, 0, 1, 1, 1, 2, 6], [5, 12, 19, 22, 24, 29]),
  ([0, 0, 1, 1, 1, 3, 6], [5, 12, 17, 22, 25, 33]),
  ([0, 0, 1, 1, 1, 4, 6], [5, 12, 17, 19, 24, 34]),
  ([0, 0, 1, 1, 2, 2, 6], [5, 12, 21, 25, 31, 34]),
  ([0, 0, 1, 1, 2, 3, 6], [10, 25, 41, 52, 67, 79]),
  ([0, 0, 1, 1, 2, 4, 6], [50, 126, 227, 267, 395, 552]),
  ([0, 0, 1, 1, 3, 3, 6], [5, 12, 17, 25, 35, 40]),
  ([0, 0, 1, 1, 3, 4, 6], [10, 25, 35, 53, 88, 123]),
  ([0, 0, 1, 2, 2, 2, 6], [5, 12, 24, 33, 37, 39]),
  ([0, 0, 1, 2, 2, 3, 6], [10, 25, 53, 84, 97, 123]),
  ([0, 0, 1, 2, 2, 4, 6], [10, 25, 53, 74, 98, 137]),
  ([0, 0, 1, 2, 3, 3, 6], [10, 25, 52, 94, 132, 147])
]

private lemma check_upper3 : checkAllNonLag1 3 19 10 upperCerts3 = true := by decide
private lemma check_upper4 : checkAllNonLag1 4 22 10 upperCerts4 = true := by decide
private lemma check_upper5 : checkAllNonLag1 5 24 10 upperCerts5 = true := by decide
private lemma check_upper6 : checkAllNonLag1 6 253 100 upperCerts6 = true := by decide

/-- **Main Theorem 3 (Clause 3):** Exact lag-1 optimality `OB_n = 1 + 2 cos(2π / (n + 3))`
for all `1 ≤ n ≤ 6` (uniquely forced for `n ≤ 2`, certified via 59 rational CW bounds for `n = 3..6`). -/
theorem obDet_eq_lag1_le_six :
    ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
      obDet n = 1 + 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 3)) := by
  intro n hn1 hn6
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨pMax, hpMax, hob, _⟩, _⟩ := obDet_eq_max_spectralRadius_and_strictMono 1 le_rfl
    obtain ⟨hlag, heq⟩ := lag1_spectral_formula 1 le_rfl
    rw [hob, bMatrix_congr hpMax hlag (fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simp [hpMax.2.1, lag1Table]
      · simp [hpMax.2.2.1, lag1Table]), heq]
  · obtain ⟨⟨pMax, hpMax, hob, _⟩, _⟩ := obDet_eq_max_spectralRadius_and_strictMono 2 (by omega)
    obtain ⟨hlag, heq⟩ := lag1_spectral_formula 2 (by omega)
    rw [hob, bMatrix_congr hpMax hlag (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp [hpMax.2.1, lag1Table]
      · have h1 := hpMax.2.2.2.1 1 le_rfl (by omega)
        simp [lag1Table]; omega
      · simp [hpMax.2.2.1, lag1Table]), heq]
  · exact obDet_eq_lag1_of_check (by omega) (by omega) (by omega) upperCerts3 check_upper3
      (lag1_ge_of_taylor6 (m := 3) (by omega) (by norm_num))
  · exact obDet_eq_lag1_of_check (by omega) (by omega) (by omega) upperCerts4 check_upper4
      (lag1_ge_of_taylor6 (m := 4) (by omega) (by norm_num))
  · exact obDet_eq_lag1_of_check (by omega) (by omega) (by omega) upperCerts5 check_upper5
      (lag1_ge_of_taylor6 (m := 5) (by omega) (by norm_num))
  · exact obDet_eq_lag1_of_check (by omega) (by omega) (by omega) upperCerts6 check_upper6
      (lag1_ge_of_taylor6 (m := 6) (by omega) (by norm_num))

/-! ### 4. Strict Failure for All `n ≥ 7` and `OB₁₃ > 3` via 7 Integer CW Lower Certificates -/

private def witP7  : List ℕ := [0, 0, 1, 1, 2, 3, 5, 7]
private def witW7  : List ℕ := [400, 1051, 1699, 2360, 3012, 4101, 5662]
private def witP8  : List ℕ := [0, 0, 1, 1, 2, 3, 4, 6, 8]
private def witW8  : List ℕ := [91, 249, 447, 586, 877, 1057, 1463, 2000]
private def witP9  : List ℕ := [0, 0, 1, 1, 2, 3, 4, 5, 7, 9]
private def witW9  : List ℕ := [67, 187, 321, 457, 646, 895, 1099, 1474, 2000]
private def witP10 : List ℕ := [0, 0, 1, 1, 2, 3, 4, 5, 6, 8, 10]
private def witW10 : List ℕ := [11, 32, 58, 81, 123, 163, 229, 276, 371, 500]
private def witP11 : List ℕ := [0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 9, 11]
private def witW11 : List ℕ := [8, 23, 41, 60, 90, 127, 171, 233, 282, 373, 500]
private def witP12 : List ℕ := [0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12]
private def witW12 : List ℕ := [5, 16, 29, 43, 66, 92, 132, 174, 237, 284, 374, 500]
private def witP13 : List ℕ := [0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13]
private def witW13 : List ℕ := [15, 46, 83, 124, 190, 275, 388, 541, 712, 958, 1147, 1502, 2000]

private lemma check_lower7  : checkIsCatalanNat 7  witP7  && checkCWLowerNat 7  21  8  witP7  witW7  = true := by decide
private lemma check_lower8  : checkIsCatalanNat 8  witP8  && checkCWLowerNat 8  100 37 witP8  witW8  = true := by decide
private lemma check_lower9  : checkIsCatalanNat 9  witP9  && checkCWLowerNat 9  119 43 witP9  witW9  = true := by decide
private lemma check_lower10 : checkIsCatalanNat 10 witP10 && checkCWLowerNat 10 110 39 witP10 witW10 = true := by decide
private lemma check_lower11 : checkIsCatalanNat 11 witP11 && checkCWLowerNat 11 106 37 witP11 witW11 = true := by decide
private lemma check_lower12 : checkIsCatalanNat 12 witP12 && checkCWLowerNat 12 119 41 witP12 witW12 = true := by decide
private lemma check_lower13 : checkIsCatalanNat 13 witP13 && checkCWLowerNat 13 3   1  witP13 witW13 = true := by decide

private lemma obDet_gt_of_lower_check {n num den : ℕ} {pL wL : List ℕ} (hden : 0 < den)
    (hchk : checkIsCatalanNat n pL && checkCWLowerNat n num den pL wL = true) :
    (num : ℝ) / (den : ℝ) < obDet n := by
  simp only [Bool.and_eq_true] at hchk
  have hp := isCatalanTable_of_checkIsCatalanNat hchk.1
  have hlt := lt_spectralRadius_of_checkCWLowerNat hp hden hchk.2
  exact lt_of_lt_of_le hlt (spectralRadius_bMatrix_le_obDet hp)

/-- **Main Theorem 3 (Clause 5):** Strict crossing `3 < OB₁₃` via the explicit integer CW witness. -/
theorem three_lt_obDet_thirteen : (3 : ℝ) < obDet 13 := by
  have h := obDet_gt_of_lower_check (by omega) check_lower13
  norm_num at h
  exact h

/-- **Main Theorem 3 (Clause 4):** Strict failure of Meng's lag-1 formula for all `n ≥ 7`. -/
theorem obDet_gt_lag1_ge_seven :
    ∀ n : ℕ, 7 ≤ n →
      1 + 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 3)) < obDet n := by
  intro n hn7
  by_cases h13 : 13 ≤ n
  · have hlt3 : 1 + 2 * Real.cos (2 * Real.pi / ((n : ℝ) + 3)) < 3 := lag1_lt_three (by omega)
    have hob13 : (3 : ℝ) < obDet 13 := three_lt_obDet_thirteen
    by_cases heq : n = 13
    · subst heq; linarith
    · exact lt_trans (lt_trans hlt3 hob13) (obDet_strictMono (by omega) (by omega))
  · have hcases : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := obDet_gt_of_lower_check (by omega) check_lower7
      have h2 := lag1_lt_of_taylor4 (n := 7) (by omega) (r := (21 : ℝ) / 8) (by norm_num)
      norm_num at h1; linarith
    · have h1 := obDet_gt_of_lower_check (by omega) check_lower8
      have h2 := lag1_lt_of_taylor4 (n := 8) (by omega) (r := (100 : ℝ) / 37) (by norm_num)
      norm_num at h1; linarith
    · have h1 := obDet_gt_of_lower_check (by omega) check_lower9
      have h2 := lag1_lt_of_taylor4 (n := 9) (by omega) (r := (119 : ℝ) / 43) (by norm_num)
      norm_num at h1; linarith
    · have h1 := obDet_gt_of_lower_check (by omega) check_lower10
      have h2 := lag1_lt_of_taylor4 (n := 10) (by omega) (r := (110 : ℝ) / 39) (by norm_num)
      norm_num at h1; linarith
    · have h1 := obDet_gt_of_lower_check (by omega) check_lower11
      have h2 := lag1_lt_of_taylor4 (n := 11) (by omega) (r := (106 : ℝ) / 37) (by norm_num)
      norm_num at h1; linarith
    · have h1 := obDet_gt_of_lower_check (by omega) check_lower12
      have h2 := lag1_lt_of_taylor4 (n := 12) (by omega) (r := (119 : ℝ) / 41) (by norm_num)
      norm_num at h1; linarith

/-- Complete assembly of `MainTheorem3Spec` from Modules 8 and 9. -/
theorem mainTheorem3_proved : MainTheorem3Spec :=
  ⟨obDet_eq_max_spectralRadius_and_strictMono,
   lag1_spectral_formula,
   obDet_eq_lag1_le_six,
   obDet_gt_lag1_ge_seven,
   three_lt_obDet_thirteen⟩

end MultislopeSki

end
