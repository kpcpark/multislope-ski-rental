module

public import Lean
public import MultislopeSki

/-!
Fail-closed `.olean` isolation, dual-tier axiom/computability, compiler-override, and
specification-lock audit for `MultislopeSki` (Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `MultislopeSki.Statement` `.olean` isolation check:**
   imports `MultislopeSki.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `MultislopeSki.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `MultislopeSki.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & headline specification theorems in `MultislopeSki/Master.lean`
   and every top-level `: Prop` specification in `MultislopeSki/Statement.lean`.
2. **Tier 1a — Computable real/specification definitions (`!isNoncomputable && !isUnsafe`,
   standard `{propext, Classical.choice, Quot.sound}`):** covers all 28 exported computable
   specification predicates, real-valued matrix/witness definitions, and vector adapters
   whose Mathlib `ℝ` types touch `Classical.choice`.
3. **Tier 1b — Choice-free discrete computable definitions (`!isNoncomputable && !isUnsafe`,
   strictly `{propext, Quot.sound}` — zero `Classical.choice`):** covers all 18 pure
   `ℕ`/`List`/`Bool` Catalan table, successor, tree-depth, and exact integer Collatz–Wielandt
   verification definitions across `MultislopeSki/Statement.lean` and `MultislopeSki/DetOBCerts.lean`.
4. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   92 headline and principal theorems spanning all 12 proof modules.
5. **Tier 3 — Fail-closed compiler-override & `unsafe` source guard:**
   scans `MultislopeSki.lean` and all 13 `.lean` files in `MultislopeSki/` (14 total)
   after stripping nested block/line comments, string literals, raw strings, and char literals
   (keeping `«...»` guillemets atomic), failing closed if any `unsafe`, `implemented_by`,
   `csimp`, or attribute `implemented_by`/`extern`/`csimp` appears.
-/

section StatementLocks

example : MultislopeSki.MainTheorem1Spec :=
  MultislopeSki.mainTheorem1Spec

example : MultislopeSki.MainTheorem2Spec :=
  MultislopeSki.mainTheorem2Spec

example : MultislopeSki.MainTheorem3Spec :=
  MultislopeSki.mainTheorem3Spec

example : MultislopeSki.MainTheorem4Spec :=
  MultislopeSki.mainTheorem4Spec

example : MultislopeSki.NonVacuitySpec :=
  MultislopeSki.nonVacuitySpec

example :
    MultislopeSki.MainTheorem1Spec ∧ MultislopeSki.MainTheorem2Spec ∧
      MultislopeSki.MainTheorem3Spec ∧ MultislopeSki.MainTheorem4Spec ∧
      MultislopeSki.NonVacuitySpec :=
  MultislopeSki.multislopeSki_master

end StatementLocks

meta section

namespace AuditHelpers

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "MultislopeSki" || s.startsWith "MultislopeSki."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: MultislopeSki.Statement .olean Isolation Check ==="
  let stmtMod : Name := `MultislopeSki.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable defs over ℝ / Mathlib Prop specs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `MultislopeSki.MSSRInstance.Valid,
    `MultislopeSki.Schedule.Valid,
    `MultislopeSki.RandSchedule.Valid,
    `MultislopeSki.IsRandCompetitive,
    `MultislopeSki.PowerDownInstance.roundTrip,
    `MultislopeSki.PowerDownInstance.Valid,
    `MultislopeSki.IsRandPDCompetitive,
    `MultislopeSki.OBUniverse.Valid,
    `MultislopeSki.ValidOBBids,
    `MultislopeSki.IsDetOBCompetitive,
    `MultislopeSki.RandOBStrat.Valid,
    `MultislopeSki.IsRandOBCompetitive,
    `MultislopeSki.IsDAGUnitFlow,
    `MultislopeSki.lbStepsValid,
    `MultislopeSki.RandLBStrat.Valid,
    `MultislopeSki.IsRandLBCompetitive,
    `MultislopeSki.ancestorHit,
    `MultislopeSki.bMatrix,
    `MultislopeSki.cMatrix,
    `MultislopeSki.cwVec7,
    `MultislopeSki.classicalSkiInst,
    `MultislopeSki.univ12,
    `MultislopeSki.MainTheorem1Spec,
    `MultislopeSki.MainTheorem2Spec,
    `MultislopeSki.MainTheorem3Spec,
    `MultislopeSki.MainTheorem4Spec,
    `MultislopeSki.NonVacuitySpec,
    `MultislopeSki.listToVec
  ]
  IO.println "=== Tier 1a: Computable Real/Spec Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free discrete computable defs (strictly [propext, Quot.sound], zero Classical.choice)
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]
  let tier1bTargets : List Name := [
    -- Statement.lean discrete Catalan & tree-depth functions
    `MultislopeSki.IsCatalanTable,
    `MultislopeSki.catalanQScan,
    `MultislopeSki.catalanQ,
    `MultislopeSki.catalanDepthAux,
    `MultislopeSki.catalanDepth,
    `MultislopeSki.lag1Table,
    `MultislopeSki.constLagTable,
    `MultislopeSki.tableWitness7,
    -- DetOBCerts.lean pure ℕ/Bool Collatz–Wielandt & Catalan enumeration engine
    `MultislopeSki.listToTable,
    `MultislopeSki.toTableList,
    `MultislopeSki.bAncSumNat,
    `MultislopeSki.bRowNat,
    `MultislopeSki.checkCWUpperNat,
    `MultislopeSki.checkCWLowerNat,
    `MultislopeSki.checkIsCatalanNat,
    `MultislopeSki.enumCatalanAux,
    `MultislopeSki.enumCatalan,
    `MultislopeSki.checkAllNonLag1
  ]
  IO.println "=== Tier 1b: Choice-Free Discrete Computable Defs (strictly [propext, Quot.sound], zero Classical.choice) ==="
  for userNm in tier1bTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} axioms outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 12 proof modules
  let tier2Targets : List Name := [
    -- Master (7 headline spec & summary theorems)
    `MultislopeSki.mainTheorem1Spec,
    `MultislopeSki.mainTheorem2Spec,
    `MultislopeSki.mainTheorem3Spec,
    `MultislopeSki.mainTheorem4Spec,
    `MultislopeSki.nonVacuitySpec,
    `MultislopeSki.multislopeSki_master,
    `MultislopeSki.multislopeSki_randomized_rate_all,
    -- Base
    `MultislopeSki.optCost_le_algCost,
    `MultislopeSki.optCost_le_randAlgCost,
    `MultislopeSki.one_le_of_isRandCompetitive,
    `MultislopeSki.scaleSepInst_valid,
    `MultislopeSki.scaleSep_pointwise_embedding,
    `MultislopeSki.obRandUniv_le_scaleSep_cRandInst,
    `MultislopeSki.obRand_le_vRand_of_bddAbove,
    `MultislopeSki.EssentialHull.exists,
    `MultislopeSki.EssentialHull.algCost_targetSchedule_le,
    `MultislopeSki.EssentialHull.algCost_targetSchedule_eq_opt_of_lt_L1,
    -- RandS2
    `MultislopeSki.exp_div_one_add_le,
    `MultislopeSki.heavyBlocks_card_bound,
    `MultislopeSki.heavyBlocks_cover_of_heavy,
    `MultislopeSki.abel_sum_diff,
    `MultislopeSki.sum_phases_le_micro_sum,
    `MultislopeSki.strategy2_abel_bound,
    `MultislopeSki.strategy2_exists_and_bound,
    -- RandUpper
    `MultislopeSki.mixHalfSchedule_valid,
    `MultislopeSki.discrete_gap_saving,
    `MultislopeSki.strategy1_exists_and_bound,
    `MultislopeSki.mainThm1_upper_small_n,
    `MultislopeSki.mainThm1_upper_large_n,
    `MultislopeSki.mainThm1_upper_pointwise,
    `MultislopeSki.vRand_le_upper,
    `MultislopeSki.obRand_le_vRand,
    -- RandLower
    `MultislopeSki.exp_sub_one_ge_quad,
    `MultislopeSki.quartic_step_ineq,
    `MultislopeSki.dualWeight_nonneg,
    `MultislopeSki.sum_dualWeight_div_geom,
    `MultislopeSki.geom_ob_dual_lower_aux,
    `MultislopeSki.sum_dualWeight_bounds,
    `MultislopeSki.mainThm1_lower_ob_large_n,
    `MultislopeSki.mainThm1_lower_ob_yao,
    `MultislopeSki.mainThm1_lower_mssr_yao,
    `MultislopeSki.obRand_ge_lower,
    -- RandChar
    `MultislopeSki.y_le_lbCost,
    `MultislopeSki.wRandUniv_le_extension,
    `MultislopeSki.algCost_schedOfLB_le,
    `MultislopeSki.cRandInst_le_wRandUniv,
    `MultislopeSki.wRandUniv_le_scaleSep_cRandInst,
    `MultislopeSki.exists_mssr_ge_wRandUniv_sub,
    `MultislopeSki.cRandInst_le_wRand,
    `MultislopeSki.vRand_eq_wRand,
    -- RandCharExt
    `MultislopeSki.wRandUniv_one_eq,
    `MultislopeSki.wRand_one,
    `MultislopeSki.vRand_one,
    `MultislopeSki.pdRand_eq_vRand,
    -- RandOBLP
    `MultislopeSki.obDAGDualVal_le_obRandUniv,
    `MultislopeSki.obDAGLPVal_le_obRandUniv,
    `MultislopeSki.obRandUniv_le_obDAGLPVal,
    `MultislopeSki.obDAGLPVal_le_obDAGDualVal,
    `MultislopeSki.obRandUniv_eq_dagLP_and_dual,
    `MultislopeSki.obRand_one,
    `MultislopeSki.obRandUniv_two_eq,
    `MultislopeSki.obRand_two,
    `MultislopeSki.univGeom3_valid_and_eq,
    `MultislopeSki.univNonGeom3_valid_and_eq,
    -- DetOBSpec
    `MultislopeSki.bMatrix_primitive,
    `MultislopeSki.bMatrix_perron_exists,
    `MultislopeSki.exists_catalan_ext_strict,
    `MultislopeSki.lag1_spectral_formula,
    `MultislopeSki.exists_univ_ge_spectralRadius,
    `MultislopeSki.obDetUniv_le_of_spectral_bound,
    `MultislopeSki.obDet_eq_max_spectralRadius_and_strictMono,
    -- DetOBCerts
    `MultislopeSki.spectralRadius_le_of_checkCWUpperNat,
    `MultislopeSki.lt_spectralRadius_of_checkCWLowerNat,
    `MultislopeSki.obDet_eq_lag1_le_six,
    `MultislopeSki.three_lt_obDet_thirteen,
    `MultislopeSki.obDet_gt_lag1_ge_seven,
    `MultislopeSki.mainTheorem3_proved,
    -- DetStructure
    `MultislopeSki.bMatrix_tree_depth_bound,
    `MultislopeSki.cMatrix_tree_depth_bound,
    `MultislopeSki.cMatrix_primitive,
    `MultislopeSki.cMatrix_perron_exists,
    `MultislopeSki.mMatrixB_elimination_and_radius,
    `MultislopeSki.mMatrixC_elimination_and_radius,
    `MultislopeSki.constLagTable_spectralRadius_le_exp,
    `MultislopeSki.constLagTable_spectral_gap,
    `MultislopeSki.mainTheorem4_proved,
    -- NonVacuity
    `MultislopeSki.nonVacuity_NV1,
    `MultislopeSki.nonVacuity_NV2,
    `MultislopeSki.nonVacuity_NV3,
    `MultislopeSki.nonVacuity_NV4,
    `MultislopeSki.nonVacuity_NV5,
    `MultislopeSki.nonVacuity_proved
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 12 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override & unsafe source guard across all 14 exported .lean files
  IO.println "=== Tier 3: Exported .lean Compiler-Override & Unsafe Source Guard ==="
  let pkgDir : System.FilePath := "MultislopeSki"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["MultislopeSki.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 14 then
    violations := violations.push
      s!"[Tier 3] expected exactly 14 exported .lean files (13 modules + thin barrel), found {leanFiles.size}"
  let forbiddenIdents : List String := ["unsafe", "implemented_by", "csimp"]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe / implemented_by / extern / csimp)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable real/spec defs, std axioms), Tier 1b ({tier1bTargets.length} choice-free discrete defs, [propext, Quot.sound]), Tier 2 ({tier2Targets.length} principal theorems across 12 proof modules), Tier 3 ({leanFiles.size} exported .lean files clean)."
