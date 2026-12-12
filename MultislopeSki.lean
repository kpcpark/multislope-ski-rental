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
public import MultislopeSki.Master

/-!
# MultislopeSki

Thin zero-declaration root barrel importing all 13 acyclic Lean 4.36.0 modules for
*Multislope Ski Rental and Finite-Universe Online Bidding: Randomized Convergence Rate,
Level-Bidding Characterization, and Spectral Structure* (`arXiv:2612.13287v1`).
All proof-free definitions and top-level `: Prop` specifications live in
`MultislopeSki/Statement.lean`, and all top-level proofs are assembled in
`MultislopeSki/Master.lean` (`multislopeSki_master`).
-/
