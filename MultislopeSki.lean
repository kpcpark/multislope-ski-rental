import MultislopeSki.Statement
import MultislopeSki.Base
import MultislopeSki.RandS2
import MultislopeSki.RandUpper
import MultislopeSki.RandLower
import MultislopeSki.RandChar
import MultislopeSki.RandCharExt
import MultislopeSki.RandOBLP
import MultislopeSki.DetOBSpec
import MultislopeSki.DetOBCerts
import MultislopeSki.DetStructure
import MultislopeSki.NonVacuity
import MultislopeSki.Master

/-!
# MultislopeSki

Thin zero-declaration root barrel importing all 13 acyclic Lean 4.36.0 modules for
*Multislope Ski Rental and Finite-Universe Online Bidding: Randomized Convergence Rate,
Level-Bidding Characterization, and Spectral Structure* (`arXiv:2612.13287v1`).
All proof-free definitions and top-level `: Prop` specifications live in
`MultislopeSki/Statement.lean`, and all top-level proofs are assembled in
`MultislopeSki/Master.lean` (`multislopeSki_master`).
-/
