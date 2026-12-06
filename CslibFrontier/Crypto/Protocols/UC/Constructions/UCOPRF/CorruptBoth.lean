/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sim
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.RealUnified

/-!
# Exact Both-Corrupted Black-Box Execution Equality for Hashed-DH (`2HashDH`) UC OPRF

This module provides the fixed both-corrupted (`C = {0, 1}`) specialization of
`Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprf_of_serverCorrupt` (`RealUnified.lean`),
establishing exact black-box execution equality between `oprfReal F gen outBits` and
`(foprf gen outBits).toProtocol` with ideal-side simulator `oprfSim F outBits` in the typed pull
and programmable-RO model:

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprf_corruptBoth`:
  `(exec (oprfReal F gen outBits) A {0, 1} Z κ z).eval =`
  `(exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) {0, 1} Z κ z).eval`.

This exact fixed-corruption (`C = {0, 1}`) execution equality is an original lemma for the
local typed pull and programmable-RO model: it quantifies over every typed adversary `A` and
establishes the output-law equality component of black-box dummy-adversary emulation (while honest-
server Gap-CDH / one-more gap Diffie–Hellman reductions for `C = ∅` and `C = {1}` and strict
machine PPT execution remain tracked in `#8377`, `#5293`, and `#6043`; background: [Canetti2020],
Feb 11, 2020 revision).

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprf_corruptBoth`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, Feb 11, 2020
  revision): Sections 4.3.1–4.3.2 (dummy adversary and black-box simulation), Section 4.4
  (variants including perfect emulation), and Section 6.1 (universal composition), cited as
  background for the original fixed-corruption lemma specialized here in the local model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-- **Exact both-corrupted execution equality (`C = {0, 1}`):** exact equality of the
environment-output law (`(exec ...).eval`) between `oprfReal F gen outBits` and the ideal execution
of `foprf gen outBits` under `compSim (oprfSim F outBits) A` in the typed pull and
programmable-RO model, quantified over every typed adversary `A` (establishing the equality
component of black-box simulation for `C = {0, 1}`, while strict machine PPT remains open in
`#6043`). -/
theorem eval_exec_oprf_corruptBoth (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (oprfReal F gen outBits) A {0, 1} Z κ z).eval =
      (exec (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A) {0, 1} Z κ z).eval :=
  eval_exec_oprf_of_serverCorrupt F gen outBits A (by decide) Z κ z

end Cslib.Crypto.Protocols.UC.OPRF
