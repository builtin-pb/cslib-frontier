/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic

/-!
# Key-size bounds of programmable PRFs

The performance bullets of Section 5 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025]
bound the size of a normal (master) key and of a programmed key. Here a key's size is the length of
its encoding, the same encoding under which `Cslib.Crypto.ProgrammablePRF.IsPPT` certifies the
algorithms, and the bounds are explicit functions of the security parameter that hold for every
key the algorithms can output.

## Main definitions

* `Cslib.Crypto.ProgrammablePRF.KeySizeBounded`: every master key in the support of `gen n` has
  encoded length at most `masterBound n`, and every programmed key in the support of
  `prog n msk x v`, for such a master key, a valid point `x` and a value `v` of `outLen n` bits,
  has encoded length at most `progBound n`.

Section 4.1 of the paper puts no size condition on keys, and without one its definitions are met
on domains of polynomial size by a truth table (see the module docstring of
`CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`); the constructions of Section 5 are
interesting for their short programmed keys. Running times are not bounded here; the library
states only that the algorithms are strict PPT (`Cslib.Crypto.ProgrammablePRF.IsPPT`).

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Sections 4.1, 5.1 and
  5.2: the syntax, and the key-size bullets of Figure 2 on GGM, Theorem 5.3 and Corollary 5.4.
-/

public section

namespace Cslib.Crypto.ProgrammablePRF

open Probability

variable {MasterKey ProgKey : Type}

/-- **Key-size bounds** of a programmable PRF under the encodings `encMasterKey` and `encProgKey`
(the "normal key" and "programmed key" bullets of [GhoshalZhouShiPeng2025], Section 5): at every
security parameter `n`, every master key that `gen n` can output has encoded length at most
`masterBound n`, and every programmed key that `prog n msk x v` can output, for such a master key
`msk`, a valid point `x` and a value `v` of `outLen n` bits, has encoded length at most
`progBound n`. -/
structure KeySizeBounded (encMasterKey : MasterKey ↪ List Bool) (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) (masterBound progBound : ℕ → ℕ) : Prop where
  /-- Every master key that `gen n` can output has encoded length at most `masterBound n`. -/
  master : ∀ n, ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
    (encMasterKey msk).length ≤ masterBound n
  /-- Every programmed key that `prog n msk x v` can output, for a master key that `gen n` can
  output, a valid point `x` and a value `v` of `outLen n` bits, has encoded length at most
  `progBound n`. -/
  programmed : ∀ n, ∀ msk ∈ (ProbComp.eval (P.gen n)).support, ∀ x v, P.valid n x = true →
    v.length = P.outLen n → ∀ sk ∈ (ProbComp.eval (P.prog n msk x v)).support,
      (encProgKey sk).length ≤ progBound n

end Cslib.Crypto.ProgrammablePRF
