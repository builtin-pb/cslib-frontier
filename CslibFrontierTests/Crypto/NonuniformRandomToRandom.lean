/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString.List

set_option linter.privateModule false

/-!
# Checked tests for random-to-random families against distinguishers with advice

Exercises `CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom` as a client. The XOR
family `f_Δ(v) = v ⊕ Δ` of Definition 4.2 meets the per-member form with error `0`
(`xorFamily_nonuniformRandomToRandom`), because `u ⊕ Δ` is uniform when `u` is, so the notion is
not contradictory; through the bridge this gives the chosen-member form, which `xorFamily` meets
by `xorFamily_randomToRandom`. A family whose every member returns the word `[false]` fails it at
error `0` on one-bit words (`not_nonuniformRandomToRandom_constFalseFamily`), so it does not hold
trivially: at `δ = 0` the notion is nonuniform indistinguishability of `f(U)` and `U`, and a fixed
word is distinguishable from a uniform one.
-/

namespace CslibFrontierTests.Crypto.NonuniformRandomToRandom

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal

/-- **The XOR family is `0`-random-to-random against distinguishers with advice**: for every
member `Δ`, `u ⊕ Δ` is uniform when `u` is, so every test has advantage `0`. -/
theorem xorFamily_nonuniformRandomToRandom (outLen : ℕ → ℕ) :
    (xorFamily outLen).NonuniformRandomToRandom encBits outLen 0 := by
  intro member _ advice _ test _
  refine ⟨0, negligible_zero, fun n => le_of_eq ?_⟩
  have h : ProbComp.eval (BitString.sampleList (outLen n) >>= (xorFamily outLen).apply n (member n))
      = BitString.uniformList (outLen n) := by
    simp only [xorFamily, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    exact (PMF.bind_pure_comp _ _).trans (BitString.uniformList_map_listXor (outLen n) (member n))
  rw [h, Game.advantage_self]
  simp

/-- The bridge applied to the XOR family gives the chosen-member form, which
`xorFamily_randomToRandom` proves directly. -/
example (outLen : ℕ → ℕ) : (xorFamily outLen).RandomToRandom encBits outLen 0 :=
  (xorFamily_nonuniformRandomToRandom outLen).randomToRandom

/-- A family with one member, which returns `[false]` on every word. -/
private def constFalseFamily : FunctionFamily Unit := ⟨fun _ _ _ => pure [false]⟩

/-- **`NonuniformRandomToRandom` fails for the constant family `constFalseFamily`** on one-bit
words at error `0`: its output is the fixed word `[false]`, which a test distinguishes from a
uniform bit. -/
theorem not_nonuniformRandomToRandom_constFalseFamily :
    ¬ constFalseFamily.NonuniformRandomToRandom encUnit (fun _ => 1) 0 := by
  intro h
  have hfixed : (fun n => ProbComp.eval
      (BitString.sampleList 1 >>= constFalseFamily.apply n ())) = fun _ => PMF.pure [false] := by
    funext n
    simp only [constFalseFamily, BitString.eval_sampleList, bind_pure_comp, ProbComp.eval_map]
    exact PMF.map_const _ _
  have hind := FunctionFamily.nonuniformRandomToRandom_zero_iff.mp h (fun _ => ())
    (PolynomiallyBounded.const _)
  rw [hfixed] at hind
  exact not_nonuniformlyIndistinguishable_pure_uniformList (fun _ => [false])
    (.of_forall fun _ => le_rfl) hind

end CslibFrontierTests.Crypto.NonuniformRandomToRandom
