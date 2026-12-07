/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Probability.BallsIntoBins

set_option linter.privateModule false

/-!
# Checked tests for balls into bins

Exercises `CslibFrontier.Probability.BallsIntoBins` as a client: a balanced map has load deficit
zero, so choosing a uniform bin and then a uniform ball in it is exactly choosing a uniform ball;
and for eight balls in two bins the averaged load deficit is at most `√(2/8)/2 = 1/4`.
-/

namespace CslibFrontierTests.Probability.BallsIntoBins

open Cslib.Probability Cslib.Probability.BallsIntoBins
open scoped NNReal

/-- Four balls into two bins by parity. -/
private def parity (r : Fin 4) : Fin 2 := ⟨r.val % 2, Nat.mod_lt _ (by norm_num)⟩

private theorem load_parity (c : Fin 2) : load parity c = 2 := by
  revert c; decide

private theorem loadDeficit_parity : loadDeficit parity = 0 := by
  simp only [loadDeficit, load_parity, Fintype.card_fin]
  norm_num

/-- With a balanced map the two ways of choosing a ball coincide. -/
example : CloseTo (binFirst parity) (ballFirst parity) 0 := by
  simpa [loadDeficit_parity] using closeTo_binFirst_ballFirst parity

/-- Eight balls into two bins: averaged over the `2 ^ 8` maps, the load deficit is at most
`√(2/8)/2 = 1/4`. -/
example : ∑ F : Fin 8 → Fin 2, (loadDeficit F : ℝ) ≤ 2 ^ 8 * (1 / 4) := by
  have h := sum_loadDeficit_le (R := Fin 8) (C := Fin 2)
  have hsqrt : Real.sqrt ((2 : ℝ) / 8) = 1 / 2 := by
    rw [show (2 : ℝ) / 8 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, hsqrt] at h
  linarith

end CslibFrontierTests.Probability.BallsIntoBins
