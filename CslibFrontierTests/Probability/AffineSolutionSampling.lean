/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.AffineSolutionSampling
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod

/-!
# Affine sampling distribution clients

The projection from two field coordinates to the first admits the nonlinear section
`y ↦ (y, y²)`. Over `ZMod 3`, the sampled free coordinate is uniform despite this
nonlinearity, and the joint law keeps the shifted target independent of the solution.
A fixed zero shift distinguishes two sections, so the uniform-shift condition matters.
A nonsurjective zero system retains pure failure, even for its consistent zero target.
-/

namespace Cslib.LinearAlgebra.AffineSolutionDistributionTests

open Classical
open Cslib.Probability

variable {K : Type*} [Field K]

private def projection : (K × K) →ₗ[K] K := LinearMap.fst K K K

private def sectionSolver (g : K → K) : AffineSolutionSolver (projection (K := K)) where
  solve y := some (y, g y)
  map_eq_of_solve_eq_some := by
    intro y x h
    cases Option.some.inj h
    rfl
  solve_eq_none_iff_not_surjective _ := by
    simp only [Option.some_ne_none, false_iff, not_not]
    exact fun y => ⟨(y, g y), rfl⟩

private def rejectSolver : AffineSolutionSolver (0 : K →ₗ[K] K) where
  solve _ := none
  map_eq_of_solve_eq_some := by simp
  solve_eq_none_iff_not_surjective _ := by
    constructor
    · intro _ hsurj
      obtain ⟨x, hx⟩ := hsurj 1
      simpa using hx
    · intro _
      rfl

-- The section in the distribution client is genuinely nonlinear.
example : (((1 + 1 : ZMod 3), (1 + 1 : ZMod 3) ^ 2) : ZMod 3 × ZMod 3) ≠
    ((1, (1 : ZMod 3) ^ 2) + (1, (1 : ZMod 3) ^ 2)) := by
  decide +kernel

-- An arbitrary section has the exact product law, without an additivity hypothesis.
example [Fintype K] (g : K → K) (y : K) :
    (PMF.uniformOfFintype (K × K)).map
        (fun r => (y - r.1, (sectionSolver g).sampleSolution y r)) =
      (PMF.uniformOfFintype K).bind fun z =>
        (PMF.uniformOfFintype (projection (K := K)).toAddMonoidHom.ker).map
          fun k => (z, some ((y, 0) + k.val)) :=
  (sectionSolver g).uniformOfFintype_map_target_sampleSolution
    (fun z => ⟨(z, 0), rfl⟩) y (y, 0) rfl

-- The nonlinear solver really produces the ordinary uniform law on the free coordinate.
example (y : ZMod 3) :
    (PMF.uniformOfFintype (ZMod 3 × ZMod 3)).map
        ((sectionSolver (fun v => v ^ 2)).sampleSolution y) =
      (PMF.uniformOfFintype (ZMod 3)).map (fun z => some (y, z)) := by
  calc
    _ = (PMF.uniformOfFintype (ZMod 3 × ZMod 3)).map
        ((sectionSolver (fun _ => 0)).sampleSolution y) :=
      AffineSolutionSolver.uniformOfFintype_map_sampleSolution_eq _ _ y
    _ = _ := by
      rw [← PMF.uniformOfFintype_prod_map_snd (α := ZMod 3) (β := ZMod 3), PMF.map_comp]
      congr 1
      funext r
      simp [AffineSolutionSolver.sampleSolution, sectionSolver, projection]

-- The same conclusion would be false for a deterministic zero shift.
example : (sectionSolver (K := ZMod 3) (fun v => v ^ 2)).sampleSolution 1 0 ≠
    (sectionSolver (K := ZMod 3) (fun _ => 0)).sampleSolution 1 0 := by
  decide +kernel

-- A consistent target is still rejected when the system is not surjective.
example : (PMF.uniformOfFintype (ZMod 3)).map
    ((rejectSolver (K := ZMod 3)).sampleSolution 0) = PMF.pure none := by
  simp [AffineSolutionSolver.sampleSolution, rejectSolver, PMF.map_const]

end Cslib.LinearAlgebra.AffineSolutionDistributionTests
