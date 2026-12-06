/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

/-!
# Uniform sampling of a homomorphism fiber

Let `f : G →+ H` be a homomorphism of finite abelian groups and let `s : H → G` be any
right inverse. Shifting the equation `f x = y` by a uniform `r : G`, applying `s` to
`y - f r`, and shifting back produces a uniform point of the fiber over `y`. Moreover,
this point is independent of the shifted target `y - f r` revealed to the section.
The section need not be additive: the argument is a bijective change of variables.

The joint law below represents a uniform fiber point as `x₀ + k`, where `f x₀ = y`
and `k` is uniform in the kernel. Its explicit product form can be mapped or bound
to any experiment that observes both the shifted target and the resulting solution.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_shifted_section`: exact joint law of the
  shifted target and solution, with no linearity assumption on the section.
-/

public section

namespace Cslib.Probability.PMF

open Classical

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]

/-- A uniform shift makes the solution uniform in the target fiber and independent of the
shifted target. The right inverse `s` may be nonlinear. The point `x₀` can be any solution,
so the right-hand side does not depend on the section. -/
theorem uniformOfFintype_map_shifted_section (f : G →+ H) (s : H → G)
    (hs : Function.RightInverse s f) (y : H) (x₀ : G) (hx₀ : f x₀ = y) :
    (uniformOfFintype G).map (fun r => (y - f r, s (y - f r) + r)) =
      (uniformOfFintype H).bind fun z =>
        (uniformOfFintype f.ker).map fun k => (z, x₀ + k.val) := by
  let e : G ≃ H × f.ker :=
    { toFun := fun r =>
        (y - f r, ⟨s (y - f r) + r - x₀, by
          change f (s (y - f r) + r - x₀) = 0
          rw [map_sub, map_add, hs, hx₀]
          abel⟩)
      invFun := fun p => p.2.val + x₀ - s p.1
      left_inv := by
        intro r
        dsimp
        abel
      right_inv := by
        rintro ⟨z, k⟩
        have hk : f k.val = 0 := k.property
        have ht : y - f (k.val + x₀ - s z) = z := by
          rw [map_sub, map_add, hs, hx₀, hk]
          abel
        apply Prod.ext
        · exact ht
        · apply Subtype.ext
          change s (y - f (k.val + x₀ - s z)) + (k.val + x₀ - s z) - x₀ = k.val
          rw [ht]
          abel }
  rw [uniformOfFintype_bind_map,
    ← uniformOfFintype_map_equiv e, _root_.PMF.map_comp]
  congr 1
  funext r
  apply Prod.ext rfl
  change s (y - f r) + r = x₀ + (s (y - f r) + r - x₀)
  abel

end Cslib.Probability.PMF
