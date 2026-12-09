/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPrivacy
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Checked tests for the parallel construction of Theorem 5.3

Exercises `CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel`,
`…ParallelCorrect` and `…ParallelPrivacy` as a client with a satisfying instance of every
hypothesis of `parallel_programmingCorrect` and `parallel_generalFunctionalProgPrivate`.

The one-bit scheme `pointBit` and its efficiency, correctness and privacy proofs are those of
`CslibFrontierTests.Crypto.ProgrammablePRF`, where they are private; they are repeated here only
as the instance of Theorem 5.3's hypotheses. Theorem 5.3 then gives `parallel pointBit outLen`
programming correctness and general functional programming privacy with δ-loss `0` for every
polynomial-time `outLen`. The scheme `failAtFalse` of the same test, whose `Prog` fails at the
target value `[false]`, shows that programming Figure 7 fails exactly when programming a copy
does.
-/

namespace CslibFrontierTests.Crypto.ProgrammablePRFParallel

open Cslib Cslib.Crypto Cslib.Crypto.ProgrammablePRF Probability Turing.MultiTapeTM
open scoped NNReal

/-- One-bit programmable PRF on the one-point domain `{[]}`: the master key is a uniform one-bit
word that evaluation returns; programming returns the target value, whose first bit programmed
evaluation returns. -/
private noncomputable def pointBit : ProgrammablePRF (List Bool) (List Bool) where
  valid _ x := x.isEmpty
  outLen _ := 1
  gen _ := BitString.sampleList 1
  eval _ msk _ := msk
  prog _ _ _ v := pure (some v)
  peval _ sk _ := [sk.headD false]
  eval_length _ _ hmsk _ _ := by
    simp only [BitString.eval_sampleList] at hmsk
    exact BitString.length_of_mem_support_uniformList hmsk
  peval_length _ _ _ _ := rfl

private theorem pointBit_isPPT : pointBit.IsPPT encBits encBits where
  valid := by
    change ComputableInPolyTime (fun input : ℕ × List Bool => input.2.isEmpty) _ _
    fun_prop
  gen := by
    change IsPPTOn encUnary encBits (fun _ => BitString.sampleList 1)
    ppt
  eval := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) _ _
    fun_prop
  prog := by
    change IsPPTOn _ _ (fun p : ℕ × List Bool × List Bool × List Bool => pure (some p.2.2.2))
    ppt
  peval := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => [p.2.1.headD false]) _ _
    fun_prop

private theorem pointBit_programmingCorrect : pointBit.ProgrammingCorrect := by
  refine ⟨0, negligible_zero, fun n x v hx hv => ?_⟩
  have hx' : x = [] := by simpa [pointBit] using hx
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hv
  subst hx'
  have h : ProbComp.eval (pointBit.correctnessGame n [] [b]) = PMF.pure true := by
    simp only [correctnessGame, pointBit, List.isEmpty_iff, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    simp
  simp [Game.failProbability, h]

/-- A privacy adversary against `pointBit` as a random-to-random distinguisher: it passes the
chosen member on, keeps the point, and at a valid point guesses on the word it receives. -/
private noncomputable def pointBitReduction {Index σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (List Bool)) Bool σ) :
    ℕ → TwoStage Unit Index (List Bool) Bool (σ × List Bool) := fun n =>
  { choose := fun _ => do
      let ((x, i), state) ← (adversary n).choose ()
      pure (i, (state, x))
    guess := fun s y => if s.2.isEmpty then (adversary n).guess s.1 (some y) else pure false }

/-- For every δ′-random-to-random family, `pointBit` has functional programming privacy with error
`δ′`, with the uniform one-bit word as simulator: both privacy experiments are random-to-random
experiments of `pointBitReduction`. -/
private theorem pointBit_functionalProgPrivate {Index : Type} (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (δ' : ℕ → ℝ≥0)
    (hrtr : F.RandomToRandom encIndex pointBit.outLen δ') :
    pointBit.FunctionalProgPrivate encBits encIndex F δ' := by
  refine ⟨fun _ => BitString.sampleList 1, by ppt, fun {σ} encσ adversary hA => ?_⟩
  have hB : TwoStage.IsPPT encUnit encIndex encBits encBool (encProd encσ encBits)
      (pointBitReduction adversary) := by
    refine ⟨?_, ?_⟩
    · ppt [pointBitReduction]
    · ppt [pointBitReduction]
  obtain ⟨ν, hν, h⟩ := hrtr (encProd encσ encBits) (pointBitReduction adversary) hB
  refine ⟨ν, hν, fun n => ?_⟩
  have hreal : ProbComp.eval (pointBit.progPrivRealGame F adversary n) =
      ProbComp.eval (F.randomToRandomRealGame pointBit.outLen (pointBitReduction adversary) n) := by
    simp only [progPrivRealGame, FunctionFamily.randomToRandomRealGame, pointBitReduction,
      bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : x.isEmpty = true <;> simp [pointBit, hx]
  have hideal : ProbComp.eval (pointBit.progPrivIdealGame (fun _ => BitString.sampleList 1)
      adversary n) = ProbComp.eval (FunctionFamily.randomToRandomIdealGame pointBit.outLen
        (pointBitReduction adversary) n) := by
    simp only [progPrivIdealGame, FunctionFamily.randomToRandomIdealGame, pointBitReduction,
      bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : x.isEmpty = true <;> simp [pointBit, hx]
  rw [hreal, hideal]
  exact h n

/-- `pointBit` has `0`-XOR functional programming privacy, since the XOR family is
`0`-random-to-random. -/
private theorem pointBit_xorPrivate : pointBit.XorFunctionalProgPrivate encBits 0 :=
  pointBit_functionalProgPrivate encBits _ 0 (xorFamily_randomToRandom _)

/-- The one-point scheme whose `Prog` fails (returns `⊥`) at the target value `[false]` and
otherwise returns the target, whose first bit `PEval` returns. -/
private noncomputable def failAtFalse : ProgrammablePRF Unit (List Bool) where
  valid _ x := x.isEmpty
  outLen _ := 1
  gen _ := pure ()
  eval _ _ _ := [false]
  prog _ _ _ v := pure (if v = [false] then none else some v)
  peval _ sk _ := [sk.headD false]
  eval_length _ _ _ _ _ := rfl
  peval_length _ _ _ _ := rfl

/-- Figure 7 fails exactly when a copy does: with pad `[false, true]`, programming `[]` to
`[false, false]` asks the first copy of `failAtFalse` for `[false]`, which fails, while
programming it to `[true, false]` asks both copies for `[true]` and returns their keys. -/
example (n : ℕ) :
    ProbComp.eval ((failAtFalse.parallel fun _ => 2).prog n ⟨[(), ()], [false, true]⟩ []
        [false, false]) = PMF.pure none ∧
      ProbComp.eval ((failAtFalse.parallel fun _ => 2).prog n ⟨[(), ()], [false, true]⟩ []
        [true, false]) = PMF.pure (some ⟨[[true], [true]], [false, true]⟩) := by
  constructor <;>
    simp [parallel, failAtFalse, BitString.listXor, List.allSome, List.range_succ, List.mapM_cons]

/-- Theorem 5.3, correctness, applies to `pointBit` with any polynomially bounded number of
copies. -/
example (outLen : ℕ → ℕ) (houtLen : PolynomiallyBounded outLen) :
    (pointBit.parallel outLen).ProgrammingCorrect :=
  parallel_programmingCorrect pointBit outLen (fun _ => rfl) pointBit_programmingCorrect houtLen

/-- Theorem 5.3, privacy, applies to `pointBit`: every polynomial-time number of copies has
general functional programming privacy with δ-loss `0`. -/
example (outLen : ℕ → ℕ) (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (pointBit.parallel outLen).GeneralFunctionalProgPrivate (encParallelProgKey encBits) 0 := by
  have h : (pointBit.parallel outLen).GeneralFunctionalProgPrivate (encParallelProgKey encBits)
      (fun n => (outLen n : ℝ≥0) * (0 : ℕ → ℝ≥0) n) :=
    parallel_generalFunctionalProgPrivate pointBit outLen pointBit_isPPT (fun _ => rfl)
      pointBit_programmingCorrect pointBit_xorPrivate houtLen
  have hzero : (fun n => (outLen n : ℝ≥0) * (0 : ℕ → ℝ≥0) n) = 0 := funext fun n => by simp
  rwa [hzero] at h

end CslibFrontierTests.Crypto.ProgrammablePRFParallel
