/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ProgrammablePRF.KeySize
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Checked tests for programmable PRF definitions

Exercises `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic` and `KeySize` as a client: a
scheme that meets the efficiency, correctness, privacy and key-size notions together, so none of
them is vacuous.

The one-bit scheme `pointBit` has the one-point domain `{[]}`. Its master key is a uniform one-bit
word and is also its output; programming returns the target value as the programmed key. It is
strict PPT, perfectly correct, and has `0`-XOR functional programming privacy: the programmed
key `Eval(msk, []) ⊕ Δ` is uniform. It is the truth-table scheme of the `Basic` module docstring
on a one-point domain, and both of its keys have one bit. Both privacy experiments reject an
invalid programming point.
-/

namespace CslibFrontierTests.Crypto.ProgrammablePRF

open Cslib Cslib.Crypto Cslib.Crypto.ProgrammablePRF Probability Turing.MultiTapeTM
open scoped NNReal

/-- One-bit programmable PRF on the one-point domain `{[]}`: the master key is a uniform one-bit
word that evaluation returns; programming returns the target value, which programmed evaluation
returns. -/
private noncomputable def pointBit : ProgrammablePRF (List Bool) (List Bool) where
  valid _ x := x.isEmpty
  outLen _ := 1
  gen _ := BitString.sampleList 1
  eval _ msk _ := msk
  prog _ _ _ v := pure v
  peval _ sk _ := sk
  eval_length _ _ hmsk _ _ := by
    simp only [BitString.eval_sampleList] at hmsk
    exact BitString.length_of_mem_support_uniformList hmsk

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
    change IsPPTOn _ _ (fun p : ℕ × List Bool × List Bool × List Bool => pure p.2.2.2)
    ppt
  peval := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) _ _
    fun_prop

private theorem pointBit_programmingCorrect : pointBit.ProgrammingCorrect := by
  refine ⟨0, negligible_zero, fun n x v hx _ => ?_⟩
  have hx' : x = [] := by simpa [pointBit] using hx
  subst hx'
  have h : ProbComp.eval (pointBit.correctnessGame n [] v) = PMF.pure true := by
    simp only [correctnessGame, pointBit, List.isEmpty_iff, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    simp
  simp [Game.failProbability, h]

/-- `pointBit` has `0`-XOR functional programming privacy, with the uniform one-bit word as
simulator. -/
private theorem pointBit_xorPrivate : pointBit.XorFunctionalProgPrivate encBits 0 := by
  refine ⟨fun _ => BitString.sampleList 1, by ppt, fun {σ} encσ adversary _ =>
    ⟨0, negligible_zero, fun n => le_of_eq ?_⟩⟩
  have h : ProbComp.eval (pointBit.progPrivRealGame (xorFamily pointBit.outLen) adversary n) =
      ProbComp.eval (pointBit.progPrivIdealGame (fun _ => BitString.sampleList 1) adversary n) := by
    simp only [progPrivRealGame, progPrivIdealGame, xorFamily, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : pointBit.valid n x = true
    · simp only [hx, ↓reduceIte]
      simp only [pointBit, pure_bind, ProbComp.eval_bind, BitString.eval_sampleList]
      conv_rhs => rw [← BitString.uniformList_map_listXor 1 i]
      rw [PMF.bind_map]
      rfl
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
  rw [h, Game.advantage_self]
  simp

/-- Both keys of `pointBit` have one bit. -/
private theorem pointBit_keySizeBounded :
    pointBit.KeySizeBounded encBits encBits (fun _ => 1) (fun _ => 1) where
  master n msk hmsk := by
    simp only [pointBit, BitString.eval_sampleList] at hmsk
    simp [encBits_apply, BitString.length_of_mem_support_uniformList hmsk]
  programmed n msk _ x v _ hv sk hsk := by
    simp only [pointBit, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsk
    subst hsk
    simpa [encBits_apply, pointBit] using hv.le

/-- An adversary that programs the invalid point `[true]` and always accepts. -/
private noncomputable def invalidPointAdversary :
    ℕ → TwoStage Unit (List Bool × List Bool) (List Bool) Bool Unit := fun _ =>
  ⟨fun _ => pure (([true], []), ()), fun _ _ => pure true⟩

/-- At an invalid programming point both privacy experiments output `false`, although the
adversary's second stage always accepts. -/
example (sim : ℕ → ProbComp (List Bool)) (n : ℕ) :
    ProbComp.eval (pointBit.progPrivRealGame (xorFamily pointBit.outLen) invalidPointAdversary n) =
        PMF.pure false ∧
      ProbComp.eval (pointBit.progPrivIdealGame sim invalidPointAdversary n) = PMF.pure false := by
  constructor <;> simp [progPrivRealGame, progPrivIdealGame, invalidPointAdversary, pointBit]

end CslibFrontierTests.Crypto.ProgrammablePRF
