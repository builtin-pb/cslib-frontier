/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Tactic.PPT

/-!
# Efficiency of Figure 7

The parallel construction of Figure 7 ([GhoshalZhouShiPeng2025], Appendix B;
`Cslib.Crypto.ProgrammablePRF.parallel`) runs in uniform polynomial time when the one-bit scheme
does and the number of output bits is computable in polynomial time from the unary parameter.

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_isPPT`: `parallel P outLen` satisfies
  `ProgrammablePRF.IsPPT`. Key generation repeats `P.gen` (`IsPPTOn.replicate`) and samples the
  pad. Evaluation and programmed evaluation map over the keys and XOR with the pad. Programming
  traverses the pairs of keys and target bits with `P.prog` (`IsPPTOn.mapMWith`) and collects the
  copies' keys (`computableInPolyTime_allSome`).

Running times are not formalized beyond this; the key sizes of Theorem 5.3 are
`Cslib.Crypto.ProgrammablePRF.parallel_keySizeBounded`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace ProgrammablePRF

variable {MasterKey ProgKey : Type}

/-- The first bit of a word is its bit at index `0`. -/
private theorem headD_eq_getD_zero (l : List Bool) : l.headD false = l.getD 0 false := by
  cases l <;> rfl

/-- The one-bit word `[b]`, named so that automation sees it as one routine. -/
private def bitWord (b : Bool) : List Bool := [b]

private theorem computableInPolyTime_bitWord : ComputableInPolyTime bitWord encBool encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
  {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}

private theorem isPPTOn_parallelGen (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn encUnary (encParallelKey encMasterKey) (P.parallel outLen).gen := by
  change IsPPTOn encUnary (encParallelKey encMasterKey) (fun n => do
    let keys ← OracleComp.replicate (outLen n) (P.gen n)
    let pad ← BitString.sampleList (outLen n)
    pure (ParallelKey.mk keys pad))
  have hgen := hP.gen
  ppt

private theorem computableInPolyTime_parallelEval (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × ParallelKey MasterKey × List Bool => (P.parallel outLen).eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encParallelKey encMasterKey) encBits)) encBits := by
  have heval : ComputableInPolyTime (fun p : ℕ × MasterKey × List Bool => P.eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encMasterKey encBits)) encBits := hP.eval
  simp only [parallel, headD_eq_getD_zero]
  fun_prop

private theorem computableInPolyTime_parallelPEval (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × ParallelProgKey ProgKey × List Bool =>
        (P.parallel outLen).peval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encParallelProgKey encProgKey) encBits)) encBits := by
  have hpeval : ComputableInPolyTime (fun p : ℕ × ProgKey × List Bool => P.peval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encProgKey encBits)) encBits := hP.peval
  simp only [parallel, headD_eq_getD_zero]
  fun_prop

private theorem isPPTOn_parallelProg (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
      (encOption (encParallelProgKey encProgKey))
      (fun p : ℕ × ParallelKey MasterKey × List Bool × List Bool =>
        (P.parallel outLen).prog p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hprog : IsPPTOn (encProd encUnary (encProd encMasterKey (encProd encBits encBits)))
      (encOption encProgKey) (fun p => P.prog p.1 p.2.1 p.2.2.1 p.2.2.2) := hP.prog
  have hbitWord := computableInPolyTime_bitWord
  have hcopy : IsPPTOn
      (encProd (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
        (encProd encMasterKey encBool)) (encOption encProgKey)
      (fun q : (ℕ × ParallelKey MasterKey × List Bool × List Bool) × (MasterKey × Bool) =>
        P.prog q.1.1 q.2.1 q.1.2.2.1 (bitWord q.2.2)) :=
    hprog.preprocess
      (prepare := fun q : (ℕ × ParallelKey MasterKey × List Bool × List Bool) ×
        (MasterKey × Bool) => (q.1.1, q.2.1, q.1.2.2.1, bitWord q.2.2)) (by fun_prop)
  have htargets : ComputableInPolyTime
      (fun p : ℕ × ParallelKey MasterKey × List Bool × List Bool =>
        BitString.listXor (outLen p.1) [p.2.2.2, p.2.1.pad])
      (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
      (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp (by fun_prop)
  have hlist : ComputableInPolyTime
      (fun p : ℕ × ParallelKey MasterKey × List Bool × List Bool =>
        p.2.1.keys.zip (BitString.listXor (outLen p.1) [p.2.2.2, p.2.1.pad]))
      (encProd encUnary (encProd (encParallelKey encMasterKey) (encProd encBits encBits)))
      (encList (encProd encMasterKey encBool)) := by
    fun_prop
  have hkeys := IsPPTOn.mapMWith
    (program := fun p kb => P.prog p.1 kb.1 p.2.2.1 (bitWord kb.2)) hcopy hlist
  have h := hkeys.map_with
    (f := fun p keys => keys.allSome.map fun keys => ParallelProgKey.mk keys p.2.1.pad)
    (by fun_prop)
  refine h.congr fun p => ?_
  simp only [parallel, bitWord, bind_pure_comp]

/-- **Efficiency of Figure 7** ([GhoshalZhouShiPeng2025], Appendix B): if the one-bit scheme `P`
runs in uniform polynomial time and the number of output bits `outLen` is computable in polynomial
time from the unary parameter, then the domain test and the four algorithms of `parallel P outLen`
run in uniform polynomial time, with master keys encoded by `encParallelKey` and programmed keys by
`encParallelProgKey`. -/
theorem parallel_isPPT (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (P.parallel outLen).IsPPT (encParallelKey encMasterKey) (encParallelProgKey encProgKey) :=
  ⟨hP.valid, isPPTOn_parallelGen P outLen hP houtLen,
    computableInPolyTime_parallelEval P outLen hP houtLen,
    isPPTOn_parallelProg P outLen hP houtLen,
    computableInPolyTime_parallelPEval P outLen hP houtLen⟩

end ProgrammablePRF

end Cslib.Crypto
