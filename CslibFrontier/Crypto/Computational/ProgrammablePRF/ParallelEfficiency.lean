/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelHybrids
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Tactic.PPT

/-!
# Efficiency of Figure 7 and of the reductions of Theorem 5.3

The construction of Figure 7 ([GhoshalZhouShiPeng2025], Appendix B;
`Cslib.Crypto.ProgrammablePRF.parallel`) runs in uniform polynomial time when the one-bit scheme
does and the number of output bits is computable in polynomial time from the unary parameter, and
so do the two reductions of the privacy proof (`…ParallelHybrids`).

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_isPPT`: `parallel P outLen` satisfies
  `ProgrammablePRF.IsPPT`. Key generation repeats `P.gen` (`IsPPTOn.replicate`) and samples the
  pad. Evaluation and programmed evaluation map over the keys and XOR with the pad. Programming
  traverses the pairs of keys and target bits with `P.prog` (`IsPPTOn.mapMWith`) and collects the
  copies' keys.
* `Cslib.Crypto.ProgrammablePRF.isPPTOn_parallelHopIndex`: the hop index of the reductions of the
  privacy and pseudorandomness proofs is drawn in strict polynomial time.
* `Cslib.Crypto.ProgrammablePRF.isPPT_parallelHopReduction`,
  `Cslib.Crypto.ProgrammablePRF.isPPT_parallelRtrReduction`: the reductions of the proof of
  Theorem 5.3 are uniform strict PPT when the scheme, its simulator, the family and the privacy
  adversary are.
* `Cslib.Crypto.ProgrammablePRF.computableInPolyTime_evalBits`: the copies' first bits at a
  point, which the pseudorandomness reduction of `…ParallelPseudorandom` computes.

Running times are not formalized beyond strict PPT: Theorem 5.3's bound
`O(ℓout · n · log n / δ²) · T_PRG(λ)` is about Figure 2 and is not stated. The key sizes of
Theorem 5.3 are `Cslib.Crypto.ProgrammablePRF.parallel_keySizeBounded`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7 and Section B.2.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace ProgrammablePRF

variable {MasterKey ProgKey : Type}

/-- The one-bit word `[b]`, named so that automation sees it as one routine. -/
private def bitWord (b : Bool) : List Bool := [b]

private theorem computableInPolyTime_bitWord : ComputableInPolyTime bitWord encBool encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `List.allSome` tests that every entry is present and then concatenates the entries. -/
private theorem allSome_eq_ite {α : Type} (l : List (Option α)) :
    l.allSome = if l.all Option.isSome then some (l.flatMap fun o => o.elim [] fun a => [a])
      else none := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => simp
    | some a =>
      have hcons : (some a :: l).allSome = l.allSome.map (a :: ·) := by
        simp only [List.allSome, List.mapM_cons, id_eq]
        cases List.mapM id l <;> rfl
      rw [hcons, ih]
      by_cases h : l.all Option.isSome = true <;> simp [h]

/-- Collecting the entries of a computed list of options (`List.allSome`, `none` when an entry is
missing) is deterministic polynomial time. -/
private theorem computableInPolyTime_allSome {α γ : Type} {encIn : γ ↪ List Bool}
    {enc : α ↪ List Bool} {l : γ → List (Option α)}
    (hl : ComputableInPolyTime l encIn (encList (encOption enc))) :
    ComputableInPolyTime (fun c => (l c).allSome) encIn (encOption (encList enc)) := by
  have h : ComputableInPolyTime (fun l : List (Option α) => l.allSome) (encList (encOption enc))
      (encOption (encList enc)) := by
    simp only [allSome_eq_ite]
    fun_prop
  exact h.comp hl

attribute [local fun_prop] computableInPolyTime_allSome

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
  simp only [parallel, List.headD_eq_getD]
  fun_prop

private theorem computableInPolyTime_parallelPEval (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × ParallelProgKey ProgKey × List Bool =>
        (P.parallel outLen).peval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encParallelProgKey encProgKey) encBits)) encBits := by
  have hpeval : ComputableInPolyTime (fun p : ℕ × ProgKey × List Bool => P.peval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encProgKey encBits)) encBits := hP.peval
  simp only [parallel, List.headD_eq_getD]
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

/-! ### The reductions of the proof of Theorem 5.3 -/

variable {σ Index : Type}

/-- The first bits of programmed keys at a point are deterministic polynomial time. -/
private theorem computableInPolyTime_pevalBits (hP : P.IsPPT encMasterKey encProgKey) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List ProgKey => P.pevalBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encProgKey))) encBits := by
  have hpeval : ComputableInPolyTime (fun p : ℕ × ProgKey × List Bool => P.peval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encProgKey encBits)) encBits := hP.peval
  simp only [pevalBits, List.headD_eq_getD]
  fun_prop

/-- The first bits of the copies with master keys `keys` at a point (`evalBits`) are
deterministic polynomial time. -/
theorem computableInPolyTime_evalBits (hP : P.IsPPT encMasterKey encProgKey) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List MasterKey => P.evalBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encMasterKey))) encBits := by
  have heval : ComputableInPolyTime (fun p : ℕ × MasterKey × List Bool => P.eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encMasterKey encBits)) encBits := hP.eval
  simp only [evalBits, List.headD_eq_getD]
  fun_prop

/-- **The random-to-random reduction is efficient**: `parallelRtrReduction P outLen sim adversary`
is uniform strict PPT when `P`, `sim` and the privacy adversary are and `outLen` is computable in
polynomial time from the unary parameter. -/
theorem isPPT_parallelRtrReduction {encIndex : Index ↪ List Bool} {encσ : σ ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ}
    (hA : TwoStage.IsPPT encUnit (encProd encBits encIndex)
      (encOption (encParallelProgKey encProgKey)) encBool encσ adversary) :
    TwoStage.IsPPT encUnit encIndex encBits encBool (encProd encσ encBits)
      (parallelRtrReduction P outLen sim adversary) := by
  have hpevalBits := computableInPolyTime_pevalBits P hP
  have hvalid := hP.valid
  exact ⟨by ppt [parallelRtrReduction], by ppt [parallelRtrReduction]⟩

/-- A copy programmed at `x` to its own bit shifted by `dₖ` is strict PPT. -/
private theorem isPPTOn_shiftCopy (hP : P.IsPPT encMasterKey encProgKey) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encUnary))) (encOption encProgKey)
      (fun p => Prod.snd <$> P.shiftCopy p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have heval : ComputableInPolyTime (fun p : ℕ × MasterKey × List Bool => P.eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encMasterKey encBits)) encBits := hP.eval
  have hprog : IsPPTOn (encProd encUnary (encProd encMasterKey (encProd encBits encBits)))
      (encOption encProgKey) (fun p => P.prog p.1 p.2.1 p.2.2.1 p.2.2.2) := hP.prog
  have hbitWord := computableInPolyTime_bitWord
  have h : IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encUnary)))
      (encOption encProgKey) (fun p => do
        let msk ← P.gen p.1
        P.prog p.1 msk p.2.1
          (bitWord ((P.eval p.1 msk p.2.1).getD 0 false ^^ p.2.2.1.getD p.2.2.2 false))) := by
    ppt
  refine h.congr fun p => ?_
  simp only [shiftCopy, progCopy, map_bind, Functor.map_map, id_map', bitWord,
    List.headD_eq_getD]

/-- **The hop index is drawn efficiently**: `parallelHopIndex outLen` at a security parameter
computable in polynomial time from the input is uniform strict PPT when `outLen` is computable in
polynomial time from the unary parameter. -/
theorem isPPTOn_parallelHopIndex {α : Type} {input : α ↪ List Bool} {param : α → ℕ}
    (hparam : ComputableInPolyTime param input encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn input encUnary fun a => parallelHopIndex outLen (param a) :=
  (isPPTOn_sampleUniformInterval (input := input) (bound := fun a => outLen (param a))
    (attempts := param) (by fun_prop) hparam).map_with
    (f := fun a (j? : Option ℕ) => j?.getD (outLen (param a))) (by fun_prop)

/-- **The hop reduction is efficient**: `parallelHopReduction P outLen sim F adversary` is
uniform strict PPT when `P`, `sim`, `F` and the privacy adversary are and `outLen` is computable in
polynomial time from the unary parameter. Its hop index is drawn by
`ProbComp.sampleUniformInterval` with `n` attempts (`parallelHopIndex`). -/
theorem isPPT_parallelHopReduction {encIndex : Index ↪ List Bool} {encσ : σ ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim) {F : FunctionFamily Index} (hF : F.IsPPT encIndex)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ}
    (hA : TwoStage.IsPPT encUnit (encProd encBits encIndex)
      (encOption (encParallelProgKey encProgKey)) encBool encσ adversary) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encProgKey) encBool
      (encParallelHopState encσ encProgKey) (parallelHopReduction P outLen sim F adversary) := by
  have hidx := isPPTOn_parallelHopIndex outLen (input := encProd encUnary encUnit)
    (param := fun a : ℕ × Unit => a.1) (by fun_prop) houtLen
  have hF' : IsPPTOn (encProd encUnary (encProd encIndex encBits)) encBits
      (fun p => F.apply p.1 p.2.1 p.2.2) := hF
  have hbitWord := computableInPolyTime_bitWord
  have hpevalBits := computableInPolyTime_pevalBits P hP
  have hshift := isPPTOn_shiftCopy P hP
  have hchoose : IsPPTOn (encProd encUnary encUnit)
      (encProd (encProd encBits encBits) (encParallelHopState encσ encProgKey)) (fun a => do
        let j ← parallelHopIndex outLen a.1
        let r ← (adversary a.1).choose ()
        let u ← BitString.sampleList (outLen a.1)
        let w ← F.apply a.1 r.1.2 u
        let front ← OracleComp.replicate j (sim a.1)
        pure ((r.1.1, bitWord ((BitString.listXor (outLen a.1) [u, w]).getD j false)),
          ParallelHopState.mk r.2 r.1.1 j (BitString.listXor (outLen a.1) [u, w]) w front)) := by
    ppt
  have hback : IsPPTOn
      (encProd encUnary (encProd (encParallelHopState encσ encProgKey) (encOption encProgKey)))
      (encList (encOption encProgKey)) (fun a =>
        (List.range (outLen a.1 - (a.2.1.hop + 1))).mapM fun k =>
          Prod.snd <$> P.shiftCopy a.1 a.2.1.point a.2.1.diff (a.2.1.hop + 1 + k)) := by
    ppt
  have hguess : IsPPTOn
      (encProd encUnary (encProd (encParallelHopState encσ encProgKey) (encOption encProgKey)))
      encBool (fun a => if a.2.1.hop < outLen a.1 then do
        let back ← (List.range (outLen a.1 - (a.2.1.hop + 1))).mapM fun k =>
          Prod.snd <$> P.shiftCopy a.1 a.2.1.point a.2.1.diff (a.2.1.hop + 1 + k)
        (adversary a.1).guess a.2.1.state
          ((a.2.1.front.map some ++ a.2.2 :: back).allSome.map fun keys =>
            ⟨keys, BitString.listXor (outLen a.1) [P.pevalBits a.1 a.2.1.point keys, a.2.1.word]⟩)
      else pure false) := by
    ppt
  refine ⟨hchoose.congr fun a => rfl, hguess.congr fun ⟨n, s, sk⟩ => congrArg ProbComp.eval ?_⟩
  simp only [parallelHopReduction, List.range'_eq_map_range, List.mapM_map, Function.comp_def]

end ProgrammablePRF

end Cslib.Crypto
