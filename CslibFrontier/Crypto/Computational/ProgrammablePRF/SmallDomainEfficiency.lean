/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.SmallDomain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Efficiency of the small-domain programmable PRF (Figure 2 on GGM)

Figure 2 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] on GGM
(`Cslib.Crypto.GGM.smallDomainPRF`) is strict PPT (`ProgrammablePRF.IsPPT`): its domain test and
its four algorithms run in uniform polynomial time. Evaluation reads the bins of all
`2 ^ ballBits n` balls, so their number must be polynomially bounded; bins are handled in binary,
so the number of bins need not be.

## Deviations from Section 5.1

* **Strict PPT instead of a running time.** The paper states that `Eval`, `PEval` and `Prog` take
  `O(m · log n) · T_PRG(λ)` time. Here only strict PPT is proved; with the padded GGM tree of
  `smallDomainPRF`, evaluating a ball costs `max n (ballBits n)` generator calls instead of
  `log m`.

## Main results

* `Cslib.Crypto.PseudorandomGenerator.smallDomainPRF_isPPT`: `smallDomainPRF` satisfies
  `ProgrammablePRF.IsPPT`, from the fields
  `Cslib.Crypto.GGM.computableInPolyTime_smallDomainValid`,
  `Cslib.Crypto.GGM.isPPTOn_smallDomainGen`,
  `Cslib.Crypto.GGM.computableInPolyTime_smallDomainEval`,
  `Cslib.Crypto.GGM.isPPTOn_smallDomainProg` and
  `Cslib.Crypto.GGM.computableInPolyTime_smallDomainPEval`.
* `Cslib.Crypto.GGM.isPPTOn_punctureInBin`: puncturing at a uniform ball of a bin is strict PPT.
* `Cslib.Crypto.GGM.computableInPolyTime_ballsInBin`,
  `Cslib.Crypto.GGM.computableInPolyTime_binParity`,
  `Cslib.Crypto.GGM.computableInPolyTime_puncturedParity`,
  `Cslib.Crypto.GGM.computableInPolyTime_paddingBit`: the balls in a bin, the parity of its load
  and the padding bit.
* `Cslib.Crypto.computableInPolyTime_two_pow_unary`: a polynomially bounded power of two, such as
  the number of balls, in unary.
* `Cslib.Crypto.GGM.computableInPolyTime_padTo`, `Cslib.Crypto.GGM.computableInPolyTime_leafBin`,
  `Cslib.Crypto.GGM.computableInPolyTime_shiftBin`: padding a ball, reading the bin of a leaf and
  shifting it by the offset.

## Implementation notes

The certificate of the capped rejection sampler (`Cslib.Probability.isPPTOn_sampleSeededTrials`)
has one output type for all inputs, while `ProbComp.sampleUniformFinTrials L` returns `Fin L`. The
proof of `isPPTOn_punctureInBin` therefore runs the same rejection rule on natural numbers and reads
the ball list at that index, which gives the same program.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.1, Figure 2.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-- A polynomially bounded power of two `2 ^ f n` is computable in unary from unary `n` when `f`
is. -/
theorem computableInPolyTime_two_pow_unary {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary)
    (hpow : PolynomiallyBounded fun n => 2 ^ f n) :
    ComputableInPolyTime (fun n => 2 ^ f n) encUnary encUnary := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hpow
  exact ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp hf) (bound := fun n => c * (n + 1) ^ d)
    (by fun_prop) hcd

end Cslib.Crypto

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM BitString

variable {α : Type} {input : α ↪ List Bool}

/-- Padding a computed word to a computed unary length is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_padTo {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => padTo (n a) (w a)) input encBits :=
  hw.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.length_bits.comp hw)))

/-- The bin of a computed leaf, in binary, is polynomial time in a unary number of bin bits. -/
@[fun_prop]
theorem computableInPolyTime_leafBin {binBits : α → ℕ} {leaf : α → List Bool}
    (hbinBits : ComputableInPolyTime binBits input encUnary)
    (hleaf : ComputableInPolyTime leaf input encBits) :
    ComputableInPolyTime (fun a => leafBin (binBits a) (leaf a)) input encNat :=
  ComputableInPolyTime.bitsBinaryValue.comp (hleaf.bitsTakeWithInput hbinBits)

/-- Shifting a computed binary bin by a computed offset is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_shiftBin {binBits bin : α → ℕ} {offset : α → List Bool}
    (hbinBits : ComputableInPolyTime binBits input encUnary)
    (hbin : ComputableInPolyTime bin input encNat)
    (hoffset : ComputableInPolyTime offset input encBits) :
    ComputableInPolyTime (fun a => shiftBin (binBits a) (bin a) (offset a)) input encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hbin (ComputableInPolyTime.bitsBinaryValue.comp hoffset))
    (ComputableInPolyTime.binary_two_pow.comp hbinBits)

/-! ### The scheme -/

section Scheme

variable {generator : List Bool → List Bool} {binBits ballBits : ℕ → ℕ}

/-- A one-bit word from its bit. -/
private theorem computableInPolyTime_singleton :
    ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The words of `k a` bits are listed in polynomial time when their number is computed in
unary. -/
theorem computableInPolyTime_allWords {k : α → ℕ} (hk : ComputableInPolyTime k input encUnary)
    (hcount : ComputableInPolyTime (fun a => 2 ^ k a) input encUnary) :
    ComputableInPolyTime (fun a => allWords (k a)) input (encList encBits) :=
  ComputableInPolyTime.mapWithInput (f := fun a i => binaryWord (k a) i)
    (ComputableInPolyTime.range_binary.comp hcount)
    (Cslib.Complexity.binaryWord_polyTime (hk.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))

/-- The balls in a bin are listed in polynomial time. -/
theorem computableInPolyTime_ballsInBin
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    {n : α → ℕ} {key offset : α → List Bool} {target : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hoffset : ComputableInPolyTime offset input encBits)
    (htarget : ComputableInPolyTime target input encNat) :
    ComputableInPolyTime
      (fun a => ballsInBin generator binBits ballBits (n a) (key a) (offset a) (target a))
      input (encList encBits) := by
  have hn' : ComputableInPolyTime (fun p : α × List Bool => n p.1) (encProd input encBits)
      encUnary := hn.comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun p : α × List Bool => binBits (n p.1))
      (encProd input encBits) encUnary := hbinBits.comp hn'
  have hleaf : ComputableInPolyTime
      (fun p : α × List Bool => eval generator (key p.1) (padTo (n p.1) p.2))
      (encProd input encBits) encBits :=
    (computableInPolyTime_eval hgenerator).comp ((hkey.comp (ComputableInPolyTime.fst _ _)).prod
      (computableInPolyTime_padTo hn' (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.filterWithInput
    (test := fun a ball => decide (shiftBin (binBits (n a))
      (leafBin (binBits (n a)) (eval generator (key a) (padTo (n a) ball))) (offset a) = target a))
    (computableInPolyTime_allWords (hballBits.comp hn)
      ((computableInPolyTime_two_pow_unary hballBits hballs).comp hn))
    (ComputableInPolyTime.decide_eq'
      (computableInPolyTime_shiftBin hb (computableInPolyTime_leafBin hb hleaf)
        (hoffset.comp (ComputableInPolyTime.fst _ _)))
      (htarget.comp (ComputableInPolyTime.fst _ _)))

/-- The parity of the load of a bin is computable in polynomial time. -/
theorem computableInPolyTime_binParity
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    {n : α → ℕ} {key offset : α → List Bool} {target : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hoffset : ComputableInPolyTime offset input encBits)
    (htarget : ComputableInPolyTime target input encNat) :
    ComputableInPolyTime
      (fun a => binParity generator binBits ballBits (n a) (key a) (offset a) (target a))
      input encBool :=
  ComputableInPolyTime.beq
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.length_list'
      (computableInPolyTime_ballsInBin hgenerator hbinBits hballBits hballs hn hkey hoffset
        htarget))
      (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 1)

/-- The padding bit is computable in polynomial time. -/
theorem computableInPolyTime_paddingBit
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {n : α → ℕ} {padding x : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hpadding : ComputableInPolyTime padding input encBits)
    (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => paddingBit generator (n a) (padding a) (x a)) input encBool :=
  ComputableInPolyTime.bitsHeadDWithInput
    ((computableInPolyTime_eval hgenerator).comp (hpadding.prod (computableInPolyTime_padTo hn hx)))
    (ComputableInPolyTime.const false)

/-- Evaluation of Figure 2 is computable in polynomial time. -/
theorem computableInPolyTime_smallDomainEval
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    ComputableInPolyTime
      (fun p : ℕ × SmallDomainKey × List Bool =>
        smallDomainEval generator binBits ballBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encSmallDomainKey encBits)) encBits := by
  have hparity := computableInPolyTime_binParity hgenerator hbinBits hballBits hballs
    (input := encProd encUnary (encProd encSmallDomainKey encBits))
    (n := fun p : ℕ × SmallDomainKey × List Bool => p.1)
    (key := fun p => p.2.1.puncturable) (offset := fun p => p.2.1.offset)
    (target := fun p => binaryValue p.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have hpadding := computableInPolyTime_paddingBit hgenerator
    (input := encProd encUnary (encProd encSmallDomainKey encBits))
    (n := fun p : ℕ × SmallDomainKey × List Bool => p.1) (padding := fun p => p.2.1.padding)
    (x := fun p => p.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
  exact computableInPolyTime_singleton.comp
    (ComputableInPolyTime.bool_xor.comp (hparity.prod hpadding))

/-- `puncturedParity` with its test written with `Option.elim`. -/
private theorem puncturedParity_eq (n : ℕ) (punctured : PuncturedKeyWord) (offset : List Bool)
    (target : ℕ) :
    puncturedParity generator binBits ballBits n punctured offset target =
      (((allWords (ballBits n)).filter fun ball =>
        (ggmEvalPuncWord generator punctured (padTo n ball)).elim false fun leaf =>
          decide (shiftBin (binBits n) (leafBin (binBits n) leaf) offset = target)).length % 2 ==
        1) := by
  unfold puncturedParity
  exact congrArg (fun l : List (List Bool) => l.length % 2 == 1) (List.filter_congr fun ball _ => by
    cases ggmEvalPuncWord generator punctured (padTo n ball) <;> rfl)

/-- The parity of the load of a bin computed from a punctured key is computable in polynomial
time. -/
theorem computableInPolyTime_puncturedParity
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    {n : α → ℕ} {punctured : α → PuncturedKeyWord} {offset : α → List Bool} {target : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hpunctured : ComputableInPolyTime punctured input encPuncturedKeyWord)
    (hoffset : ComputableInPolyTime offset input encBits)
    (htarget : ComputableInPolyTime target input encNat) :
    ComputableInPolyTime
      (fun a => puncturedParity generator binBits ballBits (n a) (punctured a) (offset a)
        (target a))
      input encBool := by
  have hn' : ComputableInPolyTime (fun p : α × List Bool => n p.1) (encProd input encBits)
      encUnary := hn.comp (ComputableInPolyTime.fst _ _)
  have hvalue : ComputableInPolyTime
      (fun p : α × List Bool => ggmEvalPuncWord generator (punctured p.1) (padTo (n p.1) p.2))
      (encProd input encBits) (encSilentOption encBits) :=
    (computableInPolyTime_ggmEvalPuncWord hgenerator).comp
      ((hpunctured.comp (ComputableInPolyTime.fst _ _)).prod
        (computableInPolyTime_padTo hn' (ComputableInPolyTime.snd _ _)))
  have hfst : ComputableInPolyTime (fun q : (α × List Bool) × List Bool => q.1.1)
      (encProd (encProd input encBits) encBits) input :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun q : (α × List Bool) × List Bool => binBits (n q.1.1))
      (encProd (encProd input encBits) encBits) encUnary := hbinBits.comp (hn.comp hfst)
  have hbody : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        decide (shiftBin (binBits (n q.1.1)) (leafBin (binBits (n q.1.1)) q.2) (offset q.1.1) =
          target q.1.1))
      (encProd (encProd input encBits) encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (computableInPolyTime_shiftBin hb
        (computableInPolyTime_leafBin hb (ComputableInPolyTime.snd _ _)) (hoffset.comp hfst))
      (htarget.comp hfst)
  have htest := ComputableInPolyTime.optionElimWithInput
    (body := fun p leaf => decide (shiftBin (binBits (n p.1))
      (leafBin (binBits (n p.1)) leaf) (offset p.1) = target p.1))
    hvalue (ComputableInPolyTime.const false) hbody
  have hfilter := ComputableInPolyTime.filterWithInput
    (test := fun a ball => (ggmEvalPuncWord generator (punctured a) (padTo (n a) ball)).elim false
      fun leaf => decide (shiftBin (binBits (n a)) (leafBin (binBits (n a)) leaf) (offset a) =
        target a))
    (computableInPolyTime_allWords (hballBits.comp hn)
      ((computableInPolyTime_two_pow_unary hballBits hballs).comp hn)) htest
  simp only [puncturedParity_eq]
  exact ComputableInPolyTime.beq
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.length_list' hfilter)
      (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 1)

/-- The rejection rule of `ProbComp.sampleUniformFinTrials`, with indices as natural numbers. -/
private def natIndexSpec (L : ℕ) : BlockRejectionSpec ℕ where
  width := Nat.log 2 L + 1
  attempt w := if binaryValue w < L then some (binaryValue w) else none

private theorem decodeTrials_natIndexSpec (L t : ℕ) (w : List Bool) :
    (natIndexSpec L).decodeTrials t w =
      ((dyadicFinRejectionSpec L).decodeTrials t w).map Fin.val := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    have hwidth : (dyadicFinRejectionSpec L).width = (natIndexSpec L).width := rfl
    have hattempt : ∀ u, (natIndexSpec L).attempt u =
        ((dyadicFinRejectionSpec L).attempt u).map Fin.val := fun u => by
      by_cases h : binaryValue u < L <;>
        simp [natIndexSpec, dyadicFinRejectionSpec, finCutoffSpec, Fin.ofNat?, h]
    rw [BlockRejectionSpec.decodeTrials, BlockRejectionSpec.decodeTrials, hwidth, hattempt, ih]
    cases (dyadicFinRejectionSpec L).attempt (w.take (natIndexSpec L).width) <;> rfl

/-- Reading a list at a uniform index from `ProbComp.sampleUniformFinTrials` is reading it at the
index decoded by `natIndexSpec`. -/
private theorem sampleUniformFinTrials_map_getElem {β : Type} (f : List Bool → β)
    (balls : List (List Bool)) (t : ℕ) :
    (do
      let index? ← ProbComp.sampleUniformFinTrials balls.length t
      pure (index?.map fun index => f balls[index])) =
      (fun j? => j?.map fun j => f (balls.getD j [])) <$>
        ProbComp.sampleSeededTrials (natIndexSpec balls.length) t := by
  simp only [ProbComp.sampleUniformFinTrials, ProbComp.sampleSeededTrials, bind_pure_comp,
    Functor.map_map]
  congr 1
  funext w
  simp only [decodeTrials_natIndexSpec, Option.map_map]
  congr 1
  funext index
  simp [List.getD_eq_getElem?_getD]

/-- Puncturing at a uniform ball of a bin is strict PPT. -/
theorem isPPTOn_punctureInBin
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n)
    {n : α → ℕ} {key offset : α → List Bool} {target : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hoffset : ComputableInPolyTime offset input encBits)
    (htarget : ComputableInPolyTime target input encNat) :
    IsPPTOn input (encSilentOption encPuncturedKeyWord)
      (fun a => punctureInBin generator binBits ballBits (n a) (key a) (offset a) (target a)) := by
  have hballsIn := computableInPolyTime_ballsInBin hgenerator hbinBits hballBits hballs hn hkey
    hoffset htarget
  have hlength := ComputableInPolyTime.length_list' hballsIn
  have hwidth : ComputableInPolyTime
      (fun a => (natIndexSpec
        (ballsInBin generator binBits ballBits (n a) (key a) (offset a) (target a)).length).width)
      input encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_log_two.comp hlength)
      (ComputableInPolyTime.const 1)
  have hlength' : ComputableInPolyTime
      (fun p : α × List Bool =>
        (ballsInBin generator binBits ballBits (n p.1) (key p.1) (offset p.1) (target p.1)).length)
      (encProd input encBits) encUnary := hlength.comp (ComputableInPolyTime.fst _ _)
  have hvalue : ComputableInPolyTime (fun p : α × List Bool => binaryValue p.2)
      (encProd input encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.snd _ _)
  have hattempt : ComputableInPolyTime
      (fun p : α × List Bool => (natIndexSpec
        (ballsInBin generator binBits ballBits (n p.1) (key p.1) (offset p.1)
          (target p.1)).length).attempt p.2)
      (encProd input encBits) (encSilentOption encUnary) := by
    have h := ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.binary_lt' hvalue (ComputableInPolyTime.unary_to_binary.comp hlength'))
      ((ComputableInPolyTime.optionSome encUnary).comp
        (ComputableInPolyTime.binary_min_unary' hlength' hvalue))
      (ComputableInPolyTime.const none)
    convert h using 2 with p
    simp only [natIndexSpec, Function.comp_apply]
    split_ifs with hlt
    · rw [min_eq_right hlt.le]
    · rfl
  have hsample := isPPTOn_sampleSeededTrials (trials := n) hn hwidth hattempt
  have hmap := hsample.map_with
    (f := fun a j? => j?.map fun j => ggmPunctureWord generator (key a)
      (padTo (n a) ((ballsInBin generator binBits ballBits (n a) (key a) (offset a)
        (target a)).getD j [])))
    (ComputableInPolyTime.optionMapWithInput (ComputableInPolyTime.snd _ _)
      ((computableInPolyTime_ggmPunctureWord hgenerator).comp
        ((hkey.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (computableInPolyTime_padTo
            (hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
            (ComputableInPolyTime.listGetDWithInput
              (hballsIn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
              (ComputableInPolyTime.snd _ _) [])))))
  have hbranch := IsPPTOn.cond
    (ComputableInPolyTime.listIsEmpty' encBits |>.comp hballsIn)
    (ComputableInPolyTime.const (encIn := input) (encOut := encSilentOption encPuncturedKeyWord)
      none).isPPTOn hmap
  refine hbranch.congr fun a => ?_
  by_cases h : ballsInBin generator binBits ballBits (n a) (key a) (offset a) (target a) = []
  · simp [punctureInBin, h]
  · have h' : (ballsInBin generator binBits ballBits (n a) (key a) (offset a)
        (target a)).isEmpty = false := by simpa [List.isEmpty_iff] using h
    simp only [punctureInBin, h, h', Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
    rw [sampleUniformFinTrials_map_getElem
      (fun b => ggmPunctureWord generator (key a) (padTo (n a) b))]

/-- The domain test of Figure 2 is polynomial time. -/
theorem computableInPolyTime_smallDomainValid
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => (smallDomainPRF generator binBits ballBits).valid p.1 p.2)
      (encProd encUnary encBits) encBool := by
  simp only [smallDomainPRF, bne]
  fun_prop

/-- Key generation of Figure 2 is strict PPT. -/
theorem isPPTOn_smallDomainGen (hbinBits : ComputableInPolyTime binBits encUnary encUnary) :
    IsPPTOn encUnary encSmallDomainKey (smallDomainPRF generator binBits ballBits).gen := by
  have h3 : IsPPTOn (encProd (encProd encUnary encBits) encBits) encSmallDomainKey
      (fun q => (fun offset => (⟨q.1.2, q.2, offset⟩ : SmallDomainKey)) <$>
        BitString.sampleList (binBits q.1.1)) :=
    (ComputableInPolyTime.sampleList (by fun_prop)).map_with (by fun_prop)
  have h2 : IsPPTOn (encProd encUnary encBits) encSmallDomainKey
      (fun p => do
        let padding ← BitString.sampleList p.1
        (fun offset => (⟨p.2, padding, offset⟩ : SmallDomainKey)) <$>
          BitString.sampleList (binBits p.1)) :=
    (ComputableInPolyTime.sampleList (by fun_prop)).bind_with h3
  simpa only [smallDomainPRF, bind_pure_comp] using isPPTOn_sampleList.bind_with h2

/-- Programming of Figure 2 is strict PPT. -/
theorem isPPTOn_smallDomainProg
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    IsPPTOn (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits)))
      (encOption encSmallDomainProgKey)
      (fun q : ℕ × SmallDomainKey × List Bool × List Bool =>
        smallDomainProg generator binBits ballBits q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hprepare : ComputableInPolyTime
      (fun q : ℕ × SmallDomainKey × List Bool × List Bool => (q.1, q.2.1, q.2.2.1))
      (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits)))
      (encProd encUnary (encProd encSmallDomainKey encBits)) := by fun_prop
  have hvalue : ComputableInPolyTime
      (fun q : ℕ × SmallDomainKey × List Bool × List Bool =>
        smallDomainEval generator binBits ballBits q.1 q.2.1 q.2.2.1)
      (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits))) encBits := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_smallDomainEval hgenerator hbinBits hballBits hballs).comp hprepare
  have hv : ComputableInPolyTime (fun q : ℕ × SmallDomainKey × List Bool × List Bool => q.2.2.2)
      (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits))) encBits := by
    fun_prop
  have hspecial : ComputableInPolyTime
      (fun q : ℕ × SmallDomainKey × List Bool × List Bool => specialBin (binBits q.1))
      (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits))) encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_two_pow.comp (hbinBits.comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.const 1)
  have hx : ComputableInPolyTime
      (fun q : ℕ × SmallDomainKey × List Bool × List Bool => binaryValue q.2.2.1)
      (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits))) encNat := by
    fun_prop
  have htarget : ComputableInPolyTime
      (fun q : ℕ × SmallDomainKey × List Bool × List Bool =>
        if q.2.2.2 = smallDomainEval generator binBits ballBits q.1 q.2.1 q.2.2.1 then
          specialBin (binBits q.1) else binaryValue q.2.2.1)
      (encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits))) encNat :=
    ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hv hvalue) hspecial hx
  have hpunctured := isPPTOn_punctureInBin hgenerator hbinBits hballBits hballs
    (input := encProd encUnary (encProd encSmallDomainKey (encProd encBits encBits)))
    (n := fun q : ℕ × SmallDomainKey × List Bool × List Bool => q.1)
    (key := fun q => q.2.1.puncturable) (offset := fun q => q.2.1.offset)
    (by fun_prop) (by fun_prop) (by fun_prop) htarget
  have h := hpunctured.map_with
    (f := fun q punctured? => punctured?.map fun punctured =>
      (⟨punctured, q.2.1.padding, q.2.1.offset⟩ : SmallDomainProgKey))
    (ComputableInPolyTime.optionMapWithInput (ComputableInPolyTime.snd _ _) (by fun_prop))
  refine h.congr fun q => ?_
  simp only [smallDomainProg, bind_pure_comp]

/-- Programmed evaluation of Figure 2 is polynomial time. -/
theorem computableInPolyTime_smallDomainPEval
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    ComputableInPolyTime
      (fun q : ℕ × SmallDomainProgKey × List Bool =>
        smallDomainPEval generator binBits ballBits q.1 q.2.1 q.2.2)
      (encProd encUnary (encProd encSmallDomainProgKey encBits)) encBits := by
  have hparity := computableInPolyTime_puncturedParity hgenerator hbinBits hballBits hballs
    (input := encProd encUnary (encProd encSmallDomainProgKey encBits))
    (n := fun q : ℕ × SmallDomainProgKey × List Bool => q.1)
    (punctured := fun q => q.2.1.punctured) (offset := fun q => q.2.1.offset)
    (target := fun q => binaryValue q.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have hpadding := computableInPolyTime_paddingBit hgenerator
    (input := encProd encUnary (encProd encSmallDomainProgKey encBits))
    (n := fun q : ℕ × SmallDomainProgKey × List Bool => q.1)
    (padding := fun q => q.2.1.padding) (x := fun q => q.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  exact computableInPolyTime_singleton.comp
    (ComputableInPolyTime.bool_xor.comp (hparity.prod hpadding))

end Scheme

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Turing.MultiTapeTM GGM

/-- **Efficiency of Figure 2 on GGM** ([GhoshalZhouShiPeng2025], Section 5.1): for a secure
generator, bin and ball bits computable in unary and a polynomially bounded number of balls, the
domain test and the four algorithms of `smallDomainPRF` run in uniform polynomial time. Only the
generator's polynomial-time evaluation is used.

Length schedule: points of `binBits n` bits other than the all-ones word, a length polynomial in
`n` because `binBits` is computable from unary to unary in polynomial time, and one output bit;
the number of bins `2 ^ binBits n` need not be polynomially bounded, because bins are handled in
binary. There is no error term. -/
theorem PseudorandomGenerator.smallDomainPRF_isPPT {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hgenerator : PseudorandomGenerator generator length)
    {binBits ballBits : ℕ → ℕ}
    (hbinBits : ComputableInPolyTime binBits encUnary encUnary)
    (hballBits : ComputableInPolyTime ballBits encUnary encUnary)
    (hballs : PolynomiallyBounded fun n => 2 ^ ballBits n) :
    (smallDomainPRF generator binBits ballBits).IsPPT encSmallDomainKey encSmallDomainProgKey :=
  ⟨computableInPolyTime_smallDomainValid hbinBits, isPPTOn_smallDomainGen hbinBits,
    computableInPolyTime_smallDomainEval hgenerator.polyTime hbinBits hballBits hballs,
    isPPTOn_smallDomainProg hgenerator.polyTime hbinBits hballBits hballs,
    computableInPolyTime_smallDomainPEval hgenerator.polyTime hbinBits hballBits hballs⟩

end Cslib.Crypto
