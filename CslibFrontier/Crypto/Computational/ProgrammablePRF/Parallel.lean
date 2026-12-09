/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.KeySize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Languages.Probabilistic.Traverse
public import CslibFrontier.Languages.Probabilistic.RejectionSampling
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.List.GetD

/-!
# Parallel copies with a random pad: general functional programming privacy

Figure 7 and Theorem 5.3 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025]: from a one-bit
programmable PRF `P` with programming correctness and δ-XOR functional programming privacy, run
`ℓout = outLen n` independent copies and XOR their outputs with a uniform pad of `ℓout` bits.

* `Cslib.Crypto.ProgrammablePRF.parallel P outLen`: the construction of Figure 7. Master keys are
  `ParallelKey` records (the copies' master keys and the pad, encoded by `encParallelKey`),
  programmed keys are `ParallelProgKey` records (the copies' programmed keys and the pad, encoded
  by `encParallelProgKey`). To program `x` to `v`, copy `i` is programmed to the bit
  `vᵢ ⊕ padᵢ`; programming fails (`none`) when the programming of some copy does.
* `Cslib.Crypto.ProgrammablePRF.parallelSim outLen sim`: the simulator of the proof, `outLen n`
  independent runs of a simulator `sim` of `P` and a uniform pad; `isPPTOn_parallelSim` certifies
  it.

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_keySizeBounded`: the key sizes of Theorem 5.3. If the
  one-bit scheme's master and programmed keys have at most `k n` and `k' n` encoded bits, those of
  the construction have at most `outLen n · (4 k n + 3) + 1` and `outLen n · (4 k' n + 3) + 1`:
  per copy its key, framed as a list element and again inside the framed list, and a pad bit, plus
  one frame bit. Theorem 5.3 states `O(ℓout · λ)` and `O(λ · ℓout · log n)` without naming the
  one-bit scheme; we read these as `ℓout` times the key sizes of Figure 2 on GGM, the scheme that
  Corollary 5.4 uses, and state the transfer for every one-bit scheme.
* `Cslib.Crypto.ProgrammablePRF.parallel_programmingCorrect`: Theorem 5.3, programming
  correctness.
* `Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivateWith`: Theorem 5.3 for a named
  simulator: from δ-XOR privacy of `P` with `sim`, functional programming privacy of the
  construction with `parallelSim outLen sim` and error `ℓout · δ + δ′` for every δ′-random-to-random
  family of PPT functions.
* `Cslib.Crypto.ProgrammablePRF.parallel_generalFunctionalProgPrivate`: Theorem 5.3,
  `(ℓout · δ)`-general functional programming privacy.

The running times of Theorem 5.3 are not formalized beyond strict PPT
(`Cslib.Crypto.ProgrammablePRF.parallel_isPPT`).

## Shared with the proof of pseudorandomness

* `Cslib.Crypto.ProgrammablePRF.evalBits` and `computableInPolyTime_evalBits`: the copies' first
  bits at a point, the word that the construction XORs with its pad.
* `Cslib.Crypto.ProgrammablePRF.advantage_hybrid_capped_le`: averaging adjacent hybrids over a hop
  index drawn by capped rejection sampling.
* `Cslib.Crypto.ProgrammablePRF.natIndexRejectionSpec`, with
  `map_sampleUniformFinTrials_eq_sampleBlockCapped` and
  `isPPTOn_sampleBlockCapped_natIndexRejectionSpec`: that hop index as a natural number, and its
  strict-PPT certificate.

## Proof outline

Correctness is a union bound over the copies. Privacy follows the hybrids of Section B.2. The
outer simulator draws `outLen n` keys of the inner simulator and a uniform pad.

1. The real experiment equals hybrid 2, which draws `u` and `w ← f(u)` first, programs copy `k`
   to its own bit XOR `uₖ ⊕ wₖ` and sets the pad to `Eval(msk, x) ⊕ u`.
2. Hybrid 3 computes the pad as `PEval(sk, x) ⊕ w` instead. The two differ only when a copy is
   incorrect at `x`. A copy's target bit depends on its master key, so each copy costs `2ν`, the
   correctness error summed over both bits.
3. Hybrid 3 reaches hybrid 4 (all copies simulated) one copy at a time, by a single reduction to
   the δ-XOR privacy of `P` with the XOR member `[uⱼ ⊕ wⱼ]` at a hop index `j`. The index is drawn
   by capped rejection sampling with `n` trials (`ProbComp.sampleUniformFinTrials`), and the
   reduction outputs `false` on failure. The loss is therefore exactly `outLen n · δ n`, plus
   `2⁻ⁿ` and `outLen n` times the reduction's negligible term.
4. Hybrid 4 reaches hybrid 5 by the random-to-random property of `F`. Hybrid 5 is the ideal
   experiment, since XOR with a uniform `w` makes the pad uniform.

The outer simulator and both reductions are explicit programs with strict-PPT certificates.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7 and Section B.2.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace ProgrammablePRF

/-- A master key of Figure 7: one master key of the one-bit scheme per output bit, and the pad. -/
structure ParallelKey (MasterKey : Type) where
  /-- The master keys `msk₁, …, msk_ℓout` of the copies. -/
  keys : List MasterKey
  /-- The uniform pad of `ℓout` bits. -/
  pad : List Bool

/-- A programmed key of Figure 7: one programmed key of the one-bit scheme per output bit, and the
pad. -/
structure ParallelProgKey (ProgKey : Type) where
  /-- The programmed keys `sk₁, …, sk_ℓout` of the copies. -/
  keys : List ProgKey
  /-- The pad of the master key. -/
  pad : List Bool

variable {MasterKey ProgKey : Type}

/-- Encoding of `ParallelKey`: the list of master keys (`encList encMasterKey`, framed) followed by
the pad (`encBits`). -/
enc_structure encParallelKey (encMasterKey : MasterKey ↪ List Bool) :
    ParallelKey MasterKey where
  keys : (encList encMasterKey),
  pad : encBits

/-- Encoding of `ParallelProgKey`: the list of programmed keys (`encList encProgKey`, framed)
followed by the pad (`encBits`). -/
enc_structure encParallelProgKey (encProgKey : ProgKey ↪ List Bool) :
    ParallelProgKey ProgKey where
  keys : (encList encProgKey),
  pad : encBits

/-- The construction of Figure 7 ([GhoshalZhouShiPeng2025], Appendix B): `outLen n` independent
copies of the one-bit programmable PRF `P` and a uniform pad. The valid points are those of `P`
and the output at `x` has `outLen n` bits: the word of the copies' bits at `x` XORed with the pad
(each copy's answer is read by its first bit). Programming `x` to `v` programs copy `i` to the
one-bit word `[vᵢ ⊕ padᵢ]` and keeps the pad; it outputs `⊥` (`none`) when the programming of some
copy does, a case that Figure 7 leaves implicit. -/
noncomputable def parallel (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ) :
    ProgrammablePRF (ParallelKey MasterKey) (ParallelProgKey ProgKey) where
  valid := P.valid
  outLen := outLen
  gen n := do
    let keys ← OracleComp.replicate (outLen n) (P.gen n)
    let pad ← BitString.sampleList (outLen n)
    pure ⟨keys, pad⟩
  eval n msk x :=
    BitString.listXor (outLen n) [msk.keys.map (fun key => (P.eval n key x).headD false), msk.pad]
  prog n msk x v := do
    let targets := BitString.listXor (outLen n) [v, msk.pad]
    let keys ← (msk.keys.zip targets).mapM fun keyBit => P.prog n keyBit.1 x [keyBit.2]
    pure (keys.allSome.map fun keys => ⟨keys, msk.pad⟩)
  peval n sk x :=
    BitString.listXor (outLen n) [sk.keys.map (fun key => (P.peval n key x).headD false), sk.pad]
  eval_length _ _ _ _ _ := BitString.length_listXor _ _
  peval_length _ _ _ _ := BitString.length_listXor _ _

/-- `List.allSome` reads a list of options as `ks` exactly when it is `ks` with every entry
present. -/
private theorem allSome_eq_some_iff_eq_map {α : Type} {l : List (Option α)} {ks : List α} :
    l.allSome = some ks ↔ l = ks.map some := by
  rw [List.allSome_eq_some_iff_forall₂, ← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]

@[simp]
private theorem allSome_map_some {α : Type} (ks : List α) : (ks.map some).allSome = some ks :=
  allSome_eq_some_iff_eq_map.2 rfl

/-- The entries of a list of options that `List.allSome` reads as `ks` are those of `ks`. -/
private theorem getElem_eq_some_of_allSome_eq_some {α : Type} {l : List (Option α)} {ks : List α}
    (h : l.allSome = some ks) (k : ℕ) (hk : k < l.length) :
    ∃ hks : k < ks.length, l[k] = some ks[k] := by
  have hl := allSome_eq_some_iff_eq_map.1 h
  subst hl
  exact ⟨by simpa using hk, by simp⟩

/-! ### Key sizes -/

section KeySize

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
  {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}

/-- A master key that `parallel P outLen` can generate has `outLen n` master keys that `P` can
generate and a pad of `outLen n` bits. -/
private theorem mem_support_parallelGen {n : ℕ} {msk : ParallelKey MasterKey}
    (hmsk : msk ∈ (ProbComp.eval ((P.parallel outLen).gen n)).support) :
    msk.keys.length = outLen n ∧ (∀ key ∈ msk.keys, key ∈ (ProbComp.eval (P.gen n)).support) ∧
      msk.pad.length = outLen n := by
  simp only [parallel, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmsk
  obtain ⟨keys, hkeys, pad, hpad, rfl⟩ := hmsk
  exact ⟨((ProbComp.mem_support_replicate_iff _ _ _).mp hkeys).1,
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hkeys).2,
    BitString.length_of_mem_support_uniformList hpad⟩

/-- **Key sizes of Figure 7** ([GhoshalZhouShiPeng2025], Theorem 5.3, the bullets "a normal key has
size `O(ℓout · λ)`" and "a programmed key has size `O(λ · ℓout · log n)`", read as `ℓout` times
the key sizes of the one-bit scheme): if the one-bit scheme `P` has master keys of at most
`masterBound n` and programmed keys of at most `progBound n` encoded bits, then
`parallel P outLen` has master keys of at most `outLen n · (4 · masterBound n + 3) + 1` encoded
bits (`encParallelKey`) and programmed keys of at most `outLen n · (4 · progBound n + 3) + 1`
(`encParallelProgKey`). Each copy's key is framed twice, as a list element and inside the framed
list, and contributes one pad bit. Programming that fails (`⊥`) outputs no key, so the second bound
is about the keys `some sk` that programming outputs.

The bounds hold at every `n`, for every `outLen`, on the valid points of `P`: they are polynomial
in `n` exactly when `outLen`, `masterBound` and `progBound` are, which this theorem does not
assume. -/
theorem parallel_keySizeBounded {masterBound progBound : ℕ → ℕ} (hbit : ∀ n, P.outLen n = 1)
    (hP : P.KeySizeBounded encMasterKey encProgKey masterBound progBound) :
    (P.parallel outLen).KeySizeBounded (encParallelKey encMasterKey)
      (encParallelProgKey encProgKey) (fun n => outLen n * (4 * masterBound n + 3) + 1)
      (fun n => outLen n * (4 * progBound n + 3) + 1) where
  master n msk hmsk := by
    obtain ⟨hlen, hkeys, hpad⟩ := mem_support_parallelGen P outLen hmsk
    have hlist := length_encList_le encMasterKey msk.keys fun key hkey =>
      hP.master n key (hkeys key hkey)
    rw [hlen] at hlist
    have hring : outLen n * (4 * masterBound n + 3) =
        2 * (outLen n * (2 * masterBound n + 1)) + outLen n := by ring
    enc_len [encParallelKey_apply]
  programmed n msk hmsk x v hx _ sk hsk := by
    obtain ⟨hlen, hkeys, hpad⟩ := mem_support_parallelGen P outLen hmsk
    simp only [parallel, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hsk
    obtain ⟨keys?, hsupp, hsk⟩ := hsk
    obtain ⟨keys, hkeys?, rfl⟩ := Option.map_eq_some_iff.1 hsk.symm
    have hforall := (ProbComp.mem_support_mapM_iff _ _ _).mp hsupp
    have hmap := allSome_eq_some_iff_eq_map.1 hkeys?
    have hcount : keys.length ≤ outLen n := by
      rw [← List.length_map (f := some), ← hmap, ← hforall.length_eq, List.length_zip, hlen]
      exact min_le_left _ _
    have hbound : ∀ sk ∈ keys, (encProgKey sk).length ≤ progBound n := by
      intro sk hsk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hsk
      have hi? : i < keys?.length := by simpa [hmap] using hi
      obtain ⟨_, hsome⟩ := getElem_eq_some_of_allSome_eq_some hkeys? i hi?
      have hrel := hforall.get (hforall.length_eq ▸ hi?) hi?
      simp only [List.get_eq_getElem, List.getElem_zip, hsome] at hrel
      exact hP.programmed n _ (hkeys _ (List.getElem_mem _)) x _ hx (by simp [hbit]) _ hrel
    have hlist := (length_encList_le encProgKey keys hbound).trans
      (Nat.mul_le_mul_right (2 * progBound n + 1) hcount)
    have hring : outLen n * (4 * progBound n + 3) =
        2 * (outLen n * (2 * progBound n + 1)) + outLen n := by ring
    enc_len [encParallelProgKey_apply]

end KeySize

/-- The simulator of the proof of Theorem 5.3 ([GhoshalZhouShiPeng2025], Section B.2): `outLen n`
independent runs of a simulator `sim` of the one-bit scheme, one per copy, and a uniform pad of
`outLen n` bits. -/
noncomputable def parallelSim (outLen : ℕ → ℕ) (sim : ℕ → ProbComp ProgKey) (n : ℕ) :
    ProbComp (ParallelProgKey ProgKey) := do
  let keys ← OracleComp.replicate (outLen n) (sim n)
  let pad ← BitString.sampleList (outLen n)
  pure ⟨keys, pad⟩

/-- `parallelSim outLen sim` is strict PPT when `sim` is and `outLen` is computable in polynomial
time from the unary parameter. -/
@[program_certificate]
theorem isPPTOn_parallelSim (outLen : ℕ → ℕ) {encProgKey : ProgKey ↪ List Bool}
    {sim : ℕ → ProbComp ProgKey} (hsim : IsPPTOn encUnary encProgKey sim)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn encUnary (encParallelProgKey encProgKey) (parallelSim outLen sim) := by
  ppt [parallelSim]

/-! ### Word and traversal lemmas -/

section Auxiliary

open BitString

/-- Two-word XOR at width `m` depends only on the bits of its words below `m`. -/
private theorem listXor_pair_congr {m : ℕ} {a a' b b' : List Bool}
    (ha : ∀ k < m, a.getD k false = a'.getD k false)
    (hb : ∀ k < m, b.getD k false = b'.getD k false) :
    listXor m [a, b] = listXor m [a', b'] := by
  unfold listXor
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  simp only [List.map_cons, List.map_nil, ← List.getD_eq_getElem?_getD, ha k hk', hb k hk']

/-- Width-one XOR of two words is the XOR of their first bits. -/
private theorem listXor_one (a b : List Bool) :
    listXor 1 [a, b] = [a.headD false ^^ b.headD false] := by
  cases a <;> cases b <;> simp [listXor]

/-- XORing a word of width `m` twice with the same pad recovers it. -/
private theorem listXor_listXor_right {m : ℕ} {v : List Bool} (hv : v.length = m)
    (pad : List Bool) : listXor m [listXor m [v, pad], pad] = v := by
  rw [listXor_pair_comm, listXor_pair_comm m v, listXor_pair_self_left_of_length _ hv]

/-- XOR with a fixed left word preserves the uniform distribution. -/
private theorem uniformList_map_listXor_left (m : ℕ) (r : List Bool) :
    (uniformList m).map (fun y => listXor m [r, y]) = uniformList m := by
  simpa only [listXor_pair_comm m r] using uniformList_map_listXor m r

/-- Pairing a list with a word of the same length is pairing it with its indices and reading the
word there. -/
private theorem zip_eq_map_zip_range {α : Type} (keys : List α) (T : List Bool)
    (f : α → ℕ → Bool) (hlen : T.length = keys.length)
    (hT : ∀ k (hk : k < keys.length), T.getD k false = f keys[k] k) :
    keys.zip T = (keys.zip (List.range keys.length)).map (fun p => (p.1, f p.1 p.2)) := by
  refine List.ext_getElem (by simp [hlen]) fun k hk hk' => ?_
  have hkT : k < keys.length := by simp at hk; omega
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and]
  rw [← hT k hkT, List.getD_eq_getElem]

/-- A traversal depends only on its calls at the list's elements. -/
private theorem mapM_congr_mem {α β : Type} {f g : α → ProbComp β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
      mapM_congr_mem fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- Traversing a list with a constant program repeats the program. -/
private theorem mapM_const {α β : Type} (c : ProbComp β) :
    ∀ l : List α, l.mapM (fun _ => c) = OracleComp.replicate l.length c
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.length_cons, OracleComp.replicate_succ, mapM_const c l]
    simp only [bind_pure_comp]

/-- Traversing with mapped programs maps the traversal. -/
private theorem mapM_map_program {α β γ : Type} (f : β → γ) (g : α → ProbComp β) :
    ∀ l : List α, l.mapM (fun a => f <$> g a) = List.map f <$> l.mapM g
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, mapM_map_program f g l, bind_map_left, map_bind, Functor.map_map,
      List.map_cons, bind_pure_comp]

/-- Traversing `List.range L` splits at an index `j < L` into the calls below `j`, the call at
`j` and the calls above `j`. -/
private theorem mapM_range_split {β : Type} (h : ℕ → ProbComp β) {j L : ℕ} (hj : j < L) :
    (List.range L).mapM h = (do
      let front ← (List.range j).mapM h
      let mid ← h j
      let back ← (List.range' (j + 1) (L - (j + 1))).mapM h
      pure (front ++ mid :: back)) := by
  have hrange : List.range L = List.range j ++ j :: List.range' (j + 1) (L - (j + 1)) := by
    have happ : List.range' 0 j ++ List.range' (0 + j) (L - j) = List.range' 0 (j + (L - j)) :=
      List.range'_append_1
    rw [Nat.zero_add, Nat.add_sub_cancel' hj.le] at happ
    rw [List.range_eq_range', List.range_eq_range', ← happ]
    obtain ⟨m, hm⟩ : ∃ m, L - j = m + 1 := ⟨L - (j + 1), by omega⟩
    rw [hm, List.range'_succ, show L - (j + 1) = m by omega]
  rw [hrange, List.mapM_append, List.mapM_cons]
  simp only [bind_assoc, pure_bind]

/-- Drawing keys and then a traversal over the keys paired with indices is a traversal that draws
each key with its call. -/
private theorem eval_replicate_bind_zip_mapM {α β γ ι : Type} (c : ProbComp α)
    (g : α → ι → ProbComp β) (l : List ι) (K : List α → List β → PMF γ) :
    (ProbComp.eval (OracleComp.replicate l.length c)).bind (fun keys =>
      (ProbComp.eval ((keys.zip l).mapM fun p => g p.1 p.2)).bind (K keys)) =
    (ProbComp.eval (l.mapM fun k => do
      let a ← c
      (a, ·) <$> g a k)).bind (fun pairs => K (pairs.map Prod.fst) (pairs.map Prod.snd)) := by
  induction l generalizing K with
  | nil => simp
  | cons k l ih =>
    simp only [List.length_cons, OracleComp.replicate_succ, List.mapM_cons, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, List.zip_cons_cons, List.map_cons]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun b => ?_)
    exact ih fun keys outs => K (a :: keys) (b :: outs)

/-- **Union bound over a traversal of `List.range L`.** -/
private theorem toOuterMeasure_mapM_range_exists_le {β : Type} (L : ℕ) (c : ℕ → ProbComp β)
    (bad : ℕ → Set β) {ε : ENNReal}
    (h : ∀ k < L, (ProbComp.eval (c k)).toOuterMeasure (bad k) ≤ ε) :
    (ProbComp.eval ((List.range L).mapM c)).toOuterMeasure
        {ys | ∃ k, ∃ hk : k < ys.length, ys[k] ∈ bad k} ≤ L * ε := by
  rw [ProbComp.eval_mapM_range, PMF.toOuterMeasure_map_apply]
  have hset : List.ofFn ⁻¹' {ys : List β | ∃ k, ∃ hk : k < ys.length, ys[k] ∈ bad k} =
      {w : Fin L → β | ∃ i : Fin L, w i ∈ bad i.val} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.length_ofFn, List.getElem_ofFn]
    exact ⟨fun ⟨k, hk, hw⟩ => ⟨⟨k, hk⟩, hw⟩, fun ⟨i, hw⟩ => ⟨i, i.isLt, hw⟩⟩
  rw [hset]
  refine (Probability.PMF.toOuterMeasure_piFin_exists_le _ (fun i => bad i.val)).trans ?_
  calc ∑ i : Fin L, (ProbComp.eval (c i)).toOuterMeasure (bad i)
      ≤ ∑ _i : Fin L, ε := Finset.sum_le_sum fun i _ => h i i.isLt
    _ = L * ε := by simp

/-- A failure bound at every possible first-stage outcome bounds the failure of the whole
experiment. -/
private theorem failProbability_bind_le {α : Type} (μ : PMF α) (f : α → Game) {ε : ℝ≥0}
    (h : ∀ a ∈ μ.support, Game.failProbability (f a) ≤ ε) :
    Game.failProbability (μ.bind f) ≤ ε := by
  have hadv := Game.advantage_bind_le_of_support μ f (fun _ => PMF.pure true) (ε := ε)
    fun a ha => by simpa only [Game.advantage_pure_true] using h a ha
  simpa only [PMF.bind_const, Game.advantage_pure_true] using hadv

/-- Drawing keys, then a traversal over the keys paired with target bits computed bitwise from
the keys, is a traversal that draws each key with its call. -/
private theorem eval_replicate_bind_zip_targets {α β γ : Type} (c : ProbComp α) (L : ℕ)
    (T : List α → List Bool) (f : α → ℕ → Bool)
    (hT : ∀ keys : List α, keys.length = L →
      (T keys).length = L ∧ ∀ k (hk : k < keys.length), (T keys).getD k false = f keys[k] k)
    (g : α × Bool → ProbComp β) (K : List α → List β → PMF γ) :
    (ProbComp.eval (OracleComp.replicate L c)).bind (fun keys =>
      (ProbComp.eval ((keys.zip (T keys)).mapM g)).bind (K keys)) =
    (ProbComp.eval ((List.range L).mapM fun k => do
      let a ← c
      (a, ·) <$> g (a, f a k))).bind
        (fun pairs => K (pairs.map Prod.fst) (pairs.map Prod.snd)) := by
  have hfuse := eval_replicate_bind_zip_mapM c (fun a k => g (a, f a k)) (List.range L) K
  rw [List.length_range] at hfuse
  rw [← hfuse]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hlen := ((ProbComp.mem_support_replicate_iff _ _ _).mp hkeys).1
  obtain ⟨hTlen, hTget⟩ := hT keys hlen
  rw [zip_eq_map_zip_range keys (T keys) f (hTlen.trans hlen.symm) hTget, hlen, List.mapM_map]
  rfl

/-- An experiment ending in a Boolean computed from its outcome fails with the probability that
the Boolean is `false`. -/
private theorem bind_pure_false {α : Type} (μ : PMF α) (f : α → Bool) :
    (μ.bind fun a => PMF.pure (f a)) false = μ.toOuterMeasure {a | f a = false} := by
  rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  cases h : f a <;> simp [h, Set.indicator]

/-- An experiment ending in a decision succeeds with the probability of the decision's event. -/
private theorem bind_pure_decide_true {α : Type} (μ : PMF α) (Q : α → Prop)
    {inst : DecidablePred Q} :
    (μ.bind fun a => PMF.pure (@decide (Q a) (inst a))) true = μ.toOuterMeasure {a | Q a} := by
  rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases h : Q a <;> simp [h, Set.indicator]

/-- Two-word XORs at width `m` agree when their bitwise XORs agree below `m`. -/
private theorem listXor_pair_eq_of_xor {m : ℕ} {a b a' b' : List Bool}
    (h : ∀ k < m, (a.getD k false ^^ b.getD k false) = (a'.getD k false ^^ b'.getD k false)) :
    listXor m [a, b] = listXor m [a', b'] := by
  refine List.ext_getElem (by simp) fun k hk hk' => ?_
  have hkm : k < m := by simpa using hk
  rw [← List.getD_eq_getElem (d := false), ← List.getD_eq_getElem (d := false),
    getD_listXor_pair m _ _ k hkm, getD_listXor_pair m _ _ k hkm, h k hkm]

private theorem xor_rotate (a b c : Bool) : (c ^^ (a ^^ b)) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem pmf_map_fun_const {α β : Type} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

private theorem toNNReal_le_of_le_coe {a : ENNReal} {b : ℝ≥0} (h : a ≤ b) : a.toNNReal ≤ b := by
  simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top h

/-- When every pair carries a key, `List.allSome` collects the keys. -/
private theorem exists_allSome_map_snd {α β : Type} {pairs : List (α × Option β)}
    (h : ∀ k (hk : k < pairs.length), pairs[k].2.isSome) :
    ∃ keys, (pairs.map Prod.snd).allSome = some keys := by
  refine List.exists_allSome_eq_some_iff.2 fun o ho => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ho
  exact Option.isSome_iff_exists.1 (by simpa using h k (by simpa using hk))

end Auxiliary

/-! ### One copy of the one-bit scheme -/

section Copy

variable (P : ProgrammablePRF MasterKey ProgKey)

/-- One copy of the one-bit scheme: sample a master key and program it at `x` to a bit chosen
from the key. -/
private noncomputable def progCopy (n : ℕ) (x : List Bool) (target : MasterKey → Bool) :
    ProbComp (MasterKey × Option ProgKey) := do
  let msk ← P.gen n
  (msk, ·) <$> P.prog n msk x [target msk]

/-- A copy programmed at `x` to the bit `b` is correct: programming returned a key that is
correct in the sense of `correctnessGame` for this copy. -/
private def CopyCorrect (n : ℕ) (x : List Bool) (b : Bool) (msk : MasterKey) :
    Option ProgKey → Prop
  | none => False
  | some sk => P.peval n sk x = [b] ∧
      ∀ x', P.valid n x' = true → x' ≠ x → P.peval n sk x' = P.eval n msk x'

/-- A correct copy returned a key. -/
private theorem isSome_of_copyCorrect {n : ℕ} {x : List Bool} {b : Bool} {msk : MasterKey}
    {sk? : Option ProgKey} (h : CopyCorrect P n x b msk sk?) : sk?.isSome := by
  cases sk? with
  | none => exact h.elim
  | some _ => rfl

/-- A copy fails with probability at most `2 ν`, also when its target bit depends on its key:
the failure event at a key-dependent bit is covered by the failure events at both bits. -/
private theorem toOuterMeasure_progCopy_le (hbit : ∀ n, P.outLen n = 1) {ν : ℕ → ℝ≥0}
    (hν : ∀ n x v, P.valid n x = true → v.length = P.outLen n →
      Game.failProbability (ProbComp.eval (P.correctnessGame n x v)) ≤ ν n)
    {n : ℕ} {x : List Bool} (hx : P.valid n x = true) (target : MasterKey → Bool) :
    (ProbComp.eval (progCopy P n x target)).toOuterMeasure
        {c | ¬ CopyCorrect P n x (target c.1) c.1 c.2} ≤ 2 * ν n := by
  classical
  let h (b : Bool) (msk : MasterKey) : ENNReal :=
    (ProbComp.eval (P.prog n msk x [b])).toOuterMeasure {sk | ¬ CopyCorrect P n x b msk sk}
  have hgame (b : Bool) : ProbComp.eval (P.correctnessGame n x [b]) false =
      ∑' msk, ProbComp.eval (P.gen n) msk * h b msk := by
    simp only [correctnessGame, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_congr fun msk => congrArg _ ?_
    simp only [h, PMF.toOuterMeasure_apply]
    refine tsum_congr fun sk? => ?_
    cases sk? with
    | none => simp [CopyCorrect, Set.indicator]
    | some sk =>
      simp only [PMF.pure_apply, Set.indicator, Set.mem_ofPred_eq, CopyCorrect, mul_ite, mul_one,
        mul_zero, Bool.false_eq, decide_eq_false_iff_not]
      congr 1
  have hfail (b : Bool) : ProbComp.eval (P.correctnessGame n x [b]) false ≤ ν n := by
    have hb := hν n x [b] hx (by simp [hbit])
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact ENNReal.coe_le_coe.mpr hb
  calc (ProbComp.eval (progCopy P n x target)).toOuterMeasure
        {c | ¬ CopyCorrect P n x (target c.1) c.1 c.2}
      = ∑' msk, ProbComp.eval (P.gen n) msk * h (target msk) msk := by
        simp only [progCopy, ProbComp.eval_bind, ProbComp.eval_map, PMF.toOuterMeasure_bind_apply,
          PMF.toOuterMeasure_map_apply]
        rfl
    _ ≤ ∑' msk, ProbComp.eval (P.gen n) msk * (h false msk + h true msk) := by
        gcongr with msk
        cases target msk
        · exact le_self_add
        · exact le_add_self
    _ = ProbComp.eval (P.correctnessGame n x [false]) false +
          ProbComp.eval (P.correctnessGame n x [true]) false := by
        rw [hgame, hgame, ← tsum_add]
        simp only [mul_add]
    _ ≤ ν n + ν n := add_le_add (hfail false) (hfail true)
    _ = 2 * ν n := by rw [two_mul]

end Copy

/-- **Theorem 5.3, programming correctness** ([GhoshalZhouShiPeng2025]): if the one-bit scheme
`P` satisfies programming correctness, so does `parallel P outLen` for every polynomially bounded
number of output bits (the failure probability grows by the factor `outLen n`).

Lengths and error: the valid points are those of `P` and there are `outLen n` output bits,
polynomially many by hypothesis. The construction fails at most with probability
`outLen n · 2 ν n` for the correctness error `ν` of `P`, counting a copy's `⊥`; this is negligible,
hence below one for all large `n`. -/
theorem parallel_programmingCorrect (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    (hbit : ∀ n, P.outLen n = 1) (hcorrect : P.ProgrammingCorrect)
    (houtLen : PolynomiallyBounded outLen) :
    (P.parallel outLen).ProgrammingCorrect := by
  obtain ⟨ν, hν, hbound⟩ := hcorrect
  refine ⟨fun n => (outLen n : ℝ≥0) * (2 * ν n),
    (Negligible.const_mul hν 2).polynomiallyBounded_mul houtLen, fun n x v hx hv => ?_⟩
  have hv' : v.length = outLen n := hv
  have hgen : (P.parallel outLen).gen n = (do
      let keys ← OracleComp.replicate (outLen n) (P.gen n)
      let pad ← BitString.sampleList (outLen n)
      pure (⟨keys, pad⟩ : ParallelKey MasterKey)) := rfl
  have hprog (msk : ParallelKey MasterKey) : (P.parallel outLen).prog n msk x v = (do
      let keys ← (msk.keys.zip (BitString.listXor (outLen n) [v, msk.pad])).mapM
        fun kb => P.prog n kb.1 x [kb.2]
      pure (keys.allSome.map fun keys => (⟨keys, msk.pad⟩ : ParallelProgKey ProgKey))) := rfl
  rw [correctnessGame, hgen]
  simp only [hprog, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine failProbability_bind_le _ _ fun pad hpad => ?_
  have hpadlen : pad.length = outLen n := by
    rw [BitString.eval_sampleList] at hpad
    exact BitString.length_of_mem_support_uniformList hpad
  rw [eval_replicate_bind_zip_targets (P.gen n) (outLen n)
    (fun _ => BitString.listXor (outLen n) [v, pad])
    (fun _ k => (BitString.listXor (outLen n) [v, pad]).getD k false)
    (fun _ _ => ⟨by simp, fun _ _ => rfl⟩)]
  rw [Game.failProbability, bind_pure_false]
  refine toNNReal_le_of_le_coe ((PMF.toOuterMeasure_mono _ ?_).trans
    ((toOuterMeasure_mapM_range_exists_le (outLen n) _
      (fun k => {c | ¬ CopyCorrect P n x
        ((BitString.listXor (outLen n) [v, pad]).getD k false) c.1 c.2})
      fun k _ => toOuterMeasure_progCopy_le P hbit hbound hx _).trans ?_))
  · rintro pairs ⟨hbad, hsupp⟩
    have hlen : pairs.length = outLen n := by
      simpa using ((ProbComp.mem_support_mapM_iff _ _ _).mp hsupp).length_eq.symm
    by_contra hnone
    have hcorr (k : ℕ) (hk : k < pairs.length) : CopyCorrect P n x
        ((BitString.listXor (outLen n) [v, pad]).getD k false) pairs[k].1 pairs[k].2 := by
      by_contra hk'
      exact hnone ⟨k, hk, hk'⟩
    obtain ⟨keys, hkeys⟩ := exists_allSome_map_snd fun k hk => isSome_of_copyCorrect P (hcorr k hk)
    have hkey (k : ℕ) (hk : k < pairs.length) : ∃ hk' : k < keys.length,
        CopyCorrect P n x ((BitString.listXor (outLen n) [v, pad]).getD k false) pairs[k].1
          (some keys[k]) := by
      obtain ⟨hk', hsome⟩ := getElem_eq_some_of_allSome_eq_some hkeys k (by simpa using hk)
      simp only [List.getElem_map] at hsome
      exact ⟨hk', hsome ▸ hcorr k hk⟩
    simp only [Set.mem_ofPred_eq, hkeys, Option.map_some, decide_eq_false_iff_not] at hbad
    apply hbad
    refine ⟨?_, fun x' hx' hne => ?_⟩
    · change BitString.listXor (outLen n)
        [keys.map (fun key => (P.peval n key x).headD false), pad] = v
      conv_rhs => rw [← listXor_listXor_right hv' pad]
      refine listXor_pair_congr (fun k hk => ?_) (fun _ _ => rfl)
      obtain ⟨hk', hck⟩ := hkey k (hlen ▸ hk)
      rw [show (keys.map fun key => (P.peval n key x).headD false).getD k false =
          (P.peval n keys[k] x).headD false by simp [List.getD_eq_getElem?_getD, hk'],
        hck.1]
      rfl
    · change BitString.listXor (outLen n)
          [keys.map (fun key => (P.peval n key x').headD false), pad] =
        BitString.listXor (outLen n)
          [(pairs.map Prod.fst).map (fun key => (P.eval n key x').headD false), pad]
      refine listXor_pair_congr (fun k hk => ?_) (fun _ _ => rfl)
      have hk'' : k < pairs.length := hlen ▸ hk
      obtain ⟨hk', hck⟩ := hkey k hk''
      rw [show (keys.map fun key => (P.peval n key x').headD false).getD k false =
          (P.peval n keys[k] x').headD false by simp [List.getD_eq_getElem?_getD, hk'],
        show ((pairs.map Prod.fst).map fun key => (P.eval n key x').headD false).getD k false =
          (P.eval n pairs[k].1 x').headD false by simp [List.getD_eq_getElem?_getD, hk''],
        hck.2 x' hx' hne]
  · exact le_of_eq (by push_cast; ring)


/-! ### Hybrids of the proof of general functional programming privacy -/

section Hybrids

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ) {σ Index : Type}

/-- The frame of the privacy experiments: run the first stage; on an invalid point output
`false`, otherwise continue with `inner` on the point, the member and the state. -/
private noncomputable def frame
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (inner : List Bool → Index → σ → ProbComp Bool) : ProbComp Bool := do
  let ((x, i), state) ← (adversary n).choose ()
  if P.valid n x then inner x i state else pure false

private theorem eval_frame_congr
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) {f g : List Bool → Index → σ → ProbComp Bool}
    (h : ∀ x i state, P.valid n x = true →
      ProbComp.eval (f x i state) = ProbComp.eval (g x i state)) :
    ProbComp.eval (frame P adversary n f) = ProbComp.eval (frame P adversary n g) := by
  simp only [frame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
  by_cases hx : P.valid n x = true
  · simp only [hx, ↓reduceIte, h x i state hx]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]

private theorem advantage_frame_le
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) {f g : List Bool → Index → σ → ProbComp Bool} {ε : ℝ≥0}
    (h : ∀ x i state, P.valid n x = true →
      Game.advantage (ProbComp.eval (f x i state)) (ProbComp.eval (g x i state)) ≤ ε) :
    Game.advantage (ProbComp.eval (frame P adversary n f))
      (ProbComp.eval (frame P adversary n g)) ≤ ε := by
  simp only [frame, ProbComp.eval_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun ⟨⟨x, i⟩, state⟩ => ?_
  by_cases hx : P.valid n x = true
  · simpa only [hx, ↓reduceIte] using h x i state hx
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

/-- The first bits at `x` of the copies with master keys `keys`: the word that `parallel` XORs with
its pad. -/
def evalBits (n : ℕ) (x : List Bool) (keys : List MasterKey) : List Bool :=
  keys.map fun key => (P.eval n key x).headD false

/-- The first bits of a list of programmed keys at `x`. -/
private def pevalBits (n : ℕ) (x : List Bool) (keys : List ProgKey) : List Bool :=
  keys.map fun key => (P.peval n key x).headD false

/-- Copy `k` programmed to its own bit XOR the `k`-th bit of `d`. -/
private noncomputable def shiftCopy (n : ℕ) (x d : List Bool) (k : ℕ) :
    ProbComp (MasterKey × Option ProgKey) :=
  progCopy P n x fun msk => (P.eval n msk x).headD false ^^ d.getD k false

/-- Hybrid 2 of the proof of Theorem 5.3: draw `u` and `w ← f(u)` first, program copy `k` to its
own bit XOR `uₖ ⊕ wₖ`, and compute the pad from the master keys as `Eval(msk, x) ⊕ u`. The
adversary receives `none` when some copy's programming failed. -/
private noncomputable def hyb2 (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) : ProbComp Bool := do
  let u ← BitString.sampleList (outLen n)
  let w ← F.apply n i u
  let pairs ← (List.range (outLen n)).mapM
    (shiftCopy P n x (BitString.listXor (outLen n) [u, w]))
  (adversary n).guess state ((pairs.map Prod.snd).allSome.map fun keys =>
    ⟨keys, BitString.listXor (outLen n) [evalBits P n x (pairs.map Prod.fst), u]⟩)

/-- Hybrid 3: as hybrid 2, with the pad computed from the programmed keys as
`PEval(sk, x) ⊕ w`. -/
private noncomputable def hyb3 (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) : ProbComp Bool := do
  let u ← BitString.sampleList (outLen n)
  let w ← F.apply n i u
  let pairs ← (List.range (outLen n)).mapM
    (shiftCopy P n x (BitString.listXor (outLen n) [u, w]))
  (adversary n).guess state ((pairs.map Prod.snd).allSome.map fun keys =>
    ⟨keys, BitString.listXor (outLen n) [pevalBits P n x keys, w]⟩)

/-- Copy `k` of the inner hybrid `j`: simulated below `j`, programmed otherwise. -/
private noncomputable def hopCopy (sim : ℕ → ProbComp ProgKey) (n : ℕ) (x d : List Bool)
    (j k : ℕ) : ProbComp (Option ProgKey) :=
  if k < j then some <$> sim n else Prod.snd <$> shiftCopy P n x d k

/-- Inner hybrid `j` between hybrids 3 and 4: the first `j` copies are simulated. -/
private noncomputable def hop (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n j : ℕ) (x : List Bool) (i : Index) (state : σ) : ProbComp Bool := do
  let u ← BitString.sampleList (outLen n)
  let w ← F.apply n i u
  let keys ← (List.range (outLen n)).mapM
    (hopCopy P sim n x (BitString.listXor (outLen n) [u, w]) j)
  (adversary n).guess state (keys.allSome.map fun keys =>
    ⟨keys, BitString.listXor (outLen n) [pevalBits P n x keys, w]⟩)

/-- The real experiment is hybrid 2: given the master keys, the pad is uniform, and so is the
value `u = Eval(msk, x) ⊕ pad` at the programmed point. -/
private theorem eval_real_eq_hyb2 (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) :
    ProbComp.eval (do
      let msk ← (P.parallel outLen).gen n
      let v ← F.apply n i ((P.parallel outLen).eval n msk x)
      let sk ← (P.parallel outLen).prog n msk x v
      (adversary n).guess state sk) = ProbComp.eval (hyb2 P outLen F adversary n x i state) := by
  have stepA : ProbComp.eval (do
      let msk ← (P.parallel outLen).gen n
      let v ← F.apply n i ((P.parallel outLen).eval n msk x)
      let sk ← (P.parallel outLen).prog n msk x v
      (adversary n).guess state sk) = ProbComp.eval (do
      let keys ← OracleComp.replicate (outLen n) (P.gen n)
      let u ← BitString.sampleList (outLen n)
      let w ← F.apply n i u
      let keys' ← (keys.zip (BitString.listXor (outLen n)
        [w, BitString.listXor (outLen n) [evalBits P n x keys, u]])).mapM
          fun kb => P.prog n kb.1 x [kb.2]
      (adversary n).guess state (keys'.allSome.map fun keys' =>
        ⟨keys', BitString.listXor (outLen n) [evalBits P n x keys, u]⟩)) := by
    simp only [parallel, evalBits, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun keys => ?_)
    conv_lhs => rw [← uniformList_map_listXor_left (outLen n)
      (keys.map fun key => (P.eval n key x).headD false)]
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    simp only [Function.comp_apply,
      BitString.listXor_pair_self_left_of_length _ (BitString.length_of_mem_support_uniformList hu)]
  have stepB : ProbComp.eval (do
      let keys ← OracleComp.replicate (outLen n) (P.gen n)
      let u ← BitString.sampleList (outLen n)
      let w ← F.apply n i u
      let keys' ← (keys.zip (BitString.listXor (outLen n)
        [w, BitString.listXor (outLen n) [evalBits P n x keys, u]])).mapM
          fun kb => P.prog n kb.1 x [kb.2]
      (adversary n).guess state (keys'.allSome.map fun keys' =>
        ⟨keys', BitString.listXor (outLen n) [evalBits P n x keys, u]⟩)) = ProbComp.eval (do
      let u ← BitString.sampleList (outLen n)
      let w ← F.apply n i u
      let keys ← OracleComp.replicate (outLen n) (P.gen n)
      let keys' ← (keys.zip (BitString.listXor (outLen n)
        [w, BitString.listXor (outLen n) [evalBits P n x keys, u]])).mapM
          fun kb => P.prog n kb.1 x [kb.2]
      (adversary n).guess state (keys'.allSome.map fun keys' =>
        ⟨keys', BitString.listXor (outLen n) [evalBits P n x keys, u]⟩)) := by
    simp only [ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun u => ?_)
    rw [PMF.bind_comm]
  rw [stepA, stepB, hyb2]
  simp only [ProbComp.eval_bind]
  refine congrArg _ (funext fun u => congrArg _ (funext fun w => ?_))
  rw [eval_replicate_bind_zip_targets (P.gen n) (outLen n)
    (fun keys => BitString.listXor (outLen n)
      [w, BitString.listXor (outLen n) [evalBits P n x keys, u]])
    (fun a k => (P.eval n a x).headD false ^^ (BitString.listXor (outLen n) [u, w]).getD k false)
    (fun keys hlen => ⟨BitString.length_listXor _ _, fun k hk => ?_⟩)]
  · rfl
  · have hkL : k < outLen n := hlen ▸ hk
    rw [BitString.getD_listXor_pair _ _ _ k hkL, BitString.getD_listXor_pair _ _ _ k hkL,
      BitString.getD_listXor_pair _ _ _ k hkL,
      show (evalBits P n x keys).getD k false = (P.eval n keys[k] x).headD false by
        simp [evalBits, List.getD_eq_getElem?_getD, hk], xor_rotate]

/-- Hybrids 2 and 3 differ only when some copy is incorrect at `x`. -/
private theorem advantage_hyb2_hyb3_le (hbit : ∀ n, P.outLen n = 1) {ν : ℕ → ℝ≥0}
    (hν : ∀ n x v, P.valid n x = true → v.length = P.outLen n →
      Game.failProbability (ProbComp.eval (P.correctnessGame n x v)) ≤ ν n)
    (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) (hx : P.valid n x = true) :
    Game.advantage (ProbComp.eval (hyb2 P outLen F adversary n x i state))
      (ProbComp.eval (hyb3 P outLen F adversary n x i state)) ≤
        (outLen n : ℝ≥0) * (2 * ν n) := by
  classical
  simp only [hyb2, hyb3, ProbComp.eval_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun u => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun w => ?_
  let key2 (pairs : List (MasterKey × Option ProgKey)) : Option (ParallelProgKey ProgKey) :=
    (pairs.map Prod.snd).allSome.map fun keys =>
      ⟨keys, BitString.listXor (outLen n) [evalBits P n x (pairs.map Prod.fst), u]⟩
  let key3 (pairs : List (MasterKey × Option ProgKey)) : Option (ParallelProgKey ProgKey) :=
    (pairs.map Prod.snd).allSome.map fun keys =>
      ⟨keys, BitString.listXor (outLen n) [pevalBits P n x keys, w]⟩
  refine (Game.advantage_bind_le_succProbability_bind _ _ _
    (fun pairs => PMF.pure (decide (key2 pairs ≠ key3 pairs)))
    fun pairs => ?_).trans ?_
  · by_cases h : key2 pairs = key3 pairs
    · simp only [key2, key3] at h
      rw [h]
      exact ⟨le_self_add, le_self_add⟩
    · have h1 : (PMF.pure (decide (key2 pairs ≠ key3 pairs))) true = 1 := by
        simp [h]
      rw [h1]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  · rw [Game.succProbability, bind_pure_decide_true]
    refine toNNReal_le_of_le_coe ((PMF.toOuterMeasure_mono _ ?_).trans
      ((toOuterMeasure_mapM_range_exists_le (outLen n) _
        (fun k => {c | ¬ CopyCorrect P n x ((P.eval n c.1 x).headD false ^^
          (BitString.listXor (outLen n) [u, w]).getD k false) c.1 c.2})
        fun k _ => toOuterMeasure_progCopy_le P hbit hν hx _).trans ?_))
    · rintro pairs ⟨hne, hsupp⟩
      have hlen : pairs.length = outLen n := by
        simpa using ((ProbComp.mem_support_mapM_iff _ _ _).mp hsupp).length_eq.symm
      by_contra hnone
      apply hne
      have hcorr (k : ℕ) (hk' : k < pairs.length) : CopyCorrect P n x
          ((P.eval n pairs[k].1 x).headD false ^^
            (BitString.listXor (outLen n) [u, w]).getD k false) pairs[k].1 pairs[k].2 := by
        by_contra hk''
        exact hnone ⟨k, hk', hk''⟩
      obtain ⟨keys, hkeys⟩ :=
        exists_allSome_map_snd fun k hk => isSome_of_copyCorrect P (hcorr k hk)
      simp only [key2, key3, hkeys, Option.map_some, Option.some.injEq, ParallelProgKey.mk.injEq,
        true_and]
      refine listXor_pair_eq_of_xor fun k hk => ?_
      have hk' : k < pairs.length := hlen ▸ hk
      obtain ⟨hk'', hsome⟩ := getElem_eq_some_of_allSome_eq_some hkeys k (by simpa using hk')
      simp only [List.getElem_map] at hsome
      have hck := hcorr k hk'
      rw [hsome] at hck
      rw [show (evalBits P n x (pairs.map Prod.fst)).getD k false =
          (P.eval n pairs[k].1 x).headD false by
            simp [evalBits, List.getD_eq_getElem?_getD, hk'],
        show (pevalBits P n x keys).getD k false = (P.peval n keys[k] x).headD false by
            simp [pevalBits, List.getD_eq_getElem?_getD, hk''],
        hck.1, BitString.getD_listXor_pair _ _ _ k hk]
      cases (P.eval n pairs[k].1 x).headD false <;> cases u.getD k false <;>
        cases w.getD k false <;> rfl
    · exact le_of_eq (by push_cast; ring)

private theorem hopCopy_zero (sim : ℕ → ProbComp ProgKey) (n : ℕ) (x d : List Bool) :
    hopCopy P sim n x d 0 = fun k => Prod.snd <$> shiftCopy P n x d k :=
  funext fun k => by simp [hopCopy]

/-- Hybrid 3 is the inner hybrid `0`. -/
private theorem eval_hyb3_eq_hop_zero (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) :
    ProbComp.eval (hyb3 P outLen F adversary n x i state) =
      ProbComp.eval (hop P outLen sim F adversary n 0 x i state) := by
  simp only [hyb3, hop, hopCopy_zero, mapM_map_program, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]


/-- Hybrid 5 of the proof of Theorem 5.3: all copies simulated and the pad computed from a uniform
word `w`. -/
private noncomputable def hyb5 (sim : ℕ → ProbComp ProgKey)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (state : σ) : ProbComp Bool := do
  let w ← BitString.sampleList (outLen n)
  let keys ← OracleComp.replicate (outLen n) (sim n)
  (adversary n).guess state (some ⟨keys, BitString.listXor (outLen n) [pevalBits P n x keys, w]⟩)

/-- The reduction to the random-to-random property of `F`: it forwards the privacy adversary's
member, keeps its state and point, and on the challenge `y` simulates every copy and sets the pad
to `PEval(sk, x) ⊕ y`. -/
private noncomputable def rtrReduction (sim : ℕ → ProbComp ProgKey)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ) :
    ℕ → TwoStage Unit Index (List Bool) Bool (σ × List Bool) := fun n =>
  { choose := fun _ => do
      let ((x, i), state) ← (adversary n).choose ()
      pure (i, (state, x))
    guess := fun s y =>
      if P.valid n s.2 then do
        let keys ← OracleComp.replicate (outLen n) (sim n)
        (adversary n).guess s.1
          (some ⟨keys, BitString.listXor (outLen n) [pevalBits P n s.2 keys, y]⟩)
      else pure false }

/-- The last inner hybrid simulates every copy. -/
private theorem eval_hop_last (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) (x : List Bool) (i : Index) (state : σ) :
    hop P outLen sim F adversary n (outLen n) x i state = (do
      let u ← BitString.sampleList (outLen n)
      let w ← F.apply n i u
      let keys ← OracleComp.replicate (outLen n) (sim n)
      (adversary n).guess state
        (some ⟨keys, BitString.listXor (outLen n) [pevalBits P n x keys, w]⟩)) := by
  have hcopies (d : List Bool) : (List.range (outLen n)).mapM (hopCopy P sim n x d (outLen n)) =
      List.map some <$> OracleComp.replicate (outLen n) (sim n) := by
    rw [mapM_congr_mem (g := fun _ => some <$> sim n) fun k hk => by
      simp [hopCopy, List.mem_range.mp hk], mapM_map_program, mapM_const, List.length_range]
  simp only [hop, hcopies, bind_map_left, allSome_map_some, Option.map_some]

/-- The last inner hybrid is the random-to-random reduction's experiment with the function. -/
private theorem eval_frame_hop_last (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n (outLen n))) =
      ProbComp.eval (F.randomToRandomRealGame outLen (rtrReduction P outLen sim adversary) n) := by
  simp only [frame, eval_hop_last, FunctionFamily.randomToRandomRealGame, rtrReduction,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
  by_cases hx : P.valid n x = true
  · simp only [hx, ↓reduceIte, ProbComp.eval_bind]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- Hybrid 5 is the random-to-random reduction's experiment without the function. -/
private theorem eval_frame_hyb5 (sim : ℕ → ProbComp ProgKey)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval (frame P adversary n fun x _ state => hyb5 P outLen sim adversary n x state) =
      ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen
        (rtrReduction P outLen sim adversary) n) := by
  simp only [frame, hyb5, FunctionFamily.randomToRandomIdealGame, rtrReduction,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
  by_cases hx : P.valid n x = true
  · simp only [hx, ↓reduceIte, ProbComp.eval_bind]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- Hybrid 5 is the ideal experiment with `parallelSim`: XOR with the uniform `w` makes the pad
uniform and independent of the simulated keys. -/
private theorem eval_frame_hyb5_eq_ideal (sim : ℕ → ProbComp ProgKey)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval (frame P adversary n fun x _ state => hyb5 P outLen sim adversary n x state) =
      ProbComp.eval
        ((P.parallel outLen).progPrivIdealGame (parallelSim outLen sim) adversary n) := by
  change _ = ProbComp.eval (frame P adversary n fun _ _ state => do
    let sk ← parallelSim outLen sim n
    (adversary n).guess state (some sk))
  refine eval_frame_congr P adversary n fun x _ state _ => ?_
  simp only [hyb5, parallelSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, BitString.eval_sampleList]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun keys => ?_)
  conv_rhs => rw [← uniformList_map_listXor_left (outLen n) (pevalBits P n x keys)]
  rw [PMF.bind_map]
  rfl

/-! #### The hop reduction -/

/-- The state the hop reduction keeps between its stages. -/
private structure HopState (σ ProgKey : Type) where
  /-- The privacy adversary's state. -/
  state : σ
  /-- The programmed point. -/
  point : List Bool
  /-- The hop index; `outLen n` when the index sampler failed. -/
  hop : ℕ
  /-- The bits `u ⊕ w` by which the copies are shifted. -/
  diff : List Bool
  /-- The word `w ← f(u)`. -/
  word : List Bool
  /-- The simulated keys of the copies below the hop index. -/
  front : List ProgKey

/-- The hop reduction to δ-XOR functional programming privacy of the one-bit scheme. It draws a
hop index `j` uniformly from `Fin (outLen n)` by capped rejection sampling with `n` trials (on
failure it outputs `false`), runs the privacy adversary's first stage, draws `u` and `w ← f(u)`,
simulates the copies below `j` and asks for copy `j` programmed with the XOR member
`Δ = [uⱼ ⊕ wⱼ]`. On the challenge key it programs the copies above `j` itself, sets the pad to
`PEval(sk, x) ⊕ w` and runs the adversary's second stage, with `none` if the challenge or a copy
it programs is `none`. -/
private noncomputable def hopReduction (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ) :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option ProgKey) Bool (HopState σ ProgKey) :=
  fun n =>
  { choose := fun _ => do
      let hop ← ProbComp.sampleUniformFinTrials (outLen n) n
      let ((x, i), state) ← (adversary n).choose ()
      let u ← BitString.sampleList (outLen n)
      let w ← F.apply n i u
      let d := BitString.listXor (outLen n) [u, w]
      let j := hop.elim (outLen n) Fin.val
      let front ← OracleComp.replicate j (sim n)
      pure ((x, [d.getD j false]), ⟨state, x, j, d, w, front⟩)
    guess := fun s sk =>
      if s.hop < outLen n then do
        let back ← (List.range' (s.hop + 1) (outLen n - (s.hop + 1))).mapM fun k =>
          Prod.snd <$> shiftCopy P n s.point s.diff k
        (adversary n).guess s.state ((s.front.map some ++ sk :: back).allSome.map fun keys =>
          ⟨keys, BitString.listXor (outLen n) [pevalBits P n s.point keys, s.word]⟩)
      else pure false }

/-- Split the copies of inner hybrid `j'` at an index `j < outLen n` at or below which `j'`
switches from simulated to programmed copies. -/
private theorem mapM_hopCopy_split (sim : ℕ → ProbComp ProgKey) (n : ℕ) (x d : List Bool)
    {j j' : ℕ} (hj : j < outLen n) (hjj' : j ≤ j') (hj' : j' ≤ j + 1) :
    (List.range (outLen n)).mapM (hopCopy P sim n x d j') = (do
      let front ← OracleComp.replicate j (sim n)
      let mid ← hopCopy P sim n x d j' j
      let back ← (List.range' (j + 1) (outLen n - (j + 1))).mapM fun k =>
        Prod.snd <$> shiftCopy P n x d k
      pure (front.map some ++ mid :: back)) := by
  rw [mapM_range_split _ hj, mapM_congr_mem (l := List.range j) (g := fun _ => some <$> sim n)
    fun k hk => by simp [hopCopy, show k < j' by have := List.mem_range.mp hk; omega],
    mapM_map_program, mapM_const, List.length_range,
    mapM_congr_mem (l := List.range' (j + 1) (outLen n - (j + 1)))
    (g := fun k => Prod.snd <$> shiftCopy P n x d k)
    fun k hk => by simp [hopCopy, show ¬ k < j' by have := (List.mem_range'_1.mp hk).1; omega],
    bind_map_left]

/-- The hop reduction's experiment with programmed keys averages the inner hybrids `j` over the
sampled index. -/
private theorem eval_hopReduction_real (hbit : ∀ n, P.outLen n = 1) (sim : ℕ → ProbComp ProgKey)
    (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen)
        (hopReduction P outLen sim F adversary) n) =
      (ProbComp.eval (ProbComp.sampleUniformFinTrials (outLen n) n)).bind fun jo =>
        jo.elim (PMF.pure false) fun j =>
          ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n j.val)) := by
  simp only [progPrivRealGame, hopReduction, xorFamily, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun jo => ?_)
  cases jo with
  | none =>
    simp only [Option.elim, lt_irrefl, ↓reduceIte]
    refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _)
    by_cases hx : P.valid n a.1.1 = true <;>
      simp [hx, PMF.bind_const, pmf_map_fun_const]
  | some j =>
    simp only [Option.elim, j.isLt, ↓reduceIte, frame, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : P.valid n x = true
    · simp only [hx, ↓reduceIte, hop, ProbComp.eval_bind]
      refine congrArg _ (funext fun u => congrArg _ (funext fun w => ?_))
      rw [mapM_hopCopy_split P outLen sim n x _ j.isLt le_rfl (Nat.le_succ _)]
      simp only [hopCopy, lt_irrefl, ↓reduceIte, shiftCopy, progCopy, hbit, listXor_one,
        List.headD_cons, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- The hop reduction's experiment with simulated keys averages the inner hybrids `j + 1`. -/
private theorem eval_hopReduction_ideal (sim : ℕ → ProbComp ProgKey) (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ)
    (n : ℕ) :
    ProbComp.eval (P.progPrivIdealGame sim (hopReduction P outLen sim F adversary) n) =
      (ProbComp.eval (ProbComp.sampleUniformFinTrials (outLen n) n)).bind fun jo =>
        jo.elim (PMF.pure false) fun j =>
          ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n (j.val + 1))) := by
  simp only [progPrivIdealGame, hopReduction, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun jo => ?_)
  cases jo with
  | none =>
    simp only [Option.elim, lt_irrefl, ↓reduceIte]
    refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _)
    by_cases hx : P.valid n a.1.1 = true <;>
      simp [hx, PMF.bind_const, pmf_map_fun_const]
  | some j =>
    simp only [Option.elim, j.isLt, ↓reduceIte, frame, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : P.valid n x = true
    · simp only [hx, ↓reduceIte, hop, ProbComp.eval_bind]
      refine congrArg _ (funext fun u => congrArg _ (funext fun w => ?_))
      rw [mapM_hopCopy_split P outLen sim n x _ j.isLt (Nat.le_succ _) le_rfl]
      simp only [hopCopy, Nat.lt_succ_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

end Hybrids


/-! ### Efficiency of the simulator and the reductions -/

section Certificates

variable {σ Index : Type}

/-- Encoding of the hop reduction's state: its fields framed in declaration order. -/
private enc_structure encHopState (encσ : σ ↪ List Bool) (encProgKey : ProgKey ↪ List Bool) :
    HopState σ ProgKey where
  state : encσ,
  point : encBits,
  hop : encUnary,
  diff : encBits,
  word : encBits,
  front : (encList encProgKey)

/-- The first bit of a word is its bit at index `0`. -/
private theorem headD_eq_getD_zero (l : List Bool) : l.headD false = l.getD 0 false := by
  cases l <;> rfl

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
@[fun_prop]
theorem computableInPolyTime_allSome {α γ : Type} {encIn : γ ↪ List Bool} {enc : α ↪ List Bool}
    {l : γ → List (Option α)} (hl : ComputableInPolyTime l encIn (encList (encOption enc))) :
    ComputableInPolyTime (fun c => (l c).allSome) encIn (encOption (encList enc)) := by
  have h : ComputableInPolyTime (fun l : List (Option α) => l.allSome) (encList (encOption enc))
      (encOption (encList enc)) := by
    simp only [allSome_eq_ite]
    fun_prop
  exact h.comp hl

/-- The one-bit word `[b]`, named so that automation sees it as one routine. -/
private def bitWord (b : Bool) : List Bool := [b]

private theorem computableInPolyTime_bitWord : ComputableInPolyTime bitWord encBool encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The first bits of programmed keys at a point are deterministic polynomial time. -/
private theorem computableInPolyTime_pevalBits (P : ProgrammablePRF MasterKey ProgKey)
    {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List ProgKey => pevalBits P p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encProgKey))) encBits := by
  have hpeval : ComputableInPolyTime (fun p : ℕ × ProgKey × List Bool => P.peval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encProgKey encBits)) encBits := hP.peval
  simp only [pevalBits, headD_eq_getD_zero]
  fun_prop

/-- The first bits of the copies with master keys at a point are deterministic polynomial time. -/
theorem computableInPolyTime_evalBits (P : ProgrammablePRF MasterKey ProgKey)
    {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List MasterKey => evalBits P p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encMasterKey))) encBits := by
  have heval : ComputableInPolyTime (fun p : ℕ × MasterKey × List Bool => P.eval p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encMasterKey encBits)) encBits := hP.eval
  simp only [evalBits, headD_eq_getD_zero]
  fun_prop

/-- The random-to-random reduction is uniform strict PPT. -/
private theorem isPPT_rtrReduction (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    {encIndex : Index ↪ List Bool} {encσ : σ ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ}
    (hA : TwoStage.IsPPT encUnit (encProd encBits encIndex)
      (encOption (encParallelProgKey encProgKey)) encBool encσ adversary) :
    TwoStage.IsPPT encUnit encIndex encBits encBool (encProd encσ encBits)
      (rtrReduction P outLen sim adversary) := by
  have hpevalBits := computableInPolyTime_pevalBits P hP
  have hvalid := hP.valid
  refine ⟨?_, ?_⟩
  · ppt [rtrReduction]
  · ppt [rtrReduction]

/-- A copy programmed at `x` to its own bit shifted by `dₖ` is strict PPT. -/
private theorem isPPTOn_shiftCopy (P : ProgrammablePRF MasterKey ProgKey)
    {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encUnary))) (encOption encProgKey)
      (fun p => Prod.snd <$> shiftCopy P p.1 p.2.1 p.2.2.1 p.2.2.2) := by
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
    headD_eq_getD_zero]

/-- The block rule of a uniform index below `L` as a natural number: a block of `⌊log₂ L⌋ + 1`
bits is accepted when its value is below `L`. It is `dyadicFinRejectionSpec L` followed by
`Fin.val` (`attempt_natIndexRejectionSpec`), with a type that does not depend on `L`. -/
def natIndexRejectionSpec (L : ℕ) : BlockRejectionSpec ℕ where
  width := Nat.log 2 L + 1
  attempt w := if BitString.boundedBinaryValue L w < L then
    some (BitString.boundedBinaryValue L w) else none

/-- An attempt of `natIndexRejectionSpec L` is an attempt of `dyadicFinRejectionSpec L`, as a
natural number. -/
theorem attempt_natIndexRejectionSpec (L : ℕ) (w : List Bool) :
    (natIndexRejectionSpec L).attempt w =
      ((dyadicFinRejectionSpec L).attempt w).map Fin.val := by
  simp only [natIndexRejectionSpec, dyadicFinRejectionSpec, finCutoffSpec, Fin.ofNat?,
    BitString.boundedBinaryValue_eq]
  by_cases h : BitString.binaryValue w < L
  · simp [h, min_eq_right h.le]
  · simp [h, min_eq_left (not_lt.mp h)]

/-- `t` trials of `natIndexRejectionSpec L` decode as `t` trials of `dyadicFinRejectionSpec L`,
as a natural number. -/
theorem decodeTrials_natIndexRejectionSpec (L : ℕ) :
    ∀ (t : ℕ) (w : List Bool), (natIndexRejectionSpec L).decodeTrials t w =
      ((dyadicFinRejectionSpec L).decodeTrials t w).map Fin.val
  | 0, _ => rfl
  | t + 1, w => by
    rw [BlockRejectionSpec.decodeTrials_succ, BlockRejectionSpec.decodeTrials_succ,
      attempt_natIndexRejectionSpec]
    have hwidth : (natIndexRejectionSpec L).width = (dyadicFinRejectionSpec L).width := rfl
    rw [hwidth]
    cases (dyadicFinRejectionSpec L).attempt (w.take (dyadicFinRejectionSpec L).width) with
    | none => exact decodeTrials_natIndexRejectionSpec L t _
    | some a => rfl

/-- The index below `L` drawn by `ProbComp.sampleUniformFinTrials L t`, as a natural number with
`L` on failure, is the capped sampler of `natIndexRejectionSpec L`. -/
theorem map_sampleUniformFinTrials_eq_sampleBlockCapped (L t : ℕ) :
    (fun o : Option (Fin L) => o.elim L Fin.val) <$> ProbComp.sampleUniformFinTrials L t =
      ProbComp.sampleBlockCapped (natIndexRejectionSpec L) L t := by
  simp only [ProbComp.sampleUniformFinTrials, ProbComp.sampleBlockCapped,
    ProbComp.sampleSeededTrials, Functor.map_map]
  congr 1
  funext w
  simp only [decodeTrials_natIndexRejectionSpec]
  cases (dyadicFinRejectionSpec L).decodeTrials t w <;> rfl

/-- The capped sampler of an index below `L a` with `t a` trials (`L a` on failure) is strict PPT
when `L` and `t` are computable in polynomial time in unary. -/
theorem isPPTOn_sampleBlockCapped_natIndexRejectionSpec {α : Type} {input : α ↪ List Bool}
    {L t : α → ℕ} (hL : ComputableInPolyTime L input encUnary)
    (ht : ComputableInPolyTime t input encUnary) :
    IsPPTOn input encUnary
      (fun a => ProbComp.sampleBlockCapped (natIndexRejectionSpec (L a)) (L a) (t a)) := by
  have hlog : ComputableInPolyTime (Nat.log 2) encUnary encUnary :=
    ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary
  exact isPPTOn_sampleBlockCapped ht (by simp only [natIndexRejectionSpec]; fun_prop)
    (by simp only [natIndexRejectionSpec]; fun_prop) hL

/-- The hop reduction is uniform strict PPT. -/
private theorem isPPT_hopReduction (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    {encIndex : Index ↪ List Bool} {encσ : σ ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim) {F : FunctionFamily Index} (hF : F.IsPPT encIndex)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (ParallelProgKey ProgKey)) Bool σ}
    (hA : TwoStage.IsPPT encUnit (encProd encBits encIndex)
      (encOption (encParallelProgKey encProgKey)) encBool encσ adversary) :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encProgKey) encBool
      (encHopState encσ encProgKey) (hopReduction P outLen sim F adversary) := by
  have hidx : IsPPTOn (encProd encUnary encUnit) encUnary (fun a : ℕ × Unit =>
      ProbComp.sampleBlockCapped (natIndexRejectionSpec (outLen a.1)) (outLen a.1) a.1) :=
    isPPTOn_sampleBlockCapped_natIndexRejectionSpec (by fun_prop) (by fun_prop)
  have hF' : IsPPTOn (encProd encUnary (encProd encIndex encBits)) encBits
      (fun p => F.apply p.1 p.2.1 p.2.2) := hF
  have hbitWord := computableInPolyTime_bitWord
  have hpevalBits := computableInPolyTime_pevalBits P hP
  have hshift := isPPTOn_shiftCopy P hP
  have hchoose : IsPPTOn (encProd encUnary encUnit)
      (encProd (encProd encBits encBits) (encHopState encσ encProgKey)) (fun a => do
        let j ← ProbComp.sampleBlockCapped (natIndexRejectionSpec (outLen a.1)) (outLen a.1) a.1
        let r ← (adversary a.1).choose ()
        let u ← BitString.sampleList (outLen a.1)
        let w ← F.apply a.1 r.1.2 u
        let front ← OracleComp.replicate j (sim a.1)
        pure ((r.1.1, bitWord ((BitString.listXor (outLen a.1) [u, w]).getD j false)),
          HopState.mk r.2 r.1.1 j (BitString.listXor (outLen a.1) [u, w]) w front)) := by
    ppt
  have hback : IsPPTOn
      (encProd encUnary (encProd (encHopState encσ encProgKey) (encOption encProgKey)))
      (encList (encOption encProgKey)) (fun a =>
        (List.range (outLen a.1 - (a.2.1.hop + 1))).mapM fun k =>
          Prod.snd <$> shiftCopy P a.1 a.2.1.point a.2.1.diff (a.2.1.hop + 1 + k)) := by
    ppt
  have hguess : IsPPTOn
      (encProd encUnary (encProd (encHopState encσ encProgKey) (encOption encProgKey)))
      encBool (fun a => if a.2.1.hop < outLen a.1 then do
        let back ← (List.range (outLen a.1 - (a.2.1.hop + 1))).mapM fun k =>
          Prod.snd <$> shiftCopy P a.1 a.2.1.point a.2.1.diff (a.2.1.hop + 1 + k)
        (adversary a.1).guess a.2.1.state
          ((a.2.1.front.map some ++ a.2.2 :: back).allSome.map fun keys =>
            ⟨keys, BitString.listXor (outLen a.1) [pevalBits P a.1 a.2.1.point keys, a.2.1.word]⟩)
      else pure false) := by
    ppt
  refine ⟨hchoose.congr fun a => congrArg ProbComp.eval ?_,
    hguess.congr fun ⟨n, s, sk⟩ => congrArg ProbComp.eval ?_⟩
  · rw [← map_sampleUniformFinTrials_eq_sampleBlockCapped, bind_map_left]
    rfl
  · simp only [hopReduction, List.range'_eq_map_range, List.mapM_map, Function.comp_def]

end Certificates

/-! ### Averaging over the capped hop index -/

/-- Averaging adjacent hybrids over an index drawn by capped rejection sampling (`false` on
failure) loses the factor `L` and the failure probability: `adv(G 0, G L) ≤ L · adv + 2^-t`, where
`adv` compares the averages of `G j` and of `G (j + 1)` over the index `j`. -/
theorem advantage_hybrid_capped_le {L : ℕ} (hL : 0 < L) (t : ℕ) (G : ℕ → Game) :
    Game.advantage (G 0) (G L) ≤ (L : ℝ≥0) * Game.advantage
      ((ProbComp.eval (ProbComp.sampleUniformFinTrials L t)).bind fun hop =>
        hop.elim (PMF.pure false) fun j => G j.val)
      ((ProbComp.eval (ProbComp.sampleUniformFinTrials L t)).bind fun hop =>
        hop.elim (PMF.pure false) fun j => G (j.val + 1)) + ((2 : ℝ≥0) ^ t)⁻¹ := by
  have : NeZero L := ⟨hL.ne'⟩
  set μ := ProbComp.eval (ProbComp.sampleUniformFinTrials L t) with hμ
  have hsome (j : Fin L) : μ (some j) = μ (some ⟨0, hL⟩) := by
    simp only [hμ, ProbComp.eval_sampleUniformFinTrials_some, PMF.uniformOfFintype_apply]
  set c : ℝ := (μ (some ⟨0, hL⟩)).toReal with hc
  set η : ℝ := (μ none).toReal with hη_def
  have hsum : η + L * c = 1 := by
    have h1 := Probability.PMF.sum_toReal μ
    rw [Fintype.sum_option] at h1
    simpa only [hsome, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hη : η ≤ ((2 : ℝ) ^ t)⁻¹ := by
    have h := ENNReal.toReal_mono (by simp) (ProbComp.eval_sampleUniformFinTrials_none_le L t)
    simpa [ENNReal.toReal_pow, inv_pow] using h
  have hsucc (H : ℕ → Game) : (Game.succProbability (μ.bind fun jo =>
      jo.elim (PMF.pure false) fun j => H j.val) : ℝ) =
        c * ∑ j : Fin L, (Game.succProbability (H j.val) : ℝ) := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
      Probability.PMF.bind_apply_toReal, Fintype.sum_option, Option.elim, hsome, Finset.mul_sum,
      PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_add]
    rfl
  have htel : ∑ j : Fin L, ((Game.succProbability (G j.val) : ℝ) -
      Game.succProbability (G (j.val + 1))) =
        Game.succProbability (G 0) - Game.succProbability (G L) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (Game.succProbability (G j) : ℝ) -
      Game.succProbability (G (j + 1)))]
    exact Finset.sum_range_sub' _ _
  have hadv : (Game.advantage
      (μ.bind fun jo => jo.elim (PMF.pure false) fun j => G j.val)
      (μ.bind fun jo => jo.elim (PMF.pure false) fun j => G (j.val + 1)) : ℝ) =
        c * Game.advantage (G 0) (G L) := by
    rw [Game.coe_advantage, Game.coe_advantage, hsucc G, hsucc (fun k => G (k + 1)), ← mul_sub,
      ← Finset.sum_sub_distrib, htel, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, hadv, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  have ha1 : (Game.advantage (G 0) (G L) : ℝ) ≤ 1 := by
    exact_mod_cast Game.advantage_le_one _ _
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  set a : ℝ := (Game.advantage (G 0) (G L) : ℝ)
  have hsplit : a = η * a + L * (c * a) := by linear_combination (-a) * hsum
  have hηa : η * a ≤ η := mul_le_of_le_one_right hη0 ha1
  linarith

/-- **Theorem 5.3, functional programming privacy with the simulator named**
([GhoshalZhouShiPeng2025], Section B.2): if the one-bit scheme `P` is PPT, satisfies programming
correctness and has δ-XOR functional programming privacy with the simulator `sim`, then for every
`δ′` and every δ′-random-to-random family `F` of PPT functions, `parallel P outLen` has functional
programming privacy with error `outLen n · δ n + δ′ n` and the simulator of the paper's proof,
`parallelSim outLen sim`: `outLen n` independent runs of `sim` and a uniform pad. `F` need not
preserve length (`FunctionFamily.PreservesLength`), which Definition 4.2 assumes.

The number of output bits is computable in polynomial time from the unary security parameter; the
paper asks only that it be polynomially bounded, and computability makes the simulator uniform.
`F` is random-to-random in the sense of `FunctionFamily.RandomToRandom`, where the distinguisher
chooses the member: a stronger hypothesis on `F` than the per-member condition of Definition 4.1
(module docstring of `CslibFrontier/Crypto/Computational/ProgrammablePRF/Basic.lean`).

Lengths and error: the valid points are those of `P` and there are `outLen n` output bits,
polynomially many since `outLen` is computable in polynomial time from unary. The error
`outLen n · δ n + δ′ n` is below one only if `δ n < 1 / outLen n`, which the hypotheses do not
ensure (`δ` and `δ′` are arbitrary); where it is at least one, privacy says nothing. -/
theorem parallel_functionalProgPrivateWith (P : ProgrammablePRF MasterKey ProgKey)
    (outLen : ℕ → ℕ) {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) (hbit : ∀ n, P.outLen n = 1)
    (hcorrect : P.ProgrammingCorrect) {δ : ℕ → ℝ≥0} {sim : ℕ → ProbComp ProgKey}
    (hsim : IsPPTOn encUnary encProgKey sim)
    (hprivate : P.FunctionalProgPrivateWith encProgKey encBits (xorFamily P.outLen) sim δ)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {Index : Type} (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) {δ' : ℕ → ℝ≥0}
    (hF : F.IsPPT encIndex) (hrtr : F.RandomToRandom encIndex (P.parallel outLen).outLen δ') :
    (P.parallel outLen).FunctionalProgPrivateWith (encParallelProgKey encProgKey) encIndex F
      (parallelSim outLen sim) (fun n => outLen n * δ n + δ' n) := by
  obtain ⟨νc, hνc, hcor⟩ := hcorrect
  have houtLenPB : PolynomiallyBounded outLen :=
    Turing.MultiTapeTM.ComputableInPolyTime.polynomiallyBounded houtLen
  intro σ encσ adversary hA
  obtain ⟨νB, hνB, hB⟩ := hprivate (encHopState encσ encProgKey)
    (hopReduction P outLen sim F adversary) (isPPT_hopReduction P outLen hP hsim hF houtLen hA)
  obtain ⟨νC, hνC, hC⟩ := hrtr (encProd encσ encBits) (rtrReduction P outLen sim adversary)
    (isPPT_rtrReduction P outLen hP hsim houtLen hA)
  refine ⟨fun n => (outLen n : ℝ≥0) * (2 * νc n) + ((outLen n : ℝ≥0) * νB n +
      ((2 : ℝ≥0) ^ n)⁻¹) + νC n,
    (((Negligible.const_mul hνc 2).polynomiallyBounded_mul houtLenPB).add
      ((hνB.polynomiallyBounded_mul houtLenPB).add negligible_inv_two_pow)).add hνC,
    fun n => ?_⟩
  have hreal : ProbComp.eval ((P.parallel outLen).progPrivRealGame F adversary n) =
      ProbComp.eval (frame P adversary n (hyb2 P outLen F adversary n)) := by
    change ProbComp.eval (frame P adversary n fun x i state => do
      let msk ← (P.parallel outLen).gen n
      let v ← F.apply n i ((P.parallel outLen).eval n msk x)
      let sk ← (P.parallel outLen).prog n msk x v
      (adversary n).guess state sk) = _
    exact eval_frame_congr P adversary n fun x i state _ =>
      eval_real_eq_hyb2 P outLen F adversary n x i state
  have h23 : Game.advantage (ProbComp.eval (frame P adversary n (hyb2 P outLen F adversary n)))
      (ProbComp.eval (frame P adversary n (hyb3 P outLen F adversary n))) ≤
        (outLen n : ℝ≥0) * (2 * νc n) :=
    advantage_frame_le P adversary n fun x i state hx =>
      advantage_hyb2_hyb3_le P outLen hbit hcor F adversary n x i state hx
  have h3 : ProbComp.eval (frame P adversary n (hyb3 P outLen F adversary n)) =
      ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n 0)) :=
    eval_frame_congr P adversary n fun x i state _ =>
      eval_hyb3_eq_hop_zero P outLen sim F adversary n x i state
  have hhop : Game.advantage
      (ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n 0)))
      (ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n (outLen n)))) ≤
        (outLen n : ℝ≥0) * δ n + ((outLen n : ℝ≥0) * νB n + ((2 : ℝ≥0) ^ n)⁻¹) := by
    rcases Nat.eq_zero_or_pos (outLen n) with h0 | hpos
    · rw [h0, Game.advantage_self]
      positivity
    · have havg := advantage_hybrid_capped_le hpos n
        (fun j => ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n j)))
      rw [← eval_hopReduction_real P outLen hbit sim F adversary n,
        ← eval_hopReduction_ideal P outLen sim F adversary n] at havg
      refine havg.trans ?_
      calc (outLen n : ℝ≥0) * Game.advantage _ _ + ((2 : ℝ≥0) ^ n)⁻¹
          ≤ (outLen n : ℝ≥0) * (δ n + νB n) + ((2 : ℝ≥0) ^ n)⁻¹ := by
            gcongr
            exact hB n
        _ = (outLen n : ℝ≥0) * δ n + ((outLen n : ℝ≥0) * νB n + ((2 : ℝ≥0) ^ n)⁻¹) := by ring
  have hlast : Game.advantage
      (ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n (outLen n))))
      (ProbComp.eval ((P.parallel outLen).progPrivIdealGame (parallelSim outLen sim) adversary n))
        ≤ δ' n + νC n := by
    rw [eval_frame_hop_last, ← eval_frame_hyb5_eq_ideal P outLen sim adversary n,
      eval_frame_hyb5]
    exact hC n
  calc Game.advantage (ProbComp.eval ((P.parallel outLen).progPrivRealGame F adversary n))
        (ProbComp.eval ((P.parallel outLen).progPrivIdealGame (parallelSim outLen sim)
          adversary n))
      ≤ Game.advantage (ProbComp.eval (frame P adversary n (hyb2 P outLen F adversary n)))
          (ProbComp.eval (frame P adversary n (hyb3 P outLen F adversary n))) +
        (Game.advantage
          (ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n 0)))
          (ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n (outLen n)))) +
        Game.advantage
          (ProbComp.eval (frame P adversary n (hop P outLen sim F adversary n (outLen n))))
          (ProbComp.eval ((P.parallel outLen).progPrivIdealGame (parallelSim outLen sim)
            adversary n))) := by
        rw [hreal]
        refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)
        rw [h3]
        exact Game.advantage_triangle _ _ _
    _ ≤ (outLen n : ℝ≥0) * (2 * νc n) + ((outLen n : ℝ≥0) * δ n +
          ((outLen n : ℝ≥0) * νB n + ((2 : ℝ≥0) ^ n)⁻¹) + (δ' n + νC n)) :=
        add_le_add h23 (add_le_add hhop hlast)
    _ = (outLen n : ℝ≥0) * δ n + δ' n + ((outLen n : ℝ≥0) * (2 * νc n) +
          ((outLen n : ℝ≥0) * νB n + ((2 : ℝ≥0) ^ n)⁻¹) + νC n) := by
        ring

/-- **Theorem 5.3, general functional programming privacy** ([GhoshalZhouShiPeng2025]): if the
one-bit scheme `P` is PPT, satisfies programming correctness and has δ-XOR functional programming
privacy, then `parallel P outLen` has `(outLen · δ)`-general functional programming privacy: for
every `δ′` and every δ′-random-to-random family `F` of PPT functions from `outLen n`-bit words to
`outLen n`-bit words, the advantage is at most `outLen n · δ n + δ′ n` plus a negligible function.
The simulator is `parallelSim outLen sim` for a simulator `sim` of `P`
(`parallel_functionalProgPrivateWith`).

The number of output bits is computable in polynomial time from the unary security parameter; the
paper asks only that it be polynomially bounded, and computability makes the simulator uniform.
`F` is random-to-random in the sense of `FunctionFamily.RandomToRandom`, where the distinguisher
chooses the member: a stronger hypothesis on `F` than the per-member condition of Definition 4.1
(module docstring of `CslibFrontier/Crypto/Computational/ProgrammablePRF/Basic.lean`). The δ-loss is
exactly the paper's `ℓout · δ`.

Lengths and error are those of `parallel_functionalProgPrivateWith`: the valid points of `P`,
`outLen n` output bits (polynomially many), and a δ-loss `outLen n · δ n` that is below one only if
`δ n < 1 / outLen n`, which the hypotheses do not ensure. -/
theorem parallel_generalFunctionalProgPrivate (P : ProgrammablePRF MasterKey ProgKey)
    (outLen : ℕ → ℕ) {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) (hbit : ∀ n, P.outLen n = 1)
    (hcorrect : P.ProgrammingCorrect) {δ : ℕ → ℝ≥0}
    (hprivate : P.XorFunctionalProgPrivate encProgKey δ)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (P.parallel outLen).GeneralFunctionalProgPrivate (encParallelProgKey encProgKey)
      (fun n => outLen n * δ n) := by
  obtain ⟨sim, hsim, hpriv⟩ := hprivate
  intro Index encIndex F δ' hF _ hrtr
  exact ⟨parallelSim outLen sim, isPPTOn_parallelSim outLen hsim houtLen,
    parallel_functionalProgPrivateWith P outLen hP hbit hcorrect hsim hpriv houtLen encIndex F hF
      hrtr⟩

end ProgrammablePRF

end Cslib.Crypto
