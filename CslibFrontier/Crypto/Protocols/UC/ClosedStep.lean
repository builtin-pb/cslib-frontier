/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition

/-!
# Closed-Evaluation Step Lemmas for Hybrid Composition and Ideal Executions

Generic single-activation `Machine.closeEval` unfolding lemmas reused across UC constructions:

* `closeEval_corruptHybrid_inl`, `closeEval_corruptHybrid_inr_inr_inl`,
  `closeEval_corruptHybrid_inr_inr_inr`: evaluate `corruptRouter C ((hybridWrap M).comp P)` on
  honest party queries, protocol network queries, and sub-protocol queries by running `M` against
  `P`'s party port.
* `idealNetOracle`, `closeEval_execMachine_ideal_inl`, `closeEval_execMachine_ideal_inr`: evaluate
  `execMachine F.toProtocol S κ C` on party inputs and adversary queries, routing the simulator's
  network oracle calls through `idealNetOracle F C`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.idealNetOracle`: network-port oracle exposed to the simulator when
  interacting with `corruptRouter C (F.toProtocol κ C)`, with party-input and backdoor equations
  `Cslib.Crypto.Protocols.UC.idealNetOracle_inl` and
  `Cslib.Crypto.Protocols.UC.idealNetOracle_inr`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_corruptHybrid_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptHybrid_inr_inr_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_corruptHybrid_inr_inr_inr`: generic closed-step lemmas for
  corrupted hybrid-protocol composition.
* `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_execMachine_ideal_inr`: generic closed-step lemmas for
  `execMachine F.toProtocol S κ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Closed-step evaluation for `corruptRouter C ((hybridWrap M).comp P)` -/

/-- Closed evaluation of a routed hybrid composition `corruptRouter C ((hybridWrap M).comp P)` on
an honest party input (`i ∉ C`): `M`'s party handler runs with subroutine calls answered by
`P`'s party port. -/
theorem closeEval_corruptHybrid_inl {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)}
    {i : Fin n} (hi : i ∉ C) (x : In) {sA : M.State} {sP : P.State} :
    Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
      (.inl (i, x))).run (sA, sP)) =
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((P.handle (.inl q)).run t))
        ((M.handle (.inl (i, x))).run sA) sP).map
        fun ((reply, sA'), sP') => (reply, (sA', sP')) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  refine (Machine.closeEval_comp_handle (hybridWrap M) P (.inl (i, x)) sA sP).trans ?_
  refine (congrArg (PMF.map _) (closeEval_runFrom_liftParty P _ sP)).trans ?_
  rfl

/-- Closed evaluation of a routed hybrid composition `corruptRouter C ((hybridWrap M).comp P)` on
an outer network query `.inr (.inr (.inl q))`: `M`'s network handler runs with subroutine calls
answered by `P`'s party port and wraps the reply in `Sum.inr (Sum.inl _)`. -/
theorem closeEval_corruptHybrid_inr_inr_inl {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)}
    (q : NetQ) {sA : M.State} {sP : P.State} :
    Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
      (.inr (.inr (.inl q)))).run (sA, sP)) =
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((P.handle (.inl q)).run t))
        ((M.handle (.inr q)).run sA) sP).map
        fun ((reply, sA'), sP') =>
          ((Sum.inr (Sum.inl reply) : RoutedNetR Out (NetR ⊕ NR)), (sA', sP')) := by
  refine (closeEval_corruptRouter_inr_inr C _ (Sum.inl q) _).trans ?_
  refine (congrArg (PMF.map _)
    (Machine.closeEval_comp_handle (hybridWrap M) P (.inr (.inl q)) sA sP)).trans ?_
  have h1 : Machine.closeEval (P.runFrom (((hybridWrap (NQ := NQ) (NR := NR) M).handle
      (.inr (.inl q))).run sA) sP) =
      Machine.closeEval (P.runFrom ((fun p => ((Sum.inl p.1 : NetR ⊕ NR), p.2)) <$>
        liftParty ((M.handle (.inr q)).run sA)) sP) :=
    congrArg (fun prog => Machine.closeEval (P.runFrom prog sP))
      (hybridWrap_handle_inr_inl M q sA)
  have h2 : Machine.closeEval (P.runFrom ((fun p => ((Sum.inl p.1 : NetR ⊕ NR), p.2)) <$>
      liftParty ((M.handle (.inr q)).run sA)) sP) =
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((P.handle (.inl q)).run t))
        ((M.handle (.inr q)).run sA) sP).map
        fun p => (((Sum.inl p.1.1 : NetR ⊕ NR), p.1.2), p.2) := by
    rw [Machine.runFrom_map, Machine.closeEval_map, closeEval_runFrom_liftParty]
    rfl
  refine (congrArg (PMF.map _) (congrArg (PMF.map _) (h1.trans h2))).trans ?_
  exact ((congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)).trans rfl

/-- Closed evaluation of a routed hybrid composition `corruptRouter C ((hybridWrap M).comp P)` on
a subroutine query `.inr (.inr (.inr q))`: forwards `q` directly to `P`'s network port and wraps
the reply in `Sum.inr (Sum.inr _)`. -/
theorem closeEval_corruptHybrid_inr_inr_inr {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)}
    (q : NQ) {sA : M.State} {sP : P.State} :
    Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
      (.inr (.inr (.inr q)))).run (sA, sP)) =
      (Machine.closeEval ((P.handle (.inr q)).run sP)).map
        fun (reply, sP') =>
          ((Sum.inr (Sum.inr reply) : RoutedNetR Out (NetR ⊕ NR)), (sA, sP')) := by
  refine (closeEval_corruptRouter_inr_inr C _ (Sum.inr q) _).trans ?_
  refine (congrArg (PMF.map _)
    (Machine.closeEval_comp_handle (hybridWrap M) P (.inr (.inr q)) sA sP)).trans ?_
  have h1 : Machine.closeEval (P.runFrom (((hybridWrap (NQ := NQ) (NR := NR) M).handle
      (.inr (.inr q))).run sA) sP) =
      Machine.closeEval (P.runFrom ((fun a => ((Sum.inr a : NetR ⊕ NR), sA)) <$>
        ProbOracleComp.query (spec := protocolSpec n SubIn SubOut NQ NR) (Sum.inr q)) sP) :=
    congrArg (fun prog => Machine.closeEval (P.runFrom prog sP))
      (hybridWrap_handle_inr_inr M q sA)
  have h2 : Machine.closeEval (P.runFrom ((fun a => ((Sum.inr a : NetR ⊕ NR), sA)) <$>
      ProbOracleComp.query (spec := protocolSpec n SubIn SubOut NQ NR) (Sum.inr q)) sP) =
      (Machine.closeEval ((P.handle (.inr q)).run sP)).map
        fun p => (((Sum.inr p.1 : NetR ⊕ NR), sA), p.2) := by
    rw [Machine.runFrom_map, Machine.closeEval_map, Machine.runFrom_query]
    rfl
  refine (congrArg (PMF.map _) (congrArg (PMF.map _) (h1.trans h2))).trans ?_
  exact ((congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)).trans rfl

/-! ### Closed-step evaluation for `execMachine F.toProtocol S` -/

/-- Network-port oracle exposed to the simulator when interacting with
`corruptRouter C (F.toProtocol κ C)`: corrupted party inputs `.inl (i, x)` (`i ∈ C`) run
`F.onInput i x`, honest party inputs (`i ∉ C`) return `.inl none`, and backdoor queries `.inr q`
run `F.onBackdoor q`. -/
noncomputable def idealNetOracle {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) :
    (q : RoutedNetQ n In BackQ) → F.State →
      PMF (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR) q × F.State)
  | .inl (i, x), s =>
    if i ∈ C then ((F.onInput i x).run s).eval.map fun p => (Sum.inl p.1, p.2)
    else PMF.pure (.inl none, s)
  | .inr q, s => ((F.onBackdoor q).run s).eval.map fun p => (Sum.inr p.1, p.2)

/-- Evaluation of `idealNetOracle F C` on an adversary-routed party input `.inl (i, x)`. -/
theorem idealNetOracle_inl {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) (i : Fin n) (x : In)
    (s : F.State) :
    idealNetOracle F C (.inl (i, x)) s =
      if i ∈ C then
        PMF.map (fun p : Option Out × F.State => (Sum.inl p.1, p.2))
          ((F.onInput i x).run s).eval
      else PMF.pure (.inl none, s) := by
  by_cases hi : i ∈ C <;> simp only [idealNetOracle, hi, ↓reduceIte]

/-- Evaluation of `idealNetOracle F C` on an adversary backdoor query `.inr q`. -/
theorem idealNetOracle_inr {n : ℕ} {In Out BackQ BackR : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) (q : BackQ)
    (s : F.State) :
    idealNetOracle F C (.inr q) s =
      PMF.map (fun p : BackR × F.State => (Sum.inr p.1, p.2))
        ((F.onBackdoor q).run s).eval := by
  rfl

/-- Closed evaluation of `execMachine F.toProtocol S κ C` on a party-port input `.inl (i, x)`:
corrupted parties return `(none, s)`, while honest parties bypass `S` and evaluate
`(F.onInput i x).run s.2`. -/
theorem closeEval_execMachine_ideal_inl {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : In)
    (s : (execMachine F.toProtocol S κ C).State) :
    Machine.closeEval (((execMachine F.toProtocol S κ C).handle (.inl (i, x))).run s) =
      if i ∈ C then PMF.pure (none, s)
      else ((F.onInput i x).run s.2).eval.map fun p => (p.1, (s.1, p.2)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, execMachine_handle_inl_of_mem F.toProtocol S κ C hi]
    exact Machine.closeEval_pure (none, s)
  · simp only [hi, ↓reduceIte]
    rw [execMachine_handle_inl_of_notMem F.toProtocol S κ C hi x s, Machine.closeEval_map]
    exact congrArg (PMF.map _) (Machine.closeEval_sample ((F.onInput i x).run s.2))

/-- Closed evaluation of `execMachine F.toProtocol S κ C` on an adversary query `.inr q`:
runs `(S κ C).handle q` against `idealNetOracle F C`. -/
theorem closeEval_execMachine_ideal_inr {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (q : AdvQ) (sS : (S κ C).State) (sF : F.State) :
    (Machine.closeEval (((execMachine F.toProtocol S κ C).handle (.inr q)).run (sS, sF)) :
        PMF (AdvR × ((S κ C).State × F.State))) =
      (ProbOracleComp.runWith (idealNetOracle F C) (((S κ C).handle q).run sS) sF).map
        (fun ((r, sS'), sF') => (r, (sS', sF'))) := by
  have h := congrArg Machine.closeEval (execMachine_handle_inr F.toProtocol S κ C q (sS, sF))
  refine h.trans ?_
  rw [Machine.closeEval_map, closeEval_runFrom_liftNet]
  congr 1
  have horacle : (fun nq (t : F.State) =>
      Machine.closeEval
        (((corruptRouter C (F.toProtocol κ C)).handle (.inr nq)).run t)) =
      idealNetOracle F C := by
    funext nq t
    rcases nq with ⟨i, x⟩ | q'
    · rw [idealNetOracle_inl]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        rw [closeEval_corruptRouter_inr_inl_mem C (F.toProtocol κ C) hi x t]
        simp only [IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample]
        rfl
      · simp only [hi, ↓reduceIte]
        rw [closeEval_corruptRouter_inr_inl_notMem C (F.toProtocol κ C) hi x t]
        rfl
    · rw [closeEval_corruptRouter_inr_inr C (F.toProtocol κ C) q' t, idealNetOracle_inr]
      simp only [IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample]
      rfl
  exact congrFun (congrFun (congrArg ProbOracleComp.runWith horacle) _) sF

end Cslib.Crypto.Protocols.UC
