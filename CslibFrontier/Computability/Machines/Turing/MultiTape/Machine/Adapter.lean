/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence

/-!
# Tape adapters for effectful transition tables

An upstream `MultiTapeNTM.Adapter` specifies what a machine reads and how to carry out its
ordinary tape actions. `Turing.MultiTapeMachine.adapt` applies that adapter directly to a choice
of transitions. It retains the control type and the oracle interface.

## Main result

* `Turing.MultiTapeMachine.toTM_adapt`: adaptation commutes with deterministic conversion.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

universe v

variable {k k' : ℕ} {Symbol State Oracle : Type} {Choose : Type → Type v}

/-- Adapt the ordinary tape operation of a step and retain oracle communication verbatim. -/
def Action.mapStep (f : Turing.Action k Symbol State → Turing.Action k' Symbol State) :
    Action k Symbol State Oracle → Action k' Symbol State Oracle
  | .step action symbol move => .step (f action) symbol move
  | .query oracle next => .query oracle next

/-- Adapt the tape inputs and ordinary actions of the transition table. Oracle answer reads, query
writes, answer head moves, and query instructions pass through the adapter. -/
def adapt [Functor Choose] (machine : MultiTapeMachine k Symbol State Oracle Choose)
    (adapter : MultiTapeNTM.Adapter k k' Symbol State State) :
    MultiTapeMachine k' Symbol State Oracle Choose where
  initial := machine.initial
  tr state symbol work answer :=
    let heads : HeadSymbols k' Symbol := ⟨symbol, work⟩
    let inner := adapter.read heads
    Action.mapStep (adapter.action heads) <$>
      machine.tr state inner.inputSymbol inner.workTapeSymbols answer

/-- Adaptation of a deterministic table agrees with upstream's deterministic machine adapter. -/
theorem toTM_adapt (machine : MultiTapeMachine k Symbol State Empty Id)
    (adapter : MultiTapeNTM.Adapter k k' Symbol State State) :
    (machine.adapt adapter).toTM = machine.toTM.adapt adapter := by
  simp only [toTM, MultiTapeTM.adapt, adapt]
  congr 1 with state symbol work : 3
  simp only [MultiTapeTM.adaptedTr, MultiTapeTM.tr_ofTr]
  cases machine.tr state (adapter.read ⟨symbol, work⟩).inputSymbol
      (adapter.read ⟨symbol, work⟩).workTapeSymbols Empty.elim with
  | step action symbol move => rfl
  | query oracle next => exact oracle.elim

end Turing.MultiTapeMachine
