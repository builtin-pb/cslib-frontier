/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession

/-! # Heterogeneous multi-session UC composition tests -/

public section

namespace CslibFrontierTests.Crypto.UCHetMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open OracleComp (IsCostBounded)

/-- Select `α` for session `0` and `β` for session `1`. -/
abbrev boolOrNat (α β : Type) : Fin 2 → Type
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => β

/-- Party input types differ across sessions: session `0` takes `Bool`, session `1` takes `ℕ`. -/
abbrev HetSubIn : Fin 2 → Type := boolOrNat Bool ℕ

/-- Party output types differ across sessions: session `0` returns `Bool`,
session `1` returns `ℕ`. -/
abbrev HetSubOut : Fin 2 → Type := boolOrNat Bool ℕ

/-- Network backdoor query types (`Unit` on both sessions). -/
abbrev HetBackQ : Fin 2 → Type := fun _ => Unit

/-- Network backdoor reply types differ across sessions (`Option Bool` vs `Option ℕ`). -/
abbrev HetBackR : Fin 2 → Type := boolOrNat (Option Bool) (Option ℕ)

/-- Latch state for a typed relay functionality. -/
structure TypedLatchState (α : Type) : Type where
  /-- Current latched value, if any. -/
  val : Option α := none
  deriving DecidableEq

/-- Two-party typed latch functionality: `some x` writes `x`, `none` reads the stored value. -/
def latchFunc {α : Type} : IdealFunctionality 2 (Option α) α Unit (Option α) where
  State := TypedLatchState α
  init _ _ := pure { val := none }
  onInput _
    | some x => fun _ => pure (some x, { val := some x })
    | none => fun s => pure (s.val, s)
  onBackdoor _ s := pure (s.val, s)

/-- Heterogeneous ideal subroutine family: session `0` latches `Bool`, session `1` latches `ℕ`. -/
def hetFuncs :
    (j : Fin 2) → IdealFunctionality 2 (Option (HetSubIn j)) (HetSubOut j) (HetBackQ j)
      (HetBackR j)
  | ⟨0, _⟩ => latchFunc (α := Bool)
  | ⟨1, _⟩ => latchFunc (α := ℕ)

/-- Combine two optional values into an optional pair. -/
abbrev pairOpt {α β : Type} : Option α → Option β → Option (α × β)
  | some a, some b => some (a, b)
  | _, _ => none

/-- Heterogeneous hybrid protocol (`m = 2, n = 2`) querying both `Option Bool` (session `0`) and
`Option ℕ` (session `1`) subroutines and returning their pair. -/
def hetPairOuter :
    HetMultiHybridProtocol 2 2 (Option (Bool × ℕ)) (Bool × ℕ) Unit Unit
      (fun j => Option (HetSubIn j)) HetSubOut :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (p, some (b, k)) => fun s => do
            let b' ← ProbOracleComp.query
              (⟨0, p, (some b : Option (HetSubIn 0))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            let k' ← ProbOracleComp.query
              (⟨1, p, (some k : Option (HetSubIn 1))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            pure (pairOpt b' k', s)
        | .inl (p, none) => fun s => do
            let b' ← ProbOracleComp.query
              (⟨0, p, (none : Option (HetSubIn 0))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            let k' ← ProbOracleComp.query
              (⟨1, p, (none : Option (HetSubIn 1))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            pure (pairOpt b' k', s)
        | .inr () => fun s => pure ((), s) }

theorem hetFuncs_polyBounded : ∀ j, (hetFuncs j).toProtocol.PolyBounded 1
  | ⟨0, _⟩ => fun _ _ =>
    ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
      rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩
  | ⟨1, _⟩ => fun _ _ =>
    ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
      rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

theorem hetPairOuter_polyBounded : hetPairOuter.PolyBounded (Polynomial.C 2) := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
    rcases q with ⟨p, x⟩ | _
    · rcases x with _ | ⟨b, k⟩
      · exact ((IsCostBounded.query (Sum.inr (⟨0, p, (none : Option (HetSubIn 0))⟩ :
            HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ =>
            (IsCostBounded.query (Sum.inr (⟨1, p, (none : Option (HetSubIn 1))⟩ :
              HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
      · exact ((IsCostBounded.query (Sum.inr (⟨0, p, (some b : Option (HetSubIn 0))⟩ :
            HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ =>
            (IsCostBounded.query (Sum.inr (⟨1, p, (some k : Option (HetSubIn 1))⟩ :
              HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
    · exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private abbrev hetTestSpec :=
  hetSessionSpec 2 (fun j => Option (HetSubIn j)) HetSubOut
    (fun j => RoutedNetQ 2 (Option (HetSubIn j)) (HetBackQ j))
    (fun j => RoutedNetR (HetSubOut j) (HetBackR j))

/-- State-isolation test across heterogeneous sessions: writing `true` to session `0` leaves
session `1` at `none`, and writing `42` to session `1` leaves session `0` at `some true`. -/
example :
    ((hetSessionRouter (∅ : Finset (Fin 2)) (fun j => (hetFuncs j).toProtocol 0 ∅)).run do
      let _ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (0, some true)⟩
      let r₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (0, none)⟩
      let _ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (1, some 42)⟩
      let r₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (1, none)⟩
      let b₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inr (Sum.inr ())⟩
      pure (r₁, r₀, b₁)).eval =
        PMF.pure (none, some true, Sum.inr (some 42)) := by
  have hback :
      StateT.run
        ((Sum.inr : Option ℕ → RoutedNetR ℕ (Option ℕ)) <$>
          (fun s => pure (s.val, s) :
            StateT (TypedLatchState ℕ) (ProbOracleComp OracleSpec.empty) (Option ℕ)))
        ({ val := some 42 } : TypedLatchState ℕ) =
        pure ((Sum.inr (some 42) : RoutedNetR ℕ (Option ℕ)),
          ({ val := some 42 } : TypedLatchState ℕ)) := by
    rw [StateT.run_map]
    simp [StateT.run]
  dsimp only [StateT.run] at hback
  simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, hetFuncs, latchFunc,
    IdealFunctionality.toProtocol, SSP.parFinDep, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
  simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, Fin.cons_zero, Function.update_self, hback]

/-- Reply projection filters matching vs. mismatched heterogeneous session tags. -/
example :
    hetSubReply (Out := Bool × ℕ) (NetR := Unit) (SubOut := HetSubOut) (NR := HetBackR) 0
      (Sum.inr (Sum.inr ⟨0, Sum.inl (some true)⟩)) = Sum.inl (some true) ∧
    hetSubReply (Out := Bool × ℕ) (NetR := Unit) (SubOut := HetSubOut) (NR := HetBackR) 0
      (Sum.inr (Sum.inr ⟨1, Sum.inr (some 7)⟩)) = Sum.inl none :=
  ⟨rfl, rfl⟩

/-- End-to-end execution of `composeHetFamily hetPairOuter (fun j => (hetFuncs j).toProtocol)`:
writing `(true, 17)` via party `0` and reading via party `1` yields `some (true, 17)`. -/
example :
    (exec (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
      (dummyAdversary 2 _ _) ∅
      (fun _ _ => do
        let r₀ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
        let r₁ ← ProbOracleComp.query (Sum.inl (1, none))
        pure (r₀ == some (true, 17) && r₁ == some (true, 17))) 0 []).eval =
        PMF.pure true := by
  have habs :
      absorbHetMultiHybrid (NQ := fun j => HetBackQ j) (NR := fun j => HetBackR j) ∅ hetPairOuter
        (fun _ _ => do
          let r₀ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r₁ ← ProbOracleComp.query (Sum.inl (1, none))
          pure (r₀ == some (true, 17) && r₁ == some (true, 17))) 0 [] =
        (do
          let b₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (0, some true)⟩
          let k₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (0, some 17)⟩
          let b₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (1, none)⟩
          let k₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (1, none)⟩
          let r₀ := pairOpt b₀ k₀
          let r₁ := pairOpt b₁ k₁
          pure (r₀ == some (true, 17) && r₁ == some (true, 17))) := by
    dsimp only [absorbHetMultiHybrid, Machine.link, routeCorrupt, hetMultiHybridWrap, hetPairOuter,
      liftHetMultiParty]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [StateT.run]; simp only [Finset.notMem_empty, ↓reduceIte, map_bind]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]; dsimp only [OracleComp.sumHandler]
    erw [bind_assoc]
  rw [exec_composeHetFamily_dummy, habs]
  simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, hetFuncs, latchFunc,
    IdealFunctionality.toProtocol, SSP.parFinDep, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
  simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure]

/-- Type-checked `Realizes.composeHetFamily` instantiation on the heterogeneous `(Bool, ℕ)`
subroutine family. -/
example :
    Emulates (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
      (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol) :=
  Realizes.composeHetFamily hetPairOuter_polyBounded hetFuncs_polyBounded hetFuncs_polyBounded
    fun _ => Emulates.refl _

end CslibFrontierTests.Crypto.UCHetMultiSession
