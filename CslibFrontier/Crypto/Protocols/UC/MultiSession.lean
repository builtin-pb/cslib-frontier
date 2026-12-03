/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Multi-session universal composition for a fixed session family

This module proves fixed-arity multi-session composition steps for this library's own call-bounded,
static-corruption port-model emulation notions (`UC.EmulatesDummyWithin`, `UC.EmulatesWithin`,
`UC.Emulates`, `UC.Realizes`), via explicit parallel simulation and the multi-session
state-separating hybrid bound `SSP.advantage_parFin_le_sum` [BrzuskaDFKK2018].

## Scope and relation to [Canetti2020]

These results adapt Theorem 22, Corollaries 23–24, and the heterogeneous-family extension of
Section 6.3 of [Canetti2020] to a **fixed number `m` of sessions chosen in advance; not dynamic
session creation; this is not the full Theorem 22**. Specifically:

1. **Fixed `Fin m` session family vs. dynamic `SID` spawning.** In Theorem 22 of [Canetti2020]
   (JACM p. 28:58; ePrint 2000/067, rev. February 11, 2020, p. 61), a calling protocol dynamically
   spawns `poly(κ)` subroutine sessions indexed by bitstring session identifiers across a recursive
   ITI call tree. Here `m : ℕ` is a fixed finite arity (`Fin m`) of depth-1 subroutine sessions,
   universally quantified over `{m : ℕ}` in every theorem (so concrete `EmulatesWithin` bounds
   instantiate `m := q.eval κ` at any fixed security parameter `κ`). Lazy first-touch spawning
   and dynamic session identifiers are not formalised here and are left to a follow-up.
2. **Heterogeneous §6.3 families with one fixed interface per side.** In Section 6.3 of
   [Canetti2020] (JACM p. 28:67; ePrint p. 70), distinct session identifiers may invoke distinct
   protocols. In `EmulatesDummyWithin.composeFamily` and `Emulates.composeFamily`, the protocol
   implementations and their private state types (`(π j κ C).State`, `(φ j κ C).State`) may vary
   with the session `j : Fin m`, while the party count `n`, party input/output types `SubIn` and
   `SubOut`, and each side's network message types (`NQ₁`, `NR₁` and `NQ₂`, `NR₂`) are shared
   across all `m` sessions.
3. **Library call-bounded statistical notions vs. PPT ITMs and §4.4.** Per-activation counting of
   oracle calls and private samples (`MultiHybridProtocol.PolyBounded`, `Protocol.PolyBounded`,
   `Adversary.PolyBounded`, `Environment.PolyBounded`) is this library's own convention (see the
   `Cslib.Crypto.Protocols.UC.Emulates` docstring); pure computation, state size, and message
   length are unbounded. By contrast, Section 4.4 of [Canetti2020] (JACM p. 28:48; ePrint p. 50)
   defines statistical emulation with computationally unbounded participants and quantitative
   running-time simulation overhead, and Theorem 22 is proved for PPT ITMs; no implication to or
   from Canetti's PPT or Section 4.4 notions is established here.
4. **Static same-party corruptions `C : Finset (Fin n)` vs. adaptive per-identity corruptions.**
   The calling protocol `ρ κ C` and all `m` subroutine sessions `corruptRouter C (σ j κ C)` share
   the same static corruption set `C`, fixed prior to execution.
5. **Structural type-level isolation and compliance vs. runtime predicates.** Subroutine-respecting
   isolation (each session `j : Fin m` is a closed `Machine OracleSpec.empty` package inside
   `SSP.parFin`), subroutine-exposing network addressing (`MultiNetQ.sub j q`), and `(π, φ, ξ)`-
   compliance (unrestricted `SubSessionCall m n SubIn`, corresponding to `ξ = univ`) are enforced
   statically by types rather than runtime directory queries.

Unlike the single-session theorem (`m = 1` in `UC.Emulates.compose`), where only `hρ` needs a
polynomial call budget, for `m ≥ 2` the single-hop hybrid distinguisher `sessionHopEnv` internally
simulates both real sessions `π j` (`j > j₀`) and ideal simulated sessions `(φ j, S j)` (`j < j₀`),
so polynomial call budgets on both `π` and `φ` (`hπ`, `hφ`) are essential—matching Canetti's
hypothesis that `ρ`, `π`, and `φ` are all bounded protocols.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SubSessionCall`: named record selecting a target subroutine session `j`
  and target party port `party`.
* `Cslib.Crypto.Protocols.UC.multiPartySpec`, `Cslib.Crypto.Protocols.UC.MultiHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.MultiHybridProtocol.PolyBounded`: multi-session hybrid protocols.
* `Cslib.Crypto.Protocols.UC.MultiNetQ`: composed network request port tagging outer vs.
  per-session subroutine traffic (paired with the sum reply type `NetR ⊕ RoutedNetR SubOut NR`).
* `Cslib.Crypto.Protocols.UC.sessionRouter`: `m` isolated static-corruption sessions via
  `SSP.parFin`.
* `Cslib.Crypto.Protocols.UC.multiHybridWrap`, `Cslib.Crypto.Protocols.UC.composeFamily`,
  `Cslib.Crypto.Protocols.UC.composeMulti`: multi-session subroutine replacement.
* `Cslib.Crypto.Protocols.UC.multiHybridSim`:
  parallel composition of per-session dummy-adversary simulators.
* `Cslib.Crypto.Protocols.UC.absorbMultiHybrid`, `Cslib.Crypto.Protocols.UC.sessionHopEnv`:
  absorbed multi-session environment and single-hop hybrid distinguisher.
* `Cslib.Crypto.Protocols.UC.sessionUnitPoly`, `Cslib.Crypto.Protocols.UC.sessionHopPoly`:
  explicit polynomial budget bounds for single-hop environments.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_composeFamily_dummy`: running `composeFamily ρ π` with the
  dummy adversary equals running `sessionRouter` against `absorbMultiHybrid`.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeFamily_multiHybridSim`: running `composeFamily ρ φ`
  with `multiHybridSim S` has the same output distribution as running `m` parallel ideal-world
  executions against `absorbMultiHybrid`.
* `Cslib.Crypto.Protocols.UC.advantage_composeFamily_le_sum`: telescoping hybrid bound reducing
  the `m`-session distinguishing advantage to the sum of `m` single-session advantages against
  `sessionHopEnv`.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeFamily`,
  `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeMulti`: fixed-session composition steps for
  dummy-adversary emulation.
* `Cslib.Crypto.Protocols.UC.EmulatesWithin.composeMulti`: fixed-session quantitative composition
  step with explicit simulator call overhead and distinguishing bound.
* `Cslib.Crypto.Protocols.UC.Emulates.composeFamily`,
  `Cslib.Crypto.Protocols.UC.Emulates.composeMulti`: fixed-session heterogeneous and homogeneous
  composition steps for `UC.Emulates`.
* `Cslib.Crypto.Protocols.UC.Realizes.composeMulti`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeMulti_trans`: fixed-session composition steps for
  `UC.Realizes`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 6.1 (Theorem 22 p. 28:58; Corollaries 23–24 p. 28:59), Section 6.2 (hybrid proof,
  pp. 28:59–28:67), and Section 6.3 (heterogeneous families, p. 28:67); IACR ePrint 2000/067
  (rev. February 11, 2020), pp. 61–62, 65, 70.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: `SSP.parFin` and `SSP.advantage_parFin_le_sum`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Ports, hybrid protocols, and session routing -/

/-- A subroutine party-port call from a multi-session hybrid protocol: delivers `input` to target
party port `party` of subroutine session `session` (or polls it). -/
abbrev SubSessionCall (m n : ℕ) (SubIn : Type) : Type :=
  HetSubSessionCall m n (fun _ => SubIn)

/-- The party-port interface of `m` subroutine sessions of `n` parties: each `SubSessionCall`
receives an optional output of the subroutine. -/
abbrev multiPartySpec (m n : ℕ) (SubIn SubOut : Type) : SubSessionCall m n SubIn → Type :=
  hetMultiPartySpec m n (fun _ => SubIn) (fun _ => SubOut)

/-- An `n`-party protocol in the multi-session hybrid model of `m` subroutine sessions with party
inputs `SubIn` and outputs `SubOut`. -/
abbrev MultiHybridProtocol (m n : ℕ) (In Out NetQ NetR SubIn SubOut : Type) : Type 1 :=
  HetMultiHybridProtocol m n In Out NetQ NetR (fun _ => SubIn) (fun _ => SubOut)

/-- Every activation of the multi-session hybrid protocol at security parameter `κ` makes at most
`p.eval κ` calls, counting private samples and subroutine calls. -/
abbrev MultiHybridProtocol.PolyBounded {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut) (p : Polynomial ℕ) : Prop :=
  HetMultiHybridProtocol.PolyBounded ρ p

/-- Network-side query to a multi-session composed protocol: either a query to the calling
protocol `ρ`'s own network port, or a query to subroutine session `session`'s routed network
port. -/
abbrev MultiNetQ (m : ℕ) (NetQ SubRoutedQ : Type) : Type :=
  HetMultiNetQ m NetQ (fun _ => SubRoutedQ)

/-- Parallel router for `m` independent subroutine sessions sharing the static corruption set `C`.
Each session `j : Fin m` owns its private state inside `SSP.parFin` and cannot inspect or mutate
any other session's state. -/
@[expose] def sessionRouter {m n : ℕ} {SubIn SubOut NQ NR : Type} (C : Finset (Fin n))
    (σ : Fin m → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)) :
    Machine OracleSpec.empty
      (SSP.sessionSpec m (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
        (RoutedNetR SubOut NR))) :=
  SSP.parFin fun j => corruptRouter C (σ j)

/-- A program calling only the multi-session subroutine party port, lifted to call the `m`-session
interface `SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)`. -/
@[expose] def liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    (program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    ProbOracleComp (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)))
        (Sum.inl k))
      fun c => ProbOracleComp.query
        (spec := SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
        (c.session, Sum.inl (c.party, c.input)))
    program

/-- Wrap a multi-session hybrid protocol machine so its subroutine party calls target
`SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)` and each subroutine session's network port
is exposed under `MultiNetQ.sub j` / `Sum.inr`. -/
@[expose] def multiHybridWrap {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
      (protocolSpec n In Out (MultiNetQ m NetQ NQ) (NetR ⊕ NR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => liftMultiParty ((M.handle (.inl p)).run s)
    | .inr (.outer q) => fun s => liftMultiParty ((Sum.inl <$> M.handle (.inr q)).run s)
    | .inr (.sub j q) => StateT.lift (Sum.inr <$>
        ProbOracleComp.query (spec := SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
          (j, Sum.inr q))

/-- Heterogeneous multi-session subroutine replacement: the hybrid protocol `ρ` with its `m`
subroutine sessions answered by the independent protocol family `σ : Fin m → Protocol …` behind
`sessionRouter C`, sharing the same parties and static corruption set `C`. -/
@[expose] def composeFamily {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : Fin m → Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  fun κ C => (multiHybridWrap (ρ κ C)).comp (sessionRouter C fun j => σ j κ C)

/-- Homogeneous multi-session subroutine replacement: `ρ` calling `m` independent instances of the
same protocol `σ`. -/
abbrev composeMulti {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  composeFamily ρ (fun _ => σ)

/-! ### Multi-session simulator, absorbed hybrid, and single-hop reduction environment -/

private def multiReplyPkg (m : ℕ) (SubOut NR : Type) :
    MultiReplyPkg m (fun _ => SubOut) (fun _ => NR) (RoutedNetR SubOut NR) where
  inj _ r := r
  proj _ r := r
  proj_inj _ _ := rfl

/-- The composed simulator for `composeFamily ρ π` against `composeFamily ρ φ`, running an
independent simulator `S j` for each subroutine session `j : Fin m`. -/
def multiHybridSim {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) :
    Adversary n
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₂)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) :=
  pkgMultiHybridSim (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) S

/-- Absorbing `ρ κ C` into an environment `Z` produces a distinguisher against the `m`-session
subroutine interface `SSP.sessionSpec m (protocolSpec n SubIn SubOut …)`. -/
@[expose] def absorbMultiHybrid {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (SSP.sessionSpec m
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)))
      Bool :=
  (routeCorrupt C (multiHybridWrap (ρ κ C))).link (Z κ z)

/-- Single-hop reduction environment for session `j₀`: runs ideal simulated sessions `(φ j, S j)`
for `j < j₀`, forwards session `j₀` externally, and runs real sessions `π j` for `j > j₀`. -/
@[expose] def sessionHopEnv {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (j₀ : Fin m) :
    Environment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) :=
  fun κ z =>
    SSP.hybridDistinguisher
      (fun j => corruptRouter C (π j κ C))
      (fun j => execMachine (φ j) (S j) κ C)
      (absorbMultiHybrid C ρ Z κ z)
      j₀

/-! ### Execution identities (via heterogeneous bridge) -/

/-- Running `composeFamily ρ π` with the dummy adversary is running `sessionRouter` against
`absorbMultiHybrid`. This is an equation of programs. -/
theorem exec_composeFamily_dummy {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : Fin m → Protocol n SubIn SubOut NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    exec (composeFamily ρ π) (dummyAdversary n _ _) C Z κ z =
      (sessionRouter C fun j => π j κ C).run (absorbMultiHybrid C ρ Z κ z) := by
  simp only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id, composeFamily, corruptRouter_comp, absorbMultiHybrid]

/-- Mapping over a multi-session party-interface program commutes with `liftMultiParty`. -/
theorem liftMultiParty_map {m n : ℕ} {SubIn SubOut NQ NR α β : Type} (f : α → β)
    (program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    liftMultiParty (NQ := NQ) (NR := NR) (f <$> program) = f <$> liftMultiParty program :=
  OracleComp.interpret_map _ _ _

section Bridge

private def multiSessToDepProg {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (program : ProbOracleComp (SSP.sessionSpec m E) α) :
    ProbOracleComp (SSP.depSessionSpec fun _ : Fin m => E) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (SSP.depSessionSpec fun _ : Fin m => E))
        (Sum.inl k))
      fun (q : Fin m × ιE) => OracleComp.query
        (spec := probOracleSpec (SSP.depSessionSpec fun _ : Fin m => E)) (Sum.inr ⟨q.1, q.2⟩))
    program

private theorem eval_run_parFin_eq_dep {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (G : Fin m → Machine OracleSpec.empty E) (A : ProbOracleComp (SSP.sessionSpec m E) α) :
    ((SSP.parFin G).run A).eval = ((SSP.parFinDep G).run (multiSessToDepProg A)).eval := by
  rw [SSP.eval_run (SSP.parFin G) A, SSP.eval_run (SSP.parFinDep G) (multiSessToDepProg A)]
  refine congrArg (SSP.parFin G).init.eval.bind (funext fun s => congrArg (PMF.map Prod.fst) ?_)
  rw [multiSessToDepProg, OracleComp.interpret_interpret]
  refine congrArg (fun h =>
      (OracleComp.interpret (m := StateT (SSP.parFin G).State PMF) h A).run s)
    (funext fun q => ?_)
  cases q with
  | inl k => simp only [sumHandler, OracleComp.interpret_query]; rfl
  | inr q => simp only [sumHandler, OracleComp.interpret_query]; rfl

private theorem multiSessToDepProg_pure {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type} (a : α) :
    multiSessToDepProg (E := E) (m := m) (pure a) = pure a := rfl

private theorem multiSessToDepProg_bind {m : ℕ} {ιE : Type} {E : ιE → Type} {α β : Type}
    (p : ProbOracleComp (SSP.sessionSpec m E) α)
    (k : α → ProbOracleComp (SSP.sessionSpec m E) β) :
    multiSessToDepProg (p >>= k) = multiSessToDepProg p >>= fun a => multiSessToDepProg (k a) := by
  rw [multiSessToDepProg]
  erw [OracleComp.interpret_bind]
  rfl

private theorem multiSessToDepProg_map {m : ℕ} {ιE : Type} {E : ιE → Type} {α β : Type}
    (f : α → β) (p : ProbOracleComp (SSP.sessionSpec m E) α) :
    multiSessToDepProg (f <$> p) = f <$> multiSessToDepProg p := by
  rw [multiSessToDepProg, OracleComp.interpret_map]; rfl

private theorem multiSessToDepProg_query_inl {m : ℕ} {ιE : Type} {E : ιE → Type} (k : ℕ) :
    multiSessToDepProg
      (OracleComp.query (spec := probOracleSpec (SSP.sessionSpec m E)) (.inl k)) =
      OracleComp.query (spec := probOracleSpec (SSP.depSessionSpec fun _ : Fin m => E))
        (.inl k) := by
  rw [multiSessToDepProg]
  erw [OracleComp.interpret_query]

private theorem multiSessToDepProg_query_inr {m : ℕ} {ιE : Type} {E : ιE → Type}
    (q : Fin m × ιE) :
    multiSessToDepProg
      (OracleComp.query (spec := probOracleSpec (SSP.sessionSpec m E)) (.inr q)) =
      OracleComp.query (spec := probOracleSpec (SSP.depSessionSpec fun _ : Fin m => E))
        (.inr ⟨q.1, q.2⟩) := by
  rw [multiSessToDepProg]
  erw [OracleComp.interpret_query]

private theorem liftMultiParty_bind {m n : ℕ} {SubIn SubOut NQ NR α β : Type}
    (p : ProbOracleComp (multiPartySpec m n SubIn SubOut) α)
    (k : α → ProbOracleComp (multiPartySpec m n SubIn SubOut) β) :
    liftMultiParty (NQ := NQ) (NR := NR) (p >>= k) =
      liftMultiParty p >>= fun a => liftMultiParty (k a) := by
  rw [liftMultiParty]
  erw [OracleComp.interpret_bind]
  rfl

private theorem liftHetMultiParty_bind {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α β : Type}
    (p : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α)
    (k : α → ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) β) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (p >>= k) =
      liftHetMultiParty p >>= fun a => liftHetMultiParty (k a) := by
  rw [liftHetMultiParty]
  erw [OracleComp.interpret_bind]
  rfl

private theorem liftMultiParty_query_inl {m n : ℕ} {SubIn SubOut NQ NR : Type} (k : ℕ) :
    liftMultiParty (NQ := NQ) (NR := NR)
      (OracleComp.query (spec := probOracleSpec (multiPartySpec m n SubIn SubOut)) (.inl k)) =
      OracleComp.query
        (spec := probOracleSpec (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)))
        (.inl k) := by
  rw [liftMultiParty]
  erw [OracleComp.interpret_query]

private theorem liftHetMultiParty_query_inl {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} (k : ℕ) :
    liftHetMultiParty (NQ := NQ) (NR := NR)
      (OracleComp.query (spec := probOracleSpec (hetMultiPartySpec m n SubIn SubOut)) (.inl k)) =
      OracleComp.query
        (spec := probOracleSpec
          (SSP.depSessionSpec fun j => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)))
        (.inl k) := by
  rw [liftHetMultiParty]
  erw [OracleComp.interpret_query]

private theorem liftMultiParty_query_inr {m n : ℕ} {SubIn SubOut NQ NR : Type}
    (c : SubSessionCall m n SubIn) :
    liftMultiParty (NQ := NQ) (NR := NR)
      (OracleComp.query (spec := probOracleSpec (multiPartySpec m n SubIn SubOut)) (.inr c)) =
      OracleComp.query
        (spec := probOracleSpec (SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR)))
        (.inr (c.session, Sum.inl (c.party, c.input))) := by
  rw [liftMultiParty]
  erw [OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  rfl

private theorem liftHetMultiParty_query_inr {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    (c : HetSubSessionCall m n SubIn) :
    liftHetMultiParty (NQ := NQ) (NR := NR)
      (OracleComp.query (spec := probOracleSpec (hetMultiPartySpec m n SubIn SubOut)) (.inr c)) =
      OracleComp.query
        (spec := probOracleSpec
          (SSP.depSessionSpec fun j => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)))
        (.inr ⟨c.session, Sum.inl (c.party, c.input)⟩) := by
  rw [liftHetMultiParty]
  erw [OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  rfl

private theorem multiSessToDepProg_liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    multiSessToDepProg (liftMultiParty (NQ := NQ) (NR := NR) prog) =
      liftHetMultiParty (NQ := fun _ => NQ) (NR := fun _ => NR) prog := by
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl k =>
      erw [liftMultiParty_bind, multiSessToDepProg_bind, liftHetMultiParty_bind,
        liftMultiParty_query_inl, multiSessToDepProg_query_inl, liftHetMultiParty_query_inl]
      exact bind_congr fun a => ih a
    | inr c =>
      erw [liftMultiParty_bind, multiSessToDepProg_bind, liftHetMultiParty_bind,
        liftMultiParty_query_inr, multiSessToDepProg_query_inr, liftHetMultiParty_query_inr]
      exact bind_congr fun a => ih a

private theorem runFrom_multiHybridWrap_eq_pkg {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR α : Type}
    (C : Finset (Fin n)) (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (κ : ℕ)
    (prog : ProbOracleComp (protocolSpec n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))) α)
    (s : (ρ κ C).State) :
    multiSessToDepProg ((routeCorrupt C (multiHybridWrap (ρ κ C))).runFrom prog s) =
      (routeCorrupt C
        (pkgMultiHybridWrap (multiReplyPkg m SubOut NR).inj (ρ κ C))).runFrom prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl k =>
      erw [Machine.runFrom_bind, Machine.runFrom_bind,
        runFrom_query_sample (routeCorrupt C (multiHybridWrap (ρ κ C))),
        runFrom_query_sample
          (routeCorrupt C (pkgMultiHybridWrap (multiReplyPkg m SubOut NR).inj (ρ κ C)))]
      rw [multiSessToDepProg_bind, multiSessToDepProg_map, multiSessToDepProg_query_inl,
        bind_map_left, bind_map_left]
      exact bind_congr fun a => ih a s
    | inr e =>
      erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.runFrom_query, multiSessToDepProg_bind]
      rcases e with p | (⟨i, x⟩ | q)
      · by_cases hp : p.1 ∈ C
        · simp only [routeCorrupt, hp, ↓reduceIte]
          erw [StateT.run_pure, StateT.run_pure, multiSessToDepProg_pure, pure_bind, pure_bind]
          exact ih none s
        · simp only [routeCorrupt, hp, ↓reduceIte, multiHybridWrap, pkgMultiHybridWrap,
            StateT.run]
          erw [multiSessToDepProg_liftMultiParty]
          exact bind_congr fun x => ih x.1 x.2
      · by_cases hi : i ∈ C
        · simp only [routeCorrupt, routeNet, hi, ↓reduceIte]
          erw [StateT.run_map, StateT.run_map, multiSessToDepProg_map]
          dsimp only [multiHybridWrap, pkgMultiHybridWrap, StateT.run]
          erw [multiSessToDepProg_liftMultiParty, bind_map_left, bind_map_left]
          exact bind_congr fun p => ih (Sum.inl p.1) p.2
        · simp only [routeCorrupt, routeNet, hi, ↓reduceIte]
          erw [StateT.run_pure, StateT.run_pure, multiSessToDepProg_pure, pure_bind, pure_bind]
          exact ih (.inl none) s
      · cases q with
        | outer q =>
          simp only [routeCorrupt, routeNet]
          erw [StateT.run_map, StateT.run_map, multiSessToDepProg_map]
          change ((fun p => (Sum.inr p.1, p.2)) <$>
              multiSessToDepProg
                (liftMultiParty ((Sum.inl <$> (ρ κ C).handle (.inr q)).run s))) >>= _ =
            ((fun p => (Sum.inr p.1, p.2)) <$>
              liftHetMultiParty ((Sum.inl <$> (ρ κ C).handle (.inr q)).run s)) >>= _
          conv_lhs =>
            erw [StateT.run_map, liftMultiParty_map, multiSessToDepProg_map, Functor.map_map,
              bind_map_left]
          conv_rhs => erw [StateT.run_map, liftHetMultiParty_map, Functor.map_map, bind_map_left]
          erw [multiSessToDepProg_liftMultiParty]
          exact bind_congr fun p => ih (Sum.inr (Sum.inl p.1)) p.2
        | sub j q =>
          simp only [routeCorrupt, routeNet, multiHybridWrap, pkgMultiHybridWrap, multiReplyPkg,
            StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map,
            multiSessToDepProg_map]
          erw [multiSessToDepProg_query_inr, bind_map_left, bind_map_left]
          exact bind_congr fun r => ih (Sum.inr (Sum.inr r)) s

private theorem multiSessToDepProg_sample {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (p : ProbComp α) :
    multiSessToDepProg (E := E) (m := m) (ProbOracleComp.sample p) = ProbOracleComp.sample p := by
  rw [multiSessToDepProg, ProbOracleComp.interpret_sample, ← OracleComp.substitute_eq_interpret]
  rfl

private theorem multiSessToDepProg_absorbMultiHybrid {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n)) (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)))
    (κ : ℕ) (z : List Bool) :
    multiSessToDepProg (absorbMultiHybrid C ρ Z κ z) =
      pkgAbsorbHetMultiHybrid (multiReplyPkg m SubOut NR) C ρ Z κ z := by
  simp only [absorbMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link]
  change multiSessToDepProg (ProbOracleComp.sample (ρ κ C).init >>= fun s => Prod.fst <$>
      (routeCorrupt C (multiHybridWrap (ρ κ C))).runFrom (Z κ z) s) = _
  rw [multiSessToDepProg_bind]
  erw [multiSessToDepProg_sample]
  refine congrArg (ProbOracleComp.sample (ρ κ C).init >>= ·) (funext fun s => ?_)
  rw [multiSessToDepProg_map]
  exact congrArg (Prod.fst <$> ·) (runFrom_multiHybridWrap_eq_pkg C ρ κ (Z κ z) s)

private theorem runFrom_sessionRouter_liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    (C : Finset (Fin n))
    (φ : Fin m → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α)
    (s : (sessionRouter C φ).State) :
    (sessionRouter C φ).runFrom (liftMultiParty prog) s =
      (hetSessionRouter C φ).runFrom (liftHetMultiParty prog) s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl k =>
      have hqL :
          (sessionRouter C φ).runFrom (liftMultiParty (OracleComp.query (.inl k) >>= cont)) s =
            ((fun a => (a, s)) <$> OracleComp.query (.inl k)) >>= fun x =>
              (sessionRouter C φ).runFrom (liftMultiParty (cont x.1)) x.2 := by
        erw [liftMultiParty_bind, liftMultiParty_query_inl, Machine.runFrom_bind,
          runFrom_query_sample (sessionRouter C φ) k s]
      have hqR :
          (hetSessionRouter C φ).runFrom
              (liftHetMultiParty (OracleComp.query (.inl k) >>= cont)) s =
            ((fun a => (a, s)) <$> OracleComp.query (.inl k)) >>= fun x =>
              (hetSessionRouter C φ).runFrom (liftHetMultiParty (cont x.1)) x.2 := by
        erw [liftHetMultiParty_bind, liftHetMultiParty_query_inl, Machine.runFrom_bind,
          runFrom_query_sample (hetSessionRouter C φ) k s]
        rfl
      rw [hqL, hqR, bind_map_left, bind_map_left]
      exact bind_congr fun a => ih a s
    | inr c =>
      have hqL :
          (sessionRouter C φ).runFrom (liftMultiParty (OracleComp.query (.inr c) >>= cont)) s =
            ((sessionRouter C φ).handle (c.session, Sum.inl (c.party, c.input))).run s >>= fun x =>
              (sessionRouter C φ).runFrom (liftMultiParty (cont x.1)) x.2 := by
        erw [liftMultiParty_bind, liftMultiParty_query_inr, Machine.runFrom_bind,
          Machine.runFrom_query (sessionRouter C φ) (c.session, Sum.inl (c.party, c.input)) s]
        rfl
      have hqR :
          (hetSessionRouter C φ).runFrom
              (liftHetMultiParty (OracleComp.query (.inr c) >>= cont)) s =
            ((hetSessionRouter C φ).handle ⟨c.session, Sum.inl (c.party, c.input)⟩).run s >>=
              fun x => (hetSessionRouter C φ).runFrom (liftHetMultiParty (cont x.1)) x.2 := by
        erw [liftHetMultiParty_bind, liftHetMultiParty_query_inr, Machine.runFrom_bind,
          Machine.runFrom_query (hetSessionRouter C φ) ⟨c.session, Sum.inl (c.party, c.input)⟩ s]
        rfl
      rw [hqL, hqR]
      have hhead :
          ((sessionRouter C φ).handle (c.session, Sum.inl (c.party, c.input))).run s =
            ((hetSessionRouter C φ).handle ⟨c.session, Sum.inl (c.party, c.input)⟩).run s :=
        rfl
      erw [hhead]
      exact bind_congr fun x => ih x.1 x.2

private theorem composeFamily_handle_eq_pkgCompose {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : Fin m → Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × In) ⊕ MultiNetQ m NetQ (RoutedNetQ n SubIn NQ))
    (s : ((composeFamily ρ φ) κ C).State) :
    (((composeFamily ρ φ) κ C).handle q).run s =
      (((pkgComposeHetFamily (multiReplyPkg m SubOut NR) ρ φ) κ C).handle q).run s := by
  rcases q with p | (outer | ⟨j, q⟩)
  · simp only [composeFamily, pkgComposeHetFamily, Machine.comp, multiHybridWrap,
      pkgMultiHybridWrap]
    exact congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (runFrom_sessionRouter_liftMultiParty C (fun j => φ j κ C) _ s.2)
  · simp only [composeFamily, pkgComposeHetFamily, Machine.comp, multiHybridWrap,
      pkgMultiHybridWrap]
    exact congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (runFrom_sessionRouter_liftMultiParty C (fun j => φ j κ C) _ s.2)
  · rfl

private theorem exec_composeFamily_eq_pkgCompose {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) :
    (exec (composeFamily ρ φ) (multiHybridSim S) C Z κ z).eval =
      (exec (pkgComposeHetFamily (multiReplyPkg m SubOut NR₂) ρ φ) (multiHybridSim S) C Z κ
        z).eval := by
  let M₁ := execMachine (composeFamily ρ φ) (multiHybridSim S) κ C
  let M₂ := execMachine (pkgComposeHetFamily (multiReplyPkg m SubOut NR₂) ρ φ)
    (multiHybridSim S) κ C
  let f : (corruptRouter C (composeFamily ρ φ κ C)).State →
      (corruptRouter C (pkgComposeHetFamily (multiReplyPkg m SubOut NR₂) ρ φ κ C)).State :=
    fun s => s
  have hmap_f {γ : Type} (x : ProbOracleComp OracleSpec.empty
      (γ × (corruptRouter C (composeFamily ρ φ κ C)).State)) :
      Prod.map (_root_.id : γ → γ) f <$> x = x := by
    have : Prod.map (_root_.id : γ → γ) f = id := funext fun ⟨_, _⟩ => rfl
    erw [this, id_map]
  have hcorrupt : ∀ q s,
      ((corruptRouter C (pkgComposeHetFamily (multiReplyPkg m SubOut NR₂) ρ φ κ C)).handle q).run
          (f s) =
        Prod.map _root_.id f <$> ((corruptRouter C (composeFamily ρ φ κ C)).handle q).run s := by
    intro q s
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · by_cases hi : i ∈ C
      · simp only [corruptRouter, hi, ↓reduceIte]
        erw [StateT.run_pure, map_pure]
        rfl
      · simp only [corruptRouter, hi, ↓reduceIte]
        erw [hmap_f, composeFamily_handle_eq_pkgCompose]
    · by_cases hi : i ∈ C
      · simp only [corruptRouter, routeNet, hi, ↓reduceIte]
        erw [StateT.run_map, StateT.run_map, hmap_f, composeFamily_handle_eq_pkgCompose]
        rfl
      · simp only [corruptRouter, routeNet, hi, ↓reduceIte]
        erw [StateT.run_pure, map_pure]
        rfl
    · simp only [corruptRouter, routeNet]
      erw [StateT.run_map, StateT.run_map, hmap_f, composeFamily_handle_eq_pkgCompose]
      rfl
  refine SSP.eval_run_eq_of_represent M₁ M₂ (Prod.map _root_.id f) ?_ (fun q ⟨sA, sP⟩ => ?_) (Z κ z)
  · have : (Prod.map _root_.id f : M₁.State → M₂.State) = id := funext fun ⟨_, _⟩ => rfl
    erw [this, PMF.map_id]; rfl
  · have hstep := Machine.comp_handle_map_state
      (liftAdversary (multiHybridSim S κ C))
      (corruptRouter C (pkgComposeHetFamily (multiReplyPkg m SubOut NR₂) ρ φ κ C))
      (corruptRouter C (composeFamily ρ φ κ C))
      f hcorrupt q ⟨sA, sP⟩
    dsimp only [M₁, M₂, execMachine]
    conv_rhs => erw [hstep, Machine.closeProgram_map, ProbComp.eval_map]
    rfl

end Bridge

/-- Running `composeFamily ρ φ` with `multiHybridSim S` has the same output distribution as
running `m` parallel ideal-world executions `execMachine (φ j) (S j) κ C` against
`absorbMultiHybrid`. -/
theorem eval_exec_composeFamily_multiHybridSim {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) :
    (exec (composeFamily ρ φ) (multiHybridSim S) C Z κ z).eval =
      ((SSP.parFin fun j => execMachine (φ j) (S j) κ C).run
        (absorbMultiHybrid C ρ Z κ z)).eval := by
  rw [exec_composeFamily_eq_pkgCompose, multiHybridSim,
    eval_exec_pkgComposeHetFamily_pkgMultiHybridSim (multiReplyPkg m SubOut NR₁)
      (multiReplyPkg m SubOut NR₂),
    eval_run_parFin_eq_dep, multiSessToDepProg_absorbMultiHybrid]

/-! ### Hybrid telescoping advantage bound and polynomial call budgets -/

/-- Hybrid telescoping bound for `m` fixed sessions: the dummy-adversary distinguishing advantage
between `composeFamily ρ π` and `composeFamily ρ φ` (under `multiHybridSim S`) is at most the
sum over `j : Fin m` of the single-session dummy-adversary distinguishing advantages between `π j`
and `φ j` against `sessionHopEnv C ρ π φ S Z j`. -/
theorem advantage_composeFamily_le_sum {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁)
    (φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂)
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) :
    advantage (composeFamily ρ π) (composeFamily ρ φ)
        (dummyAdversary n _ _) (multiHybridSim S) C Z κ z ≤
      ∑ j : Fin m,
        advantage (π j) (φ j) (dummyAdversary n _ _) (S j) C
          (sessionHopEnv C ρ π φ S Z j) κ z := by
  rw [advantage, exec_composeFamily_dummy, eval_exec_composeFamily_multiHybridSim]
  refine (SSP.advantage_parFin_le_sum
    (fun j => corruptRouter C (π j κ C))
    (fun j => execMachine (φ j) (S j) κ C)
    (absorbMultiHybrid C ρ Z κ z)).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [advantage, SSP.advantage, sessionHopEnv, exec, execMachine, dummyAdversary,
    Machine.liftRight_id, Machine.run_comp, Machine.link_id]

private theorem isQueryBounded_liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR α : Type}
    {program : ProbOracleComp (multiPartySpec m n SubIn SubOut) α} {t : ℕ}
    (h : OracleComp.IsQueryBounded program t) :
    OracleComp.IsQueryBounded (liftMultiParty (NQ := NQ) (NR := NR) program) t := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  cases q with
  | inl k => exact OracleComp.IsCostBounded.query (Sum.inl k)
  | inr c => exact OracleComp.IsCostBounded.query (Sum.inr (c.session, Sum.inl (c.party, c.input)))

/-- Wrapping a `t`-bounded multi-session hybrid machine yields a `(t + 1)`-bounded machine
(accounting for `1`-query forwarding of `.inr (.sub j q)`). -/
theorem isBounded_multiHybridWrap {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {t : ℕ} (h : M.IsBounded t) :
    (multiHybridWrap (NQ := NQ) (NR := NR) M).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | outer | ⟨j, q⟩
  · exact (isQueryBounded_liftMultiParty (h.2 (.inl p) s)).mono (Nat.le_succ t)
  · dsimp only [multiHybridWrap] at s ⊢
    change OracleComp.IsQueryBounded
      (liftMultiParty ((Sum.inl <$> M.handle (.inr outer)).run s)) (t + 1)
    rw [StateT.run_map, liftMultiParty_map, ← bind_pure_comp]
    refine ((isQueryBounded_liftMultiParty (h.2 (.inr outer) s)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_succ t)
  · change OracleComp.IsQueryBounded ((StateT.lift (Sum.inr <$>
      ProbOracleComp.query (spec := SSP.sessionSpec m (protocolSpec n SubIn SubOut NQ NR))
        (j, Sum.inr q))).run s) (t + 1)
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map, ← bind_pure_comp]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (j, Sum.inr q))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_add_left 1 t)

/-- Absorbing a `pρ`-bounded multi-session hybrid protocol into a `pZ`-bounded environment gives
query bound `(absorbPoly pZ pρ).eval κ`. -/
theorem absorbMultiHybrid_polyBounded {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (C : Finset (Fin n))
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    ∀ κ z, (absorbMultiHybrid C ρ Z κ z).IsQueryBounded ((absorbPoly pZ pρ).eval κ) := by
  intro κ z
  refine (Machine.isQueryBounded_link
    (isBounded_routeCorrupt C (isBounded_multiHybridWrap (hρ κ C))) (hZ κ z)).mono (le_of_eq ?_)
  simp [absorbPoly, Polynomial.eval_ofNat]

/-- Composing a `pρ`-bounded multi-session hybrid protocol with a family of `pσ`-bounded
protocols yields a `((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ)`-bounded
composed protocol. -/
theorem composeFamily_polyBounded {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : Fin m → Protocol n SubIn SubOut NQ NR} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : ∀ j, (σ j).PolyBounded pσ) :
    (composeFamily ρ σ).PolyBounded
      ((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ) := fun κ C =>
  ((isBounded_multiHybridWrap (hρ κ C)).comp
    (SSP.isBounded_parFin fun j => isBounded_routeCorrupt C (hσ j κ C))).mono (le_of_eq (by simp))

/-- Parallel composition `multiHybridSim S` of `pS`-bounded simulators has polynomial call budget
`Polynomial.C m * pS + 1`. -/
theorem multiHybridSim_polyBounded {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {pS : Polynomial ℕ} (hS : ∀ j, (S j).PolyBounded pS) :
    (multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (Polynomial.C m * pS + 1) :=
  pkgMultiHybridSim_polyBounded (multiReplyPkg m SubOut NR₁) (multiReplyPkg m SubOut NR₂) hS

/-- Each single-hop hybrid distinguisher `sessionHopEnv C ρ π φ S Z j₀` has polynomial call budget
`sessionHopPoly m pZ pρ pπ pφ pD`. -/
theorem sessionHopEnv_polyBounded {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (C : Finset (Fin n))
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
        (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {pρ pπ pφ pD pZ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ)
    (hφ : ∀ j, (φ j).PolyBounded pφ) (hS : ∀ j, (S j).PolyBounded pD)
    (hZ : Z.PolyBounded pZ) (j₀ : Fin m) :
    (sessionHopEnv C ρ π φ S Z j₀).PolyBounded (sessionHopPoly m pZ pρ pπ pφ pD) := by
  intro κ z
  have hreal : ∀ j : Fin m,
      (corruptRouter C (π j κ C)).IsBounded ((sessionUnitPoly pπ pφ pD).eval κ) := fun j =>
    (isBounded_routeCorrupt C (hπ j κ C)).mono (by simp [sessionUnitPoly])
  have hideal : ∀ j : Fin m,
      (execMachine (φ j) (S j) κ C).IsBounded ((sessionUnitPoly pπ pφ pD).eval κ) := fun j =>
    ((Machine.isBounded_liftRight (partySpec n SubIn SubOut) (hS j κ C)).comp
      (isBounded_routeCorrupt C (hφ j κ C))).mono (by simp [sessionUnitPoly])
  refine (SSP.isQueryBounded_hybridDistinguisher
    (fun j => corruptRouter C (π j κ C)) (fun j => execMachine (φ j) (S j) κ C)
    j₀ hreal hideal (absorbMultiHybrid_polyBounded C hρ hZ κ z)).mono (le_of_eq ?_)
  simp only [sessionHopPoly, sessionUnitPoly, absorbPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]

/-! ### Multi-session UC composition theorems -/

private theorem emulatesDummyWithin_mono_bound {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {π : Protocol n In Out NQ₁ NR₁} {φ : Protocol n In Out NQ₂ NR₂}
    {pD pD' : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : EmulatesDummyWithin π φ pD ε) (hp : ∀ κ, pD.eval κ ≤ pD'.eval κ) :
    EmulatesDummyWithin π φ pD' ε := by
  rcases h with ⟨S_D, hSD, hadv⟩
  exact ⟨S_D, hSD.mono hp, hadv⟩

/-- Fixed-session composition step for `EmulatesDummyWithin`, this library's own call-bounded
dummy-adversary emulation relation, with an explicit parallel simulator `multiHybridSim` over a
fixed family of `m` sessions sharing party count, party input/output types, and one fixed network
interface per side (implementations and private state types may vary per session).
Adapts Theorem 22 and Section 6.3 of [Canetti2020] (JACM p. 28:58, p. 28:67; ePrint 2000/067,
pp. 61, 70) to static corruptions and a fixed `Fin m` session family; see the module docstring for
the relation to Canetti's PPT theorem. -/
theorem EmulatesDummyWithin.composeFamily {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, EmulatesDummyWithin (π j) (φ j) pD (ε j)) :
    EmulatesDummyWithin (composeFamily ρ π) (composeFamily ρ φ)
      (Polynomial.C m * pD + 1)
      (fun pZ κ => ∑ j : Fin m, ε j (sessionHopPoly m pZ pρ pπ pφ pD) κ) := by
  choose S_D hSD hadv using h
  refine ⟨multiHybridSim S_D, multiHybridSim_polyBounded hSD, fun C Z pZ hZ κ z => ?_⟩
  refine (advantage_composeFamily_le_sum ρ π φ S_D C Z κ z).trans (Finset.sum_le_sum fun j _ => ?_)
  exact hadv j C _ _ (sessionHopEnv_polyBounded C hρ hπ hφ hSD hZ j) κ z

/-- Fixed-session homogeneous composition step for `EmulatesDummyWithin`, this library's own
call-bounded dummy-adversary emulation relation, specializing `EmulatesDummyWithin.composeFamily`
to `m` instances of a single subroutine protocol `π` replaced by `φ`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem EmulatesDummyWithin.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesDummyWithin π φ pD ε) :
    EmulatesDummyWithin (composeMulti ρ π) (composeMulti ρ φ)
      (Polynomial.C m * pD + 1)
      (fun pZ κ => m • ε (sessionHopPoly m pZ pρ pπ pφ pD) κ) := by
  simpa [composeMulti, Finset.sum_const, Finset.card_fin] using
    EmulatesDummyWithin.composeFamily hρ (fun _ => hπ) (fun _ => hφ) (fun _ => h)

/-- Fixed-session quantitative composition step for `EmulatesWithin`, this library's own
call-bounded emulation relation, yielding explicit simulator call overhead and distinguishing bound
`m • ε 1 (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ (g.comp (X + 1)))`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem EmulatesWithin.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : EmulatesWithin π φ g ε) :
    EmulatesWithin (composeMulti ρ π) (composeMulti ρ φ)
      (compSimPoly (Polynomial.C m * g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ κ =>
        m • ε 1 (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ
          (g.comp (Polynomial.X + 1))) κ) := by
  rcases h.emulatesDummyWithin with ⟨pD, hpD, hD⟩
  have hD' : EmulatesDummyWithin π φ (g.comp (Polynomial.X + 1)) (fun pZ => ε 1 pZ) :=
    emulatesDummyWithin_mono_bound hD fun κ => by
      simpa [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        using hpD κ
  exact (EmulatesDummyWithin.composeMulti hρ hπ hφ hD').emulatesWithin

/-- Fixed-session composition step for `Emulates`, this library's own call-bounded emulation
relation, with an explicit parallel simulator and one fixed interface per side: protocol
implementations and private state types may vary per session `j : Fin m`, while party count `n`,
party input/output types, and each side's network message types are shared across sessions.
Adapts Theorem 22 and Section 6.3 of [Canetti2020] (JACM p. 28:58, p. 28:67; ePrint 2000/067,
pp. 61, 70) to static corruptions and a fixed `Fin m` session family; see the module docstring for
the relation to Canetti's PPT theorem. -/
theorem Emulates.composeFamily {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ₁ NR₁}
    {φ : Fin m → Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, Emulates (π j) (φ j)) :
    Emulates (composeFamily ρ π) (composeFamily ρ φ) := by
  obtain ⟨pD_max, ε, hε, hD⟩ := exists_emulatesDummyWithin_uniform h
  refine (EmulatesDummyWithin.composeFamily hρ hπ hφ hD).emulatesWithin.emulates fun pA pZ => ?_
  rw [← Finset.sum_fn]
  exact Negligible.sum Finset.univ fun j _ =>
    hε j (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ pD_max)

/-- Fixed-session homogeneous composition step for `Emulates`, this library's own call-bounded
emulation relation, specializing `Emulates.composeFamily` to `m` instances of `π` replaced by `φ`.
Adapts Theorem 22 of [Canetti2020] (JACM p. 28:58; ePrint 2000/067, p. 61) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem Emulates.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hφ : φ.PolyBounded pφ)
    (h : Emulates π φ) :
    Emulates (composeMulti ρ π) (composeMulti ρ φ) :=
  Emulates.composeFamily hρ (fun _ => hπ) (fun _ => hφ) (fun _ => h)

/-- Fixed-session composition step for `Realizes`, this library's own call-bounded emulation
relation against an ideal functionality, replacing `m` instances of `F` in `composeMulti ρ` with
a protocol `π` that realizes `F`.
Adapts Corollary 23 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem Realizes.composeMulti {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (h : Realizes π F) :
    Emulates (composeMulti ρ π) (composeMulti ρ F.toProtocol) :=
  Emulates.composeMulti hρ hπ hF h

/-- Fixed-session transitive hybrid replacement step for `Realizes`, this library's own
call-bounded emulation relation against an ideal functionality: if `π` realizes `F` and
`composeMulti ρ F.toProtocol` realizes `G`, then `composeMulti ρ π` realizes `G`.
Adapts Corollary 24 of [Canetti2020] (JACM p. 28:59; ePrint 2000/067, p. 62) to static corruptions
and a fixed `Fin m` session count; see the module docstring for the relation to Canetti's PPT
theorem. -/
theorem Realizes.composeMulti_trans {m n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR GQ GR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ NR}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : π.PolyBounded pπ) (hF : F.toProtocol.PolyBounded pF)
    (hπF : Realizes π F) (hρG : Realizes (UC.composeMulti ρ F.toProtocol) G) :
    Realizes (UC.composeMulti ρ π) G :=
  Emulates.trans (Realizes.composeMulti hρ hπ hF hπF) hρG

end Cslib.Crypto.Protocols.UC
