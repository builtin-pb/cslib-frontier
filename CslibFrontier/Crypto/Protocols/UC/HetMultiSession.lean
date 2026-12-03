/-
Copyright (c) 2026 Karn Seth, Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.MultiSession
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Heterogeneous multi-session universal composition for a fixed session family

This module extends `CslibFrontier.Crypto.Protocols.UC.MultiSession` to allow each subroutine
session `j : Fin m` of a calling hybrid protocol to carry its own party input/output types
(`SubIn j`, `SubOut j`) and its own real/ideal network message types (`NQ₁ j`, `NR₁ j` and
`NQ₂ j`, `NR₂ j`).

As in `MultiSession.lean`, the composition theorems target this library's call-bounded,
static-corruption port-model emulation notions (`UC.EmulatesDummyWithin`, `UC.Emulates`,
`UC.Realizes`), adapting Theorem 22, Corollaries 23–24, and Section 6.3 of [Canetti2020] to a
fixed finite family `Fin m`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HetSubSessionCall`: named record selecting a target subroutine
  session `session : Fin m`, party `party : Fin n`, and session-typed input `SubIn session`.
* `Cslib.Crypto.Protocols.UC.hetMultiPartySpec`,
  `Cslib.Crypto.Protocols.UC.HetMultiHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.HetMultiHybridProtocol.PolyBounded`: heterogeneous multi-session
  hybrid protocols.
* `Cslib.Crypto.Protocols.UC.HetMultiNetQ`: composed network request port tagging outer vs.
  per-session subroutine traffic (paired with the sum-sigma reply type
  `NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))`).
* `Cslib.Crypto.Protocols.UC.hetSessionRouter`: `m` isolated static-corruption sessions via
  `SSP.parFinDep`.
* `Cslib.Crypto.Protocols.UC.hetMultiHybridWrap`,
  `Cslib.Crypto.Protocols.UC.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.hetMultiHybridSim`,
  `Cslib.Crypto.Protocols.UC.absorbHetMultiHybrid`,
  `Cslib.Crypto.Protocols.UC.hetSessionHopEnv`: heterogeneous composition, parallel simulator,
  and single-hop reduction environment.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_composeHetFamily_dummy`: running `composeHetFamily ρ π` with
  the dummy adversary equals running `hetSessionRouter` against `absorbHetMultiHybrid`.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeHetFamily_hetMultiHybridSim`: running
  `composeHetFamily ρ φ` with `hetMultiHybridSim S` has the same output distribution as running
  `m` parallel ideal-world executions against `absorbHetMultiHybrid`.
* `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_le_sum`: telescoping hybrid bound.
* `Cslib.Crypto.Protocols.UC.EmulatesDummyWithin.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.Emulates.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeHetFamily`,
  `Cslib.Crypto.Protocols.UC.Realizes.composeHetFamily_trans`: heterogeneous fixed-family UC
  composition theorems.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020:
  Section 6.1–6.3 (Theorem 22, Corollaries 23–24, heterogeneous families).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: parallel state-separating hybrid bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open scoped NNReal

/-! ### Ports, heterogeneous hybrid protocols, and session routing -/

/-- A subroutine party-port call from a heterogeneous multi-session hybrid protocol: delivers
`input : SubIn session` to party `party` of subroutine session `session`. -/
structure HetSubSessionCall (m n : ℕ) (SubIn : Fin m → Type) : Type where
  /-- Target subroutine session index (`0 ≤ session < m`). -/
  session : Fin m
  /-- Target party port index (`0 ≤ party < n`) in that subroutine session. -/
  party : Fin n
  /-- Input (or poll token) delivered to `(session, party)`. -/
  input : SubIn session

/-- The party-port interface of `m` heterogeneous subroutine sessions of `n` parties: each
`HetSubSessionCall` receives an optional output of type `SubOut c.session`. -/
@[expose] def hetMultiPartySpec (m n : ℕ) (SubIn SubOut : Fin m → Type) :
    HetSubSessionCall m n SubIn → Type :=
  fun c => Option (SubOut c.session)

/-- An `n`-party protocol in the heterogeneous multi-session hybrid model of `m` subroutine
sessions with session-indexed party inputs `SubIn` and outputs `SubOut`. -/
abbrev HetMultiHybridProtocol (m n : ℕ) (In Out NetQ NetR : Type)
    (SubIn SubOut : Fin m → Type) : Type 1 :=
  ℕ → Finset (Fin n) →
    Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)

/-- Every activation of the heterogeneous multi-session hybrid protocol at security parameter `κ`
makes at most `p.eval κ` calls, counting private samples and subroutine calls. -/
@[expose] def HetMultiHybridProtocol.PolyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut) (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (ρ κ C).IsBounded (p.eval κ)

/-- Network-side query to a heterogeneous multi-session composed protocol: either a query to the
calling protocol `ρ`'s own network port, or a query to subroutine session `session`'s routed
network port. -/
inductive HetMultiNetQ (m : ℕ) (NetQ : Type) (SubRoutedQ : Fin m → Type) : Type
  /-- A query directed to the outer calling protocol `ρ`'s own network port. -/
  | outer (query : NetQ)
  /-- A query directed to subroutine session `session`'s routed network port. -/
  | sub (session : Fin m) (query : SubRoutedQ session)

/-- The combined interface of `m` heterogeneous subroutine sessions. -/
abbrev hetSessionSpec {m : ℕ} (n : ℕ) (SubIn SubOut NQ NR : Fin m → Type) :=
  SSP.depSessionSpec fun j : Fin m => protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)

/-- Parallel router for `m` independent heterogeneous subroutine sessions sharing the static
corruption set `C`. Each session `j : Fin m` owns its private state inside `SSP.parFinDep`. -/
@[expose] def hetSessionRouter {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} (C : Finset (Fin n))
    (σ : (j : Fin m) →
      Machine OracleSpec.empty (protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j))) :
    Machine OracleSpec.empty
      (hetSessionSpec n SubIn SubOut
        (fun j => RoutedNetQ n (SubIn j) (NQ j))
        (fun j => RoutedNetR (SubOut j) (NR j))) :=
  SSP.parFinDep fun j => corruptRouter C (σ j)

/-- A program calling only the heterogeneous multi-session subroutine party port, lifted to call
the `m`-session interface `hetSessionSpec`. -/
@[expose] def liftHetMultiParty {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (program : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α) :
    ProbOracleComp (hetSessionSpec n SubIn SubOut NQ NR) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (hetSessionSpec n SubIn SubOut NQ NR)) (Sum.inl k))
      fun c : HetSubSessionCall m n SubIn => ProbOracleComp.query
        (spec := hetSessionSpec n SubIn SubOut NQ NR)
        ⟨c.session, Sum.inl (c.party, c.input)⟩)
    program

/-- Wrap a heterogeneous multi-session hybrid protocol machine so its subroutine party calls target
`hetSessionSpec` and each subroutine session's network port is exposed under `HetMultiNetQ.sub j`
with tagged replies `Sum.inr ⟨j, r⟩`. -/
@[expose] def hetMultiHybridWrap {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)) :
    Machine (hetSessionSpec n SubIn SubOut NQ NR)
      (protocolSpec n In Out (HetMultiNetQ m NetQ NQ) (NetR ⊕ ((j : Fin m) × NR j))) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => liftHetMultiParty ((M.handle (.inl p)).run s)
    | .inr (.outer q) => fun s => liftHetMultiParty ((Sum.inl <$> M.handle (.inr q)).run s)
    | .inr (.sub j q) => StateT.lift ((fun r => Sum.inr ⟨j, r⟩) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, Sum.inr q⟩)

/-- Heterogeneous multi-session subroutine replacement: the hybrid protocol `ρ` with its `m`
subroutine sessions answered by the independent heterogeneous protocol family `σ` behind
`hetSessionRouter C`, sharing the same parties and static corruption set `C`. -/
@[expose] def composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)) :
    Protocol n In Out
      (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))) :=
  fun κ C => (hetMultiHybridWrap (ρ κ C)).comp (hetSessionRouter C fun j => σ j κ C)

/-! ### Heterogeneous multi-session simulator, absorbed hybrid, and single-hop environment -/

/-- Extract a session `j` reply from the tagged heterogeneous composed reply type. -/
@[expose] def hetSubReply {m : ℕ} {Out NetR : Type} {SubOut NR : Fin m → Type} (j : Fin m) :
    RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i))) →
      RoutedNetR (SubOut j) (NR j)
  | .inr (.inr ⟨i, r⟩) => if h : i = j then h ▸ r else .inl none
  | _ => .inl none

/-- Forward an outer reply across a change of subroutine reply types. -/
@[expose] def hetOuterReply {m : ℕ} {Out NetR : Type} {SubOut NR₁ NR₂ : Fin m → Type} :
    RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i))) →
      RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))
  | .inl o => .inl o
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr _) => .inl none

private def liftHetMultiSubNet {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {α : Type} (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α) :
    ProbOracleComp
      (netSpec (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
        (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i))))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (netSpec
          (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
          (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i))))))
        (Sum.inl k))
      fun q => hetSubReply j <$> ProbOracleComp.query
        (spec := netSpec
          (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
          (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i)))))
        (.inr (.sub j q)))
    program

/-- Machine combining `m` independent heterogeneous subroutine simulators `S j` side by side on
the composed network interface. -/
def hetMultiHybridSimMachine {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j)))) :
    Machine
      (netSpec (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i)))))
      (netSpec (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
        (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))) where
  State := (j : Fin m) → (S j).State
  init := OracleComp.pi fun j => (S j).init
  handle
    | .inl p => StateT.lift (hetOuterReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i))))) (.inl p))
    | .inr (.outer q) => StateT.lift (hetOuterReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i))))) (.inr (.outer q)))
    | .inr (.sub j q) => fun s =>
        liftHetMultiSubNet j
          ((fun x => (Sum.inr (Sum.inr ⟨j, x.1⟩), Function.update s j x.2)) <$>
            ((S j).handle q).run (s j))

/-- The composed simulator for `composeHetFamily ρ π` against `composeHetFamily ρ φ`, running an
independent simulator `S j` for each heterogeneous subroutine session `j : Fin m`. -/
@[expose] def hetMultiHybridSim {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))) :
    Adversary n
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i)))) :=
  fun κ C => hetMultiHybridSimMachine fun j => S j κ C

/-- Absorbing `ρ κ C` into an environment `Z` produces a distinguisher against the `m`-session
heterogeneous subroutine interface. -/
@[expose] def absorbHetMultiHybrid {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (C : Finset (Fin n))
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i)))))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ i))
        (fun i => RoutedNetR (SubOut i) (NR i)))
      Bool :=
  (routeCorrupt C (hetMultiHybridWrap (ρ κ C))).link (Z κ z)

/-- Single-hop reduction environment for heterogeneous session `j₀`: runs ideal simulated sessions
`(φ j, S j)` for `j < j₀`, forwards session `j₀` externally, and runs real sessions `π j` for
`j > j₀`. -/
@[expose] def hetSessionHopEnv {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j))
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))))
    (j₀ : Fin m) :
    Environment n (SubIn j₀) (SubOut j₀)
      (RoutedNetQ n (SubIn j₀) (NQ₁ j₀)) (RoutedNetR (SubOut j₀) (NR₁ j₀)) :=
  fun κ z =>
    SSP.hybridDistinguisherDep
      (fun j => corruptRouter C (π j κ C))
      (fun j => execMachine (φ j) (S j) κ C)
      (absorbHetMultiHybrid C ρ Z κ z)
      j₀

/-! ### Execution identities -/

/-- Running `composeHetFamily ρ π` with the dummy adversary is running `hetSessionRouter` against
`absorbHetMultiHybrid`. -/
theorem exec_composeHetFamily_dummy {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i)))))
    (κ : ℕ) (z : List Bool) :
    exec (composeHetFamily ρ π) (dummyAdversary n _ _) C Z κ z =
      (hetSessionRouter C fun j => π j κ C).run (absorbHetMultiHybrid C ρ Z κ z) := by
  simp only [exec, execMachine, dummyAdversary, Machine.liftRight_id, Machine.run_comp,
    Machine.link_id, composeHetFamily, corruptRouter_comp, absorbHetMultiHybrid]

section Swap

private def liftHetSessionNet {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α) :
    ProbOracleComp
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ i))
        (fun i => RoutedNetR (SubOut i) (NR i))) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ i))
          (fun i => RoutedNetR (SubOut i) (NR i))))
        (Sum.inl k))
      fun q => ProbOracleComp.query
        (spec := hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ i))
          (fun i => RoutedNetR (SubOut i) (NR i)))
        ⟨j, Sum.inr q⟩)
    program

private def parLiftHetAdversary {m n : ℕ} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j)))) :
    Machine
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
        (fun i => RoutedNetR (SubOut i) (NR₂ i)))
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
        (fun i => RoutedNetR (SubOut i) (NR₁ i))) where
  State := (j : Fin m) → (S j).State
  init := OracleComp.pi fun j => (S j).init
  handle
    | ⟨j, .inl p⟩ => StateT.lift (ProbOracleComp.query
        (spec := hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
          (fun i => RoutedNetR (SubOut i) (NR₂ i)))
        ⟨j, Sum.inl p⟩)
    | ⟨j, .inr q⟩ => fun s =>
        liftHetSessionNet j ((fun x => (x.1, Function.update s j x.2)) <$>
          ((S j).handle q).run (s j))

private theorem runFrom_parLiftHetAdversary_liftHetMultiParty {m n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {α : Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (program : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α)
    (s : (parLiftHetAdversary S).State) :
    (parLiftHetAdversary S).runFrom (liftHetMultiParty program) s =
      (fun a => (a, s)) <$> liftHetMultiParty program := by
  refine Machine.runFrom_interpret_of_forward (parLiftHetAdversary S) _ _ (fun q s => ?_) program s
  cases q with
  | inl k => exact runFrom_query_sample _ k s
  | inr c => simp only [sumHandler, parLiftHetAdversary]; rfl

/-- Mapping over a heterogeneous multi-session party-interface program commutes with
`liftHetMultiParty`. -/
theorem liftHetMultiParty_map {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α β : Type}
    (f : α → β) (program : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α) :
    liftHetMultiParty (NQ := NQ) (NR := NR) (f <$> program) = f <$> liftHetMultiParty program :=
  OracleComp.interpret_map _ _ _

private theorem liftHetMultiSubNet_map {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} {α β : Type} (j : Fin m) (f : α → β)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α) :
    liftHetMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) j (f <$> program) =
      f <$> liftHetMultiSubNet j program :=
  OracleComp.interpret_map _ _ _

private theorem liftHetSessionNet_map {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} {α β : Type}
    (j : Fin m) (f : α → β)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α) :
    liftHetSessionNet j (f <$> program) = f <$> liftHetSessionNet j program :=
  OracleComp.interpret_map _ _ _

private theorem hetMultiHybridWrap_handle_inl {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (p : Fin n × In) (s : M.State) :
    ((hetMultiHybridWrap (NQ := NQ) (NR := NR) M).handle (.inl p)).run s =
      liftHetMultiParty ((M.handle (.inl p)).run s) := rfl

private theorem hetMultiHybridWrap_handle_inr_outer {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (s : M.State) :
    ((hetMultiHybridWrap (NQ := NQ) (NR := NR) M).handle (.inr (.outer q))).run s =
      (fun p => (Sum.inl p.1, p.2)) <$> liftHetMultiParty ((M.handle (.inr q)).run s) := by
  change liftHetMultiParty ((Sum.inl <$> M.handle (.inr q)).run s) = _
  rw [StateT.run_map, liftHetMultiParty_map]

private theorem hetMultiHybridWrap_handle_inr_sub {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (j : Fin m) (q : NQ j) (s : M.State) :
    ((hetMultiHybridWrap (NR := NR) M).handle (.inr (.sub j q))).run s =
      (fun a => (Sum.inr ⟨j, a⟩, s)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, Sum.inr q⟩ := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map]

private theorem hetMultiHybridSimMachine_handle_inl {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (p : Fin n × In) (s : (hetMultiHybridSimMachine S).State) :
    ((hetMultiHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).handle
        (.inl p)).run s =
      (fun a => (hetOuterReply a, s)) <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i))))) (.inl p) := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map]

private theorem hetMultiHybridSimMachine_handle_inr_outer {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (q : NetQ) (s : (hetMultiHybridSimMachine S).State) :
    ((hetMultiHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).handle
        (.inr (.outer q))).run s =
      (fun a => (hetOuterReply a, s)) <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₂ i)))
        (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₂ i)))))
        (.inr (.outer q)) := by
  change (StateT.lift _).run s = _
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map]

private theorem hetMultiHybridSimMachine_handle_inr_sub {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (j : Fin m) (q : RoutedNetQ n (SubIn j) (NQ₁ j)) (s : (hetMultiHybridSimMachine S).State) :
    ((hetMultiHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).handle
        (.inr (.sub j q))).run s =
      (fun x => (Sum.inr (Sum.inr ⟨j, x.1⟩), Function.update s j x.2)) <$>
        liftHetMultiSubNet j (((S j).handle q).run (s j)) := by
  change liftHetMultiSubNet j (_ <$> ((S j).handle q).run (s j)) = _
  rw [liftHetMultiSubNet_map]

private theorem runFrom_routeCorrupt_liftNet_liftHetMultiSubNet {m n : ℕ}
    {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (C : Finset (Fin n))
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α)
    (s : M.State) :
    (routeCorrupt C
        (hetMultiHybridWrap (NQ := fun i => RoutedNetQ n (SubIn i) (NQ i))
          (NR := fun i => RoutedNetR (SubOut i) (NR i)) M)).runFrom
        (liftNet (liftHetMultiSubNet j program)) s =
      (fun a => (a, s)) <$> liftHetSessionNet j program := by
  dsimp only [liftNet]
  rw [Machine.liftRightProgram, liftHetMultiSubNet, OracleComp.interpret_interpret,
    liftHetSessionNet]
  refine Machine.runFrom_interpret_of_forward (routeCorrupt C (hetMultiHybridWrap M)) _ _
    (fun q s => ?_) program s
  cases q with
  | inl k => simpa only [OracleComp.interpret_query] using runFrom_query_sample _ k s
  | inr q =>
    simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query, Machine.runFrom_map,
      Machine.runFrom_query]
    change Prod.map (hetSubReply j) _root_.id <$>
      ((Sum.inr <$> StateT.lift ((fun r => Sum.inr ⟨j, r⟩) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut
          (fun i => RoutedNetQ n (SubIn i) (NQ i))
          (fun i => RoutedNetR (SubOut i) (NR i))) ⟨j, Sum.inr q⟩)).run s) = _
    rw [StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map, Functor.map_map,
      Functor.map_map]
    simp only [Prod.map_apply, id_eq, hetSubReply, ↓reduceDIte]

private theorem parLiftHetAdversary_handle_inr {m n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (j : Fin m) (q : RoutedNetQ n (SubIn j) (NQ₁ j)) (s : (parLiftHetAdversary S).State) :
    ((parLiftHetAdversary S).handle ⟨j, Sum.inr q⟩).run s =
      liftHetSessionNet j ((fun x => (x.1, Function.update s j x.2)) <$>
        ((S j).handle q).run (s j)) := rfl

private theorem het_handle_swap {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (q : (Fin n × In) ⊕ RoutedNetQ n In
      (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
    (sρ : M.State) (sS : (j : Fin m) → (S j).State) :
    Equiv.prodAssoc _ _ _ <$> (routeCorrupt C (hetMultiHybridWrap
        (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
        (NR := fun i => RoutedNetR (SubOut i) (NR₂ i)) M)).runFrom
        (((liftAdversary (n := n) (In := In) (Out := Out)
          (hetMultiHybridSimMachine S)).handle q).run sS) sρ =
      Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
        (parLiftHetAdversary S).runFrom
          (((routeCorrupt C (hetMultiHybridWrap
            (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
            (NR := fun i => RoutedNetR (SubOut i) (NR₁ i)) M)).handle q).run sρ) sS) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | ⟨j, q⟩
  · erw [liftAdversary_handle_inl, Machine.runFrom_map, Machine.runFrom_query,
      routeCorrupt_handle_inl, routeCorrupt_handle_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · rfl
    · erw [hetMultiHybridWrap_handle_inl, hetMultiHybridWrap_handle_inl,
        runFrom_parLiftHetAdversary_liftHetMultiParty]
      repeat erw [Functor.map_map]
      rfl
  · erw [liftAdversary_handle_inr, hetMultiHybridSimMachine_handle_inl,
      Machine.liftRightProgram_map,
      Machine.liftRightProgram_query, Machine.runFrom_map, Machine.runFrom_query,
      routeCorrupt_handle_inr_inl, routeCorrupt_handle_inr_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · erw [hetMultiHybridWrap_handle_inl, hetMultiHybridWrap_handle_inl, Machine.runFrom_map,
        runFrom_parLiftHetAdversary_liftHetMultiParty]
      repeat erw [Functor.map_map]
      rfl
    · rfl
  · erw [liftAdversary_handle_inr, hetMultiHybridSimMachine_handle_inr_outer,
      Machine.liftRightProgram_map, Machine.liftRightProgram_query, Machine.runFrom_map,
      Machine.runFrom_query, routeCorrupt_handle_inr_inr, routeCorrupt_handle_inr_inr,
      hetMultiHybridWrap_handle_inr_outer, hetMultiHybridWrap_handle_inr_outer]
    repeat erw [Functor.map_map]
    erw [Machine.runFrom_map, runFrom_parLiftHetAdversary_liftHetMultiParty]
    repeat erw [Functor.map_map]
    rfl
  · erw [liftAdversary_handle_inr, hetMultiHybridSimMachine_handle_inr_sub,
      Machine.liftRightProgram_map, Machine.runFrom_map,
      runFrom_routeCorrupt_liftNet_liftHetMultiSubNet, routeCorrupt_handle_inr_inr,
      hetMultiHybridWrap_handle_inr_sub]
    repeat erw [Functor.map_map]
    erw [Machine.runFrom_map, Machine.runFrom_query, parLiftHetAdversary_handle_inr,
      liftHetSessionNet_map]
    repeat erw [Functor.map_map]
    rfl

private theorem runFrom_hetSessionRouter_liftHetSessionNet {m n : ℕ}
    {SubIn SubOut NQ NR : Fin m → Type} {α : Type}
    (C : Finset (Fin n))
    (φ : (j : Fin m) → Machine OracleSpec.empty (protocolSpec n (SubIn j) (SubOut j) (NQ j) (NR j)))
    (j : Fin m)
    (program : ProbOracleComp (netSpec (RoutedNetQ n (SubIn j) (NQ j))
      (RoutedNetR (SubOut j) (NR j))) α)
    (s : (hetSessionRouter C φ).State) :
    (hetSessionRouter C φ).runFrom (liftHetSessionNet j program) s =
      (fun x => (x.1, Function.update s j x.2)) <$>
        (corruptRouter C (φ j)).runFrom (liftNet program) (s j) := by
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    simp only [liftHetSessionNet, Machine.liftRightProgram_pure, OracleComp.interpret_pure,
      Machine.runFrom_pure, map_pure]
    erw [Function.update_eq_self]
    rfl
  | query_bind q cont ih =>
    cases q with
    | inl k =>
      have h₁ : liftHetSessionNet (NQ := NQ) (NR := NR) j
          (OracleComp.query (spec := probOracleSpec (netSpec (RoutedNetQ n (SubIn j) (NQ j))
            (RoutedNetR (SubOut j) (NR j)))) (Sum.inl k)) =
          ProbOracleComp.sample (ProbComp.unifFin k) := by
        simp only [liftHetSessionNet, OracleComp.interpret_query, sumHandler, ProbOracleComp.sample,
          ProbComp.unifFin, OracleComp.substitute_query]
      have h₂ : liftNet (n := n) (In := SubIn j) (Out := SubOut j)
          (OracleComp.query (spec := probOracleSpec (netSpec (RoutedNetQ n (SubIn j) (NQ j))
            (RoutedNetR (SubOut j) (NR j)))) (Sum.inl k)) =
          ProbOracleComp.sample (ProbComp.unifFin k) := by
        rw [liftNet, ← Machine.liftRightProgram_sample (partySpec n (SubIn j) (SubOut j))]; rfl
      simp only [liftHetSessionNet, liftNet]
      change (hetSessionRouter C φ).runFrom
          (liftHetSessionNet j (OracleComp.query (.inl k)) >>= fun a =>
            liftHetSessionNet j (cont a)) s =
        (fun x => (x.1, Function.update s j x.2)) <$> (corruptRouter C (φ j)).runFrom
          (liftNet (OracleComp.query (.inl k)) >>= fun a => liftNet (cont a)) (s j)
      rw [h₁, h₂, Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_sample,
        Machine.runFrom_sample, bind_map_left, bind_map_left, map_bind]
      exact bind_congr fun a => ih a s
    | inr e =>
      simp only [liftHetSessionNet, liftNet]
      change (hetSessionRouter C φ).runFrom
          (ProbOracleComp.query ⟨j, Sum.inr e⟩ >>= fun a => liftHetSessionNet j (cont a)) s =
        (fun x => (x.1, Function.update s j x.2)) <$> (corruptRouter C (φ j)).runFrom
          (ProbOracleComp.query (Sum.inr e) >>= fun a => liftNet (cont a)) (s j)
      rw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_query]
      erw [SSP.parFinDep_handle, bind_map_left, map_bind]
      refine bind_congr fun x => ?_
      rw [ih x.1 (Function.update s j x.2)]
      erw [Function.update_self]
      exact congrArg (· <$> _) (funext fun y => by erw [Function.update_idem])

private theorem eval_run_parLiftHetAdversary_comp_hetSessionRouter {m n : ℕ}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type} {α : Type}
    (C : Finset (Fin n))
    (φ : (j : Fin m) →
      Machine OracleSpec.empty (protocolSpec n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)))
    (S : (j : Fin m) →
      Machine (netSpec (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
        (netSpec (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))))
    (program : ProbOracleComp
      (hetSessionSpec n SubIn SubOut
        (fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
        (fun i => RoutedNetR (SubOut i) (NR₁ i))) α) :
    (((parLiftHetAdversary S).comp (hetSessionRouter C φ)).run program).eval =
      ((SSP.parFinDep fun j =>
          (liftAdversary (n := n) (In := SubIn j) (Out := SubOut j) (S j)).comp
            (corruptRouter C (φ j))).run program).eval := by
  refine SSP.eval_run_eq_of_represent
    ((parLiftHetAdversary S).comp (hetSessionRouter C φ))
    (SSP.parFinDep fun j =>
      (liftAdversary (n := n) (In := SubIn j) (Out := SubOut j) (S j)).comp
        (corruptRouter C (φ j)))
    (fun s j => (s.1 j, s.2 j)) ?_ ?_ program
  · have hpair := congrArg (PMF.map fun f (j : Fin m) => (f j).swap)
      (ProbComp.eval_pi_pair (fun j => (φ j).init) (fun j => (S j).init))
    rw [← ProbComp.eval_pi_map] at hpair
    simp only [map_bind, map_pure, Prod.swap_prod_mk, PMF.map_bind, PMF.map_comp] at hpair
    dsimp only [Machine.comp, parLiftHetAdversary, hetSessionRouter, SSP.parFinDep]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    exact hpair.symm
  · rintro ⟨j, q⟩ ⟨sS, sφ⟩
    conv_lhs =>
      enter [2, 1, 1]
      change Equiv.prodAssoc _ _ _ <$>
        (hetSessionRouter C φ).runFrom (((parLiftHetAdversary S).handle ⟨j, q⟩).run sS) sφ
    rcases q with p | nq
    on_goal 1 =>
      erw [StateT.run_lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
        SSP.parFinDep_handle, SSP.parFinDep_handle]
      simp only [Machine.comp, liftAdversary, Machine.liftRight, StateT.run, StateT.lift,
        bind_pure_comp]
      erw [Machine.runFrom_map, Machine.runFrom_query]
    on_goal 2 =>
      erw [parLiftHetAdversary_handle_inr, liftHetSessionNet_map, Machine.runFrom_map,
        runFrom_hetSessionRouter_liftHetSessionNet, SSP.parFinDep_handle]
      simp only [Machine.comp, liftAdversary, Machine.liftRight, StateT.run]
    all_goals
      repeat erw [Machine.closeProgram_map]
      repeat erw [ProbComp.eval_map]
      repeat erw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun ⟨r, sφ'⟩ => ?_)
      dsimp only [hetSessionRouter, parLiftHetAdversary, SSP.parFinDep, Function.comp_apply,
        Prod.map_apply, id_eq] at r sφ' sS sφ ⊢
      erw [Equiv.prodAssoc_apply]
      refine Prod.ext rfl (funext fun i => ?_)
      obtain rfl | hi := eq_or_ne i j <;> simp [*]

end Swap

/-- Running `composeHetFamily ρ φ` with `hetMultiHybridSim S` has the same output distribution as
running `m` parallel ideal-world executions `execMachine (φ j) (S j) κ C` against
`absorbHetMultiHybrid`. -/
theorem eval_exec_composeHetFamily_hetMultiHybridSim {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))))
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily ρ φ) (hetMultiHybridSim S) C Z κ z).eval =
      ((SSP.parFinDep fun j => execMachine (φ j) (S j) κ C).run
        (absorbHetMultiHybrid C ρ Z κ z)).eval := by
  simp only [exec, execMachine, composeHetFamily, corruptRouter_comp, hetMultiHybridSim,
    absorbHetMultiHybrid, Machine.run_comp]
  rw [← Machine.link_comp]
  refine (eval_run_link_swap
    (liftAdversary (n := n) (In := In) (Out := Out) (hetMultiHybridSimMachine fun j => S j κ C))
    (routeCorrupt C (hetMultiHybridWrap (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₂ i))
      (NR := fun i => RoutedNetR (SubOut i) (NR₂ i)) (ρ κ C)))
    (routeCorrupt C (hetMultiHybridWrap (NQ := fun i => RoutedNetQ n (SubIn i) (NQ₁ i))
      (NR := fun i => RoutedNetR (SubOut i) (NR₁ i)) (ρ κ C)))
    (parLiftHetAdversary fun j => S j κ C)
    _root_.id _root_.id (id_map _) (id_map _)
    (fun q s => het_handle_swap C (ρ κ C) (fun j => S j κ C) q s.1 s.2)
    (hetSessionRouter C fun j => φ j κ C) (Z κ z)).trans ?_
  rw [Machine.link_comp, ← Machine.run_comp]
  exact eval_run_parLiftHetAdversary_comp_hetSessionRouter C (fun j => φ j κ C)
    (fun j => S j κ C) _

/-! ### Hybrid telescoping advantage bound and polynomial call budgets -/

/-- Hybrid telescoping bound for `m` fixed heterogeneous sessions: the dummy-adversary
distinguishing advantage between `composeHetFamily ρ π` and `composeHetFamily ρ φ` (under
`hetMultiHybridSim S`) is at most the sum over `j : Fin m` of the single-session advantages. -/
theorem advantage_composeHetFamily_le_sum {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j))
    (φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j))
    (S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i)))))
    (κ : ℕ) (z : List Bool) :
    advantage (composeHetFamily ρ π) (composeHetFamily ρ φ)
        (dummyAdversary n _ _) (hetMultiHybridSim S) C Z κ z ≤
      ∑ j : Fin m,
        advantage (π j) (φ j) (dummyAdversary n _ _) (S j) C
          (hetSessionHopEnv C ρ π φ S Z j) κ z := by
  rw [advantage, exec_composeHetFamily_dummy, eval_exec_composeHetFamily_hetMultiHybridSim]
  refine (SSP.advantage_parFinDep_le_sum
    (fun j => corruptRouter C (π j κ C))
    (fun j => execMachine (φ j) (S j) κ C)
    (absorbHetMultiHybrid C ρ Z κ z)).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [advantage, SSP.advantage, hetSessionHopEnv, exec, execMachine, dummyAdversary,
    Machine.liftRight_id, Machine.run_comp, Machine.link_id]

private theorem isQueryBounded_liftHetMultiParty {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {α : Type} {program : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α} {t : ℕ}
    (h : OracleComp.IsQueryBounded program t) :
    OracleComp.IsQueryBounded (liftHetMultiParty (NQ := NQ) (NR := NR) program) t := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  cases q with
  | inl k => exact OracleComp.IsCostBounded.query (Sum.inl k)
  | inr c =>
    exact OracleComp.IsCostBounded.query _

/-- Wrapping a `t`-bounded heterogeneous multi-session hybrid machine yields a `(t + 1)`-bounded
machine. -/
theorem isBounded_hetMultiHybridWrap {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    {M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)}
    {t : ℕ} (h : M.IsBounded t) :
    (hetMultiHybridWrap (NQ := NQ) (NR := NR) M).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | outer | ⟨j, q⟩
  · exact (isQueryBounded_liftHetMultiParty (h.2 (.inl p) s)).mono (Nat.le_succ t)
  · dsimp only [hetMultiHybridWrap] at s ⊢
    change OracleComp.IsQueryBounded
      (liftHetMultiParty ((Sum.inl <$> M.handle (.inr outer)).run s)) (t + 1)
    rw [StateT.run_map, liftHetMultiParty_map, ← bind_pure_comp]
    refine ((isQueryBounded_liftHetMultiParty (h.2 (.inr outer) s)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_succ t)
  · change OracleComp.IsQueryBounded
      ((StateT.lift ((fun r => (Sum.inr ⟨j, r⟩ : NetR ⊕ ((i : Fin m) × NR i))) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR)
          ⟨j, Sum.inr q⟩)).run s) (t + 1)
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map, ← bind_pure_comp]
    exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (Nat.le_add_left 1 t)

/-- Absorbing a `pρ`-bounded heterogeneous multi-session hybrid protocol into a `pZ`-bounded
environment gives query bound `(absorbPoly pZ pρ).eval κ`. -/
theorem absorbHetMultiHybrid_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i))))}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    ∀ κ z, (absorbHetMultiHybrid C ρ Z κ z).IsQueryBounded ((absorbPoly pZ pρ).eval κ) := by
  intro κ z
  refine (Machine.isQueryBounded_link
    (isBounded_routeCorrupt C (isBounded_hetMultiHybridWrap (hρ κ C))) (hZ κ z)).mono (le_of_eq ?_)
  simp [absorbPoly, Polynomial.eval_ofNat]

/-- Composing a `pρ`-bounded heterogeneous multi-session hybrid protocol with a family of
`pσ`-bounded protocols yields a `((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ)`-
bounded composed protocol. -/
theorem composeHetFamily_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : ∀ j, (σ j).PolyBounded pσ) :
    (composeHetFamily ρ σ).PolyBounded
      ((pρ + 1) * (Polynomial.C m * pσ + 1) + Polynomial.C m * pσ) := fun κ C =>
  ((isBounded_hetMultiHybridWrap (hρ κ C)).comp
    (SSP.isBounded_parFinDep fun j => isBounded_routeCorrupt C (hσ j κ C))).mono
    (le_of_eq (by simp))

/-- Parallel composition `hetMultiHybridSim S` of `pS`-bounded simulators has polynomial call
budget `Polynomial.C m * pS + 1`. -/
theorem hetMultiHybridSim_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {pS : Polynomial ℕ} (hS : ∀ j, (S j).PolyBounded pS) :
    (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).PolyBounded
      (Polynomial.C m * pS + 1) := by
  intro κ C
  refine ⟨?_, fun q s => ?_⟩
  · simpa [hetMultiHybridSim, hetMultiHybridSimMachine] using
      (OracleComp.isCostBounded_pi fun j => (hS j κ C).1).mono (Nat.le_succ (m * pS.eval κ))
  · rcases q with p | outer | ⟨j, q⟩
    iterate 2
      dsimp only [hetMultiHybridSim, hetMultiHybridSimMachine] at s ⊢
      rw [StateT.run_lift, bind_pure_comp, Functor.map_map, ← bind_pure_comp]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
    dsimp only [hetMultiHybridSim, hetMultiHybridSimMachine, StateT.run] at s ⊢
    rw [liftHetMultiSubNet_map, ← bind_pure_comp]
    have hsub : OracleComp.IsQueryBounded
        (liftHetMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) j
          (((S j κ C).handle q).run (s j))) (pS.eval κ) := by
      refine OracleComp.IsCostBounded.interpret (fun r => ?_) ((hS j κ C).2 q (s j))
      cases r with
      | inl k => exact OracleComp.IsCostBounded.query (Sum.inl k)
      | inr q' =>
        dsimp only [sumHandler]
        rw [← bind_pure_comp]
        exact (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    refine (hsub.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
    simpa using (Nat.le_mul_of_pos_left (pS.eval κ) j.pos).trans (Nat.le_succ _)

/-- Each single-hop hybrid distinguisher `hetSessionHopEnv C ρ π φ S Z j₀` has polynomial call
budget `sessionHopPoly m pZ pρ pπ pφ pD`. -/
theorem hetSessionHopEnv_polyBounded {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
    {pρ pπ pφ pD pZ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ)
    (hφ : ∀ j, (φ j).PolyBounded pφ) (hS : ∀ j, (S j).PolyBounded pD)
    (hZ : Z.PolyBounded pZ) (j₀ : Fin m) :
    (hetSessionHopEnv C ρ π φ S Z j₀).PolyBounded (sessionHopPoly m pZ pρ pπ pφ pD) := by
  intro κ z
  have hreal : ∀ j : Fin m,
      (corruptRouter C (π j κ C)).IsBounded ((sessionUnitPoly pπ pφ pD).eval κ) := fun j =>
    (isBounded_routeCorrupt C (hπ j κ C)).mono (by simp [sessionUnitPoly])
  have hideal : ∀ j : Fin m,
      (execMachine (φ j) (S j) κ C).IsBounded ((sessionUnitPoly pπ pφ pD).eval κ) := fun j =>
    ((Machine.isBounded_liftRight (partySpec n (SubIn j) (SubOut j)) (hS j κ C)).comp
      (isBounded_routeCorrupt C (hφ j κ C))).mono (by simp [sessionUnitPoly])
  refine (SSP.isQueryBounded_hybridDistinguisherDep
    (fun j => corruptRouter C (π j κ C)) (fun j => execMachine (φ j) (S j) κ C)
    j₀ hreal hideal (absorbHetMultiHybrid_polyBounded C hρ hZ κ z)).mono (le_of_eq ?_)
  simp only [sessionHopPoly, sessionUnitPoly, absorbPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]

/-! ### Heterogeneous multi-session UC composition theorems -/

/-- Fixed-session heterogeneous composition step for `EmulatesDummyWithin`. -/
theorem EmulatesDummyWithin.composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ pπ pφ pD : Polynomial ℕ} {ε : Fin m → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, EmulatesDummyWithin (π j) (φ j) pD (ε j)) :
    EmulatesDummyWithin (composeHetFamily ρ π) (composeHetFamily ρ φ)
      (Polynomial.C m * pD + 1)
      (fun pZ κ => ∑ j : Fin m, ε j (sessionHopPoly m pZ pρ pπ pφ pD) κ) := by
  choose S_D hSD hadv using h
  refine ⟨hetMultiHybridSim S_D, hetMultiHybridSim_polyBounded hSD, fun C Z pZ hZ κ z => ?_⟩
  refine (advantage_composeHetFamily_le_sum ρ π φ S_D C Z κ z).trans
    (Finset.sum_le_sum fun j _ => ?_)
  exact hadv j C _ _ (hetSessionHopEnv_polyBounded C hρ hπ hφ hSD hZ j) κ z

/-- Fixed-session heterogeneous composition step for `Emulates`: each session `j : Fin m` may
carry its own party input/output types and its own real/ideal network message types. -/
theorem Emulates.composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {pρ pπ pφ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ) (hφ : ∀ j, (φ j).PolyBounded pφ)
    (h : ∀ j, Emulates (π j) (φ j)) :
    Emulates (composeHetFamily ρ π) (composeHetFamily ρ φ) := by
  choose S_D pD hSD hadv using
    fun j => h j _ _ (dummyAdversary n _ _) 1 (dummyAdversary_polyBounded n _ _)
  let pD_max : Polynomial ℕ := ∑ j : Fin m, pD j
  have hdummy (j : Fin m) : ∃ ε : Polynomial ℕ → ℕ → ℝ≥0,
      (∀ pZ, Negligible (ε pZ)) ∧ EmulatesDummyWithin (π j) (φ j) pD_max ε := by
    choose ε hε hε_adv using hadv j
    refine ⟨ε, hε, S_D j, (hSD j).mono fun κ => ?_, fun C Z pZ hZ κ z => hε_adv pZ C Z hZ κ z⟩
    exact (Finset.single_le_sum (f := fun i => (pD i).eval κ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq (map_sum (Polynomial.evalRingHom κ) pD Finset.univ).symm
  choose ε hε hD using hdummy
  refine (EmulatesDummyWithin.composeHetFamily hρ hπ hφ hD).emulatesWithin.emulates fun pA pZ => ?_
  rw [← Finset.sum_fn]
  exact Negligible.sum Finset.univ fun j _ =>
    hε j (sessionHopPoly m (absorbPoly pZ pA) pρ pπ pφ pD_max)

/-- Fixed-session heterogeneous composition step for `Realizes`, replacing each ideal functionality
`F j` by a protocol `π j` realizing it. -/
theorem Realizes.composeHetFamily {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR BackQ BackR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {F : (j : Fin m) → IdealFunctionality n (SubIn j) (SubOut j) (BackQ j) (BackR j)}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ)
    (hF : ∀ j, (F j).toProtocol.PolyBounded pF)
    (h : ∀ j, Realizes (π j) (F j)) :
    Emulates (composeHetFamily ρ π) (composeHetFamily ρ fun j => (F j).toProtocol) :=
  Emulates.composeHetFamily hρ hπ hF h

/-- Fixed-session transitive heterogeneous hybrid replacement for `Realizes`: if each `π j`
realizes `F j` and `composeHetFamily ρ (fun j => (F j).toProtocol)` realizes `G`, then
`composeHetFamily ρ π` realizes `G`. -/
theorem Realizes.composeHetFamily_trans {m n : ℕ} {In Out NetQ NetR GQ GR : Type}
    {SubIn SubOut NQ NR BackQ BackR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
    {F : (j : Fin m) → IdealFunctionality n (SubIn j) (SubOut j) (BackQ j) (BackR j)}
    {G : IdealFunctionality n In Out GQ GR}
    {pρ pπ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hπ : ∀ j, (π j).PolyBounded pπ)
    (hF : ∀ j, (F j).toProtocol.PolyBounded pF)
    (hπF : ∀ j, Realizes (π j) (F j))
    (hρG : Realizes (UC.composeHetFamily ρ fun j => (F j).toProtocol) G) :
    Realizes (UC.composeHetFamily ρ π) G :=
  Emulates.trans (Realizes.composeHetFamily hρ hπ hF hπF) hρG

end Cslib.Crypto.Protocols.UC
