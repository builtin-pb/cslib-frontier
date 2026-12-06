/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Output-Marginal Simulation and Single-Draw Pre-Sampling Rules for `runWith`

Generic state-simulation and lazy-vs-eager single-draw pre-sampling rules for stateful PMF
handlers run via `Cslib.ProbOracleComp.runWith` (distinct from the stateless oracle pre-sampling
in `CslibFrontier.Languages.Probabilistic.Presample`).

## Main definitions

* `Cslib.ProbOracleComp.presampleRelate`: relational coupling pairing an oracle state `s` with a
  value recovered via `read s` (if already drawn) or freshly sampled from `dR`.

## Main results

* `Cslib.ProbOracleComp.runWith_map_fst_simulation_of_invariant`: output-marginal corollary of
  `ProbOracleComp.runWith_simulation_of_invariant`.
* `Cslib.ProbOracleComp.runWith_presample`: lifting a single-step pre-sampling commutation to full
  adaptive `ProbOracleComp` executions via `runWith`.
* `Cslib.ProbOracleComp.presample_pure_step`,
  `Cslib.ProbOracleComp.presample_draw_step`,
  `Cslib.ProbOracleComp.presample_indep_step`: single-step helpers for pure `read`-preserving
  steps, single-draw recovery steps, and general `read`-preserving transitions.
-/

public section

namespace Cslib.ProbOracleComp

open Probability

/-- Output-marginal corollary of `ProbOracleComp.runWith_simulation_of_invariant`. -/
theorem runWith_map_fst_simulation_of_invariant {Query α State State' : Type}
    {spec : Query → Type}
    (f₁ : (q : Query) → StateT State PMF (spec q))
    (f₂ : (q : Query) → StateT State' PMF (spec q))
    (relate : State → PMF State') (inv : State → Prop)
    (preserve : ∀ q s, inv s → ∀ a s', (a, s') ∈ (f₁ q s).support → inv s')
    (step : ∀ q s, inv s →
      (f₁ q s).bind (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (f₂ q))
    (prog : ProbOracleComp spec α) (s : State) (hs : inv s) :
    (ProbOracleComp.runWith f₁ prog s).map Prod.fst =
      (relate s).bind fun s' => (ProbOracleComp.runWith f₂ prog s').map Prod.fst := by
  have h := congrArg (·.map Prod.fst)
    (ProbOracleComp.runWith_simulation_of_invariant f₁ f₂ relate inv preserve step prog s hs)
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] at h
  exact h

/-- Couple a handler state `s` with a single parameter drawn lazily from `dR` on first access,
recovering it via `read s` once recorded. -/
@[expose] noncomputable def presampleRelate {State R : Type} (dR : PMF R)
    (read : State → Option R) (s : State) : PMF (State × R) :=
  match read s with
  | none => dR.map (s, ·)
  | some r => PMF.pure (s, r)

/-- Shared lazy-vs-eager single-draw pre-sampling rule for stateful PMF handlers. -/
theorem runWith_presample {Query α State R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (read : State → Option R) (s₀ : State) (h₀ : read s₀ = none)
    (hstep : ∀ q s,
      (step dR q s).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind fun p =>
        (step (PMF.pure p.2) q p.1).map fun (x : spec q × State) => (x.1, (x.2, p.2)))
    (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (step dR) prog s₀).map Prod.fst =
      dR.bind fun r => (ProbOracleComp.runWith (step (PMF.pure r)) prog s₀).map Prod.fst := by
  let f₂ : (q : Query) → StateT (State × R) PMF (spec q) :=
    fun q p => (step (PMF.pure p.2) q p.1).map fun x => (x.1, (x.2, p.2))
  have h := runWith_map_fst_simulation_of_invariant (step dR) f₂ (presampleRelate dR read)
    (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) prog s₀ trivial
  rw [h]; dsimp only [presampleRelate]; rw [h₀, PMF.bind_map]
  refine congrArg dR.bind (funext fun r => ?_)
  exact ProbOracleComp.runWith_map_fst_of_invariant f₂ (step (PMF.pure r)) Prod.fst
    (fun p => p.2 = r)
    (fun q p hp _ p' hm => by
      rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hp)
    (fun q p hp => by
      subst hp; simp only [f₂, PMF.map_comp, Function.comp_def]; exact PMF.map_id _)
    prog (s₀, r) rfl

/-- Single-step pre-sampling helper for pure transitions that leave `read` invariant. -/
theorem presample_pure_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {a : α} {s s' : State} {g : State × R → PMF (α × (State × R))}
    (hread : read s' = read s) (hg : ∀ r, g (s, r) = PMF.pure (a, (s', r))) :
    (PMF.pure (a, s')).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g := by
  rw [PMF.pure_bind]; dsimp only [presampleRelate]; rw [hread]
  cases read s with
  | none =>
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, hg]
    rw [← PMF.bind_pure_comp]; rfl
  | some r => simp only [PMF.pure_bind, PMF.pure_map, hg]

/-- Single-step pre-sampling helper for the unique step that draws from `dR` and records the
result so `read` recovers it. -/
theorem presample_draw_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {s : State} {out : R → α × State} {g : State × R → PMF (α × (State × R))}
    (hnone : read s = none) (hsome : ∀ r, read (out r).2 = some r)
    (hg : ∀ r, g (s, r) = PMF.pure ((out r).1, ((out r).2, r))) :
    (dR.map out).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g := by
  simp only [presampleRelate, hnone, PMF.bind_map, Function.comp_def, hg]
  refine congrArg dR.bind (funext fun r => ?_)
  simp only [hsome r, PMF.pure_map]

/-- Single-step pre-sampling helper for a general transition `m` whose support leaves `read`
invariant and whose switched handler commutes `r` out untouched. -/
theorem presample_indep_step {α State R : Type} {d₀ : PMF R} {read : State → Option R}
    {s : State} (m : PMF (α × State)) {g : State × R → PMF (α × (State × R))}
    (hread : ∀ a s', (a, s') ∈ m.support → read s' = read s)
    (hg : ∀ r, g (s, r) = m.map fun p => (p.1, (p.2, r))) :
    m.bind (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      (presampleRelate d₀ read s).bind g := by
  have hsup : m.bind (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      m.bind (fun p => (presampleRelate d₀ read s).map fun q => (p.1, (p.2, q.2))) := by
    refine Probability.PMF.bind_congr_on_support m _ _ fun ⟨a, s'⟩ hm => ?_
    simp only [presampleRelate, hread a s' hm]
    cases read s with
    | none => simp only [PMF.map_comp, Function.comp_def]
    | some _ => simp only [PMF.pure_map]
  rw [hsup]
  dsimp only [presampleRelate]
  cases read s with
  | none =>
    simp only [pmf_norm, hg]
    simp only [PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  | some _ =>
    simp only [pmf_norm, hg]
    rfl

end Cslib.ProbOracleComp
