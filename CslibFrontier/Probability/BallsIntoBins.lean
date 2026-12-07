/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.MeanInequalities

/-!
# A uniform bin versus a uniform ball

Throw the balls `R` into the bins `C` by a map `bin : R → C`. Two ways to pick a ball together with
its bin are compared:

* `binFirst bin`: choose a uniform bin, then a uniform ball in it (`none` if the bin is empty);
* `ballFirst bin`: choose a uniform ball and report its bin.

Their statistical distance is at most the *load deficit*
`loadDeficit bin = ∑ c, (1/|C| - load c / |R|)⁺`, half the `ℓ₁` distance between the uniform law
on bins and the law of the bin of a uniform ball (`closeTo_binFirst_ballFirst`). For a uniformly
random map, the expected load deficit is at most `√(|C| / |R|) / 2`
(`sum_loadDeficit_le`): each load is binomial with mean `|R| / |C|`, and Cauchy–Schwarz bounds the
absolute deviations by the variance.

This is the statistical core of Lemma B.1 of Ghoshal, Zhou, Shi and Peng
[GhoshalZhouShiPeng2025], which the paper imports from Boyle, Gilboa, Ishai and Kolobov without
proof: there the balls are the inputs of a puncturable PRF, `bin` is the PRF shifted by a random
offset, `binFirst` is how `Prog` chooses the punctured point and `ballFirst` is the same choice
made before the offset. The argument here is original to this library.

## Main definitions

* `Cslib.Probability.BallsIntoBins.load`, `Cslib.Probability.BallsIntoBins.loadDeficit`.
* `Cslib.Probability.BallsIntoBins.binFirst`, `Cslib.Probability.BallsIntoBins.ballFirst`.

## Main results

* `Cslib.Probability.BallsIntoBins.closeTo_binFirst_ballFirst`: the two choices are within
  statistical distance `loadDeficit bin`.
* `Cslib.Probability.BallsIntoBins.sum_loadDeficit_le`: averaged over all maps `R → C`, the load
  deficit is at most `√(|C| / |R|) / 2`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Appendix B.1,
  Lemma B.1.
-/

@[expose] public section

namespace Cslib.Probability.BallsIntoBins

open Finset
open scoped ENNReal NNReal

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

/-- The load of bin `c`: the number of balls that `bin` throws into `c`. -/
def load (bin : R → C) (c : C) : ℕ := (univ.filter fun r => bin r = c).card

/-- The load deficit `∑ c, (1/|C| - load c / |R|)⁺` (truncated subtraction): the statistical
distance between the uniform law on bins and the law of the bin of a uniform ball. -/
noncomputable def loadDeficit (bin : R → C) : ℝ≥0 :=
  ∑ c, ((Fintype.card C : ℝ≥0)⁻¹ - (load bin c : ℝ≥0) / Fintype.card R)

/-- Choose a uniform bin, then a uniform ball in it; `none` if the chosen bin is empty. -/
noncomputable def binFirst [Nonempty C] (bin : R → C) : PMF (Option (R × C)) :=
  (PMF.uniformOfFintype C).bind fun c =>
    if h : (univ.filter fun r => bin r = c).Nonempty then
      (PMF.uniformOfFinset _ h).map fun r => some (r, c)
    else
      PMF.pure none

/-- Choose a uniform ball and report it together with its bin. -/
noncomputable def ballFirst [Nonempty R] (bin : R → C) : PMF (Option (R × C)) :=
  (PMF.uniformOfFintype R).map fun r => some (r, bin r)

omit [Fintype C] in
theorem load_eq_zero_iff (bin : R → C) (c : C) :
    load bin c = 0 ↔ ¬ (univ.filter fun r => bin r = c).Nonempty := by
  rw [load, Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty]

/-- The loads add up to the number of balls. -/
theorem sum_load (bin : R → C) : ∑ c, load bin c = Fintype.card R := by
  simp only [load]
  rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (bin r))]

theorem binFirst_none [Nonempty C] (bin : R → C) :
    binFirst bin none =
      ∑ c, if load bin c = 0 then (Fintype.card C : ℝ≥0∞)⁻¹ else 0 := by
  rw [binFirst, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PMF.uniformOfFintype_apply]
  by_cases h : (univ.filter fun r => bin r = c).Nonempty
  · have h0 : load bin c ≠ 0 := fun h0 => (load_eq_zero_iff bin c).1 h0 h
    simp [h, h0, PMF.map_apply]
  · have h0 : load bin c = 0 := (load_eq_zero_iff bin c).2 h
    simp [h, h0]

theorem binFirst_some [Nonempty C] (bin : R → C) (r : R) (c : C) :
    binFirst bin (some (r, c)) =
      if bin r = c then (Fintype.card C : ℝ≥0∞)⁻¹ * (load bin c : ℝ≥0∞)⁻¹ else 0 := by
  rw [binFirst, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
  · rw [PMF.uniformOfFintype_apply]
    by_cases h : (univ.filter fun r => bin r = c).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true h), PMF.map_apply,
        tsum_eq_single r (fun r' hr' => by simp [Ne.symm hr'])]
      by_cases hr : bin r = c
      · simp [hr, PMF.uniformOfFinset_apply, load]
      · simp [hr, PMF.uniformOfFinset_apply]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hr : bin r ≠ c := fun hr => h ⟨r, by simp [hr]⟩
      simp [hr]
  · by_cases h : (univ.filter fun r => bin r = c').Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true h), PMF.map_apply]
      simp [Ne.symm hc']
    · simp [h]

omit [Fintype C] [DecidableEq C] in
theorem ballFirst_none [Nonempty R] (bin : R → C) : ballFirst bin none = 0 := by
  simp [ballFirst, PMF.map_apply]

omit [Fintype C] in
theorem ballFirst_some [Nonempty R] (bin : R → C) (r : R) (c : C) :
    ballFirst bin (some (r, c)) = if bin r = c then (Fintype.card R : ℝ≥0∞)⁻¹ else 0 := by
  rw [ballFirst, PMF.map_apply, tsum_eq_single r (fun r' hr' => by simp [Ne.symm hr'])]
  by_cases hr : bin r = c
  · simp [hr]
  · have hr' : c ≠ bin r := fun h => hr h.symm
    simp [hr, hr']

/-- Positive part of one bin's term, summed over the balls of that bin. -/
private theorem sum_fiber_tsub (bin : R → C) (c : C) :
    (∑ _r ∈ univ.filter (fun r => bin r = c),
        ((Fintype.card C : ℝ≥0∞)⁻¹ * (load bin c : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹)) +
      (if load bin c = 0 then (Fintype.card C : ℝ≥0∞)⁻¹ else 0) =
      (Fintype.card C : ℝ≥0∞)⁻¹ - (load bin c : ℝ≥0∞) / Fintype.card R := by
  rw [Finset.sum_const, nsmul_eq_mul]
  change (load bin c : ℝ≥0∞) * _ + _ = _
  by_cases h0 : load bin c = 0
  · simp [h0]
  · have hL : (load bin c : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
    have hLt : (load bin c : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    simp only [h0, ↓reduceIte, add_zero]
    rw [ENNReal.mul_sub (fun _ _ => hLt), ← mul_assoc,
      mul_comm (load bin c : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hL hLt, mul_one,
      div_eq_mul_inv]

/-- **Statistical core of Lemma B.1.** Choosing a uniform bin and then a uniform ball in it is
within statistical distance `loadDeficit bin` of choosing a uniform ball. -/
theorem closeTo_binFirst_ballFirst [Nonempty R] [Nonempty C] (bin : R → C) :
    CloseTo (binFirst bin) (ballFirst bin) (loadDeficit bin) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_option, binFirst_none, ballFirst_none,
    tsub_zero, Fintype.sum_prod_type]
  have hsome : ∀ r : R, ∑ c, (binFirst bin (some (r, c)) - ballFirst bin (some (r, c))) =
      (Fintype.card C : ℝ≥0∞)⁻¹ * (load bin (bin r) : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹ := by
    intro r
    rw [Finset.sum_eq_single (bin r) (fun c _ hc => by
      simp [binFirst_some, ballFirst_some, Ne.symm hc]) (by simp)]
    simp [binFirst_some, ballFirst_some]
  simp only [hsome]
  rw [← Finset.sum_fiberwise univ bin, add_comm, ← Finset.sum_add_distrib]
  have hfib : ∀ c : C, ∑ r ∈ univ.filter (fun r => bin r = c),
      ((Fintype.card C : ℝ≥0∞)⁻¹ * (load bin (bin r) : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹) =
      ∑ r ∈ univ.filter (fun r => bin r = c),
        ((Fintype.card C : ℝ≥0∞)⁻¹ * (load bin c : ℝ≥0∞)⁻¹ - (Fintype.card R : ℝ≥0∞)⁻¹) :=
    fun c => Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2]
  simp only [hfib, sum_fiber_tsub, loadDeficit]
  push_cast
  refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
  rfl

/-! ### The expected load deficit of a uniformly random map -/

/-- The load deficit as half the `ℓ₁` deviation of the loads from their mean, in real numbers. -/
private theorem coe_loadDeficit [Nonempty R] [Nonempty C] (bin : R → C) :
    (loadDeficit bin : ℝ) = (∑ c, |(load bin c : ℝ) - Fintype.card R / Fintype.card C|) /
      (2 * Fintype.card R) := by
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ c, ((load bin c : ℝ) - Fintype.card R / Fintype.card C) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (∑ c, (load bin c : ℝ)) = Fintype.card R := by exact_mod_cast sum_load bin
    rw [this]
    field_simp
    ring
  have hterm : ∀ c, (((Fintype.card C : ℝ≥0)⁻¹ - (load bin c : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ) =
      (|(load bin c : ℝ) - Fintype.card R / Fintype.card C| -
        ((load bin c : ℝ) - Fintype.card R / Fintype.card C)) / (2 * Fintype.card R) := by
    intro c
    rw [NNReal.coe_sub_def, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_natCast, NNReal.coe_natCast]
    rcases le_total ((load bin c : ℝ) - Fintype.card R / Fintype.card C) 0 with h | h
    · rw [abs_of_nonpos h]
      have : (0 : ℝ) ≤ (Fintype.card C : ℝ)⁻¹ - load bin c / Fintype.card R := by
        rw [sub_nonneg, div_le_iff₀ hR, inv_mul_eq_div]
        linarith
      rw [max_eq_left this]
      field_simp
      ring
    · rw [abs_of_nonneg h, sub_self, zero_div]
      apply max_eq_right
      rw [sub_nonpos, le_div_iff₀ hR, inv_mul_eq_div]
      linarith
  rw [loadDeficit, NNReal.coe_sum]
  simp only [hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, sub_zero]

/-- The sum of squared loads counts ordered pairs of balls in a common bin. -/
private theorem sum_load_sq (bin : R → C) :
    ∑ c, ((load bin c : ℝ)) ^ 2 =
      ∑ r : R, ∑ r' : R, if bin r = bin r' then (1 : ℝ) else 0 := by
  have hload : ∀ c, (load bin c : ℝ) = ∑ r : R, if bin r = c then (1 : ℝ) else 0 := by
    intro c
    simp [load, Finset.sum_boole]
  simp only [hload, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_eq_single (bin r) (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  by_cases h : bin r = bin r' <;> simp [h, eq_comm]

/-- Two distinct balls share a bin under exactly `|C| ^ (|R| - 1)` maps. -/
private theorem card_maps_eq_of_ne [DecidableEq R] {r r' : R} (hne : r ≠ r') :
    ∑ F : R → C, (if F r = F r' then (1 : ℝ) else 0) =
      (Fintype.card C : ℝ) ^ (Fintype.card R - 1) := by
  have hsplit : ∀ F : R → C, (if F r = F r' then (1 : ℝ) else 0) =
      ∑ c : C, if F r = c ∧ F r' = c then (1 : ℝ) else 0 := by
    intro F
    rw [Finset.sum_eq_single (F r) (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    by_cases h : F r = F r' <;> simp [h, eq_comm]
  simp only [hsplit]
  rw [Finset.sum_comm]
  have hcount : ∀ c : C, ∑ F : R → C, (if F r = c ∧ F r' = c then (1 : ℝ) else 0) =
      (Fintype.card C : ℝ) ^ (Fintype.card R - 2) := by
    intro c
    rw [Finset.sum_boole]
    have hset : (univ.filter fun F : R → C => F r = c ∧ F r' = c) =
        Fintype.piFinset (Function.update (Function.update (fun _ : R => (univ : Finset C)) r {c})
          r' {c}) := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ j
        by_cases hj' : j = r'
        · subst hj'; simp [h2]
        · by_cases hj : j = r
          · subst hj; simp [hj', h1]
          · simp [hj, hj']
      · intro h
        have h1 := h r
        have h2 := h r'
        simp only [Function.update_self, Finset.mem_singleton] at h2
        rw [Function.update_of_ne hne, Function.update_self, Finset.mem_singleton] at h1
        exact ⟨h1, h2⟩
    rw [hset, Fintype.card_piFinset]
    have hprod : ∀ j : R, (Function.update (Function.update (fun _ : R => (univ : Finset C)) r {c})
        r' {c} j).card = if j = r ∨ j = r' then 1 else Fintype.card C := by
      intro j
      by_cases hj' : j = r'
      · subst hj'; simp
      · by_cases hj : j = r
        · subst hj; simp [hj']
        · simp [hj, hj']
    simp only [hprod]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hcard : (univ.filter fun j : R => ¬ (j = r ∨ j = r')).card = Fintype.card R - 2 := by
      have : (univ.filter fun j : R => (j = r ∨ j = r')) = {r, r'} := by
        ext j; simp
      rw [Finset.filter_not, this, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Finset.card_pair hne]
    rw [hcard]
    push_cast
    rfl
  simp only [hcount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR2 : 2 ≤ Fintype.card R := by
    rw [← Finset.card_pair hne]
    exact Finset.card_le_univ _
  rw [← pow_succ']
  congr 1
  omega

/-- The total squared deviation of the loads, averaged over all maps, is at most `|R|`. -/
private theorem sum_sum_sq_deviation_le [DecidableEq R] [Nonempty R] [Nonempty C] :
    ∑ F : R → C, ∑ c, ((load F c : ℝ) - Fintype.card R / Fintype.card C) ^ 2 ≤
      (Fintype.card C : ℝ) ^ Fintype.card R * Fintype.card R := by
  classical
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  -- Expand the square: `∑ c, (L_c - μ)^2 = ∑ c, L_c^2 - |R|^2/|C|`.
  have hexp : ∀ F : R → C, ∑ c, ((load F c : ℝ) - Fintype.card R / Fintype.card C) ^ 2 =
      ∑ c, ((load F c : ℝ)) ^ 2 - (Fintype.card R : ℝ) ^ 2 / Fintype.card C := by
    intro F
    have hL : (∑ c, (load F c : ℝ)) = Fintype.card R := by exact_mod_cast sum_load F
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hL]
    field_simp
    ring
  simp only [hexp, sum_load_sq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun]
  -- Pairs: diagonal pairs always collide; each off-diagonal pair collides under `|C|^(|R|-1)` maps.
  rw [Finset.sum_comm]
  have hpair : ∀ r : R, ∑ F : R → C, ∑ r' : R, (if F r = F r' then (1 : ℝ) else 0) =
      (Fintype.card C : ℝ) ^ Fintype.card R +
        (Fintype.card R - 1) * (Fintype.card C : ℝ) ^ (Fintype.card R - 1) := by
    intro r
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hdiag : ∑ F : R → C, (if F r = F r then (1 : ℝ) else 0) =
        (Fintype.card C : ℝ) ^ Fintype.card R := by
      simp
    rw [hdiag, Finset.sum_congr rfl fun r' hr' =>
      card_maps_eq_of_ne (C := C) (Finset.ne_of_mem_erase hr').symm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul]
    have : 1 ≤ Fintype.card R := Fintype.card_pos
    push_cast [this]
    ring
  simp only [hpair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR : 1 ≤ Fintype.card R := Fintype.card_pos
  have hpow : (Fintype.card C : ℝ) ^ Fintype.card R =
      Fintype.card C * (Fintype.card C : ℝ) ^ (Fintype.card R - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : (Fintype.card R : ℝ) * ((Fintype.card C : ℝ) ^ Fintype.card R +
      (Fintype.card R - 1) * (Fintype.card C : ℝ) ^ (Fintype.card R - 1)) -
      (Fintype.card C : ℝ) ^ Fintype.card R * ((Fintype.card R : ℝ) ^ 2 / Fintype.card C) =
      (Fintype.card C : ℝ) ^ Fintype.card R * Fintype.card R -
        Fintype.card R * (Fintype.card C : ℝ) ^ (Fintype.card R - 1) := by
    rw [hpow]
    field_simp
    ring
  have hnonneg : (0 : ℝ) ≤ Fintype.card R * (Fintype.card C : ℝ) ^ (Fintype.card R - 1) := by
    positivity
  push_cast
  linarith [key, hnonneg]

/-- **Expected load deficit of a random map.** Averaged over all maps `R → C`, the load deficit is
at most `√(|C| / |R|) / 2`. -/
theorem sum_loadDeficit_le [DecidableEq R] [Nonempty R] [Nonempty C] :
    ∑ F : R → C, (loadDeficit F : ℝ) ≤
      (Fintype.card C : ℝ) ^ Fintype.card R *
        (Real.sqrt (Fintype.card C / Fintype.card R) / 2) := by
  classical
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card C : ℝ) ^ Fintype.card R with hN
  have hNpos : 0 < N := by positivity
  set dev : (R → C) → ℝ := fun F =>
    ∑ c, |(load F c : ℝ) - Fintype.card R / Fintype.card C| with hdev
  -- Cauchy–Schwarz over bins.
  have hcs : ∀ F : R → C, dev F ^ 2 ≤ Fintype.card C *
      ∑ c, ((load F c : ℝ) - Fintype.card R / Fintype.card C) ^ 2 := by
    intro F
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun c : C => |(load F c : ℝ) - Fintype.card R / Fintype.card C|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq_abs]
      at h
    simpa [hdev, mul_comm] using h
  -- Cauchy–Schwarz over maps.
  have hcs2 : (∑ F : R → C, dev F) ^ 2 ≤ N * ∑ F : R → C, dev F ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ dev (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun] at h
    rw [hN]
    push_cast at h ⊢
    linarith
  have hsq : ∑ F : R → C, dev F ^ 2 ≤ Fintype.card C * (N * Fintype.card R) := by
    calc ∑ F : R → C, dev F ^ 2
        ≤ ∑ F : R → C, (Fintype.card C : ℝ) *
            ∑ c, ((load F c : ℝ) - Fintype.card R / Fintype.card C) ^ 2 :=
          Finset.sum_le_sum fun F _ => hcs F
      _ = Fintype.card C * ∑ F : R → C,
            ∑ c, ((load F c : ℝ) - Fintype.card R / Fintype.card C) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ Fintype.card C * (N * Fintype.card R) := by
          gcongr
          exact sum_sum_sq_deviation_le
  have hdev_nonneg : 0 ≤ ∑ F : R → C, dev F :=
    Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∑ F : R → C, dev F ≤ N * Real.sqrt (Fintype.card C * Fintype.card R) := by
    have h2 : (∑ F : R → C, dev F) ^ 2 ≤ (N * Real.sqrt (Fintype.card C * Fintype.card R)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ F : R → C, dev F) ^ 2 ≤ N * ∑ F : R → C, dev F ^ 2 := hcs2
        _ ≤ N * (Fintype.card C * (N * Fintype.card R)) := by gcongr
        _ = N ^ 2 * (Fintype.card C * Fintype.card R) := by ring
    exact (pow_le_pow_iff_left₀ hdev_nonneg (by positivity) two_ne_zero).1 h2
  have hrewrite :
      ∑ F : R → C, (loadDeficit F : ℝ) = (∑ F : R → C, dev F) / (2 * Fintype.card R) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun F _ => coe_loadDeficit F
  rw [hrewrite, div_le_iff₀ (by positivity)]
  calc ∑ F : R → C, dev F ≤ N * Real.sqrt (Fintype.card C * Fintype.card R) := hbound
    _ = N * (Real.sqrt (Fintype.card C / Fintype.card R) / 2) * (2 * Fintype.card R) := by
      have hsplit : Real.sqrt (Fintype.card C * Fintype.card R) =
          Real.sqrt (Fintype.card C / Fintype.card R) * Fintype.card R := by
        rw [show (Fintype.card C : ℝ) * Fintype.card R =
            (Fintype.card C / Fintype.card R) * (Fintype.card R : ℝ) ^ 2 by field_simp,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
      rw [hsplit]
      field_simp

end Cslib.Probability.BallsIntoBins
