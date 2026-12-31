/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Discounted deviations along a counterstrategy path -/

public section

namespace GrainOfTruth

open Filter
open scoped Topology

/-- A bounded discounted recursion controls the value at every point of its tail. -/
private theorem le_of_discounted_recursion (value : ℕ → ℝ) (discount bound steady : ℝ)
    (discountNonnegative : 0 ≤ discount) (discountLt : discount < 1)
    (bounded : ∀ n, value n ≤ bound) (start : ℕ)
    (recursion : ∀ n ≥ start, value n ≤ discount * value (n + 1) + (1 - discount) * steady) :
    ∀ n ≥ start, value n ≤ steady := by
  intro n hn
  have iterated (k m : ℕ) (hm : start ≤ m) :
      value m ≤ steady + discount ^ k * (bound - steady) := by
    induction k generalizing m with
    | zero => simpa using bounded m
    | succ k ih =>
      calc
        value m ≤ discount * value (m + 1) + (1 - discount) * steady := recursion m hm
        _ ≤ discount * (steady + discount ^ k * (bound - steady)) + (1 - discount) * steady :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (m + 1) (by omega)) discountNonnegative) le_rfl
        _ = steady + discount ^ (k + 1) * (bound - steady) := by rw [pow_succ]; ring
  have power := tendsto_pow_atTop_nhds_zero_of_lt_one discountNonnegative discountLt
  have limit : Tendsto (fun k : ℕ => steady + discount ^ k * (bound - steady))
      atTop (𝓝 steady) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (power.mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds limit
    (Eventually.of_forall fun k => iterated k n hn)

/-- If the selected action's value controls the policy's value, a vanishing loss
on the selected path forces a profitable alternative with a positive limiting return. -/
theorem discounted_counter_path_gain
    (value selected other predicted bestFloor : ℕ → ℝ)
    (discount bound ε penalty bestLimit : ℝ)
    (discountNonnegative : 0 ≤ discount) (discountLt : discount < 1)
    (errorSmall : ε + penalty / (1 - discount) < bestLimit)
    (bounded : ∀ n, value n ≤ bound)
    (localBound : ∀ n, value n ≤ selected n + penalty)
    (prediction : Tendsto predicted atTop (𝓝 1))
    (bestConvergence : Tendsto bestFloor atTop (𝓝 bestLimit))
    (otherLower : ∀ n, bestFloor n ≤ other n)
    (selectedUpper : ∀ n,
      selected n ≤ discount * value (n + 1) + (1 - predicted n) * bound) :
    ∃ n, value n + ε < other n := by
  by_contra noGain
  push Not at noGain
  have oneSubPositive : 0 < 1 - discount := sub_pos.mpr discountLt
  let center := penalty / (1 - discount)
  let slack := (bestLimit - ε - center) / 2
  have slackPositive : 0 < slack := by dsimp [slack, center]; linarith
  have centerEq : (1 - discount) * center = penalty := by
    dsimp [center]
    field_simp [oneSubPositive.ne']
  have loss : Tendsto (fun n => (1 - predicted n) * bound) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub prediction).mul
      (tendsto_const_nhds (x := bound))
  obtain ⟨start, tail⟩ := eventually_atTop.1 (loss.eventually_lt_const
    (mul_pos oneSubPositive slackPositive))
  have recursion (n : ℕ) (hn : start ≤ n) :
      value n ≤ discount * value (n + 1) + (1 - discount) * (center + slack) := by
    linarith only [localBound n, selectedUpper n, tail n hn, centerEq,
      mul_add (1 - discount) center slack]
  have upper := le_of_discounted_recursion value discount bound (center + slack)
    discountNonnegative discountLt bounded start recursion
  have eventual : ∀ᶠ n in atTop, bestFloor n ≤ center + slack + ε :=
    eventually_atTop.2 ⟨start, fun n hn => (otherLower n).trans ((noGain n).trans
      (add_le_add (upper n hn) le_rfl))⟩
  have limiting := le_of_tendsto bestConvergence eventual
  dsimp [slack, center] at limiting
  linarith

/-- Along a counter path, a policy with a fixed positive mass on the countered action
cannot be uniformly ε-optimal against one-step deviations. The selected-action continuation
bound accommodates missing probability mass when a terminated play has zero later reward. -/
theorem not_uniformly_optimal_on_counter_path
    (value selected other predicted bestFloor mass : ℕ → ℝ)
    (discount bound c ε bestLimit : ℝ)
    (discountNonnegative : 0 ≤ discount) (discountLt : discount < 1)
    (cPositive : 0 < c) (errorNonnegative : 0 ≤ ε)
    (errorSmall : ε + ε / (c * (1 - discount)) < bestLimit)
    (bounded : ∀ n, value n ≤ bound)
    (massLower : ∀ n, c ≤ mass n) (massUpper : ∀ n, mass n ≤ 1)
    (mixture : ∀ n, value n = mass n * selected n + (1 - mass n) * other n)
    (prediction : Tendsto predicted atTop (𝓝 1))
    (bestConvergence : Tendsto bestFloor atTop (𝓝 bestLimit))
    (otherLower : ∀ n, bestFloor n ≤ other n)
    (selectedUpper : ∀ n,
      selected n ≤ discount * value (n + 1) + (1 - predicted n) * bound) :
    ∃ n, value n + ε < other n := by
  by_contra noGain
  push Not at noGain
  have localBound (n : ℕ) : value n ≤ selected n + ε / c := by
    have positive : 0 < mass n := cPositive.trans_le (massLower n)
    have mix := le_of_eq (mixture n)
    have weighted := mul_le_mul_of_nonneg_left (noGain n) (sub_nonneg.mpr (massUpper n))
    have errorBound : (1 - mass n) * ε ≤ ε := by
      simpa using mul_le_mul_of_nonneg_right (show 1 - mass n ≤ 1 by linarith) errorNonnegative
    have scaled : mass n * (value n - selected n) ≤ ε := by
      nlinarith only [mix, weighted, errorBound]
    by_contra! above
    have gap : ε / c < value n - selected n := by linarith
    have gapNonnegative : 0 ≤ value n - selected n :=
      (div_nonneg errorNonnegative cPositive.le).trans gap.le
    have first : ε < c * (value n - selected n) := by
      simpa [mul_comm] using (div_lt_iff₀ cPositive).mp gap
    exact (first.trans_le
      (mul_le_mul_of_nonneg_right (massLower n) gapNonnegative)).not_ge scaled
  obtain ⟨n, gain⟩ := discounted_counter_path_gain value selected other predicted bestFloor
    discount bound ε (ε / c) bestLimit discountNonnegative discountLt
    (by simpa only [div_div] using errorSmall) bounded localBound prediction bestConvergence
    otherLower selectedUpper
  exact gain.not_ge (noGain n)

end GrainOfTruth
