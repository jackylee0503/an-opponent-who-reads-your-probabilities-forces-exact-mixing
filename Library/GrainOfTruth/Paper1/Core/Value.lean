/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Core.Prior

/-! # Finite-horizon value under a fixed policy -/

@[expose] public section

open scoped ENNReal BigOperators

namespace GrainOfTruth

variable {Action Observation Index : Type*} [Finite Action] [Finite Observation]

namespace Model

/-- Expected cumulative score over the next `horizon` rounds. The caller supplies
the nonnegative score assigned to each rational reward. -/
noncomputable def finiteValue (model : Model Action Observation) (score : ℚ → ℝ≥0∞) :
    ℕ → History Action Observation → ℝ≥0∞
  | 0, _ => 0
  | horizon + 1, history =>
    ∑' round, model.step history round *
      (score round.2.reward + model.finiteValue score horizon (history ++ [round]))

theorem finiteValue_le (model : Model Action Observation) (score : ℚ → ℝ≥0∞)
    (bounded : ∀ history round, round ∈ (model.step history).support →
      score round.2.reward ≤ 1) (horizon : ℕ) (history : History Action Observation) :
    model.finiteValue score horizon history ≤ horizon := by
  induction horizon generalizing history with
  | zero => simp [finiteValue]
  | succ horizon ih =>
    calc
      model.finiteValue score (horizon + 1) history ≤
          ∑' round, model.step history round * ((horizon : ℝ≥0∞) + 1) := by
        rw [finiteValue]
        apply tsum_le_tsum
        intro round
        by_cases supported : round ∈ (model.step history).support
        · rw [add_comm (horizon : ℝ≥0∞)]
          exact mul_le_mul' le_rfl (add_le_add (bounded history round supported) (ih _))
        · have zero : model.step history round = 0 := by
            simpa only [PMF.mem_support_iff, not_ne_iff] using supported
          simp [zero]
      _ = ((horizon + 1 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, Nat.cast_succ]

end Model

namespace FinitePrior

variable [Fintype Index] (prior : FinitePrior Index Action Observation)
variable (policy : Policy Action Observation) (score : ℚ → ℝ≥0∞)

/-- The history-weighted sum of component values, defined even at zero evidence. -/
noncomputable def weightedValue (horizon : ℕ) (history : History Action Observation) :
    ℝ≥0∞ :=
  ∑ index, prior.jointMass policy history index *
    (prior.component policy index).finiteValue score horizon history

@[simp]
theorem weightedValue_zero (history : History Action Observation) :
    prior.weightedValue policy score 0 history = 0 := by
  simp [weightedValue, Model.finiteValue]

theorem weightedValue_succ (horizon : ℕ) (history : History Action Observation) :
    prior.weightedValue policy score (horizon + 1) history =
      ∑' round, (prior.evidence policy (history ++ [round]) * score round.2.reward +
        prior.weightedValue policy score horizon (history ++ [round])) := by
  conv_lhs =>
    simp only [weightedValue, Model.finiteValue, ← ENNReal.tsum_mul_left]
    rw [← tsum_fintype (L := SummationFilter.unconditional Index)]
    rw [tsum_comm]
  apply tsum_congr
  intro round
  rw [tsum_fintype, evidence, weightedValue, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro index _
  simp only [jointMass, Model.historyMass_append_singleton, ← mul_assoc, mul_add]

theorem weightedValue_eq_zero_of_evidence_eq_zero (horizon : ℕ)
    (history : History Action Observation) (zero : prior.evidence policy history = 0) :
    prior.weightedValue policy score horizon history = 0 := by
  have jointZero (index : Index) : prior.jointMass policy history index = 0 := by
    have bound : prior.jointMass policy history index ≤ prior.evidence policy history :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ index)
    exact le_antisymm (zero ▸ bound) zero_le
  simp [weightedValue, jointZero]

/-- Conditional cumulative score under the fixed policy, extended by zero at histories
of zero evidence. -/
noncomputable def conditionalValue (horizon : ℕ) (history : History Action Observation) :
    ℝ≥0∞ :=
  prior.weightedValue policy score horizon history / prior.evidence policy history

theorem conditionalValue_succ (horizon : ℕ) (history : History Action Observation)
    (positive : 0 < prior.evidence policy history) :
    prior.conditionalValue policy score (horizon + 1) history =
      ∑' round, prior.predictive policy history positive round *
        (score round.2.reward +
          prior.conditionalValue policy score horizon (history ++ [round])) := by
  rw [conditionalValue, weightedValue_succ, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro round
  rw [predictive_apply, conditionalValue]
  by_cases zero : prior.evidence policy (history ++ [round]) = 0
  · simp [zero, prior.weightedValue_eq_zero_of_evidence_eq_zero policy score horizon _ zero]
  · have finite : prior.evidence policy (history ++ [round]) ≠ ⊤ :=
      ((prior.evidence_le_one policy _).trans_lt ENNReal.one_lt_top).ne
    simp only [div_eq_mul_inv]
    rw [mul_right_comm (prior.evidence policy (history ++ [round])), mul_add,
      mul_left_comm _ (prior.weightedValue policy score horizon (history ++ [round])),
      ENNReal.mul_inv_cancel zero finite, mul_one]

-- A zero-evidence extension contributes zero even with an infinite immediate score.
example (horizon : ℕ) (history : History Action Observation)
    (positive : 0 < prior.evidence policy history) (round : Action × Percept Observation)
    (zero : prior.evidence policy (history ++ [round]) = 0) :
    prior.predictive policy history positive round *
        (⊤ + prior.conditionalValue policy (fun _ => ⊤) horizon (history ++ [round])) = 0 := by
  simp [predictive_apply, zero]

/-- Sum of component continuation values weighted by their action-conditioned joint masses. -/
noncomputable def actionWeightedValue (horizon : ℕ)
    (history : History Action Observation) : ℝ≥0∞ :=
  ∑ index, prior.actionJointMass history index *
    (prior.component policy index).finiteValue score horizon history

/-- Expected cumulative score under the continuation policy, conditioning on the
recorded actions and their percepts. The value is zero at zero action evidence. -/
noncomputable def actionConditionalValue (horizon : ℕ)
    (history : History Action Observation) : ℝ≥0∞ :=
  prior.actionWeightedValue policy score horizon history / prior.actionEvidence history

/-- A component contributes a lower bound to the action-weighted value. -/
theorem actionJointMass_mul_finiteValue_le_actionWeightedValue
    (horizon : ℕ) (history : History Action Observation) (index : Index) :
    prior.actionJointMass history index *
        (prior.component policy index).finiteValue score horizon history ≤
      prior.actionWeightedValue policy score horizon history := by
  unfold actionWeightedValue
  apply Finset.single_le_sum _ (Finset.mem_univ index)
  intro other _
  exact zero_le

/-- A component's action joint mass times its continuation value is a lower bound
for the mixture's action-conditioned value. -/
theorem actionJointMass_mul_finiteValue_le_actionConditionalValue
    (horizon : ℕ) (history : History Action Observation) (index : Index) :
    prior.actionJointMass history index *
        (prior.component policy index).finiteValue score horizon history ≤
      prior.actionConditionalValue policy score horizon history := by
  have normalizationBound : prior.actionWeightedValue policy score horizon history ≤
      prior.actionConditionalValue policy score horizon history := by
    simpa only [div_one, actionConditionalValue] using
      ENNReal.div_le_div_left (prior.actionEvidence_le_one history)
        (prior.actionWeightedValue policy score horizon history)
  exact (prior.actionJointMass_mul_finiteValue_le_actionWeightedValue
    policy score horizon history index).trans normalizationBound

@[simp]
theorem actionConditionalValue_zero (history : History Action Observation) :
    prior.actionConditionalValue policy score 0 history = 0 := by
  simp [actionConditionalValue, actionWeightedValue, Model.finiteValue]

private theorem actionWeightedValue_succ (horizon : ℕ)
    (history : History Action Observation) :
    prior.actionWeightedValue policy score (horizon + 1) history =
      ∑' round, policy history round.1 *
        (prior.actionEvidence (history ++ [round]) * score round.2.reward +
          prior.actionWeightedValue policy score horizon (history ++ [round])) := by
  conv_lhs =>
    simp only [actionWeightedValue, Model.finiteValue, ← ENNReal.tsum_mul_left]
    rw [← tsum_fintype (L := SummationFilter.unconditional Index), tsum_comm]
  apply tsum_congr
  rintro ⟨action, percept⟩
  rw [tsum_fintype, actionEvidence, actionWeightedValue, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  simp only [Model.step_apply, component, actionJointMass,
    Environment.historyMass_append_singleton, ← mul_add]
  ac_rfl

/-- Extend the history by one round under the continuation policy. At zero action
evidence the value and every round's coefficient are zero. -/
theorem actionConditionalValue_succ (horizon : ℕ) (history : History Action Observation) :
    prior.actionConditionalValue policy score (horizon + 1) history =
      ∑' round, policy history round.1 *
        (prior.actionEvidence (history ++ [round]) / prior.actionEvidence history) *
        (score round.2.reward +
          prior.actionConditionalValue policy score horizon (history ++ [round])) := by
  rw [actionConditionalValue, actionWeightedValue_succ, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro round
  let next := history ++ [round]
  change policy history round.1 *
      (prior.actionEvidence next * score round.2.reward +
        prior.actionWeightedValue policy score horizon next) * (prior.actionEvidence history)⁻¹ =
    policy history round.1 * (prior.actionEvidence next / prior.actionEvidence history) *
      (score round.2.reward + prior.actionConditionalValue policy score horizon next)
  by_cases zero : prior.actionEvidence next = 0
  · have jointZero (index : Index) : prior.actionJointMass next index = 0 := by
      have bound : prior.actionJointMass next index ≤ prior.actionEvidence next :=
        Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ index)
      exact le_antisymm (zero ▸ bound) zero_le
    simp [zero, actionWeightedValue, jointZero]
  · have finite : prior.actionEvidence next ≠ ⊤ :=
      ((prior.actionEvidence_le_one next).trans_lt ENNReal.one_lt_top).ne
    have cancel :
        prior.actionEvidence next * prior.actionConditionalValue policy score horizon next =
          prior.actionWeightedValue policy score horizon next := by
      rw [actionConditionalValue, div_eq_mul_inv, mul_left_comm,
        ENNReal.mul_inv_cancel zero finite, mul_one]
    rw [← cancel, ← mul_add, div_eq_mul_inv]
    ac_rfl

theorem weightedValue_le (bounded : ∀ index history round,
    round ∈ ((prior.component policy index).step history).support →
      score round.2.reward ≤ 1) (horizon : ℕ) (history : History Action Observation) :
    prior.weightedValue policy score horizon history ≤
      prior.evidence policy history * horizon := by
  rw [weightedValue, evidence, Finset.sum_mul]
  exact Finset.sum_le_sum fun index _ =>
    mul_le_mul' le_rfl (Model.finiteValue_le _ _ (bounded index) horizon history)

theorem actionWeightedValue_le (bounded : ∀ index history round,
    round ∈ ((prior.component policy index).step history).support →
      score round.2.reward ≤ 1) (horizon : ℕ) (history : History Action Observation) :
    prior.actionWeightedValue policy score horizon history ≤
      prior.actionEvidence history * horizon := by
  rw [actionWeightedValue, actionEvidence, Finset.sum_mul]
  exact Finset.sum_le_sum fun index _ =>
    mul_le_mul' le_rfl (Model.finiteValue_le _ _ (bounded index) horizon history)

theorem evidence_mul_horizon_le (history : History Action Observation) (horizon : ℕ) :
    prior.evidence policy history * (horizon : ℝ≥0∞) ≤ horizon :=
  (mul_le_mul' (prior.evidence_le_one policy history) le_rfl).trans_eq (one_mul _)

end FinitePrior

end GrainOfTruth
