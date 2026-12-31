/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Core.Model
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.List.Induction

/-! # Finite PMF mixtures under a fixed policy -/

@[expose] public section

open scoped ENNReal BigOperators

namespace GrainOfTruth

variable {Action Observation Index : Type*}

namespace Policy

/-- Product of the policy's probabilities for the actions recorded in the history. -/
noncomputable def historyMass (policy : Policy Action Observation)
    (history : History Action Observation) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1
    fun past round mass => mass * policy past round.1

theorem historyMass_le_one (policy : Policy Action Observation)
    (history : History Action Observation) : policy.historyMass history ≤ 1 := by
  induction history using List.reverseRecOn with
  | nil => simp [historyMass]
  | append_singleton past round ih =>
    simpa only [historyMass, List.reverseRecOn_concat, mul_one] using
      mul_le_mul' ih (PMF.coe_le_one (policy past) round.1)

end Policy

namespace Environment

/-- Product of percept probabilities conditional on the recorded actions. -/
noncomputable def historyMass (environment : Environment Action Observation)
    (history : History Action Observation) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1
    fun past round mass => mass * environment past round.1 round.2

@[simp]
theorem historyMass_nil (environment : Environment Action Observation) :
    environment.historyMass [] = 1 := by
  simp [historyMass]

@[simp]
theorem historyMass_append_singleton (environment : Environment Action Observation)
    (history : History Action Observation) (round : Action × Percept Observation) :
    environment.historyMass (history ++ [round]) =
      environment.historyMass history * environment history round.1 round.2 := by
  simp [historyMass]

theorem historyMass_le_one (environment : Environment Action Observation)
    (history : History Action Observation) : environment.historyMass history ≤ 1 := by
  induction history using List.reverseRecOn with
  | nil => simp
  | append_singleton past round ih =>
    rw [historyMass_append_singleton]
    exact (mul_le_mul' ih (PMF.coe_le_one _ _)).trans_eq (mul_one 1)

end Environment

variable [Finite Action] [Finite Observation]

namespace Model

/-- The probability of a particular chronological history from the empty history. -/
noncomputable def historyMass (model : Model Action Observation)
    (history : History Action Observation) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1
    fun past round mass => mass * model.step past round

@[simp]
theorem historyMass_nil (model : Model Action Observation) : model.historyMass [] = 1 := by
  simp [historyMass]

@[simp]
theorem historyMass_append_singleton (model : Model Action Observation)
    (history : History Action Observation) (round : Action × Percept Observation) :
    model.historyMass (history ++ [round]) =
      model.historyMass history * model.step history round := by
  simp [historyMass]

theorem historyMass_le_one (model : Model Action Observation)
    (history : History Action Observation) : model.historyMass history ≤ 1 := by
  induction history using List.reverseRecOn with
  | nil => simp
  | append_singleton past round ih =>
    rw [historyMass_append_singleton]
    exact (mul_le_mul' ih (PMF.coe_le_one _ _)).trans_eq (one_mul 1)

theorem step_apply (model : Model Action Observation) (history : History Action Observation)
    (action : Action) (percept : Percept Observation) :
    model.step history (action, percept) =
      model.policy history action * model.environment history action percept := by
  classical
  simp only [step, PMF.bind_apply]
  rw [tsum_eq_single action]
  · congr 1
    rw [tsum_eq_single percept]
    · simp
    · intro other different
      rw [PMF.pure_apply_of_ne _ _ (by simpa using different.symm), mul_zero]
  · intro other different
    simp [PMF.pure_apply, Ne.symm different]

theorem historyMass_eq_policy_mul_environment (model : Model Action Observation)
    (history : History Action Observation) :
    model.historyMass history =
      model.policy.historyMass history * model.environment.historyMass history := by
  induction history using List.reverseRecOn with
  | nil => simp [Policy.historyMass]
  | append_singleton past round ih =>
    rw [historyMass_append_singleton, ih, Environment.historyMass_append_singleton]
    rcases round with ⟨action, percept⟩
    rw [step_apply]
    simp [Policy.historyMass]
    ac_rfl

end Model

/-- A finite family of environments with normalized prior weights. -/
structure FinitePrior (Index Action Observation : Type*) where
  weights : PMF Index
  environment : Index → Environment Action Observation

namespace FinitePrior

variable [Fintype Index] (prior : FinitePrior Index Action Observation)
variable (policy : Policy Action Observation) (history : History Action Observation)

/-- The interaction model for one prior component under the fixed policy. -/
def component (index : Index) : Model Action Observation :=
  ⟨policy, prior.environment index⟩

/-- Joint mass of the component index and the observed history. -/
noncomputable def jointMass (index : Index) : ℝ≥0∞ :=
  prior.weights index * (prior.component policy index).historyMass history

/-- The mixture probability of the history. -/
noncomputable def evidence : ℝ≥0∞ :=
  ∑ index, prior.jointMass policy history index

theorem evidence_le_one : prior.evidence policy history ≤ 1 := by
  rw [evidence, ← prior.weights.tsum_coe, tsum_fintype]
  exact Finset.sum_le_sum fun index _ => by
    exact (mul_le_mul' le_rfl ((prior.component policy index).historyMass_le_one history)).trans_eq
      (mul_one (prior.weights index))

theorem evidence_append_singleton (round : Action × Percept Observation) :
    prior.evidence policy (history ++ [round]) =
      ∑ index, prior.jointMass policy history index *
        (prior.component policy index).step history round := by
  simp only [evidence, jointMass, Model.historyMass_append_singleton, mul_assoc]

/-- Normalize the joint masses when the history has positive evidence. -/
noncomputable def posterior (positive : 0 < prior.evidence policy history) : PMF Index :=
  PMF.normalize (prior.jointMass policy history)
    (by rw [tsum_fintype, ← evidence]
        exact positive.ne')
    (by rw [tsum_fintype, ← evidence]
        exact ((prior.evidence_le_one policy history).trans_lt ENNReal.one_lt_top).ne)

theorem posterior_apply (positive : 0 < prior.evidence policy history) (index : Index) :
    prior.posterior policy history positive index =
      prior.jointMass policy history index / prior.evidence policy history := by
  simp only [posterior, PMF.normalize_apply, tsum_fintype, evidence, div_eq_mul_inv]

theorem mem_posterior_support (positive : 0 < prior.evidence policy history) (index : Index) :
    index ∈ (prior.posterior policy history positive).support ↔
      0 < prior.weights index ∧ 0 < (prior.component policy index).historyMass history := by
  have finite := ((prior.evidence_le_one policy history).trans_lt ENNReal.one_lt_top).ne
  simp [PMF.mem_support_iff, posterior_apply, div_eq_mul_inv, jointMass, finite, pos_iff_ne_zero]

/-- The prior-weighted likelihood conditional on the recorded actions. -/
noncomputable def actionJointMass (index : Index) : ℝ≥0∞ :=
  prior.weights index * (prior.environment index).historyMass history

/-- Mixture likelihood conditional on the recorded actions. -/
noncomputable def actionEvidence : ℝ≥0∞ :=
  ∑ index, prior.actionJointMass history index

omit [Finite Action] [Finite Observation] in
theorem actionEvidence_le_one : prior.actionEvidence history ≤ 1 := by
  rw [actionEvidence, ← prior.weights.tsum_coe, tsum_fintype]
  exact Finset.sum_le_sum fun index _ =>
    (mul_le_mul' le_rfl ((prior.environment index).historyMass_le_one history)).trans_eq
      (mul_one (prior.weights index))

omit [Fintype Index] in
theorem jointMass_eq_policy_mul_actionJointMass (index : Index) :
    prior.jointMass policy history index =
      policy.historyMass history * prior.actionJointMass history index := by
  rw [jointMass, Model.historyMass_eq_policy_mul_environment]
  simp only [component, actionJointMass]
  ac_rfl

theorem evidence_eq_policy_mul_actionEvidence :
    prior.evidence policy history = policy.historyMass history * prior.actionEvidence history := by
  simp only [evidence, jointMass_eq_policy_mul_actionJointMass, actionEvidence, Finset.mul_sum]

theorem evidence_eq_zero_iff :
    prior.evidence policy history = 0 ↔
      policy.historyMass history = 0 ∨ prior.actionEvidence history = 0 := by
  rw [evidence_eq_policy_mul_actionEvidence, mul_eq_zero]

/-- Normalize the action-conditioned likelihoods when the mixture likelihood is positive. -/
noncomputable def actionPosterior (positive : 0 < prior.actionEvidence history) : PMF Index :=
  PMF.normalize (prior.actionJointMass history)
    (by rw [tsum_fintype, ← actionEvidence]
        exact positive.ne')
    (by rw [tsum_fintype, ← actionEvidence]
        exact ((prior.actionEvidence_le_one history).trans_lt ENNReal.one_lt_top).ne)

omit [Finite Action] [Finite Observation] in
theorem actionPosterior_apply (positive : 0 < prior.actionEvidence history) (index : Index) :
    prior.actionPosterior history positive index =
      prior.actionJointMass history index / prior.actionEvidence history := by
  simp only [actionPosterior, PMF.normalize_apply, tsum_fintype, actionEvidence, div_eq_mul_inv]

theorem posterior_eq_actionPosterior (positive : 0 < prior.evidence policy history)
    (actionPositive : 0 < prior.actionEvidence history) :
    prior.posterior policy history positive = prior.actionPosterior history actionPositive := by
  have policyNeZero : policy.historyMass history ≠ 0 :=
    fun h => positive.ne' ((prior.evidence_eq_zero_iff policy history).2 (Or.inl h))
  have policyNeTop := ((policy.historyMass_le_one history).trans_lt ENNReal.one_lt_top).ne
  ext index
  rw [posterior_apply, actionPosterior_apply, jointMass_eq_policy_mul_actionJointMass,
    evidence_eq_policy_mul_actionEvidence, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl policyNeZero) (Or.inl policyNeTop)]
  calc
    _ = (policy.historyMass history * (policy.historyMass history)⁻¹) *
        (prior.actionJointMass history index * (prior.actionEvidence history)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel policyNeZero policyNeTop, one_mul]

/-- The predictive PMF mixes component steps using the posterior weights. -/
noncomputable def predictive (positive : 0 < prior.evidence policy history) :
    PMF (Action × Percept Observation) :=
  (prior.posterior policy history positive).bind fun index =>
    (prior.component policy index).step history

theorem predictive_apply (positive : 0 < prior.evidence policy history)
    (round : Action × Percept Observation) :
    prior.predictive policy history positive round =
      prior.evidence policy (history ++ [round]) / prior.evidence policy history := by
  rw [predictive, PMF.bind_apply, tsum_fintype, evidence_append_singleton, div_eq_mul_inv,
    Finset.sum_mul]
  simp only [posterior_apply, div_eq_mul_inv, mul_right_comm]

-- Both components always return the observation false, so true has zero mixture mass.
example (weights : PMF Bool) :
    (⟨weights, fun _ _ _ => PMF.pure ⟨false, 0⟩⟩ : FinitePrior Bool Bool Bool).evidence
      (fun _ => PMF.pure true) [(true, ⟨true, 0⟩)] = 0 := by
  classical
  have step_eq (index : Bool) :
      ((⟨weights, fun _ _ _ => PMF.pure ⟨false, 0⟩⟩ :
        FinitePrior Bool Bool Bool).component (fun _ => PMF.pure true) index).step [] =
        PMF.pure (true, (⟨false, 0⟩ : Percept Bool)) :=
    Model.step_eq_pure _ _ _ _ rfl rfl
  have different : (true, (⟨true, 0⟩ : Percept Bool)) ≠ (true, ⟨false, 0⟩) := by
    intro equal
    cases congrArg (fun round => round.2.observation) equal
  rw [← List.nil_append [(true, (⟨true, 0⟩ : Percept Bool))], evidence_append_singleton]
  simp [step_eq, PMF.pure_apply_of_ne _ _ different]

end FinitePrior

end GrainOfTruth
