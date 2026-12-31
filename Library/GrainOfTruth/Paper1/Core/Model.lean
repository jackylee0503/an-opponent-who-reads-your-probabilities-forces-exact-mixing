/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! # A normalized model of sequential interaction -/

@[expose] public section

namespace GrainOfTruth

/-- The observation and rational reward returned after an action. -/
structure Percept (Observation : Type*) where
  observation : Observation
  reward : ℚ

/-- Completed rounds in chronological order, starting with the oldest. -/
abbrev History (Action Observation : Type*) :=
  List (Action × Percept Observation)

/-- A policy samples the next action from the history of completed rounds. -/
abbrev Policy (Action Observation : Type*) :=
  History Action Observation → PMF Action

/-- An environment samples the next percept given the history and current action. -/
abbrev Environment (Action Observation : Type*) :=
  History Action Observation → Action → PMF (Percept Observation)

/-- A normalized interaction model with finite action and observation alphabets. -/
structure Model (Action Observation : Type*) [Finite Action] [Finite Observation] where
  policy : Policy Action Observation
  environment : Environment Action Observation

namespace Model

variable {Action Observation : Type*} [Finite Action] [Finite Observation]

/-- Sample the next action, then the percept conditioned on that action. -/
noncomputable def step (model : Model Action Observation) (history : History Action Observation) :
    PMF (Action × Percept Observation) :=
  (model.policy history).bind fun action =>
    (model.environment history action).bind fun percept =>
      PMF.pure (action, percept)

/-- Point-mass choices by the policy and environment give a point-mass next round. -/
theorem step_eq_pure (model : Model Action Observation) (history : History Action Observation)
    (action : Action) (percept : Percept Observation)
    (hPolicy : model.policy history = PMF.pure action)
    (hEnvironment : model.environment history action = PMF.pure percept) :
    model.step history = PMF.pure (action, percept) := by
  simp [step, hPolicy, hEnvironment]

end Model

end GrainOfTruth
