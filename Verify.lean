import Paper.Section1
import Paper.Section2
import Paper.Section3
import Paper.Section4
import Paper.Section5
import Paper.Section6
import Paper.Section7

/-! # Check of the axioms

`lake env lean Verify.lean` goes through every theorem of `Paper/`, and then through every formal
theorem in the table "What was checked by machine" of the paper, under the names that are printed there.
It stops with an error if one of them uses an axiom other than the three standard ones of Lean and Mathlib,
`propext`, `Classical.choice` and `Quot.sound`. In particular `sorry` would be found. -/

open Lean Elab Command in
/-- An error unless each of the theorems uses only the three standard axioms. -/
elab "#standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let used ← collectAxioms name
    let extra := used.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless extra.isEmpty do throwErrorAt id "{name} uses {extra}"
    logInfoAt id m!"{name}: ok"

/-! ## The statements of the paper, in its order -/

-- Paper/Section1.lean
#standard_axioms
  Paper.theorem_1_2
  Paper.theorem_1_2_programs
  Paper.theorem_1_3
  Paper.corollary_1_4
  Paper.corollary_1_4_no_finite_set
  Paper.theorem_1_5
  Paper.theorem_1_5_optimal
  Paper.theorem_1_6_a
  Paper.theorem_1_6_a_almost_surely
  Paper.theorem_1_6_b
  Paper.theorem_1_6_b_almost_surely
  Paper.theorem_1_6_b_never
  Paper.theorem_1_6_b_order
  Paper.theorem_1_6_b_reached
  Paper.theorem_1_6_c

-- Paper/Section2.lean
#standard_axioms
  Paper.pennies
  Paper.d_eq
  Paper.onPath
  Paper.contains_of_weight
  Paper.reads_nil
  Paper.reader_plays_past

-- Paper/Section3.lean
#standard_axioms
  Paper.fits_of_follows
  Paper.follows_iff
  Paper.lemma_3_1

-- Paper/Section4.lean
#standard_axioms
  Paper.theorem_4_1

-- Paper/Section5.lean
#standard_axioms
  Paper.lemma_5_1_d
  Paper.lemma_5_1_D
  Paper.lemma_5_2
  Paper.lemma_5_3

-- Paper/Section6.lean
#standard_axioms
  Paper.theorem_1_7
  Paper.programs_proper

-- Paper/Section7.lean
#standard_axioms
  Paper.theorem_7_1

/-! ## The formal theorems of the paper's table -/

-- Theorem 1.2
#standard_axioms
  NoComputableStrategy.no_strategy_from_an_oracle
  NoComputableStrategy.no_computable_strategy

-- Theorem 1.3
#standard_axioms
  ExactMixing.fixed_threshold

-- Corollary 1.4
#standard_axioms
  ExactMixing.every_level
  ExactMixing.no_finite_set

-- Theorem 1.5
#standard_axioms
  Leaning.every_threshold
  Leaning.every_threshold_optimal

-- Theorem 1.6
#standard_axioms
  GrainOfTruth.Games.ExpectedNonTieRoundsAtMostLogTimesBSqPlusBInvOverGapSq.target
  Paper3.PathMeasure.path_measure_corollaries
  Leaning.boundary
  Leaning.rate
  Paper3.EqualityBoundary.equality_w_one
  Paper3.EndpointRate.endpoint_rate
  AboveTheCriticalError.leans_in_a_fixed_share

-- Theorem 1.7
#standard_axioms
  ReflectiveLearner.learner
  ReflectiveLearner.weight_pos

-- Lemma 3.1
#standard_axioms
  ExactMixing.cap

-- Theorem 4.1
#standard_axioms
  ExactMixing.moving_threshold

-- Lemma 5.1
#standard_axioms
  GrainOfTruth.Games.ActualPlayMerge.kl_merge
  Paper3.StoppingEnergy.stopping_energy

-- Lemma 5.2
#standard_axioms
  Leaning.hope_step

-- Lemma 5.3
#standard_axioms
  Leaning.tilt_step

-- Theorem 7.1
#standard_axioms
  Paper3.MutualGeneralBinv.mutual_general_binv
