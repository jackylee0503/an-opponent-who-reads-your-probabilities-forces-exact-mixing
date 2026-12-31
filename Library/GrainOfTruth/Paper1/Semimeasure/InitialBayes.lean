/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Semimeasure.ChronologicalSemimeasure
import Mathlib.Tactic.Linarith

/-! # Bayes optimality from the empty history

For a positive discount, a strict gain from changing the policy at one reachable history
also gives a strict gain before any observations have been made.
-/

public section

namespace GrainOfTruth.ChronologicalPrior

open scoped ENNReal

variable {Index Action Observation : Type*} (prior : ChronologicalPrior Index Action Observation)

private theorem jointMass_append_le (policy : Policy Action Observation)
    (history : History Action Observation) (round : Action × Percept Observation) :
    policy.historyMass (history ++ [round]) * prior.evidence (history ++ [round]) ≤
      policy.historyMass history * prior.evidence history := by
  have evidence : prior.evidence (history ++ [round]) ≤ prior.evidence history :=
    (le_tsum (fun p => prior.evidence (history ++ [(round.1, p)])) round.2).trans
      (prior.append_sum_le history round.1)
  have mass : policy.historyMass (history ++ [round]) ≤ policy.historyMass history := by
    simp only [Policy.historyMass, List.reverseRecOn_concat]
    exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
  exact mul_le_mul' mass evidence

private theorem jointMass_suffix_le (policy : Policy Action Observation)
    (history suffix : History Action Observation) :
    policy.historyMass (history ++ suffix) * prior.evidence (history ++ suffix) ≤
      policy.historyMass history * prior.evidence history := by
  induction suffix using List.reverseRecOn with
  | nil => simp
  | append_singleton past round ih =>
    rw [← List.append_assoc]
    exact (prior.jointMass_append_le policy (history ++ past) round).trans ih

private theorem actionReturn_mono_at (discount : ℝ≥0∞) (score : Percept Observation → ℝ≥0∞)
    (v w : History Action Observation → ℝ≥0∞) (h : History Action Observation) (a : Action)
    (comparison : ∀ p, v (h ++ [(a, p)]) ≤ w (h ++ [(a, p)])) :
    prior.actionReturn discount score v h a ≤ prior.actionReturn discount score w h a :=
  tsum_le_tsum fun p => mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (comparison p)))

private theorem policyReturn_lt_of_successor (policy : Policy Action Observation)
    (discount : ℝ≥0∞) (discountPositive : 0 < discount) (discountFinite : discount ≠ ∞)
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1) (bound : ℝ≥0∞)
    (boundFinite : bound ≠ ∞) (boundStep : 1 + discount * bound ≤ bound)
    (v w : History Action Observation → ℝ≥0∞) (vBound : ∀ h, v h ≤ bound)
    (h : History Action Observation) (a : Action) (p : Percept Observation)
    (actionPositive : 0 < policy h a) (perceptPositive : 0 < prior.predict h a p)
    (comparison : ∀ b y, v (h ++ [(b, y)]) ≤ w (h ++ [(b, y)]))
    (gain : v (h ++ [(a, p)]) < w (h ++ [(a, p)]))
    (finite : prior.policyReturn policy discount score v h ≠ ∞) :
    prior.policyReturn policy discount score v h <
      prior.policyReturn policy discount score w h := by
  have actionGain : prior.actionReturn discount score v h a <
      prior.actionReturn discount score w h a := by
    have resultFinite : prior.actionReturn discount score v h a ≠ ∞ :=
      ne_top_of_le_ne_top boundFinite
        (prior.actionReturn_le discount score v h a bound scoreBound vBound boundStep)
    have predictionFinite : prior.predict h a p ≠ ∞ :=
      ((le_tsum (prior.predict h a) p).trans (prior.predict_sum_le h a) |>.trans_lt
        ENNReal.one_lt_top).ne
    apply ENNReal.tsum_lt_tsum (i := p) resultFinite
    · intro y
      exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (comparison a y)))
    · apply (ENNReal.mul_lt_mul_iff_right perceptPositive.ne' predictionFinite).2
      apply ENNReal.add_lt_add_left ((scoreBound p).trans_lt ENNReal.one_lt_top).ne
      exact (ENNReal.mul_lt_mul_iff_right discountPositive.ne' discountFinite).2 gain
  exact ENNReal.tsum_lt_tsum (i := a) finite
    (fun b => mul_le_mul' le_rfl (prior.actionReturn_mono_at discount score v w h b (comparison b)))
    ((ENNReal.mul_lt_mul_iff_right actionPositive.ne' (PMF.apply_ne_top _ _)).2 actionGain)

/-- A strict gain from a reachable one-history policy change propagates back to the initial value.
Loss of probability mass after other actions is allowed. -/
theorem discountedReturn_forceAction_initial_lt (policy : Policy Action Observation)
    (discount : ℝ≥0∞) (discountPositive : 0 < discount) (discountFinite : discount ≠ ∞)
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1) (bound : ℝ≥0∞)
    (boundFinite : bound ≠ ∞) (boundStep : 1 + discount * bound ≤ bound)
    (target : History Action Observation) (action : Action)
    (reachable : 0 < policy.historyMass target * prior.evidence target)
    (gain : prior.discountedReturn policy discount score target <
      prior.discountedReturn (forceAction policy target action) discount score target) :
    prior.discountedReturn policy discount score [] <
      prior.discountedReturn (forceAction policy target action) discount score [] := by
  classical
  let forced := forceAction policy target action
  let v := prior.discountedReturn policy discount score
  let w := prior.discountedReturn forced discount score
  have outside (h : History Action Observation) (notPrefix : ¬ h <+: target) : v h = w h := by
    apply prior.discountedReturn_congr policy forced discount score (fun h => ¬ h <+: target)
    · intro past a p notPrefix nextPrefix
      exact notPrefix ((List.prefix_append past [(a, p)]).trans nextPrefix)
    · intro past notPrefix
      have different : past ≠ target := fun same => notPrefix (same ▸ List.prefix_refl past)
      simp [forced, forceAction, different]
    · exact notPrefix
  have vBound := prior.discountedReturn_le policy discount score bound scoreBound boundStep
  have propagate (suffix h : History Action Observation) (record : h ++ suffix = target) :
      v h < w h := by
    induction suffix generalizing h with
    | nil =>
      simp only [List.append_nil] at record
      subst h
      exact gain
    | cons round tail ih =>
      let next := h ++ [round]
      have nextRecord : next ++ tail = target := by simpa [next, List.append_assoc] using record
      have nextGain : v next < w next := ih next nextRecord
      have positive := reachable.trans_le (nextRecord ▸ prior.jointMass_suffix_le policy next tail)
      obtain ⟨policyMass, evidence⟩ := ENNReal.mul_pos_iff.mp positive
      have movePositive : 0 < policy h round.1 := by
        have expanded : 0 < policy.historyMass h * policy h round.1 := by
          simpa only [next, Policy.historyMass, List.reverseRecOn_concat] using policyMass
        exact (ENNReal.mul_pos_iff.mp expanded).2
      have signalPositive : 0 < prior.predict h round.1 round.2 :=
        ENNReal.div_pos evidence.ne' ((prior.evidence_le_one h).trans_lt ENNReal.one_lt_top).ne
      have comparison (a : Action) (p : Percept Observation) :
          v (h ++ [(a, p)]) ≤ w (h ++ [(a, p)]) := by
        by_cases same : (a, p) = round
        · simpa only [same] using nextGain.le
        · apply le_of_eq (outside _ _)
          intro isPrefix
          rw [← record] at isPrefix
          exact same (List.cons_prefix_cons.mp ((List.prefix_append_right_inj h).mp isPrefix)).1
      have proper : h ≠ target := by
        intro same
        have lengths := congrArg List.length record
        rw [← same] at lengths
        simp at lengths
      have agree : forced h = policy h := by simp [forced, forceAction, proper]
      have originalStep : v h = prior.policyReturn policy discount score v h :=
        prior.discountedReturn_eq policy discount score h
      have forcedStep : w h = prior.policyReturn policy discount score w h := by
        rw [show w h = prior.policyReturn forced discount score w h from
          prior.discountedReturn_eq forced discount score h]
        unfold policyReturn
        rw [agree]
      rw [originalStep, forcedStep]
      exact prior.policyReturn_lt_of_successor policy discount discountPositive discountFinite
        score scoreBound bound boundFinite boundStep v w vBound h round.1 round.2 movePositive
        signalPositive comparison nextGain
        (originalStep ▸ ne_top_of_le_ne_top boundFinite (vBound h))
  exact propagate target [] (List.nil_append target)

private theorem encode_injective : Function.Injective
    (History.encode : History Action Observation → EncodedHistory Action Observation) := by
  let decode := fun round : Action × Observation × RationalCode =>
    (round.1, (⟨round.2.1, round.2.2.value⟩ : Percept Observation))
  have decoded (h : History Action Observation) : h.encode.map decode = h := by
    induction h with
    | nil => rfl
    | cons round tail ih =>
      rcases round with ⟨action, ⟨observation, reward⟩⟩
      simp only [History.encode, List.map_cons, decode, RationalCode.value_encode] at ih ⊢
      rw [ih]
  intro x y same
  rw [← decoded x, ← decoded y, same]

/-- Updating the policy at one fixed history preserves its computability. -/
theorem forceAction_computable [Primcodable Action] [Primcodable Observation]
    (policy : Policy Action Observation) (computable : policy.Computable)
    (history : History Action Observation) (action : Action) :
    (forceAction policy history action).Computable := by
  classical
  obtain ⟨approx, ha, accurate⟩ := computable
  obtain ⟨fixed, hf, fixedAccurate⟩ := Policy.computable_pure (fun _ => action)
    (Computable.const action : Computable (fun _ : EncodedHistory Action Observation => action))
  let test := fun input : EncodedHistory Action Observation × Action × ℕ =>
    decide (input.1 = history.encode)
  have computableTest : Computable test :=
    (Primrec₂.to_comp Primrec.eq.decide).comp Computable.fst (Computable.const history.encode)
  refine ⟨fun input => cond (test input) (fixed input) (approx input),
    computableTest.cond hf ha, ?_⟩
  intro h a n
  by_cases same : h = history
  · simpa [test, same, forceAction] using
      fixedAccurate history a n
  · have different : h.encode ≠ history.encode := fun eq => same (encode_injective eq)
    simpa [test, different, forceAction, same] using accurate h a n

/-- Bayes optimality when all policies are evaluated from the empty history. -/
@[expose] def InitiallyBayesOptimal (policy : Policy Action Observation) (discount : ℝ)
    (score : Percept Observation → ℝ≥0∞) : Prop :=
  ∀ alternative : Policy Action Observation,
    (prior.discountedReturn alternative (ENNReal.ofReal discount) score []).toReal ≤
      (prior.discountedReturn policy (ENNReal.ofReal discount) score []).toReal

/-- At a positive discount even a computable alternative can improve the initial return. -/
theorem exists_computable_initial_improvement [Finite Action] [Nontrivial Action]
    [Primcodable Action]
    [Primcodable Observation] (policy : Policy Action Observation) (computable : policy.Computable)
    (covers : ∀ env : ChronologicalSemimeasure Action Observation, env.HasComputableResponse →
      ∃ i, prior.env i = env ∧ 0 < prior.weight i)
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (low high : Percept Observation) (lowScore : score low = 0) (highScore : score high = 1)
    (discount : ℝ) (positive : 0 < discount) (ltOne : discount < 1) :
    ∃ alternative : Policy Action Observation, alternative.Computable ∧
      (prior.discountedReturn policy (ENNReal.ofReal discount) score []).toReal <
      (prior.discountedReturn alternative (ENNReal.ofReal discount) score []).toReal := by
  obtain ⟨history, action, reachable, gain⟩ := prior.no_computable_bayes_optimal policy computable
    covers score scoreBound low high lowScore highScore discount positive.le ltOne
  let bound := (1 - discount)⁻¹
  have boundStep := real_discount_bound discount positive.le ltOne
  have finite (p : Policy Action Observation) (h : History Action Observation) :
      prior.discountedReturn p (ENNReal.ofReal discount) score h ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (prior.discountedReturn_le p _ score _ scoreBound boundStep h)
  have alternate := prior.discountedReturn_forceAction_initial_lt policy (ENNReal.ofReal discount)
    (ENNReal.ofReal_pos.mpr positive) ENNReal.ofReal_ne_top score scoreBound (ENNReal.ofReal bound)
    ENNReal.ofReal_ne_top boundStep history action reachable
    ((ENNReal.toReal_lt_toReal (finite _ _) (finite _ _)).mp gain)
  exact ⟨forceAction policy history action, forceAction_computable policy computable history action,
    (ENNReal.toReal_lt_toReal (finite _ _) (finite _ _)).mpr alternate⟩

/-- With discount zero, an optimal first action can always be implemented by a constant policy. -/
theorem exists_computable_initially_optimal_zero [Finite Action] [Nonempty Action]
    [Primcodable Action] [Primcodable Observation]
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1) :
    ∃ policy : Policy Action Observation,
      policy.Computable ∧ prior.InitiallyBayesOptimal policy 0 score := by
  classical
  let := Fintype.ofFinite Action
  let q := fun a => prior.actionReturn 0 score (fun _ => 0) [] a
  obtain ⟨action, _, greatest⟩ := Finset.exists_max_image (Finset.univ : Finset Action) q
    Finset.univ_nonempty
  let policy : Policy Action Observation := fun _ => PMF.pure action
  have formula (alt : Policy Action Observation) :
      prior.discountedReturn alt 0 score [] = ∑' a : Action, alt [] a * q a := by
    rw [prior.discountedReturn_eq alt 0 score []]
    simp [policyReturn, q, actionReturn]
  have chosen : prior.discountedReturn policy 0 score [] = q action := by
    rw [formula, tsum_eq_single action]
    · simp [policy]
    · intro other different
      simp [policy, PMF.pure_apply_of_ne action other different]
  have bound : q action ≤ 1 :=
    prior.actionReturn_le 0 score (fun _ => 0) [] action 1 scoreBound (fun _ => zero_le) (by simp)
  refine ⟨policy, Policy.computable_pure (fun _ => action) (Computable.const action), ?_⟩
  intro alternative
  rw [ENNReal.ofReal_zero, formula, chosen]
  apply ENNReal.toReal_mono (bound.trans_lt ENNReal.one_lt_top).ne
  calc
    _ ≤ ∑' a : Action, alternative [] a * q action :=
      tsum_le_tsum fun a => mul_le_mul' le_rfl (greatest a (Finset.mem_univ _))
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end GrainOfTruth.ChronologicalPrior

namespace GrainOfTruth

open scoped ENNReal

/-- At every strictly positive discount, a fully supported expressive chronological prior
has no computable Bayes-optimal policy even when evaluated only at the empty history. -/
theorem generalized_grain_of_truth_initial_impossibility {Action Observation : Type*}
    [Finite Action] [Nontrivial Action] [Primcodable Action] [Primcodable Observation]
    (modelClass : Set (ChronologicalSemimeasure Action Observation)) (weight : modelClass → ℝ≥0∞)
    (total : ∑' env, weight env ≤ 1) (positiveWeight : ∀ env, 0 < weight env)
    (expressive : ∀ env : ChronologicalSemimeasure Action Observation, env.HasComputableResponse →
      env ∈ modelClass)
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (low high : Percept Observation) (lowScore : score low = 0) (highScore : score high = 1)
    (discount : ℝ) (discountPositive : 0 < discount) (ltOne : discount < 1) :
    let prior : ChronologicalPrior modelClass Action Observation := ⟨Subtype.val, weight, total⟩
    ¬ ∃ policy : Policy Action Observation,
      policy.Computable ∧ prior.InitiallyBayesOptimal policy discount score := by
  let prior : ChronologicalPrior modelClass Action Observation := ⟨Subtype.val, weight, total⟩
  change ¬ ∃ policy : Policy Action Observation,
    policy.Computable ∧ prior.InitiallyBayesOptimal policy discount score
  rintro ⟨policy, computable, optimal⟩
  have covers (env : ChronologicalSemimeasure Action Observation) (computableEnv :
      env.HasComputableResponse) : ∃ i, prior.env i = env ∧ 0 < prior.weight i := by
    let i : modelClass := ⟨env, expressive env computableEnv⟩
    exact ⟨i, rfl, positiveWeight i⟩
  obtain ⟨alternative, _, gain⟩ := prior.exists_computable_initial_improvement policy computable
    covers score scoreBound low high lowScore highScore discount discountPositive ltOne
  exact gain.not_ge (optimal alternative)

end GrainOfTruth
