/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Core.Computability
public import Library.GrainOfTruth.Paper1.Core.Prior
public import Library.GrainOfTruth.Paper1.Semimeasure.DiscountedDeviation
import Mathlib.Tactic.Linarith

/-! # Discounted control with chronological semimeasure mixtures

A recorded action is an input to the environment. The environment may use that action
when assigning probabilities to the next percept. Missing mass terminates play.
-/

@[expose] public section

namespace GrainOfTruth

open Filter
open scoped ENNReal Topology

/-- A chronological semimeasure on percept histories given recorded actions. -/
structure ChronologicalSemimeasure (Action Observation : Type*) where
  likelihood : History Action Observation → ℝ≥0∞
  empty_le_one : likelihood [] ≤ 1
  append_le : ∀ (history : History Action Observation) (action : Action),
    ∑' percept : Percept Observation, likelihood (history ++ [(action, percept)]) ≤
      likelihood history

namespace ChronologicalSemimeasure

variable {Action Observation : Type*}

theorem likelihood_append_le (env : ChronologicalSemimeasure Action Observation)
    (history : History Action Observation) (action : Action) (percept : Percept Observation) :
    env.likelihood (history ++ [(action, percept)]) ≤ env.likelihood history :=
  (le_tsum (fun p => env.likelihood (history ++ [(action, p)])) percept).trans
    (env.append_le history action)

theorem likelihood_le_one (env : ChronologicalSemimeasure Action Observation)
    (history : History Action Observation) : env.likelihood history ≤ 1 := by
  induction history using List.reverseRecOn with
  | nil => exact env.empty_le_one
  | append_singleton past round ih => exact
      (env.likelihood_append_le past round.1 round.2).trans ih

/-- Prefix likelihood of a deterministic response to the recorded actions. -/
noncomputable def deterministicLikelihood (response : History Action Observation → Action →
    Percept Observation) (history : History Action Observation) : ℝ≥0∞ := by
  classical
  exact List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1 fun past round likelihood =>
    if round.2 = response past round.1 then likelihood else 0

/-- A deterministic environment emits exactly one percept at each history and action. -/
noncomputable def deterministic (response : History Action Observation → Action →
    Percept Observation) : ChronologicalSemimeasure Action Observation where
  likelihood := deterministicLikelihood response
  empty_le_one := by simp [deterministicLikelihood]
  append_le history action := by
    classical
    rw [tsum_eq_single (response history action)]
    · simp [deterministicLikelihood]
    · intro other different
      simp [deterministicLikelihood, different]

@[simp]
theorem deterministic_append (response : History Action Observation → Action → Percept Observation)
    (history : History Action Observation) (action : Action) :
    (deterministic response).likelihood (history ++ [(action, response history action)]) =
      (deterministic response).likelihood history := by
  simp [deterministic, deterministicLikelihood]

/-- The selected action always gets the low percept and the opposite action the high one. -/
noncomputable def counter (choose : History Action Observation → Action)
    (low high : Percept Observation) : ChronologicalSemimeasure Action Observation := by
  classical
  exact deterministic fun history action => if action = choose history then low else high

/-- The counter path records the selected action and the low percept at every step. -/
def counterPath (choose : History Action Observation → Action) (low : Percept Observation) :
    ℕ → History Action Observation
  | 0 => []
  | n + 1 => let history := counterPath choose low n; history ++ [(choose history, low)]

theorem counterPath_likelihood (choose : History Action Observation → Action)
    (low high : Percept Observation) (n : ℕ) :
    (counter choose low high).likelihood (counterPath choose low n) = 1 := by
  induction n with
  | zero => simp [counterPath, counter, deterministic, deterministicLikelihood]
  | succ n ih =>
    classical
    let h := counterPath choose low n
    let response := fun past action => if action = choose past then low else high
    have actual := deterministic_append response h (choose h)
    simpa [counterPath, h, response, counter] using actual.trans ih

theorem counterPath_other_likelihood (choose : History Action Observation → Action)
    (low high : Percept Observation) (n : ℕ) (action : Action)
    (different : action ≠ choose (counterPath choose low n)) :
    let h := counterPath choose low n
    (counter choose low high).likelihood (h ++ [(action, high)]) = 1 := by
  classical
  let h := counterPath choose low n
  have distinct : action ≠ choose h := different
  let response := fun past move => if move = choose past then low else high
  have actual := deterministic_append response h action
  change (deterministic response).likelihood (h ++ [(action, high)]) = 1
  have step : (deterministic response).likelihood (h ++ [(action, high)]) =
      (deterministic response).likelihood h := by
    simpa only [response, ite_eq_right distinct] using actual
  exact step.trans (counterPath_likelihood choose low high n)

end ChronologicalSemimeasure

/-- A discrete prior with total mass at most one over chronological semimeasures. -/
structure ChronologicalPrior (Index Action Observation : Type*) where
  env : Index → ChronologicalSemimeasure Action Observation
  weight : Index → ℝ≥0∞
  total_le_one : ∑' i, weight i ≤ 1

namespace ChronologicalPrior

variable {Index Action Observation : Type*} (prior : ChronologicalPrior Index Action Observation)

open ChronologicalSemimeasure

noncomputable def evidence (history : History Action Observation) : ℝ≥0∞ :=
  ∑' i, prior.weight i * (prior.env i).likelihood history

theorem evidence_le_one (history : History Action Observation) : prior.evidence history ≤ 1 :=
  (tsum_le_tsum fun i =>
    mul_le_of_le_one_right' ((prior.env i).likelihood_le_one history)).trans prior.total_le_one

theorem component_le_evidence (history : History Action Observation) (index : Index) :
    prior.weight index * (prior.env index).likelihood history ≤ prior.evidence history :=
  le_tsum (fun i => prior.weight i * (prior.env i).likelihood history) index

theorem append_sum_le (history : History Action Observation) (action : Action) :
    ∑' percept : Percept Observation, prior.evidence (history ++ [(action, percept)]) ≤
      prior.evidence history := by
  unfold evidence
  rw [tsum_comm]
  exact tsum_le_tsum fun i => by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl ((prior.env i).append_le history action)

/-- Probability of the next percept conditional on the prefix and current action. -/
noncomputable def predict (history : History Action Observation) (action : Action)
    (percept : Percept Observation) : ℝ≥0∞ :=
  prior.evidence (history ++ [(action, percept)]) / prior.evidence history

theorem predict_sum_le (history : History Action Observation) (action : Action) :
    ∑' percept, prior.predict history action percept ≤ 1 := by
  simp only [predict, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have finite := ((prior.evidence_le_one history).trans_lt ENNReal.one_lt_top).ne
  have bound := prior.append_sum_le history action
  by_cases zero : prior.evidence history = 0
  · rw [zero, le_zero_iff] at bound
    rw [bound, zero_mul]
    exact zero_le_one
  · exact (ENNReal.div_le_iff zero finite).2 (by simpa using bound)

theorem predict_le_one (history : History Action Observation) (action : Action)
    (percept : Percept Observation) : prior.predict history action percept ≤ 1 :=
  (le_tsum (prior.predict history action) percept).trans (prior.predict_sum_le history action)

theorem evidence_mul_predict (h : History Action Observation) (a : Action)
    (p : Percept Observation) :
    prior.evidence h * prior.predict h a p = prior.evidence (h ++ [(a, p)]) := by
  by_cases zero : prior.evidence h = 0
  · have extension : prior.evidence (h ++ [(a, p)]) = 0 := by
      apply le_zero_iff.mp
      exact ((le_tsum (fun q => prior.evidence (h ++ [(a, q)])) p).trans
        (prior.append_sum_le h a)).trans_eq zero
    simp [zero, extension]
  · have finite := ((prior.evidence_le_one h).trans_lt ENNReal.one_lt_top).ne
    unfold predict
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel zero finite, one_mul]

theorem counterPath_evidence_ge (choose : History Action Observation → Action)
    (low high : Percept Observation) (index : Index)
    (hcounter : prior.env index = counter choose low high) (n : ℕ) :
    prior.weight index ≤ prior.evidence (counterPath choose low n) := by
  simpa only [hcounter, counterPath_likelihood, mul_one] using
    prior.component_le_evidence (counterPath choose low n) index

/-- A counter of positive weight makes the observed low payoff predictable on its path.
The other hypotheses may depend on the current action. -/
theorem tendsto_predict_counterPath (choose : History Action Observation → Action)
    (low high : Percept Observation) (index : Index)
    (hcounter : prior.env index = counter choose low high) (positive : 0 < prior.weight index) :
    Tendsto (fun n => prior.predict (counterPath choose low n) (choose (counterPath choose low n))
        low) atTop (𝓝 1) := by
  let evidence := fun n => prior.evidence (counterPath choose low n)
  have decreasing : Antitone evidence := by
    apply antitone_nat_of_succ_le
    intro n
    let h := counterPath choose low n
    change prior.evidence (h ++ [(choose h, low)]) ≤ prior.evidence h
    exact (le_tsum (fun p => prior.evidence (h ++ [(choose h, p)])) low).trans
      (prior.append_sum_le h (choose h))
  have limitPositive := positive.trans_le (le_iInf (prior.counterPath_evidence_ge choose low high
    index hcounter))
  have limitFinite : (⨅ n, evidence n) ≠ ∞ :=
    ((iInf_le evidence 0).trans_lt ((prior.evidence_le_one _).trans_lt ENNReal.one_lt_top)).ne
  have converges := tendsto_atTop_iInf decreasing
  have shifted := converges.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_apply, evidence, counterPath, predict,
    ENNReal.div_self limitPositive.ne' limitFinite] using
    ENNReal.Tendsto.div shifted (Or.inl limitPositive.ne') converges (Or.inl limitFinite)

/-- Under the opposite action, the winning percept always has at least the counter weight.
No prediction statement about other components under that action is required. -/
theorem counterPath_other_predict_ge (choose : History Action Observation → Action)
    (low high : Percept Observation) (index : Index)
    (hcounter : prior.env index = counter choose low high) (n : ℕ) (action : Action)
    (different : action ≠ choose (counterPath choose low n)) :
    let h := counterPath choose low n
    prior.weight index ≤ prior.predict h action high := by
  let h := counterPath choose low n
  have component : prior.weight index ≤ prior.evidence (h ++ [(action, high)]) := by
    have mass : (prior.env index).likelihood (h ++ [(action, high)]) = 1 :=
      hcounter ▸ counterPath_other_likelihood choose low high n action different
    simpa only [mass, mul_one] using prior.component_le_evidence (h ++ [(action, high)]) index
  change prior.weight index ≤ prior.evidence (h ++ [(action, high)]) / prior.evidence h
  exact component.trans (by
    simpa only [div_one] using ENNReal.div_le_div_left (prior.evidence_le_one h)
      (prior.evidence (h ++ [(action, high)])))

/-- The undiscounted reward bound one gives the geometric upper bound on discounted returns. -/
theorem real_discount_bound (discount : ℝ) (nonnegative : 0 ≤ discount) (ltOne : discount < 1) :
    let bound := (1 - discount)⁻¹
    1 + ENNReal.ofReal discount * ENNReal.ofReal bound ≤ ENNReal.ofReal bound := by
  let bound := (1 - discount)⁻¹
  have boundNonnegative : 0 ≤ bound := inv_nonneg.mpr (sub_nonneg.mpr ltOne.le)
  have boundEq : 1 + discount * bound = bound := by
    have h := mul_inv_cancel₀ (sub_pos.mpr ltOne).ne'
    change (1 - discount) * bound = 1 at h
    linarith
  change 1 + ENNReal.ofReal discount * ENNReal.ofReal bound ≤ ENNReal.ofReal bound
  rw [← ENNReal.ofReal_mul nonnegative, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (mul_nonneg nonnegative boundNonnegative), boundEq]

/-- Conditional value of a specified action with future values supplied by the caller. -/
noncomputable def actionReturn (discount : ℝ≥0∞) (score : Percept Observation → ℝ≥0∞)
    (future : History Action Observation → ℝ≥0∞) (history : History Action Observation)
    (action : Action) : ℝ≥0∞ :=
  ∑' p, prior.predict history action p * (score p + discount * future (history ++ [(action, p)]))

/-- One step of the fixed-policy Bellman recursion. -/
noncomputable def policyReturn (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) (future : History Action Observation → ℝ≥0∞)
    (history : History Action Observation) : ℝ≥0∞ :=
  ∑' a : Action, policy history a * prior.actionReturn discount score future history a

theorem actionReturn_le (discount : ℝ≥0∞) (score : Percept Observation → ℝ≥0∞)
    (future : History Action Observation → ℝ≥0∞) (history : History Action Observation)
    (action : Action) (bound : ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (futureBound : ∀ h, future h ≤ bound) (boundStep : 1 + discount * bound ≤ bound) :
    prior.actionReturn discount score future history action ≤ bound := by
  calc
    _ ≤ ∑' p, prior.predict history action p * bound := by
      apply tsum_le_tsum
      intro p
      apply mul_le_mul' le_rfl
      exact (add_le_add (scoreBound p) (mul_le_mul' le_rfl (futureBound _))).trans boundStep
    _ ≤ bound := by
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul' (prior.predict_sum_le history action) le_rfl).trans_eq (one_mul bound)

/-- The expected discounted score for the next `n` rounds, with zero terminal value. -/
noncomputable def finiteReturn (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) : ℕ → History Action Observation → ℝ≥0∞
  | 0 => fun _ => 0
  | n + 1 => prior.policyReturn policy discount score (finiteReturn policy discount score n)

theorem finiteReturn_le (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) (bound : ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (boundStep : 1 + discount * bound ≤ bound) (n : ℕ) (h : History Action Observation) :
    prior.finiteReturn policy discount score n h ≤ bound := by
  induction n generalizing h with
  | zero => exact zero_le
  | succ n ih =>
    change prior.policyReturn policy discount score (prior.finiteReturn policy discount score n)
      h ≤ bound
    unfold policyReturn
    calc
      _ ≤ ∑' a : Action, policy h a * bound := by
        exact tsum_le_tsum fun a => mul_le_mul' le_rfl
          (prior.actionReturn_le discount score _ h a bound scoreBound ih boundStep)
      _ = bound := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem policyReturn_mono (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) {v w : History Action Observation → ℝ≥0∞}
    (hv : v ≤ w) : prior.policyReturn policy discount score v ≤
      prior.policyReturn policy discount score w := by
  intro h
  apply tsum_le_tsum
  intro a
  apply mul_le_mul' le_rfl
  apply tsum_le_tsum
  intro p
  exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (hv _)))

private theorem finiteReturn_monotone (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) : Monotone (prior.finiteReturn policy discount score) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ => zero_le
  | succ n ih => exact prior.policyReturn_mono policy discount score ih

/-- The loss of mass ends play, and rewards obtained before termination are retained. -/
noncomputable def discountedReturn (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) (history : History Action Observation) : ℝ≥0∞ :=
  ⨆ n, prior.finiteReturn policy discount score n history

theorem discountedReturn_le (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) (bound : ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (boundStep : 1 + discount * bound ≤ bound) (h : History Action Observation) :
    prior.discountedReturn policy discount score h ≤ bound :=
  iSup_le fun n => prior.finiteReturn_le policy discount score bound scoreBound boundStep n h

/-- Nonnegative sums commute with directed increasing suprema. -/
theorem tsum_iSup_of_monotone {α κ : Type*} [Nonempty κ] [Preorder κ] [IsDirectedOrder κ]
    (f : κ → α → ℝ≥0∞) (monotone : Monotone f) :
    (∑' a, ⨆ n, f n a) = ⨆ n, ∑' a, f n a := by
  classical
  apply le_antisymm
  · rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    have swap : (∑ a ∈ s, ⨆ n, f n a) = ⨆ n, ∑ a ∈ s, f n a := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, ih]
        exact ENNReal.iSup_add_iSup_of_monotone (fun _ _ h => monotone h a)
          (fun _ _ h => Finset.sum_le_sum fun b _ => monotone h b)
    rw [swap]
    exact iSup_le fun n => (by
      calc
        (∑ a ∈ s, f n a) ≤ ∑' a, f n a := by
          rw [tsum_eq_iSup_sum]
          exact le_iSup (fun t : Finset α => ∑ a ∈ t, f n a) s
        _ ≤ ⨆ k, ∑' a, f k a := le_iSup (fun k => ∑' a, f k a) n)
  · exact iSup_le fun n => tsum_le_tsum fun a => le_iSup (fun k => f k a) n

/-- The expected action return is monotone in the continuation values. -/
theorem actionReturn_mono (discount : ℝ≥0∞) (score : Percept Observation → ℝ≥0∞)
    {v w : History Action Observation → ℝ≥0∞} (le : v ≤ w)
    (h : History Action Observation) (a : Action) :
    prior.actionReturn discount score v h a ≤ prior.actionReturn discount score w h a :=
  tsum_le_tsum fun p =>
    mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (le (h ++ [(a, p)]))))

/-- Action values preserve increasing suprema of continuations. -/
theorem actionReturn_iSup_nat (discount : ℝ≥0∞) (score : Percept Observation → ℝ≥0∞)
    (values : ℕ → History Action Observation → ℝ≥0∞) (monotone : Monotone values)
    (h : History Action Observation) (a : Action) :
    prior.actionReturn discount score (fun history => ⨆ n, values n history) h a =
      ⨆ n, prior.actionReturn discount score (values n) h a := by
  simp only [actionReturn]
  simp_rw [ENNReal.mul_iSup, ENNReal.add_iSup, ENNReal.mul_iSup]
  exact tsum_iSup_of_monotone _ fun _ _ hmn _ =>
    mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (monotone hmn _)))

private theorem policyReturn_iSup_nat (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) (values : ℕ → History Action Observation → ℝ≥0∞)
    (monotone : Monotone values) (h : History Action Observation) :
    prior.policyReturn policy discount score (fun history => ⨆ n, values n history) h =
      ⨆ n, prior.policyReturn policy discount score (values n) h := by
  simp only [policyReturn, prior.actionReturn_iSup_nat discount score values monotone,
    ENNReal.mul_iSup]
  exact tsum_iSup_of_monotone _ fun _ _ hmn a => mul_le_mul' le_rfl
    (prior.actionReturn_mono discount score (monotone hmn) h a)

/-- The infinite discounted return satisfies the fixed-policy Bellman equation. -/
theorem discountedReturn_eq (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) (h : History Action Observation) :
    prior.discountedReturn policy discount score h =
      prior.policyReturn policy discount score
        (prior.discountedReturn policy discount score) h := by
  let values := prior.finiteReturn policy discount score
  have monotone := prior.finiteReturn_monotone policy discount score
  change (⨆ n, values n h) = prior.policyReturn policy discount score
    (fun history => ⨆ n, values n history) h
  rw [prior.policyReturn_iSup_nat policy discount score values monotone]
  change (⨆ n, values n h) = ⨆ n, values (n + 1) h
  exact (Monotone.iSup_nat_add (fun _ _ hmn => monotone hmn h) 1).symm

theorem actionReturn_zero_percept_bound (discount bound : ℝ)
    (nonnegative : 0 ≤ discount) (boundNonnegative : 0 ≤ bound)
    (leBound : 1 + ENNReal.ofReal discount * ENNReal.ofReal bound ≤ ENNReal.ofReal bound)
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (future : History Action Observation → ℝ≥0∞)
    (futureBound : ∀ h, future h ≤ ENNReal.ofReal bound)
    (history : History Action Observation) (action : Action) (low : Percept Observation)
    (lowScore : score low = 0) :
    (prior.actionReturn (ENNReal.ofReal discount) score future history action).toReal ≤
      discount * (future (history ++ [(action, low)])).toReal +
        (1 - (prior.predict history action low).toReal) * bound := by
  classical
  let prediction := prior.predict history action
  let miss := ∑' p, if p = low then 0 else prediction p
  have probability : prediction low + miss ≤ 1 := by
    rw [← tsum_eq_add_tsum_ite (f := prediction) low]
    exact prior.predict_sum_le history action
  have predictionFinite : prediction low ≠ ∞ :=
    ((prior.predict_le_one history action low).trans_lt ENNReal.one_lt_top).ne
  have missFinite : miss ≠ ∞ := ((le_add_self.trans probability).trans_lt
    ENNReal.one_lt_top).ne
  have missBound : miss.toReal ≤ 1 - (prediction low).toReal := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top probability
    rw [ENNReal.toReal_add predictionFinite missFinite, ENNReal.toReal_one] at h
    linarith
  let discounted := ENNReal.ofReal discount * future (history ++ [(action, low)])
  have finite : discounted ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (futureBound _))
  have cut : prior.actionReturn (ENNReal.ofReal discount) score future history action ≤
      prediction low * discounted + miss * ENNReal.ofReal bound := by
    unfold actionReturn
    rw [tsum_eq_add_tsum_ite low]
    rw [lowScore, zero_add]
    apply add_le_add le_rfl
    rw [← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro p
    by_cases hp : p = low
    · simp [hp]
    · simp only [ite_eq_right hp]
      apply mul_le_mul' le_rfl
      exact (add_le_add (scoreBound p) (mul_le_mul' le_rfl (futureBound _))).trans leBound
  have cutReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top predictionFinite finite,
      ENNReal.mul_ne_top missFinite ENNReal.ofReal_ne_top⟩) cut
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top predictionFinite finite)
    (ENNReal.mul_ne_top missFinite ENNReal.ofReal_ne_top)] at cutReal
  simp only [discounted, ENNReal.toReal_mul, ENNReal.toReal_ofReal nonnegative,
    ENNReal.toReal_ofReal boundNonnegative] at cutReal
  apply cutReal.trans
  apply add_le_add
  · apply mul_le_of_le_one_left (mul_nonneg nonnegative ENNReal.toReal_nonneg)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      (prior.predict_le_one history action low)).trans_eq ENNReal.toReal_one
  · exact mul_le_mul_of_nonneg_right missBound boundNonnegative

theorem path_policy_positive (policy : Policy Action Observation)
    (choose : History Action Observation → Action) (low : Percept Observation)
    (positive : ∀ h, 0 < (policy h (choose h)).toReal) (n : ℕ) :
    0 < policy.historyMass (counterPath choose low n) := by
  induction n with
  | zero => simp [counterPath, Policy.historyMass]
  | succ n ih =>
    have mass := (ENNReal.toReal_pos_iff.mp (positive (counterPath choose low n))).1
    simpa only [counterPath, Policy.historyMass, List.reverseRecOn_concat] using
      ENNReal.mul_pos ih.ne' mass.ne'

/-- A counter path witnesses a profitable deviation even when other components react
 to the current move or terminate after seeing it. The error bound may depend on the weight
 of the specified counter component. -/
theorem exists_discounted_gain [Finite Action] [Nontrivial Action]
    (policy : Policy Action Observation)
    (choose : History Action Observation → Action) (low high : Percept Observation)
    (index : Index) (covered : prior.env index = counter choose low high)
    (weightPositive : 0 < prior.weight index) (score : Percept Observation → ℝ≥0∞)
    (scoreBound : ∀ p, score p ≤ 1) (lowScore : score low = 0) (highScore : score high = 1)
    (discount c ε : ℝ) (discountNonnegative : 0 ≤ discount) (discountLt : discount < 1)
    (cPositive : 0 < c) (errorNonnegative : 0 ≤ ε)
    (errorSmall : ε + ε / (c * (1 - discount)) < (prior.weight index).toReal)
    (massLower : ∀ h, c ≤ (policy h (choose h)).toReal) :
    let value := prior.discountedReturn policy (ENNReal.ofReal discount) score
    ∃ history action, 0 < policy.historyMass history * prior.evidence history ∧
      (value history).toReal + ε <
        (prior.actionReturn (ENNReal.ofReal discount) score value history action).toReal := by
  let value := prior.discountedReturn policy (ENNReal.ofReal discount) score
  let path := counterPath choose low
  let bound := (1 - discount)⁻¹
  have boundNonnegative : 0 ≤ bound := inv_nonneg.mpr (sub_nonneg.mpr discountLt.le)
  have boundStep := real_discount_bound discount discountNonnegative discountLt
  have valueBound (h : History Action Observation) : value h ≤ ENNReal.ofReal bound :=
    prior.discountedReturn_le policy _ score _ scoreBound boundStep h
  let q := prior.actionReturn (ENNReal.ofReal discount) score value
  have qFinite (history : History Action Observation) (action : Action) : q history action ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (prior.actionReturn_le _ score value history action _ scoreBound valueBound boundStep)
  let forecast := fun n => (prior.predict (path n) (choose (path n)) low).toReal
  have convergence : Tendsto forecast atTop (𝓝 1) := by
    simpa only [forecast, path, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        (prior.tendsto_predict_counterPath choose low high index covered weightPositive)
  classical
  let := Fintype.ofFinite Action
  change ∃ history action, 0 < policy.historyMass history * prior.evidence history ∧
    (value history).toReal + ε < (q history action).toReal
  by_contra! noGain
  have reachable (n : ℕ) : 0 < policy.historyMass (path n) * prior.evidence (path n) := by
    have chosen := path_policy_positive policy choose low (fun h =>
      cPositive.trans_le (massLower h)) n
    have evidence := weightPositive.trans_le
      (prior.counterPath_evidence_ge choose low high index covered n)
    exact ENNReal.mul_pos chosen.ne' evidence.ne'
  have comparison (n : ℕ) (a : Action) : (q (path n) a).toReal ≤ (value (path n)).toReal + ε :=
    noGain (path n) a (reachable n)
  have localBound (n : ℕ) :
      (value (path n)).toReal ≤ (q (path n) (choose (path n))).toReal + ε / c := by
    let history := path n
    let a := choose history
    let mass := fun b => (policy history b).toReal
    let ret := fun b => (q history b).toReal
    let v := (value history).toReal
    have total : ∑ b : Action, mass b = 1 := by
      have sum := (tsum_fintype (f := fun b : Action => policy history b)).symm.trans
        (PMF.tsum_coe (policy history))
      unfold mass
      rw [← ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ _), sum, ENNReal.toReal_one]
    have mix : v = ∑ b : Action, mass b * ret b := by
      have bellman : value history =
          prior.policyReturn policy (ENNReal.ofReal discount) score value history :=
        prior.discountedReturn_eq policy (ENNReal.ofReal discount) score history
      unfold v
      rw [bellman]
      unfold policyReturn
      rw [tsum_fintype]
      change (∑ b : Action, policy history b * q history b).toReal = _
      rw [ENNReal.toReal_sum (fun b _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (qFinite history b))]
      simp only [mass, ret, ENNReal.toReal_mul]
    let others := (Finset.univ : Finset Action).erase a
    have massPart : (∑ b ∈ others, mass b) = 1 - mass a := by
      have added := Finset.sum_erase_add (Finset.univ : Finset Action) mass (Finset.mem_univ a)
      rw [total] at added
      exact eq_sub_of_add_eq added
    have valuePart : (∑ b ∈ others, mass b * ret b) + mass a * ret a = v := by
      exact (Finset.sum_erase_add (Finset.univ : Finset Action) (fun b => mass b * ret b)
        (Finset.mem_univ a)).trans mix.symm
    have rest : (∑ b ∈ others, mass b * ret b) ≤ (1 - mass a) * (v + ε) := by
      rw [← massPart, Finset.sum_mul]
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (comparison n b)
        ENNReal.toReal_nonneg
    have nonnegative : 0 ≤ mass a := ENNReal.toReal_nonneg
    have upper : (1 - mass a) * ε ≤ ε := by
      simpa using mul_le_mul_of_nonneg_right (show 1 - mass a ≤ 1 by linarith)
        errorNonnegative
    have scaled : mass a * (v - ret a) ≤ ε := by nlinarith only [valuePart, rest, upper]
    change v ≤ ret a + ε / c
    by_contra! larger
    have gap : ε / c < v - ret a := by linarith
    have gapNonnegative : 0 ≤ v - ret a := (div_nonneg errorNonnegative cPositive.le).trans gap.le
    have first : ε < c * (v - ret a) := by
      simpa [mul_comm] using (div_lt_iff₀ cPositive).mp gap
    exact (first.trans_le (mul_le_mul_of_nonneg_right (massLower history) gapNonnegative)).not_ge
      scaled
  let alternative := fun n => Classical.choose (exists_ne (choose (path n)))
  have different (n : ℕ) : alternative n ≠ choose (path n) := Classical.choose_spec (exists_ne _)
  have win (n : ℕ) : (prior.weight index).toReal ≤ (q (path n) (alternative n)).toReal := by
    have prediction := prior.counterPath_other_predict_ge choose low high index covered n
      (alternative n) (different n)
    have lower : prior.weight index ≤ q (path n) (alternative n) := by
      apply prediction.trans
      unfold q actionReturn
      apply le_trans _ (le_tsum _ high)
      rw [highScore]
      exact le_mul_of_one_le_right' (le_self_add : (1 : ℝ≥0∞) ≤ 1 + _)
    exact ENNReal.toReal_mono (qFinite (path n) (alternative n)) lower
  obtain ⟨n, gain⟩ := discounted_counter_path_gain
    (fun n => (value (path n)).toReal)
    (fun n => (q (path n) (choose (path n))).toReal)
    (fun n => (q (path n) (alternative n)).toReal)
    forecast (fun _ => (prior.weight index).toReal)
    discount bound ε (ε / c) (prior.weight index).toReal discountNonnegative discountLt
    (by simpa only [div_div] using errorSmall)
    (fun n => (ENNReal.toReal_mono ENNReal.ofReal_ne_top (valueBound (path n))).trans_eq
      (ENNReal.toReal_ofReal boundNonnegative))
    localBound convergence tendsto_const_nhds win
    (fun n => prior.actionReturn_zero_percept_bound discount bound discountNonnegative
      boundNonnegative boundStep score scoreBound value valueBound (path n) (choose (path n))
        low lowScore)
  exact gain.not_ge (comparison n (alternative n))

/-- The policy obeys the prescribed move at precisely one history. -/
noncomputable def forceAction (policy : Policy Action Observation)
    (history : History Action Observation) (action : Action) : Policy Action Observation := by
  classical
  exact fun h => if h = history then PMF.pure action else policy h

private theorem finiteReturn_congr (policy other : Policy Action Observation)
    (discount : ℝ≥0∞) (score : Percept Observation → ℝ≥0∞)
    (region : History Action Observation → Prop)
    (closed : ∀ h a p, region h → region (h ++ [(a, p)]))
    (agree : ∀ h, region h → policy h = other h)
    (n : ℕ) (h : History Action Observation) (within : region h) :
    prior.finiteReturn policy discount score n h = prior.finiteReturn other discount score n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [finiteReturn, policyReturn, agree h within, actionReturn]
    congr 1
    funext a
    congr 1
    congr 1
    funext p
    rw [ih _ (closed h a p within)]

/-- Policies that agree on a region closed under history extension have equal returns there. -/
theorem discountedReturn_congr (policy other : Policy Action Observation)
    (discount : ℝ≥0∞) (score : Percept Observation → ℝ≥0∞)
    (region : History Action Observation → Prop)
    (closed : ∀ h a p, region h → region (h ++ [(a, p)]))
    (agree : ∀ h, region h → policy h = other h)
    (h : History Action Observation) (within : region h) :
    prior.discountedReturn policy discount score h =
      prior.discountedReturn other discount score h := by
  unfold discountedReturn
  congr 1
  funext n
  exact prior.finiteReturn_congr policy other discount score region closed agree n h within

/-- The action return is the value of an actual policy that deviates at one history. -/
theorem discountedReturn_forceAction (policy : Policy Action Observation) (discount : ℝ≥0∞)
    (score : Percept Observation → ℝ≥0∞) (history : History Action Observation) (action : Action) :
    prior.discountedReturn (forceAction policy history action) discount score history =
      prior.actionReturn discount score (prior.discountedReturn policy discount score) history
        action := by
  classical
  let forced := forceAction policy history action
  have agree : ∀ h : History Action Observation, history.length + 1 ≤ h.length →
      forced h = policy h := by
    intro h longer
    have different : h ≠ history := by
      intro equal
      rw [equal] at longer
      omega
    simp [forced, forceAction, different]
  have after (h : History Action Observation) (longer : history.length + 1 ≤ h.length) :
      prior.discountedReturn forced discount score h =
        prior.discountedReturn policy discount score h :=
    prior.discountedReturn_congr forced policy discount score (history.length + 1 ≤ ·.length)
      (fun past _ _ long => by simpa using Nat.le_succ_of_le long) agree h longer
  change prior.discountedReturn forced discount score history = _
  rw [prior.discountedReturn_eq forced discount score history]
  unfold policyReturn
  have atHistory : forced history = PMF.pure action := by simp [forced, forceAction]
  rw [atHistory, tsum_eq_single action]
  · simp only [PMF.pure_apply_self, one_mul, actionReturn]
    congr 1
    funext p
    rw [after _ (by simp)]
  · intro other different
    rw [PMF.pure_apply_of_ne _ _ different, zero_mul]

end ChronologicalPrior

namespace ChronologicalSemimeasure

variable {Action Observation : Type*} [Primcodable Action] [Primcodable Observation]

/-- A deterministic environment realized by a total recursive percept program. -/
def HasComputableResponse (environment : ChronologicalSemimeasure Action Observation) : Prop :=
  ∃ response : History Action Observation → Action → Percept Observation,
    environment = deterministic response ∧
      ∃ output : EncodedHistory Action Observation × Action → Observation × RationalCode,
        _root_.Computable output ∧ ∀ history action,
          output (history.encode, action) = ((response history action).observation,
            RationalCode.encode (response history action).reward)

/-- The counter is realized by a fixed comparison followed by one of two constant outputs. -/
theorem counter_hasComputableResponse (select : EncodedHistory Action Observation → Action)
    (computable : _root_.Computable select) (low high : Percept Observation) :
    (counter (fun history => select history.encode) low high).HasComputableResponse := by
  classical
  let encode := fun p : Percept Observation => (p.observation, RationalCode.encode p.reward)
  let respond := fun h a => if a = select (History.encode h) then low else high
  let code := fun input : EncodedHistory Action Observation × Action =>
    if input.2 = select input.1 then encode low else encode high
  have test : _root_.Computable (fun input : EncodedHistory Action Observation × Action =>
      decide (input.2 = select input.1)) :=
    (Primrec₂.to_comp Primrec.eq.decide).comp Computable.snd (computable.comp Computable.fst)
  refine ⟨respond, rfl, code, ?_, ?_⟩
  · exact (Primrec.cond Primrec.id (Primrec.const (encode low))
      (Primrec.const (encode high))).to_comp.comp test |>.of_eq (fun input => by simp [code])
  · intro h a
    by_cases equal : a = select h.encode <;> simp [code, respond, equal, encode]

end ChronologicalSemimeasure

namespace ChronologicalPrior

variable {Index Action Observation : Type*} [Primcodable Action] [Primcodable Observation]

open ChronologicalSemimeasure

/-- Positive coverage of every computable deterministic environment precludes a computable
policy from maximizing discounted value at all reachable histories. The prior can include
arbitrary chronological semimeasures. -/
theorem no_computable_bayes_optimal [Finite Action] [Nontrivial Action]
    (prior : ChronologicalPrior Index Action Observation)
    (policy : Policy Action Observation) (computable : policy.Computable)
    (covers : ∀ env : ChronologicalSemimeasure Action Observation, env.HasComputableResponse →
      ∃ i, prior.env i = env ∧ 0 < prior.weight i)
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (low high : Percept Observation) (lowScore : score low = 0) (highScore : score high = 1)
    (discount : ℝ) (nonnegative : 0 ≤ discount) (ltOne : discount < 1) :
    ∃ history action, 0 < policy.historyMass history * prior.evidence history ∧
      (prior.discountedReturn policy (ENNReal.ofReal discount) score history).toReal <
      (prior.discountedReturn (forceAction policy history action) (ENNReal.ofReal discount) score
        history).toReal := by
  let := Fintype.ofFinite Action
  obtain ⟨select, selectComputable, bound⟩ := computable.exists_pure_selector
  let choose : History Action Observation → Action := fun history => select history.encode
  let mass : ℝ := 1 / (2 * Fintype.card Action)
  have massPositive : 0 < mass := by
    have cardinal := Fintype.card_pos (α := Action)
    positivity
  obtain ⟨index, hcounter, positive⟩ := covers _
    (counter_hasComputableResponse select selectComputable low high)
  have massLower (h : History Action Observation) : mass ≤ (policy h (choose h)).toReal :=
    bound h
  have finite : prior.weight index ≠ ∞ :=
    (((le_tsum prior.weight index).trans prior.total_le_one).trans_lt ENNReal.one_lt_top).ne
  have small : (0 : ℝ) + 0 / (mass * (1 - discount)) < (prior.weight index).toReal := by
    simpa only [zero_div, zero_add] using ENNReal.toReal_pos positive.ne' finite
  obtain ⟨history, action, reachable, gain⟩ := prior.exists_discounted_gain policy choose low high
    index hcounter positive score scoreBound lowScore highScore discount mass 0 nonnegative ltOne
      massPositive le_rfl small massLower
  rw [← prior.discountedReturn_forceAction policy (ENNReal.ofReal discount) score history action]
    at gain
  exact ⟨history, action, reachable, by simpa only [add_zero] using gain⟩

/-- Uniform Bayes optimality over histories reachable under the policy and the mixture. -/
def UniformlyBayesOptimal (prior : ChronologicalPrior Index Action Observation)
    (policy : Policy Action Observation) (discount : ℝ)
    (score : Percept Observation → ℝ≥0∞) : Prop :=
  ∀ (history : History Action Observation),
    0 < policy.historyMass history * prior.evidence history →
    ∀ alternative : Policy Action Observation,
      (prior.discountedReturn alternative (ENNReal.ofReal discount) score history).toReal ≤
        (prior.discountedReturn policy (ENNReal.ofReal discount) score history).toReal

end ChronologicalPrior

/-- Even positive coverage of all computable deterministic environments rules out a
computable uniformly Bayes-optimal policy for a chronological semimeasure prior. -/
theorem generalized_grain_of_truth_impossibility {Action Observation : Type*}
    [Finite Action] [Nontrivial Action] [Primcodable Action] [Primcodable Observation]
    (modelClass : Set (ChronologicalSemimeasure Action Observation)) (weight : modelClass → ℝ≥0∞)
    (total : ∑' env, weight env ≤ 1) (positive : ∀ env, 0 < weight env)
    (expressive : ∀ env : ChronologicalSemimeasure Action Observation, env.HasComputableResponse →
      env ∈ modelClass)
    (score : Percept Observation → ℝ≥0∞) (scoreBound : ∀ p, score p ≤ 1)
    (low high : Percept Observation) (lowScore : score low = 0) (highScore : score high = 1)
    (discount : ℝ) (nonnegative : 0 ≤ discount) (ltOne : discount < 1) :
    let prior : ChronologicalPrior modelClass Action Observation := ⟨Subtype.val, weight, total⟩
    ¬ ∃ policy : Policy Action Observation,
      policy.Computable ∧ prior.UniformlyBayesOptimal policy discount score := by
  let prior : ChronologicalPrior modelClass Action Observation := ⟨Subtype.val, weight, total⟩
  change ¬ ∃ policy : Policy Action Observation,
    policy.Computable ∧ prior.UniformlyBayesOptimal policy discount score
  rintro ⟨policy, computable, optimal⟩
  have covers (env : ChronologicalSemimeasure Action Observation) (computableEnv :
      env.HasComputableResponse) : ∃ i, prior.env i = env ∧ 0 < prior.weight i := by
    let i : modelClass := ⟨env, expressive env computableEnv⟩
    exact ⟨i, rfl, positive i⟩
  obtain ⟨history, action, reachable, gain⟩ := prior.no_computable_bayes_optimal policy computable
    covers score scoreBound low high lowScore highScore discount nonnegative ltOne
  exact gain.not_ge (optimal history reachable
    (ChronologicalPrior.forceAction policy history action))

end GrainOfTruth
