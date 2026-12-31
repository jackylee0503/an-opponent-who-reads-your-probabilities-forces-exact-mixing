/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.MatchingPennies
public import Library.GrainOfTruth.Paper1.Semimeasure.DiscountedDeviation
import Mathlib.Tactic.Linarith

/-! # Countable mixtures with action-independent termination in matching pennies

We use the unnormalized discounted sum of matching rewards. Starting from a positive-evidence
history, absent mass for a next move ends the play and contributes zero to all future rewards.
-/

@[expose] public section

namespace GrainOfTruth.MatchingPennies

open Filter
open scoped ENNReal Topology

/-- The probability missing from the two opponent moves is termination with zero reward.
The opponent's move and termination probabilities depend only on the completed history. -/
structure OpponentSemimeasure where
  moveMass : PlayerHistory → Bool → ℝ≥0∞
  mass_le_one : ∀ history, moveMass history false + moveMass history true ≤ 1

namespace OpponentSemimeasure

theorem moveMass_le_one (kernel : OpponentSemimeasure) (history : PlayerHistory) (move : Bool) :
    kernel.moveMass history move ≤ 1 := by
  cases move
  · exact le_self_add.trans (kernel.mass_le_one history)
  · exact le_add_self.trans (kernel.mass_le_one history)

/-- An inconsistent reward has likelihood zero. Otherwise the likelihood uses the
opponent's recorded move, with the first player's recorded actions treated as inputs. -/
noncomputable def historyMass (kernel : OpponentSemimeasure) (history : PlayerHistory) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1 fun past round mass =>
    mass * if round.2.reward = (firstPercept round.1 round.2.observation).reward then
      kernel.moveMass past round.2.observation else 0

@[simp]
theorem historyMass_nil (kernel : OpponentSemimeasure) : kernel.historyMass [] = 1 := by
  simp [historyMass]

@[simp]
theorem historyMass_append (kernel : OpponentSemimeasure) (history : PlayerHistory)
    (first second : Bool) :
    kernel.historyMass (history ++ [(first, firstPercept first second)]) =
      kernel.historyMass history * kernel.moveMass history second := by
  simp [historyMass, firstPercept]

theorem historyMass_le_one (kernel : OpponentSemimeasure) (history : PlayerHistory) :
    kernel.historyMass history ≤ 1 := by
  induction history using List.reverseRecOn with
  | nil => simp
  | append_singleton past round ih =>
    rw [historyMass, List.reverseRecOn_concat]
    change kernel.historyMass past * _ ≤ 1
    split
    · simpa only [mul_one] using mul_le_mul' ih (kernel.moveMass_le_one past round.2.observation)
    · simp

/-- The opponent plays the complement of the selected first-player action. -/
noncomputable def counterKernel (choose : PlayerHistory → Bool) : OpponentSemimeasure where
  moveMass history move := if move = !(choose history) then 1 else 0
  mass_le_one history := by cases choose history <;> simp

theorem counterKernel_historyMass (choose : PlayerHistory → Bool) (n : ℕ) :
    (counterKernel choose).historyMass (counterHistory choose n) = 1 := by
  induction n with
  | zero => simp [counterHistory]
  | succ n ih => rw [counterHistory, historyMass_append, ih]; simp [counterKernel]

end OpponentSemimeasure

/-- A discrete mixture with total initial mass at most one. -/
structure SemimeasurePrior (Index : Type*) where
  kernel : Index → OpponentSemimeasure
  weight : Index → ℝ≥0∞
  total_le_one : ∑' i, weight i ≤ 1

namespace SemimeasurePrior

variable {Index : Type*} (prior : SemimeasurePrior Index)

noncomputable def evidence (history : PlayerHistory) : ℝ≥0∞ :=
  ∑' i, prior.weight i * (prior.kernel i).historyMass history

/-- Mixture likelihood of the prefix followed by the specified opponent move. -/
noncomputable def nextMass (history : PlayerHistory) (move : Bool) : ℝ≥0∞ :=
  ∑' i, prior.weight i * (prior.kernel i).historyMass history *
    (prior.kernel i).moveMass history move

noncomputable def predict (history : PlayerHistory) (move : Bool) : ℝ≥0∞ :=
  prior.nextMass history move / prior.evidence history

theorem evidence_le_one (history : PlayerHistory) : prior.evidence history ≤ 1 :=
  (tsum_le_tsum fun i =>
    mul_le_of_le_one_right' ((prior.kernel i).historyMass_le_one history)).trans prior.total_le_one

@[simp]
theorem evidence_append (history : PlayerHistory) (first second : Bool) :
    prior.evidence (history ++ [(first, firstPercept first second)]) =
      prior.nextMass history second := by
  simp only [evidence, nextMass, OpponentSemimeasure.historyMass_append, mul_assoc]

theorem nextMass_sum_le (history : PlayerHistory) :
    prior.nextMass history false + prior.nextMass history true ≤ prior.evidence history := by
  unfold nextMass evidence
  rw [← tsum_add]
  exact tsum_le_tsum fun i => by
    rw [← mul_add]
    exact mul_le_of_le_one_right' ((prior.kernel i).mass_le_one history)

theorem predict_sum_le (history : PlayerHistory) :
    prior.predict history false + prior.predict history true ≤ 1 := by
  have bound := prior.nextMass_sum_le history
  by_cases positive : prior.evidence history = 0
  · rw [positive, le_zero_iff, add_eq_zero] at bound
    simp [predict, bound.1, bound.2]
  · rw [predict, predict, ← ENNReal.add_div]
    exact (ENNReal.div_le_iff positive
      ((prior.evidence_le_one history).trans_lt ENNReal.one_lt_top).ne).2 (by simpa using bound)

theorem counter_weight_le (choose : PlayerHistory → Bool) (index : Index)
    (counter : prior.kernel index = OpponentSemimeasure.counterKernel choose) (n : ℕ) :
    prior.weight index ≤ prior.evidence (counterHistory choose n) := by
  simpa only [evidence, counter, OpponentSemimeasure.counterKernel_historyMass, mul_one] using
    (le_tsum (fun i => prior.weight i *
      (prior.kernel i).historyMass (counterHistory choose n)) index)

/-- The conditioned prediction of the selected counter move tends to one, even when
other hypotheses lose probability mass or share the same realized opponent moves. -/
theorem tendsto_predict_counter (choose : PlayerHistory → Bool) (index : Index)
    (counter : prior.kernel index = OpponentSemimeasure.counterKernel choose)
    (positive : 0 < prior.weight index) :
    Tendsto (fun n => prior.predict (counterHistory choose n) (!(choose (counterHistory choose n))))
      atTop (𝓝 1) := by
  let pathEvidence := fun n => prior.evidence (counterHistory choose n)
  have monotone : Antitone pathEvidence := by
    apply antitone_nat_of_succ_le
    intro n
    change prior.evidence (counterHistory choose (n + 1)) ≤ prior.evidence (counterHistory choose n)
    rw [counterHistory, evidence_append]
    have leSum := prior.nextMass_sum_le (counterHistory choose n)
    cases choose (counterHistory choose n)
    · exact le_add_self.trans leSum
    · exact le_self_add.trans leSum
  have limitPositive := positive.trans_le (le_iInf (prior.counter_weight_le choose index counter))
  have limitFinite : (⨅ n, pathEvidence n) ≠ ∞ :=
    ((iInf_le pathEvidence 0).trans_lt ((prior.evidence_le_one _).trans_lt ENNReal.one_lt_top)).ne
  have convergence := tendsto_atTop_iInf monotone
  have shifted := convergence.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_apply, pathEvidence, counterHistory, evidence_append, predict,
    ENNReal.div_self limitPositive.ne' limitFinite] using
    (ENNReal.Tendsto.div shifted (Or.inl limitPositive.ne') convergence (Or.inl limitFinite))

/-- The probability of a live opponent move, interpreted as a real number. -/
noncomputable def predictReal (history : PlayerHistory) (move : Bool) : ℝ :=
  (prior.predict history move).toReal

theorem predict_le_one (history : PlayerHistory) (move : Bool) :
    prior.predict history move ≤ 1 := by
  cases move
  · exact le_self_add.trans (prior.predict_sum_le history)
  · exact le_add_self.trans (prior.predict_sum_le history)

theorem predictReal_sum_le (history : PlayerHistory) :
    prior.predictReal history false + prior.predictReal history true ≤ 1 := by
  have finite (move : Bool) := ((prior.predict_le_one history move).trans_lt
    ENNReal.one_lt_top).ne
  rw [predictReal, predictReal, ← ENNReal.toReal_add (finite false) (finite true)]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (prior.predict_sum_le history)).trans_eq
    ENNReal.toReal_one

/-- The value of one forced action followed by a continuation. A terminated round
has reward zero and supplies no continuation. -/
noncomputable def actionValue (discount : ℝ) (value : PlayerHistory → ℝ)
    (history : PlayerHistory) (action : Bool) : ℝ :=
  ∑ move : Bool, prior.predictReal history move *
    ((if action = move then 1 else 0) +
      discount * value (history ++ [(action, firstPercept action move)]))

/-- A bounded evaluation of a fixed policy satisfying the discounted Bellman equation. -/
structure DiscountedEvaluation (policy : Policy Bool Bool) (discount : ℝ) where
  value : PlayerHistory → ℝ
  nonnegative : ∀ history, 0 ≤ value history
  bounded : ∀ history, value history ≤ (1 - discount)⁻¹
  bellman : ∀ history, value history = ∑ action : Bool,
    (policy history action).toReal * prior.actionValue discount value history action

private theorem policy_mass_sum (policy : Policy Bool Bool) (history : PlayerHistory) :
    (policy history false).toReal + (policy history true).toReal = 1 := by
  have total : (∑ b : Bool, policy history b) = 1 :=
    (tsum_fintype (f := fun b : Bool => policy history b)).symm.trans (PMF.tsum_coe _)
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    add_comm, ← Fintype.sum_bool (f := policy history), total, ENNReal.toReal_one]

private theorem sum_bool_at (f : Bool → ℝ) (move : Bool) :
    ∑ b : Bool, f b = f move + f (!move) := by
  cases move <;> simp [add_comm]

private theorem chosen_path_positive (policy : Policy Bool Bool) (choose : PlayerHistory → Bool)
    (positive : ∀ h, 0 < (policy h (choose h)).toReal) (n : ℕ) :
    0 < policy.historyMass (counterHistory choose n) := by
  induction n with
  | zero => simp [counterHistory, Policy.historyMass]
  | succ n ih =>
    have mass : 0 < policy (counterHistory choose n) (choose (counterHistory choose n)) :=
      pos_iff_ne_zero.mpr fun h => by simpa [h] using positive (counterHistory choose n)
    simpa only [counterHistory, Policy.historyMass, List.reverseRecOn_concat] using
      ENNReal.mul_pos ih.ne' mass.ne'

/-- In a simultaneous mixture covering the selected pure counter, every sufficiently
small uniform error admits a profitable one-step deviation on a positive-evidence history. -/
theorem exists_discounted_deviation (policy : Policy Bool Bool) (choose : PlayerHistory → Bool)
    (index : Index) (counter : prior.kernel index = OpponentSemimeasure.counterKernel choose)
    (positive : 0 < prior.weight index) (discount c ε : ℝ)
    (discountNonnegative : 0 ≤ discount) (discountLt : discount < 1)
    (cPositive : 0 < c) (errorNonnegative : 0 ≤ ε)
    (errorSmall : ε + ε / (c * (1 - discount)) < 1)
    (massLower : ∀ history, c ≤ (policy history (choose history)).toReal)
    (evaluation : prior.DiscountedEvaluation policy discount) :
    ∃ history, 0 < policy.historyMass history * prior.evidence history ∧
      evaluation.value history + ε <
        prior.actionValue discount evaluation.value history (!(choose history)) := by
  let path := counterHistory choose
  let forecast := fun n => prior.predictReal (path n) (!(choose (path n)))
  have forecastLimit : Tendsto forecast atTop (𝓝 1) := by
    simpa only [forecast, path, predictReal, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (prior.tendsto_predict_counter choose index
        counter positive)
  have complement (h : PlayerHistory) :
      (policy h (!(choose h))).toReal = 1 - (policy h (choose h)).toReal := by
    have sum := policy_mass_sum policy h
    cases choose h <;> simp_all <;> linarith
  have predictionNonnegative (h : PlayerHistory) (move : Bool) :
      0 ≤ prior.predictReal h move := ENNReal.toReal_nonneg
  have predictionTotal (h : PlayerHistory) :
      prior.predictReal h (choose h) + prior.predictReal h (!(choose h)) ≤ 1 := by
    have sum := prior.predictReal_sum_le h
    cases choose h <;> simp_all [add_comm]
  let bound := (1 - discount)⁻¹
  have boundPositive : 0 < bound := inv_pos.mpr (sub_pos.mpr discountLt)
  have boundEq : 1 + discount * bound = bound := by
    have h := mul_inv_cancel₀ (sub_pos.mpr discountLt).ne'
    change (1 - discount) * bound = 1 at h
    linarith
  have gain := not_uniformly_optimal_on_counter_path
    (fun n => evaluation.value (path n))
    (fun n => prior.actionValue discount evaluation.value (path n) (choose (path n)))
    (fun n => prior.actionValue discount evaluation.value (path n) (!(choose (path n))))
    forecast forecast (fun n => (policy (path n) (choose (path n))).toReal) discount bound c ε 1
    discountNonnegative discountLt cPositive errorNonnegative errorSmall
    (fun n => evaluation.bounded (path n)) (fun n => massLower (path n))
    (fun n => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
    ?_ forecastLimit forecastLimit ?_ ?_
  · obtain ⟨n, gain⟩ := gain
    have reachable := chosen_path_positive policy choose (fun h =>
      cPositive.trans_le (massLower h)) n
    have evidence := positive.trans_le (prior.counter_weight_le choose index counter n)
    exact ⟨path n, ENNReal.mul_pos reachable.ne' evidence.ne', gain⟩
  · intro n
    rw [evaluation.bellman (path n), sum_bool_at _ (choose (path n)), complement]
  · intro n
    let history := path n
    let good := !(choose history)
    change prior.predictReal history good ≤ prior.actionValue discount evaluation.value history good
    unfold actionValue
    rw [sum_bool_at _ good, ite_eq_left rfl]
    have main : prior.predictReal history good ≤ prior.predictReal history good *
        (1 + discount * evaluation.value (history ++ [(good, firstPercept good good)])) := by
      exact le_mul_of_one_le_right (predictionNonnegative history good)
        (le_add_of_nonneg_right (mul_nonneg discountNonnegative (evaluation.nonnegative _)))
    have reward : 0 ≤ (if good = !good then (1 : ℝ) else 0) := by split <;> norm_num
    exact main.trans (le_add_of_nonneg_right (mul_nonneg (predictionNonnegative history (!good))
      (add_nonneg reward (mul_nonneg discountNonnegative (evaluation.nonnegative _)))))
  · intro n
    let history := path n
    let bad := choose history
    change prior.actionValue discount evaluation.value history bad ≤
      discount * evaluation.value (path (n + 1)) + (1 - prior.predictReal history (!bad)) * bound
    unfold actionValue
    rw [sum_bool_at _ (!bad)]
    have different : bad ≠ !bad := by cases bad <;> decide
    simp only [ite_eq_right different, Bool.not_not, zero_add]
    change prior.predictReal history (!bad) * (discount * evaluation.value (path (n + 1))) +
      prior.predictReal history bad *
        (1 + discount * evaluation.value (history ++ [(bad, firstPercept bad bad)])) ≤ _
    have main : prior.predictReal history (!bad) * (discount * evaluation.value (path (n + 1))) ≤
        discount * evaluation.value (path (n + 1)) := by
      apply mul_le_of_le_one_left (mul_nonneg discountNonnegative (evaluation.nonnegative _))
      linarith only [predictionTotal history, predictionNonnegative history bad]
    have other : prior.predictReal history bad *
        (1 + discount * evaluation.value (history ++ [(bad, firstPercept bad bad)])) ≤
        (1 - prior.predictReal history (!bad)) * bound := by
      calc
        _ ≤ prior.predictReal history bad * (1 + discount * bound) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (evaluation.bounded _)
              discountNonnegative)) (predictionNonnegative history bad)
        _ = prior.predictReal history bad * bound := by rw [boundEq]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ boundPositive.le
          linarith only [predictionTotal history]
    exact add_le_add main other

/-- The expected discounted score for the next `horizon` rounds, with zero terminal value. -/
noncomputable def finiteDiscountedValue (policy : Policy Bool Bool) (discount : ℝ) :
    ℕ → PlayerHistory → ℝ
  | 0 => fun _ => 0
  | horizon + 1 => fun history => ∑ action : Bool, (policy history action).toReal *
      prior.actionValue discount (finiteDiscountedValue policy discount horizon) history action

/-- Infinite discounted values exist as bounded monotone limits of finite-horizon expectations. -/
noncomputable def discountedEvaluation (policy : Policy Bool Bool) (discount : ℝ)
    (discountNonnegative : 0 ≤ discount) (discountLt : discount < 1) :
    prior.DiscountedEvaluation policy discount := by
  let finite := prior.finiteDiscountedValue policy discount
  let bound := (1 - discount)⁻¹
  have boundNonnegative : 0 ≤ bound := inv_nonneg.mpr (sub_nonneg.mpr discountLt.le)
  have boundEq : 1 + discount * bound = bound := by
    have h := mul_inv_cancel₀ (sub_pos.mpr discountLt).ne'
    change (1 - discount) * bound = 1 at h
    linarith
  have rewardNonnegative (action move : Bool) : 0 ≤ (if action = move then (1 : ℝ) else 0) := by
    split <;> norm_num
  have rewardBound (action move : Bool) : (if action = move then (1 : ℝ) else 0) ≤ 1 := by
    split <;> norm_num
  have bounds (n : ℕ) (h : PlayerHistory) : 0 ≤ finite n h ∧ finite n h ≤ bound := by
    induction n generalizing h with
    | zero => exact ⟨le_rfl, boundNonnegative⟩
    | succ n ih =>
      change 0 ≤ (∑ a : Bool, (policy h a).toReal * prior.actionValue discount (finite n) h a) ∧
        (∑ a : Bool, (policy h a).toReal * prior.actionValue discount (finite n) h a) ≤ bound
      constructor
      · apply Finset.sum_nonneg
        intro a _
        apply mul_nonneg ENNReal.toReal_nonneg
        unfold actionValue
        exact Finset.sum_nonneg fun move _ => mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg (rewardNonnegative a move) (mul_nonneg discountNonnegative (ih _).1))
      · have actionBound (a : Bool) : prior.actionValue discount (finite n) h a ≤ bound := by
          calc
            _ ≤ ∑ move : Bool, prior.predictReal h move * bound := by
              apply Finset.sum_le_sum
              intro move _
              apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
              exact (add_le_add (rewardBound a move)
                (mul_le_mul_of_nonneg_left (ih _).2 discountNonnegative)).trans_eq boundEq
            _ ≤ bound := by
              rw [← Finset.sum_mul, Fintype.sum_bool]
              apply mul_le_of_le_one_left boundNonnegative
              simpa [add_comm] using prior.predictReal_sum_le h
        calc
          _ ≤ ∑ a : Bool, (policy h a).toReal * bound := by
            exact Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (actionBound a) ENNReal.toReal_nonneg
          _ = bound := by
            rw [← Finset.sum_mul, Fintype.sum_bool, add_comm, policy_mass_sum, one_mul]
  have increasing (n : ℕ) (h : PlayerHistory) : finite n h ≤ finite (n + 1) h := by
    induction n generalizing h with
    | zero => exact (bounds 1 h).1
    | succ n ih =>
      dsimp only [finite, finiteDiscountedValue]
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      unfold actionValue
      apply Finset.sum_le_sum
      intro move _
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) discountNonnegative))
        ENNReal.toReal_nonneg
  let limit := fun h => ⨆ n, finite n h
  have converges (h : PlayerHistory) : Tendsto (fun n => finite n h) atTop (𝓝 (limit h)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => increasing n h))
      ⟨bound, fun _ ⟨n, hn⟩ => hn ▸ (bounds n h).2⟩
  refine ⟨limit,
    fun h => le_of_tendsto_of_tendsto tendsto_const_nhds (converges h)
      (Eventually.of_forall fun n => (bounds n h).1),
    fun h => le_of_tendsto (converges h) (Eventually.of_forall fun n => (bounds n h).2), ?_⟩
  intro h
  have actionLimit (action : Bool) :
      Tendsto (fun n => prior.actionValue discount (finite n) h action) atTop
        (𝓝 (prior.actionValue discount limit h action)) := by
    simp only [actionValue, Fintype.sum_bool]
    exact (by
      apply Tendsto.add <;>
        exact tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_const_nhds.mul (converges _))))
  have stepLimit : Tendsto (fun n => finite (n + 1) h) atTop
      (𝓝 (∑ a : Bool, (policy h a).toReal * prior.actionValue discount limit h a)) := by
    simp only [finite, finiteDiscountedValue, Fintype.sum_bool]
    exact (tendsto_const_nhds.mul (actionLimit true)).add
      (tendsto_const_nhds.mul (actionLimit false))
  exact tendsto_nhds_unique ((converges h).comp (tendsto_add_atTop_nat 1)) stepLimit

/-- Coverage of computable pure counterstrategies rules out small-uniform-error
computable Bayes responses in the simultaneous, zero-on-termination model. -/
theorem no_computable_uniform_response (policy : Policy Bool Bool) (computable : policy.Computable)
    (covers : ∀ choose : PlayerHistory → Bool,
      Policy.Computable (fun history => PMF.pure (choose history)) →
        ∃ i, prior.kernel i = OpponentSemimeasure.counterKernel choose ∧ 0 < prior.weight i)
    (discount ε : ℝ) (discountNonnegative : 0 ≤ discount) (discountLt : discount < 1)
    (errorNonnegative : 0 ≤ ε) (errorSmall : ε + ε / ((1 / 4) * (1 - discount)) < 1) :
    let evaluation := prior.discountedEvaluation policy discount discountNonnegative discountLt
    ∃ history action, 0 < policy.historyMass history * prior.evidence history ∧
      evaluation.value history + ε <
        prior.actionValue discount evaluation.value history action := by
  obtain ⟨select, selectComputable, bound⟩ := computable.exists_pure_selector
  let choose : PlayerHistory → Bool := fun history => select history.encode
  obtain ⟨i, counter, positive⟩ := covers choose (Policy.computable_pure select selectComputable)
  have massLower (h : PlayerHistory) : (1 / 4 : ℝ) ≤ (policy h (choose h)).toReal := by
    convert bound h using 1
    norm_num
  obtain ⟨history, reachable, gain⟩ := prior.exists_discounted_deviation policy choose i counter
    positive discount (1 / 4) ε discountNonnegative discountLt (by norm_num) errorNonnegative
    errorSmall massLower (prior.discountedEvaluation policy discount discountNonnegative discountLt)
  exact ⟨history, !(choose history), reachable, gain⟩

/-- Change a policy to play a prescribed move at one particular history. -/
noncomputable def forceAt (policy : Policy Bool Bool) (atHistory : PlayerHistory)
    (action : Bool) : Policy Bool Bool := by
  classical
  exact fun history => if history = atHistory then PMF.pure action else policy history

private theorem finiteDiscountedValue_congr_from (policy other : Policy Bool Bool)
    (discount : ℝ) (start : ℕ) (agree : ∀ h : PlayerHistory, start ≤ h.length → policy h = other h)
    (horizon : ℕ) (history : PlayerHistory) (length : start ≤ history.length) :
    prior.finiteDiscountedValue policy discount horizon history =
      prior.finiteDiscountedValue other discount horizon history := by
  induction horizon generalizing history with
  | zero => rfl
  | succ n ih =>
    simp only [finiteDiscountedValue, agree history length]
    apply Finset.sum_congr rfl
    intro move _
    congr 1
    unfold actionValue
    apply Finset.sum_congr rfl
    intro opponent _
    rw [ih _ (by simpa using Nat.le_succ_of_le length)]

/-- Forcing an action at a particular history and otherwise following the original policy
has exactly the action value of that move at that history. -/
theorem discountedEvaluation_forceAt (policy : Policy Bool Bool) (discount : ℝ)
    (nonnegative : 0 ≤ discount) (ltOne : discount < 1)
    (history : PlayerHistory) (action : Bool) :
    (prior.discountedEvaluation (forceAt policy history action) discount nonnegative ltOne).value
      history = prior.actionValue discount
        (prior.discountedEvaluation policy discount nonnegative ltOne).value history action := by
  classical
  let forced := prior.discountedEvaluation (forceAt policy history action)
    discount nonnegative ltOne
  let original := prior.discountedEvaluation policy discount nonnegative ltOne
  have agree : ∀ h : PlayerHistory, history.length + 1 ≤ h.length →
      forceAt policy history action h = policy h := by
    intro h longer
    have different : h ≠ history := by
      intro equal
      rw [equal] at longer
      omega
    simp [forceAt, different]
  have after (h : PlayerHistory) (longer : history.length + 1 ≤ h.length) :
      forced.value h = original.value h := by
    change (⨆ n, prior.finiteDiscountedValue (forceAt policy history action) discount n h) =
      (⨆ n, prior.finiteDiscountedValue policy discount n h)
    congr 1
    funext n
    exact prior.finiteDiscountedValue_congr_from _ _ discount _ agree n h longer
  change forced.value history = prior.actionValue discount original.value history action
  rw [forced.bellman history]
  have atHistory : forceAt policy history action history = PMF.pure action := by simp [forceAt]
  rw [atHistory, Finset.sum_eq_single action]
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, actionValue]
    apply Finset.sum_congr rfl
    intro opponent _
    rw [after _ (by simp)]
  · intro move _ hmove
    rw [PMF.pure_apply_of_ne _ _ hmove, ENNReal.toReal_zero, zero_mul]
  · simp

/-- In a prior covering the computable counters, every computable policy can be improved
by a change at a reachable history, for sufficiently small uniform additive error. -/
theorem no_computable_uniform_bayes_response (policy : Policy Bool Bool)
    (computable : policy.Computable)
    (covers : ∀ choose : PlayerHistory → Bool,
      Policy.Computable (fun history => PMF.pure (choose history)) →
        ∃ i, prior.kernel i = OpponentSemimeasure.counterKernel choose ∧ 0 < prior.weight i)
    (discount ε : ℝ) (nonnegative : 0 ≤ discount) (ltOne : discount < 1)
    (errorNonnegative : 0 ≤ ε) (errorSmall : ε + ε / ((1 / 4) * (1 - discount)) < 1) :
    ∃ history action, 0 < policy.historyMass history * prior.evidence history ∧
      (prior.discountedEvaluation policy discount nonnegative ltOne).value history + ε <
      (prior.discountedEvaluation (forceAt policy history action) discount nonnegative ltOne).value
        history := by
  obtain ⟨history, action, reachable, gain⟩ :=
    prior.no_computable_uniform_response policy computable covers discount ε nonnegative ltOne
      errorNonnegative errorSmall
  rw [← prior.discountedEvaluation_forceAt policy discount nonnegative ltOne history action] at gain
  exact ⟨history, action, reachable, gain⟩

end SemimeasurePrior
end GrainOfTruth.MatchingPennies
