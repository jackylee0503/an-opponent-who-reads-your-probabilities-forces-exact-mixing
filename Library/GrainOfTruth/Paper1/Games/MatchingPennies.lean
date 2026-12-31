/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Core.Computability
public import Library.GrainOfTruth.Paper1.Core.Value

/-! # A computable counterstrategy in deterministic matching pennies -/

@[expose] public section

open scoped ENNReal Topology

namespace GrainOfTruth.MatchingPennies

/-- Each player observes the other player's action. -/
abbrev PlayerHistory := History Bool Bool

/-- Player one's percept, reconstructed from the two actions. -/
def firstPercept (first second : Bool) : Percept Bool :=
  ⟨second, if first = second then 1 else 0⟩

/-- Recover player one's history from player two's actions and observations. -/
def firstHistory (history : PlayerHistory) : PlayerHistory :=
  history.map fun (second, percept) =>
    (percept.observation, firstPercept percept.observation second)

private def translateRound (round : Bool × Bool × RationalCode) : Bool × Bool × RationalCode :=
  (round.2.1, round.1,
    if round.2.1 = round.1 then RationalCode.encode 1 else RationalCode.encode 0)

private theorem primrec_translateRound : Primrec translateRound := by
  have first := Primrec.fst.comp (Primrec.snd :
    Primrec (Prod.snd : Bool × Bool × RationalCode → Bool × RationalCode))
  have second : Primrec (Prod.fst : Bool × Bool × RationalCode → Bool) := Primrec.fst
  exact first.pair (second.pair (Primrec.ite (Primrec.eq.comp first second)
    (Primrec.const _) (Primrec.const _)))

/-- The translation has a computable realization on encoded histories. -/
theorem exists_computable_firstHistory :
    ∃ translate : EncodedHistory Bool Bool → EncodedHistory Bool Bool,
      _root_.Computable translate ∧
        ∀ history : PlayerHistory, translate history.encode = (firstHistory history).encode := by
  refine ⟨List.map translateRound,
    (Primrec.list_map Primrec.id (primrec_translateRound.comp Primrec.snd).to₂).to_comp, ?_⟩
  intro history
  simp only [History.encode, firstHistory, List.map_map]
  apply List.map_congr_left
  intro round _
  rcases round with ⟨second, first, reward⟩
  by_cases h : first = second <;> simp [firstPercept, translateRound, h]

/-- Player two chooses the opposite of player one's action at the reconstructed history. -/
def counter (choose : PlayerHistory → Bool) (history : PlayerHistory) : Bool :=
  !(choose (firstHistory history))

theorem computable_counter {choose : PlayerHistory → Bool}
    (hchoose : Policy.Computable (fun history => PMF.pure (choose history))) :
    Policy.Computable (fun history => PMF.pure (counter choose history)) := by
  obtain ⟨translate, htranslate, hencode⟩ := exists_computable_firstHistory
  exact Policy.computable_pure_translate hchoose Bool.not firstHistory translate htranslate hencode

/-- The opponent samples from the completed history before seeing the current action. -/
noncomputable def strategyEnvironment (opponent : PlayerHistory → PMF Bool) :
    Environment Bool Bool :=
  fun history first => (opponent history).map (firstPercept first)

/-- Player one's normalized next-round model against the counterstrategy. -/
noncomputable def counterModel (choose : PlayerHistory → Bool) : Model Bool Bool where
  policy history := PMF.pure (choose history)
  environment history first := PMF.pure (firstPercept first (!(choose history)))

theorem strategyEnvironment_pure (choose : PlayerHistory → Bool) :
    strategyEnvironment (fun history => PMF.pure (!(choose history))) =
      (counterModel choose).environment := by
  funext history first
  simp [strategyEnvironment, counterModel, ← PMF.bind_pure_comp, Function.comp_def]

/-- At every first-player history, the original policy receives zero reward. -/
theorem step_counter_zero (choose : PlayerHistory → Bool) (history : PlayerHistory) :
    (counterModel choose).step history =
      PMF.pure (choose history, (⟨!(choose history), 0⟩ : Percept Bool)) := by
  apply Model.step_eq_pure
  · rfl
  · change PMF.pure (firstPercept (choose history) (!(choose history))) = _
    cases choose history <;> rfl

/-- At compatible histories, the counterstrategy forces a point mass at a zero-reward round. -/
theorem step_counter (choose : PlayerHistory → Bool) (history : PlayerHistory) :
    (counterModel choose).step (firstHistory history) =
      PMF.pure (choose (firstHistory history), (⟨counter choose history, 0⟩ : Percept Bool)) :=
  step_counter_zero choose (firstHistory history)

/-- Flip the first player's choice while keeping the opponent's response rule fixed. -/
noncomputable def deviationModel (choose : PlayerHistory → Bool) : Model Bool Bool where
  policy history := PMF.pure (!(choose history))
  environment := (counterModel choose).environment

/-- Against the same response rule, the flipped choice receives reward one everywhere. -/
theorem step_deviation (choose : PlayerHistory → Bool) (history : PlayerHistory) :
    (deviationModel choose).step history =
      PMF.pure (!(choose history), (⟨!(choose history), 1⟩ : Percept Bool)) := by
  apply Model.step_eq_pure
  · rfl
  · change PMF.pure (firstPercept (!(choose history)) (!(choose history))) = _
    simp [firstPercept]

private theorem finiteValue_succ_of_step_pure (model : Model Bool Bool) (score : ℚ → ℝ≥0∞)
    (horizon : ℕ) (history : PlayerHistory) (round : Bool × Percept Bool)
    (step : model.step history = PMF.pure round) :
    model.finiteValue score (horizon + 1) history =
      score round.2.reward + model.finiteValue score horizon (history ++ [round]) := by
  rw [Model.finiteValue, step, tsum_eq_single round]
  · rw [PMF.pure_apply_self, one_mul]
  · intro other different
    rw [PMF.pure_apply_of_ne _ _ different, zero_mul]

/-- The original policy earns zero over any finite horizon against its counterstrategy. -/
theorem finiteValue_counter (choose : PlayerHistory → Bool) (horizon : ℕ)
    (history : PlayerHistory) :
    (counterModel choose).finiteValue (fun reward => ENNReal.ofReal (reward : ℝ))
      horizon history = 0 := by
  induction horizon generalizing history with
  | zero => rfl
  | succ horizon ih =>
      rw [finiteValue_succ_of_step_pure _ _ _ _ _ (step_counter_zero choose history), ih]
      simp

/-- Flipping the first player's choices earns one per round against the same counterstrategy. -/
theorem finiteValue_deviation (choose : PlayerHistory → Bool) (horizon : ℕ)
    (history : PlayerHistory) :
    (deviationModel choose).finiteValue (fun reward => ENNReal.ofReal (reward : ℝ))
      horizon history = horizon := by
  induction horizon generalizing history with
  | zero => simp [Model.finiteValue]
  | succ horizon ih =>
      rw [finiteValue_succ_of_step_pure _ _ _ _ _ (step_deviation choose history), ih]
      simp [Nat.cast_succ, add_comm]

/-- A certain history under the counter-environment preserves its prior weight as a
lower bound on its contribution to the deviation value. -/
theorem actionConditionalValue_deviation_ge {Index : Type*} [Fintype Index]
    (prior : FinitePrior Index Bool Bool) (index : Index) (choose : PlayerHistory → Bool)
    (horizon : ℕ) (history : PlayerHistory)
    (environment : prior.environment index = (counterModel choose).environment)
    (certain : (prior.environment index).historyMass history = 1) :
    prior.weights index * (horizon : ℝ≥0∞) ≤
      prior.actionConditionalValue (deviationModel choose).policy
        (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history := by
  have component :
      prior.component (deviationModel choose).policy index = deviationModel choose := by
    rw [FinitePrior.component, environment]
    rfl
  simpa only [FinitePrior.actionJointMass, certain, mul_one, component, finiteValue_deviation]
    using prior.actionJointMass_mul_finiteValue_le_actionConditionalValue
      (deviationModel choose).policy (fun reward => ENNReal.ofReal (reward : ℝ))
      horizon history index

/-- The fair policy assigns probability one half to each action at every history. -/
noncomputable def fairPolicy : Policy Bool Bool :=
  fun _ => PMF.ofFintype (fun _ => (1 / 2 : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    rw [← two_mul, div_eq_mul_inv, one_mul, ENNReal.mul_inv_cancel] <;> norm_num)

/-- The opponent samples from the completed history before seeing the current action. -/
noncomputable def fairModel (opponent : PlayerHistory → PMF Bool) : Model Bool Bool where
  policy := fairPolicy
  environment history first :=
    (opponent history).bind fun second => PMF.pure (firstPercept first second)

theorem strategyEnvironment_eq_fairModel (opponent : PlayerHistory → PMF Bool) :
    strategyEnvironment opponent = (fairModel opponent).environment := rfl

/-- The fair opponent assigns half mass to each percept that encodes a legal round. -/
private theorem fair_environment_apply (history : PlayerHistory) (first second : Bool) :
    (fairModel fairPolicy).environment history first (firstPercept first second) = 1 / 2 := by
  simp only [fairModel, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, fairPolicy,
    PMF.ofFintype_apply, PMF.pure_apply]
  cases second <;> simp [firstPercept]

/-- Every counter-compatible action record has geometric likelihood against the fair opponent. -/
theorem fair_historyMass_of_counter_historyMass_eq_one
    (choose : PlayerHistory → Bool) (history : PlayerHistory)
    (certain : (counterModel choose).environment.historyMass history = 1) :
    (fairModel fairPolicy).environment.historyMass history = (1 / 2) ^ history.length := by
  induction history using List.reverseRecOn with
  | nil => simp
  | append_singleton history round ih =>
    rw [Environment.historyMass_append_singleton] at certain
    change (counterModel choose).environment.historyMass history *
      PMF.pure (firstPercept round.1 (!(choose history))) round.2 = 1 at certain
    by_cases compatible : round.2 = firstPercept round.1 (!(choose history))
    · rw [compatible, PMF.pure_apply_self, mul_one] at certain
      rw [Environment.historyMass_append_singleton, ih certain, List.length_append,
        List.length_singleton, pow_succ, compatible, fair_environment_apply]
    · simp [PMF.pure_apply_of_ne _ _ compatible] at certain

/-- A two-component prior with the counter at index `true` and the fair opponent at `false`. -/
noncomputable def counterFairPrior (choose : PlayerHistory → Bool) (weights : PMF Bool) :
    FinitePrior Bool Bool Bool where
  weights := weights
  environment index := if index then (counterModel choose).environment
    else (fairModel fairPolicy).environment

/-- At compatible histories the counter keeps its prior mass and the fair component decays. -/
theorem counterFairPrior_masses (choose : PlayerHistory → Bool) (weights : PMF Bool)
    (history : PlayerHistory)
    (certain : (counterModel choose).environment.historyMass history = 1) :
    (counterFairPrior choose weights).actionJointMass history true = weights true ∧
      (counterFairPrior choose weights).actionEvidence history =
        weights true + weights false * (1 / 2) ^ history.length := by
  have fair := fair_historyMass_of_counter_historyMass_eq_one choose history certain
  constructor
  · simp [FinitePrior.actionJointMass, counterFairPrior, certain]
  · simp [FinitePrior.actionEvidence, FinitePrior.actionJointMass,
      counterFairPrior, certain, fair]

/-- Eventually every compatible history meets the finite-prior dominance threshold. -/
theorem counterFairPrior_eventual_dominance (choose : PlayerHistory → Bool)
    (weights : PMF Bool) (positive : 0 < weights true) :
    ∃ length : ℕ, ∀ history : PlayerHistory, length ≤ history.length →
      (counterModel choose).environment.historyMass history = 1 →
      4 * (counterFairPrior choose weights).actionEvidence history <
        5 * (counterFairPrior choose weights).actionJointMass history true := by
  have decay := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (1 / 2 : ℝ≥0∞) < 1 by norm_num)
  have bound : ∀ᶠ n in Filter.atTop, 4 * weights false * (1 / 2) ^ n < weights true := by
    have limit := ENNReal.Tendsto.const_mul decay (a := 4 * weights false)
      (Or.inr (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
        (PMF.apply_ne_top weights false)))
    rw [mul_zero] at limit
    exact limit.eventually_lt_const positive
  obtain ⟨length, bound⟩ := Filter.eventually_atTop.1 bound
  refine ⟨length, fun history long certain => ?_⟩
  obtain ⟨joint, evidence⟩ := counterFairPrior_masses choose weights history certain
  rw [joint, evidence, mul_add, ← mul_assoc, show (5 : ℝ≥0∞) = 4 + 1 by norm_num,
    add_mul, one_mul]
  exact ENNReal.add_lt_add_left
    (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top weights true))
    (bound history.length long)

/-- The deterministic selector generates a counter-compatible history at every length. -/
theorem exists_counter_history (choose : PlayerHistory → Bool) (length : ℕ) :
    ∃ history : PlayerHistory, history.length = length ∧
      (counterModel choose).historyMass history = 1 ∧
      (counterModel choose).environment.historyMass history = 1 := by
  induction length with
  | zero => exact ⟨[], rfl, Model.historyMass_nil _, Environment.historyMass_nil _⟩
  | succ length ih =>
    obtain ⟨history, historyLength, joint, likelihood⟩ := ih
    let round : Bool × Percept Bool :=
      (choose history, firstPercept (choose history) (!(choose history)))
    have step : (counterModel choose).step history = PMF.pure round := by
      apply Model.step_eq_pure <;> rfl
    refine ⟨history ++ [round], by simp [historyLength], ?_, ?_⟩
    · rw [Model.historyMass_append_singleton, joint, step, PMF.pure_apply_self, one_mul]
    · rw [Environment.historyMass_append_singleton, likelihood]
      change 1 * PMF.pure round.2 round.2 = 1
      rw [PMF.pure_apply_self, one_mul]

/-- Follow the pure selector against its counter, extending the same record at each round. -/
def counterHistory (choose : PlayerHistory → Bool) : ℕ → PlayerHistory
  | 0 => []
  | n + 1 =>
    let history := counterHistory choose n
    history ++ [(choose history, firstPercept (choose history) (!(choose history)))]

theorem counterHistory_likelihood (choose : PlayerHistory → Bool) (n : ℕ) :
    (counterModel choose).environment.historyMass (counterHistory choose n) = 1 := by
  induction n with
  | zero => exact Environment.historyMass_nil _
  | succ n ih =>
    rw [counterHistory, Environment.historyMass_append_singleton, ih]
    change 1 * PMF.pure _ _ = 1
    rw [PMF.pure_apply_self, one_mul]

/-- A positive-weight counter component forces successive evidence ratios to approach one.
Other components may assign positive likelihood to the entire counter path as well. -/
theorem tendsto_counterHistory_actionEvidence_ratio {Index : Type*} [Fintype Index]
    (prior : FinitePrior Index Bool Bool) (choose : PlayerHistory → Bool) (index : Index)
    (environment : prior.environment index = (counterModel choose).environment)
    (positive : 0 < prior.weights index) :
    Filter.Tendsto (fun n =>
      prior.actionEvidence (counterHistory choose (n + 1)) /
        prior.actionEvidence (counterHistory choose n)) Filter.atTop (𝓝 1) := by
  let evidence := fun n => prior.actionEvidence (counterHistory choose n)
  have lower (n : ℕ) : prior.weights index ≤ evidence n := by
    have single : prior.actionJointMass (counterHistory choose n) index ≤ evidence n :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
    simpa [FinitePrior.actionJointMass, environment, counterHistory_likelihood] using single
  have monotone : Antitone evidence := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [evidence]
    unfold FinitePrior.actionEvidence
    apply Finset.sum_le_sum
    intro i _
    unfold FinitePrior.actionJointMass
    rw [counterHistory, Environment.historyMass_append_singleton]
    calc
      _ ≤ prior.weights i * ((prior.environment i).historyMass (counterHistory choose n) * 1) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (PMF.coe_le_one _ _))
      _ = _ := by rw [mul_one]
  have limitPositive : 0 < ⨅ n, evidence n := positive.trans_le (le_iInf lower)
  have limitFinite : (⨅ n, evidence n) ≠ ∞ :=
    ((iInf_le evidence 0).trans_lt
      ((prior.actionEvidence_le_one _).trans_lt ENNReal.one_lt_top)).ne
  have convergence := tendsto_atTop_iInf monotone
  have shifted := convergence.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_apply, evidence, ENNReal.div_self limitPositive.ne' limitFinite] using
    (ENNReal.Tendsto.div shifted (Or.inl limitPositive.ne') convergence (Or.inl limitFinite))

/-- The same opponent-action mass enters the evidence extension for either first action. -/
theorem actionEvidence_append_strategyEnvironment {Index : Type*} [Fintype Index]
    (prior : FinitePrior Index Bool Bool) (opponent : Index → PlayerHistory → PMF Bool)
    (environment : ∀ i, prior.environment i = strategyEnvironment (opponent i))
    (history : PlayerHistory) (first second : Bool) :
    prior.actionEvidence (history ++ [(first, firstPercept first second)]) =
      ∑ i, prior.actionJointMass history i * opponent i history second := by
  unfold FinitePrior.actionEvidence
  apply Finset.sum_congr rfl
  intro i _
  simp only [FinitePrior.actionJointMass, Environment.historyMass_append_singleton, mul_assoc]
  congr 2
  rw [environment i]
  cases first <;> cases second <;>
    simp [strategyEnvironment, PMF.map_apply, tsum_fintype, firstPercept]

private theorem sum_bind_mul {α β : Type*} (p : PMF α) (next : α → PMF β)
    (value : β → ℝ≥0∞) :
    (∑' b, p.bind next b * value b) = ∑' a, p a * ∑' b, next a b * value b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left]

private theorem sum_pure_mul {α : Type*} (a : α) (value : α → ℝ≥0∞) :
    (∑' b, PMF.pure a b * value b) = value a := by
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    rw [PMF.pure_apply_of_ne _ _ hb, zero_mul]

/-- The one-round value uses the same opponent forecast for both possible first actions. -/
theorem actionConditionalValue_one_strategyEnvironment {Index : Type*} [Fintype Index]
    (prior : FinitePrior Index Bool Bool) (opponent : Index → PlayerHistory → PMF Bool)
    (environment : ∀ i, prior.environment i = strategyEnvironment (opponent i))
    (policy : Policy Bool Bool) (history : PlayerHistory) :
    prior.actionConditionalValue policy (fun reward => ENNReal.ofReal (reward : ℝ)) 1 history =
      ∑ first : Bool, policy history first *
        ((∑ i, prior.actionJointMass history i * opponent i history first) /
          prior.actionEvidence history) := by
  unfold FinitePrior.actionConditionalValue FinitePrior.actionWeightedValue
  have component (i : Index) :
      (prior.component policy i).finiteValue (fun reward => ENNReal.ofReal (reward : ℝ))
        1 history = ∑ first : Bool, policy history first * opponent i history first := by
    simp only [Model.finiteValue, add_zero, FinitePrior.component, Model.step, environment,
      strategyEnvironment_eq_fairModel, fairModel, sum_bind_mul, sum_pure_mul]
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro first _
    rw [tsum_fintype, Fintype.sum_bool]
    cases first <;> simp [firstPercept]
  simp only [component, Finset.mul_sum]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro first _
  rw [div_eq_mul_inv]
  simp only [mul_left_comm (prior.actionJointMass history _) (policy history first),
    ← Finset.mul_sum]
  ac_rfl

private theorem ofReal_quarter : ENNReal.ofReal (1 / 4 : ℝ) = 1 / 4 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Along the counter path, flipping the selector eventually gains at least
a quarter point up to any positive tolerance, at histories of positive joint evidence. -/
theorem eventually_counterHistory_one_round_gain {Index : Type*} [Fintype Index]
    (prior : FinitePrior Index Bool Bool) (opponent : Index → PlayerHistory → PMF Bool)
    (environment : ∀ i, prior.environment i = strategyEnvironment (opponent i))
    (policy : Policy Bool Bool) (choose : PlayerHistory → Bool)
    (mass : ∀ history, 1 / 4 ≤ policy history (choose history)) (index : Index)
    (counterEnvironment : prior.environment index = (counterModel choose).environment)
    (positive : 0 < prior.weights index) {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      let history := counterHistory choose n
      0 < prior.evidence policy history ∧
        (prior.actionConditionalValue policy (fun reward => ENNReal.ofReal (reward : ℝ))
          1 history).toReal + 1 / 4 ≤
        (prior.actionConditionalValue (deviationModel choose).policy
          (fun reward => ENNReal.ofReal (reward : ℝ)) 1 history).toReal + ε := by
  let forecast (history : PlayerHistory) (second : Bool) :=
    (∑ i, prior.actionJointMass history i * opponent i history second) /
      prior.actionEvidence history
  have limit : Filter.Tendsto (fun n =>
      (forecast (counterHistory choose n) (!(choose (counterHistory choose n)))).toReal)
      Filter.atTop (𝓝 1) := by
    have ratio := tendsto_counterHistory_actionEvidence_ratio prior choose index
      counterEnvironment positive
    have realLimit := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ratio
    simpa [Function.comp_def, counterHistory, actionEvidence_append_strategyEnvironment
      prior opponent environment, forecast] using realLimit
  have reachable (n : ℕ) : 0 < policy.historyMass (counterHistory choose n) := by
    induction n with
    | zero => simp [counterHistory, Policy.historyMass]
    | succ n ih =>
      rw [counterHistory]
      simpa only [Policy.historyMass, List.reverseRecOn_concat] using
        ENNReal.mul_pos ih.ne' ((by norm_num : (0 : ℝ≥0∞) < 1 / 4).trans_le
          (mass (counterHistory choose n))).ne'
  filter_upwards [limit.eventually (lt_mem_nhds (show 1 - ε / 2 < (1 : ℝ) by linarith))] with
    n near
  let history := counterHistory choose n
  let first := choose history
  let q := forecast history (!first)
  let r := forecast history first
  have evidencePositive : 0 < prior.actionEvidence history := by
    apply positive.trans_le
    have lower : prior.actionJointMass history index ≤ prior.actionEvidence history :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ index)
    simpa [FinitePrior.actionJointMass, history, counterEnvironment, counterHistory_likelihood]
      using lower
  refine ⟨?_, ?_⟩
  · rw [FinitePrior.evidence_eq_policy_mul_actionEvidence]
    exact ENNReal.mul_pos (reachable n).ne' evidencePositive.ne'
  have boolTotal (p : PMF Bool) (b : Bool) : p b + p (!b) = 1 := by
    have total := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at total
    cases b <;> simpa [add_comm] using total
  have forecastTotal : r + q = 1 := by
    simp only [r, q, forecast, div_eq_mul_inv, ← add_mul, ← Finset.sum_add_distrib, ← mul_add,
      boolTotal, mul_one]
    exact ENNReal.mul_inv_cancel evidencePositive.ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (prior.actionEvidence_le_one history))
  have rFinite : r ≠ ∞ := by
    intro hr
    simp [hr] at forecastTotal
  have qFinite : q ≠ ∞ := by
    intro hq
    simp [hq] at forecastTotal
  have value (continuation : Policy Bool Bool) :
      prior.actionConditionalValue continuation (fun reward => ENNReal.ofReal (reward : ℝ))
        1 history = continuation history first * r + continuation history (!first) * q := by
    rw [actionConditionalValue_one_strategyEnvironment prior opponent environment, Fintype.sum_bool]
    change continuation history true * forecast history true +
      continuation history false * forecast history false =
        continuation history first * forecast history first +
          continuation history (!first) * forecast history (!first)
    cases first <;> simp [add_comm]
  have dev :
      prior.actionConditionalValue (deviationModel choose).policy
        (fun reward => ENNReal.ofReal (reward : ℝ)) 1 history = q := by
    rw [value]
    change PMF.pure (!first) first * r + PMF.pure (!first) (!first) * q = q
    cases first <;> simp [PMF.pure_apply]
  have pFinite (b : Bool) : policy history b ≠ ∞ := PMF.apply_ne_top _ _
  have realPolicy := congrArg ENNReal.toReal (boolTotal (policy history) first)
  rw [ENNReal.toReal_add (pFinite _) (pFinite _), ENNReal.toReal_one] at realPolicy
  have realForecast := congrArg ENNReal.toReal forecastTotal
  rw [ENNReal.toReal_add rFinite qFinite, ENNReal.toReal_one] at realForecast
  have lower : (1 : ℝ) / 4 ≤ (policy history first).toReal := by
    simpa [← ofReal_quarter] using
      ENNReal.toReal_mono (pFinite _) (mass history)
  have upper : (policy history first).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (policy history) first)
  have product := mul_le_mul_of_nonneg_right upper (ENNReal.toReal_nonneg (a := r))
  change 1 - ε / 2 < q.toReal at near
  change (prior.actionConditionalValue policy _ 1 history).toReal + 1 / 4 ≤
    (prior.actionConditionalValue (deviationModel choose).policy _ 1 history).toReal + ε
  rw [dev, value, ENNReal.toReal_add (ENNReal.mul_ne_top (pFinite _) rFinite)
    (ENNReal.mul_ne_top (pFinite _) qFinite), ENNReal.toReal_mul, ENNReal.toReal_mul]
  nlinarith [congrArg (fun x : ℝ => x * q.toReal) realPolicy,
    congrArg (fun x : ℝ => x * (policy history first).toReal) realForecast]

private theorem expected_counter_reward (policy : Policy Bool Bool)
    (choose : PlayerHistory → Bool) (history : PlayerHistory) :
    (∑' round, (⟨policy, (counterModel choose).environment⟩ : Model Bool Bool).step
      history round * ENNReal.ofReal (round.2.reward : ℝ)) =
      policy history (!(choose history)) := by
  simp only [Model.step, counterModel, sum_bind_mul, sum_pure_mul]
  rw [tsum_fintype, Fintype.sum_bool]
  cases choose history <;> simp [firstPercept]


private theorem quarter_add_three_quarters : (1 / 4 + 3 / 4 : ℝ≥0∞) = 1 := by
  have threeQuarters : ENNReal.ofReal (3 / 4 : ℝ) = 3 / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← ofReal_quarter, ← threeQuarters, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, ENNReal.ofReal_one]

private theorem finiteValue_against_counter_le (policy : Policy Bool Bool)
    (choose : PlayerHistory → Bool) (mass : ∀ history, 1 / 4 ≤ policy history (choose history))
    (horizon : ℕ) (history : PlayerHistory) :
    (⟨policy, (counterModel choose).environment⟩ : Model Bool Bool).finiteValue
      (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history ≤
        (horizon : ℝ≥0∞) * (3 / 4) := by
  induction horizon generalizing history with
  | zero => simp [Model.finiteValue]
  | succ horizon ih =>
    let model : Model Bool Bool := ⟨policy, (counterModel choose).environment⟩
    have total : policy history (choose history) + policy history (!(choose history)) = 1 := by
      have normalized := (policy history).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at normalized
      cases choose history <;> simpa [add_comm] using normalized
    have wins : policy history (!(choose history)) ≤ 3 / 4 := by
      apply (ENNReal.add_le_add_iff_left (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ⊤)).mp
      calc
        _ ≤ policy history (choose history) + policy history (!(choose history)) :=
          add_le_add (mass history) le_rfl
        _ = 1 := total
        _ = 1 / 4 + 3 / 4 := quarter_add_three_quarters.symm
    change model.finiteValue _ (horizon + 1) history ≤ _
    rw [Model.finiteValue]
    calc
      _ ≤ ∑' round, model.step history round *
          (ENNReal.ofReal (round.2.reward : ℝ) + (horizon : ℝ≥0∞) * (3 / 4)) :=
        tsum_le_tsum fun round => mul_le_mul' le_rfl (add_le_add le_rfl (ih _))
      _ = policy history (!(choose history)) + (horizon : ℝ≥0∞) * (3 / 4) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [expected_counter_reward policy choose history]
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul, add_comm ((horizon : ℝ≥0∞) * (3 / 4))]
        exact add_le_add wins le_rfl

/-- In a finite prior containing the counter-environment, bound the original policy
and the deviation using the counter component's action-conditioned joint mass. -/
theorem actionWeightedValue_counter_bounds {Index : Type*} [Fintype Index]
    [DecidableEq Index] (prior : FinitePrior Index Bool Bool) (index : Index)
    (policy : Policy Bool Bool) (choose : PlayerHistory → Bool)
    (mass : ∀ history, 1 / 4 ≤ policy history (choose history))
    (environment : prior.environment index = (counterModel choose).environment)
    (bounded : ∀ other history round,
      round ∈ ((prior.component policy other).step history).support →
        ENNReal.ofReal (round.2.reward : ℝ) ≤ 1)
    (horizon : ℕ) (history : PlayerHistory) :
    prior.actionWeightedValue policy (fun reward => ENNReal.ofReal (reward : ℝ))
        horizon history ≤
      prior.actionJointMass history index * ((horizon : ℝ≥0∞) * (3 / 4)) +
        (∑ other ∈ Finset.univ.erase index, prior.actionJointMass history other) * horizon ∧
    prior.actionJointMass history index * (horizon : ℝ≥0∞) ≤
      prior.actionWeightedValue (deviationModel choose).policy
        (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history := by
  constructor
  · have counterBound :
        (prior.component policy index).finiteValue
            (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history ≤
          (horizon : ℝ≥0∞) * (3 / 4) := by
      simpa only [FinitePrior.component, environment] using
        finiteValue_against_counter_le policy choose mass horizon history
    unfold FinitePrior.actionWeightedValue
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ index), Finset.sum_mul]
    exact add_le_add (mul_le_mul' le_rfl counterBound) (Finset.sum_le_sum fun other _ =>
      mul_le_mul' le_rfl (Model.finiteValue_le _ _ (bounded other) horizon history))
  · have component :
        prior.component (deviationModel choose).policy index = deviationModel choose := by
      rw [FinitePrior.component, environment]
      rfl
    simpa only [component, finiteValue_deviation] using
      prior.actionJointMass_mul_finiteValue_le_actionWeightedValue
        (deviationModel choose).policy (fun reward => ENNReal.ofReal (reward : ℝ))
        horizon history index

/-- A counter component with more than four fifths of the evidence gives a strict gain. -/
theorem actionWeightedValue_counter_lt {Index : Type*} [Fintype Index]
    (prior : FinitePrior Index Bool Bool) (index : Index)
    (policy : Policy Bool Bool) (choose : PlayerHistory → Bool)
    (mass : ∀ history, 1 / 4 ≤ policy history (choose history))
    (environment : prior.environment index = (counterModel choose).environment)
    (bounded : ∀ other history round,
      round ∈ ((prior.component policy other).step history).support →
        ENNReal.ofReal (round.2.reward : ℝ) ≤ 1)
    (horizon : ℕ) (history : PlayerHistory)
    (positiveHorizon : 0 < horizon)
    (dominance : 4 * prior.actionEvidence history < 5 * prior.actionJointMass history index) :
    prior.actionWeightedValue policy (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history <
      prior.actionWeightedValue (deviationModel choose).policy
        (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history := by
  classical
  obtain ⟨upper, lower⟩ :=
    actionWeightedValue_counter_bounds prior index policy choose mass environment bounded
      horizon history
  let joint := prior.actionJointMass history index
  let rest := ∑ other ∈ Finset.univ.erase index, prior.actionJointMass history other
  have split : prior.actionEvidence history = joint + rest :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ index)).symm
  have finite : joint + rest ≠ ∞ := by
    rw [← split]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (prior.actionEvidence_le_one history)
  have jointFinite : joint ≠ ∞ := ne_top_of_le_ne_top finite le_self_add
  have restFinite : rest ≠ ∞ := ne_top_of_le_ne_top finite le_add_self
  have threeQuartersFinite : (3 / 4 : ℝ≥0∞) ≠ ∞ := by
    exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [split] at dominance
  have realDominance := (ENNReal.toReal_lt_toReal
    (ENNReal.mul_ne_top (by norm_num) finite)
    (ENNReal.mul_ne_top (by norm_num) jointFinite)).mpr dominance
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add jointFinite restFinite]
    at realDominance
  have gap : joint * (3 / 4) + rest < joint := by
    apply (ENNReal.toReal_lt_toReal
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top jointFinite threeQuartersFinite, restFinite⟩)
      jointFinite).mp
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top jointFinite threeQuartersFinite) restFinite,
      ENNReal.toReal_mul, ENNReal.toReal_div]
    norm_num at realDominance ⊢
    linarith
  refine upper.trans_lt (lt_of_lt_of_le ?_ lower)
  change joint * ((horizon : ℝ≥0∞) * (3 / 4)) + rest * horizon < joint * horizon
  rw [mul_comm (horizon : ℝ≥0∞) (3 / 4), ← mul_assoc, ← add_mul]
  exact ENNReal.mul_lt_mul_left (by exact_mod_cast positiveHorizon.ne')
    (ENNReal.natCast_ne_top horizon) gap

/-- The strict gain persists after conditioning on the common action evidence. -/
theorem actionConditionalValue_counter_lt {Index : Type*} [Fintype Index]
    (prior : FinitePrior Index Bool Bool) (index : Index)
    (policy : Policy Bool Bool) (choose : PlayerHistory → Bool)
    (mass : ∀ history, 1 / 4 ≤ policy history (choose history))
    (environment : prior.environment index = (counterModel choose).environment)
    (bounded : ∀ other history round,
      round ∈ ((prior.component policy other).step history).support →
        ENNReal.ofReal (round.2.reward : ℝ) ≤ 1)
    (horizon : ℕ) (history : PlayerHistory)
    (positiveHorizon : 0 < horizon)
    (dominance : 4 * prior.actionEvidence history < 5 * prior.actionJointMass history index) :
    prior.actionConditionalValue policy (fun reward => ENNReal.ofReal (reward : ℝ))
        horizon history <
      prior.actionConditionalValue (deviationModel choose).policy
        (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history := by
  have positiveEvidence : prior.actionEvidence history ≠ 0 := by
    intro zeroEvidence
    have jointBound : prior.actionJointMass history index ≤ prior.actionEvidence history :=
      Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ index)
    rw [zeroEvidence, nonpos_iff_eq_zero] at jointBound
    simp [zeroEvidence, jointBound] at dominance
  unfold FinitePrior.actionConditionalValue
  exact ENNReal.div_lt_div_right positiveEvidence
    (ne_top_of_le_ne_top ENNReal.one_ne_top (prior.actionEvidence_le_one history))
    (actionWeightedValue_counter_lt prior index policy choose mass environment bounded
      horizon history positiveHorizon dominance)

/-- The two-component fixture admits a profitable deviation at a reachable history. -/
theorem counterFairPrior_exists_profitable_deviation (choose : PlayerHistory → Bool)
    (weights : PMF Bool) (positive : 0 < weights true) :
    ∃ history : PlayerHistory,
      0 < (counterFairPrior choose weights).evidence (counterModel choose).policy history ∧
      ∀ horizon : ℕ, 0 < horizon →
        (counterFairPrior choose weights).actionConditionalValue (counterModel choose).policy
            (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history <
          (counterFairPrior choose weights).actionConditionalValue (deviationModel choose).policy
            (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history := by
  let prior := counterFairPrior choose weights
  obtain ⟨length, dominates⟩ := counterFairPrior_eventual_dominance choose weights positive
  obtain ⟨history, historyLength, joint, likelihood⟩ := exists_counter_history choose length
  have counterEnvironment : prior.environment true = (counterModel choose).environment := rfl
  refine ⟨history, ?_, fun horizon positiveHorizon => ?_⟩
  · have component : prior.component (counterModel choose).policy true = counterModel choose := rfl
    have le : prior.jointMass (counterModel choose).policy history true ≤
        prior.evidence (counterModel choose).policy history :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ true)
    rw [FinitePrior.jointMass, component, joint, mul_one] at le
    exact positive.trans_le le
  · apply actionConditionalValue_counter_lt prior true _ choose _ counterEnvironment _
      horizon history positiveHorizon (dominates history historyLength.ge likelihood)
    · intro past
      change 1 / 4 ≤ PMF.pure (choose past) (choose past)
      rw [PMF.pure_apply_self]
      norm_num
    · intro index past round support
      simp only [FinitePrior.component, Model.step, prior, counterFairPrior,
        PMF.mem_support_bind_iff] at support
      obtain ⟨first, _, percept, perceptSupport, roundSupport⟩ := support
      rw [PMF.mem_support_pure_iff] at roundSupport
      subst round
      have legal : ∃ second, percept = firstPercept first second := by
        cases index
        · simp only [Bool.false_eq_true, ite_false, fairModel, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at perceptSupport
          obtain ⟨second, _, equality⟩ := perceptSupport
          exact ⟨second, equality⟩
        · refine ⟨!(choose past), ?_⟩
          change percept ∈ (PMF.pure (firstPercept first (!(choose past)))).support
            at perceptSupport
          simpa only [PMF.mem_support_pure_iff] using perceptSupport
      obtain ⟨second, rfl⟩ := legal
      by_cases equal : first = second <;> simp [firstPercept, equal]

/-- Every computable Boolean policy admits a computable pure opponent against which
a fixed deviation gains at least a quarter point per round over every finite horizon. -/
theorem exists_computable_counter_gain {policy : Policy Bool Bool} (hpolicy : policy.Computable) :
    ∃ choose : PlayerHistory → Bool,
      Policy.Computable (fun history => PMF.pure (counter choose history)) ∧
      ∀ horizon history,
        (⟨policy, (counterModel choose).environment⟩ : Model Bool Bool).finiteValue
            (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history +
          (horizon : ℝ≥0∞) * (1 / 4) ≤
          (deviationModel choose).finiteValue
            (fun reward => ENNReal.ofReal (reward : ℝ)) horizon history := by
  obtain ⟨select, hselect, hmass⟩ := hpolicy.exists_pure_selector
  let choose (history : PlayerHistory) := select history.encode
  refine ⟨choose, computable_counter (Policy.computable_pure select hselect), ?_⟩
  have mass (history : PlayerHistory) : 1 / 4 ≤ policy history (choose history) := by
    have bound : (1 : ℝ) / 4 ≤ (policy history (choose history)).toReal := by
      norm_num [choose, Fintype.card_bool] at hmass ⊢
      exact hmass history
    calc
      (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := ofReal_quarter.symm
      _ ≤ ENNReal.ofReal (policy history (choose history)).toReal :=
        ENNReal.ofReal_le_ofReal bound
      _ ≤ _ := ENNReal.ofReal_toReal_le
  intro horizon history
  rw [finiteValue_deviation]
  calc
    _ ≤ (horizon : ℝ≥0∞) * (3 / 4) + (horizon : ℝ≥0∞) * (1 / 4) :=
      add_le_add (finiteValue_against_counter_le policy choose mass horizon history) le_rfl
    _ = _ := by rw [← mul_add, add_comm, quarter_add_three_quarters, mul_one]

private theorem expected_fair_reward (opponent : PlayerHistory → PMF Bool)
    (history : PlayerHistory) :
    (∑' round, (fairModel opponent).step history round *
      ENNReal.ofReal (round.2.reward : ℝ)) = 1 / 2 := by
  simp only [Model.step, fairModel, PMF.bind_bind, sum_bind_mul, sum_pure_mul,
    fairPolicy, PMF.ofFintype_apply]
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (1 / 2 : ℝ≥0∞)]
  rw [tsum_comm]
  have fairAgainstPure (second : Bool) :
      1 / 2 * ENNReal.ofReal ((firstPercept true second).reward : ℝ) +
      1 / 2 * ENNReal.ofReal ((firstPercept false second).reward : ℝ) = (1 / 2 : ℝ≥0∞) := by
    cases second <;> simp [firstPercept]
  calc
    _ = ∑' second, opponent history second * (1 / 2) := by
      apply tsum_congr
      intro second
      rw [ENNReal.tsum_mul_left, tsum_fintype, Fintype.sum_bool, fairAgainstPure]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Fair play earns exactly half a point per round in expectation from every history. -/
theorem finiteValue_fair (opponent : PlayerHistory → PMF Bool) (horizon : ℕ)
    (history : PlayerHistory) :
    (fairModel opponent).finiteValue (fun reward => ENNReal.ofReal (reward : ℝ))
      horizon history = (horizon : ℝ≥0∞) * (1 / 2) := by
  induction horizon generalizing history with
  | zero => simp [Model.finiteValue]
  | succ horizon ih =>
    simp only [Model.finiteValue, ih, mul_add]
    rw [tsum_add, expected_fair_reward, ENNReal.tsum_mul_right, PMF.tsum_coe,
      one_mul, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Player two's chronological history on the deterministic joint path. -/
def secondPath (choose : PlayerHistory → Bool) : ℕ → PlayerHistory
  | 0 => []
  | n + 1 =>
    let history := secondPath choose n
    history ++ [(counter choose history, ⟨choose (firstHistory history), 1⟩)]

private theorem firstPath_succ (choose : PlayerHistory → Bool) (n : ℕ) :
    firstHistory (secondPath choose (n + 1)) =
      firstHistory (secondPath choose n) ++
        [(choose (firstHistory (secondPath choose n)),
          ⟨counter choose (secondPath choose n), 0⟩)] := by
  let history := secondPath choose n
  let first := choose (firstHistory history)
  let second := counter choose history
  have hreward : firstPercept first second = ⟨second, 0⟩ := by
    change firstPercept first (!first) = ⟨!first, 0⟩
    cases first <;> rfl
  change firstHistory (history ++ [(second, ⟨first, 1⟩)]) = _
  rw [show firstHistory (history ++ [(second, ⟨first, 1⟩)]) =
    firstHistory history ++ [(first, firstPercept first second)] by
      exact List.map_append]
  rw [hreward]

/-- Every completed round on the joint path gives player one reward zero. -/
theorem reward_zero (choose : PlayerHistory → Bool) (n : ℕ) {round : Bool × Percept Bool}
    (hround : round ∈ firstHistory (secondPath choose n)) : round.2.reward = 0 := by
  induction n with
  | zero => simp [secondPath, firstHistory] at hround
  | succ n ih =>
    rw [firstPath_succ] at hround
    rcases List.mem_append.mp hround with hround | hround
    · exact ih hround
    · obtain rfl := List.mem_singleton.mp hround
      rfl

end GrainOfTruth.MatchingPennies
