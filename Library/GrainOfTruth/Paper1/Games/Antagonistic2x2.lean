/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.ProgramOpponentPrior
public import Library.GrainOfTruth.Paper1.Semimeasure.DiscountedDeviation
public import Mathlib.Computability.PartrecCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Semimeasure Grain-of-Truth Impossibility for 2×2 Antagonistic Games

Promoted from verified TARGET-005 (external gate PASS, 927 declarations, standard axioms only).
Explicit assumptions: `counter_zero : ∀ a₁, payoff a₁ (counterMove a₁) = 0`, bounded payoffs in
`[0, 1]`, and unnormalized discounted value with 1-step deviation (`forceAt`).
-/

@[expose] public section

namespace GrainOfTruth.Games

open Filter
open scoped ENNReal Topology
open GrainOfTruth.MatchingPennies

/-- Explicit 2×2 simultaneous-move antagonistic stage game class for Player 1. -/
structure Antagonistic2x2Game where
  /-- Stage payoff `u(a₁, a₂)` for Player 1. -/
  payoff : Bool → Bool → ℚ
  /-- Adversarial opponent counter-action against each Player 1 action. -/
  counterMove : Bool → Bool
  /-- Strictly positive unilateral deviation gain lower bound `Δ > 0`. -/
  gap : ℝ
  gap_pos : 0 < gap
  /-- [Condition 1] Non-negative stage payoffs. -/
  payoff_nonneg : ∀ a₁ a₂, 0 ≤ payoff a₁ a₂
  /-- [Condition 2] Stage payoffs bounded above by 1. -/
  payoff_le_one : ∀ a₁ a₂, payoff a₁ a₂ ≤ 1
  /-- [Condition 3] Zero payoff when countered (compatible with zero-payoff termination). -/
  counter_zero : ∀ a₁, payoff a₁ (counterMove a₁) = 0
  /-- [Condition 4] Unilateral deviation against `counterMove a₁` gains at least `gap`. -/
  deviation_gain : ∀ a₁, gap ≤ (payoff (!a₁) (counterMove a₁) : ℝ)

namespace Antagonistic2x2Game

/-- Percept observed by Player 1 in game `G` after simultaneous actions `(first, second)`. -/
def percept (G : Antagonistic2x2Game) (first second : Bool) : Percept Bool :=
  ⟨second, G.payoff first second⟩

/-- History likelihood of an `OpponentSemimeasure` under game `G`'s payoff consistency rule. -/
noncomputable def historyMass (G : Antagonistic2x2Game) (kernel : OpponentSemimeasure)
    (history : PlayerHistory) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1 fun past round mass =>
    mass * if round.2.reward = (G.percept round.1 round.2.observation).reward then
      kernel.moveMass past round.2.observation else 0

/-- Mixture evidence of `history` under `prior` in game `G`. -/
noncomputable def evidence (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history

/-- Mixture predictive mass of next opponent move `move` after `history` in game `G`. -/
noncomputable def nextMass (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) (move : Bool) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history *
    (prior.kernel i).moveMass history move

/-- Posterior predictive probability of next opponent move `move` in game `G`. -/
noncomputable def predictReal (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) (move : Bool) : ℝ :=
  (G.nextMass prior history move / G.evidence prior history).toReal

/-- Unnormalized finite-horizon discounted value of `policy` in game `G` under `prior`. -/
noncomputable def finiteValue (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ) :
    ℕ → PlayerHistory → ℝ
  | 0, _ => 0
  | n + 1, history =>
    ∑ action : Bool, (policy history action).toReal *
      ∑ opp : Bool, G.predictReal prior history opp *
        ((G.payoff action opp : ℝ) +
          discount * G.finiteValue prior policy discount n
            (history ++ [(action, G.percept action opp)]))

/-- Unnormalized infinite-horizon discounted value of `policy` in game `G` under `prior`. -/
noncomputable def discountedValue (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (history : PlayerHistory) : ℝ :=
  ⨆ n, G.finiteValue prior policy discount n history

end Antagonistic2x2Game

private noncomputable def asymmetricGame : Antagonistic2x2Game where
  payoff a₁ a₂ := match a₁, a₂ with
    | true, true => 1
    | false, false => 1 / 3
    | _, _ => 0
  counterMove a := !a
  gap := 1 / 3
  gap_pos := by norm_num
  payoff_nonneg a₁ a₂ := by cases a₁ <;> cases a₂ <;> norm_num
  payoff_le_one a₁ a₂ := by cases a₁ <;> cases a₂ <;> norm_num
  counter_zero a₁ := by cases a₁ <;> rfl
  deviation_gain a₁ := by cases a₁ <;> norm_num

theorem exists_asymmetric_antagonistic2x2 :
    ∃ G : Antagonistic2x2Game, G.payoff true true ≠ G.payoff false false :=
  ⟨asymmetricGame, by norm_num [asymmetricGame]⟩

theorem programOpponentPrior_weight_pos_and_ne_top (n : ℕ) :
    0 < programOpponentPrior.weight n ∧ programOpponentPrior.weight n ≠ ⊤ := by
  refine ⟨ENNReal.zpow_pos (by norm_num) (by simp) _, ?_⟩
  have hle : programOpponentPrior.weight n ≤ 1 :=
    (le_tsum programOpponentPrior.weight n).trans programOpponentPrior.total_le_one
  exact (hle.trans_lt ENNReal.one_lt_top).ne

/-! ## Semimeasure likelihood & prediction lemmas for general `G : Antagonistic2x2Game` -/

private theorem game_historyMass_nil (G : Antagonistic2x2Game) (kernel : OpponentSemimeasure) :
    G.historyMass kernel [] = 1 := by
  simp [Antagonistic2x2Game.historyMass]

private theorem game_historyMass_append (G : Antagonistic2x2Game) (kernel : OpponentSemimeasure)
    (history : PlayerHistory) (first second : Bool) :
    G.historyMass kernel (history ++ [(first, G.percept first second)]) =
      G.historyMass kernel history * kernel.moveMass history second := by
  simp [Antagonistic2x2Game.historyMass, Antagonistic2x2Game.percept]

private theorem game_historyMass_le_one (G : Antagonistic2x2Game) (kernel : OpponentSemimeasure)
    (history : PlayerHistory) : G.historyMass kernel history ≤ 1 := by
  induction history using List.reverseRecOn with
  | nil => simp [game_historyMass_nil]
  | append_singleton past round ih =>
    rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
    change G.historyMass kernel past * _ ≤ 1
    split
    · simpa only [mul_one] using mul_le_mul' ih (kernel.moveMass_le_one past round.2.observation)
    · simp

private theorem game_evidence_le_one (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) :
    G.evidence prior history ≤ 1 :=
  (tsum_le_tsum fun i =>
    mul_le_of_le_one_right' (game_historyMass_le_one G (prior.kernel i) history)).trans
    prior.total_le_one

private theorem game_evidence_append (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) (first second : Bool) :
    G.evidence prior (history ++ [(first, G.percept first second)]) =
      G.nextMass prior history second := by
  simp only [Antagonistic2x2Game.evidence, Antagonistic2x2Game.nextMass,
    game_historyMass_append, mul_assoc]

private theorem game_nextMass_sum_le (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) :
    G.nextMass prior history false + G.nextMass prior history true ≤ G.evidence prior history := by
  unfold Antagonistic2x2Game.nextMass Antagonistic2x2Game.evidence
  rw [← tsum_add]
  exact tsum_le_tsum fun i => by
    rw [← mul_add]
    exact mul_le_of_le_one_right' ((prior.kernel i).mass_le_one history)

private theorem game_predict_sum_le (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) :
    G.nextMass prior history false / G.evidence prior history +
      G.nextMass prior history true / G.evidence prior history ≤ 1 := by
  have hbound := game_nextMass_sum_le G prior history
  by_cases hzero : G.evidence prior history = 0
  · rw [hzero, le_zero_iff, add_eq_zero] at hbound
    simp [hbound.1, hbound.2]
  · rw [← ENNReal.add_div]
    exact (ENNReal.div_le_iff hzero
      ((game_evidence_le_one G prior history).trans_lt ENNReal.one_lt_top).ne).2
      (by simpa using hbound)

private theorem game_predictReal_nonneg (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) (move : Bool) :
    0 ≤ G.predictReal prior history move :=
  ENNReal.toReal_nonneg

private theorem game_predictReal_sum_le (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (history : PlayerHistory) :
    G.predictReal prior history false + G.predictReal prior history true ≤ 1 := by
  have hsum := game_predict_sum_le G prior history
  have hf_ne : G.nextMass prior history false / G.evidence prior history ≠ ⊤ :=
    ((le_self_add.trans hsum).trans_lt ENNReal.one_lt_top).ne
  have ht_ne : G.nextMass prior history true / G.evidence prior history ≠ ⊤ :=
    ((le_add_self.trans hsum).trans_lt ENNReal.one_lt_top).ne
  unfold Antagonistic2x2Game.predictReal
  rw [← ENNReal.toReal_add hf_ne ht_ne]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hsum).trans_eq ENNReal.toReal_one

/-! ## Discounted value monotonicity, boundedness, Bellman equation, and `forceAt` -/

private noncomputable def gameActionValue (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (discount : ℝ) (future : PlayerHistory → ℝ)
    (history : PlayerHistory) (action : Bool) : ℝ :=
  ∑ opp : Bool, G.predictReal prior history opp *
    ((G.payoff action opp : ℝ) + discount * future (history ++ [(action, G.percept action opp)]))

private theorem game_finiteValue_nonneg (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) :
    ∀ n history, 0 ≤ G.finiteValue prior policy discount n history := by
  intro n
  induction n with
  | zero => intro _; simp [Antagonistic2x2Game.finiteValue]
  | succ n ih =>
    intro history
    unfold Antagonistic2x2Game.finiteValue
    refine Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg ?_
    refine Finset.sum_nonneg fun opp _ =>
      mul_nonneg (game_predictReal_nonneg G prior history opp) ?_
    have hp : (0 : ℝ) ≤ (G.payoff a opp : ℝ) := by exact_mod_cast G.payoff_nonneg a opp
    exact add_nonneg hp (mul_nonneg nonneg (ih _))

private theorem game_finiteValue_mono (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) (history : PlayerHistory) :
    Monotone (fun n => G.finiteValue prior policy discount n history) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing history with
  | zero => exact game_finiteValue_nonneg G prior policy discount nonneg 1 history
  | succ n ih =>
    unfold Antagonistic2x2Game.finiteValue
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Finset.sum_le_sum fun opp _ =>
      mul_le_mul_of_nonneg_left ?_ (game_predictReal_nonneg G prior history opp)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) nonneg)

private theorem policy_toReal_sum_one (policy : Policy Bool Bool) (history : PlayerHistory) :
    (∑ a : Bool, (policy history a).toReal) = 1 := by
  have hsum : policy history true + policy history false = 1 := by
    simpa [tsum_fintype] using (policy history).tsum_coe
  have ht : policy history true ≠ ⊤ :=
    ((le_self_add.trans hsum.le).trans_lt ENNReal.one_lt_top).ne
  have hf : policy history false ≠ ⊤ :=
    ((le_add_self.trans hsum.le).trans_lt ENNReal.one_lt_top).ne
  rw [Fintype.sum_bool, ← ENNReal.toReal_add ht hf, hsum, ENNReal.toReal_one]

private theorem game_finiteValue_le_bound (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) (ltOne : discount < 1) :
    ∀ n history, G.finiteValue prior policy discount n history ≤ (1 - discount)⁻¹ := by
  have hBpos : 0 < (1 - discount)⁻¹ := inv_pos.mpr (sub_pos.mpr ltOne)
  have hBstep : 1 + discount * (1 - discount)⁻¹ = (1 - discount)⁻¹ := by
    have hne : 1 - discount ≠ 0 := (sub_pos.mpr ltOne).ne'
    field_simp
    ring
  intro n
  induction n with
  | zero => intro _; simpa [Antagonistic2x2Game.finiteValue] using hBpos.le
  | succ n ih =>
    intro history
    unfold Antagonistic2x2Game.finiteValue
    calc
      ∑ a : Bool, (policy history a).toReal *
          ∑ opp : Bool, G.predictReal prior history opp *
            ((G.payoff a opp : ℝ) +
              discount * G.finiteValue prior policy discount n
                (history ++ [(a, G.percept a opp)]))
        ≤ ∑ a : Bool, (policy history a).toReal * (1 - discount)⁻¹ := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            ∑ opp : Bool, G.predictReal prior history opp *
                ((G.payoff a opp : ℝ) +
                  discount * G.finiteValue prior policy discount n
                    (history ++ [(a, G.percept a opp)]))
              ≤ ∑ opp : Bool, G.predictReal prior history opp * (1 - discount)⁻¹ := by
                refine Finset.sum_le_sum fun opp _ =>
                  mul_le_mul_of_nonneg_left ?_ (game_predictReal_nonneg G prior history opp)
                have hpay : (G.payoff a opp : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a opp
                calc
                  (G.payoff a opp : ℝ) +
                      discount * G.finiteValue prior policy discount n
                        (history ++ [(a, G.percept a opp)])
                    ≤ 1 + discount * (1 - discount)⁻¹ :=
                      add_le_add hpay (mul_le_mul_of_nonneg_left (ih _) nonneg)
                  _ = (1 - discount)⁻¹ := hBstep
            _ = (G.predictReal prior history false + G.predictReal prior history true) *
                  (1 - discount)⁻¹ := by
                rw [← Finset.sum_mul, Fintype.sum_bool, add_comm]
            _ ≤ 1 * (1 - discount)⁻¹ :=
                mul_le_mul_of_nonneg_right (game_predictReal_sum_le G prior history) hBpos.le
            _ = (1 - discount)⁻¹ := one_mul _
      _ = (∑ a : Bool, (policy history a).toReal) * (1 - discount)⁻¹ := by rw [← Finset.sum_mul]
      _ = (1 - discount)⁻¹ := by rw [policy_toReal_sum_one, one_mul]

private theorem game_discountedValue_nonneg (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) (ltOne : discount < 1) (history : PlayerHistory) :
    0 ≤ G.discountedValue prior policy discount history := by
  have hbdd : BddAbove (Set.range fun n => G.finiteValue prior policy discount n history) :=
    ⟨(1 - discount)⁻¹, by
      rintro _ ⟨n, rfl⟩
      exact game_finiteValue_le_bound G prior policy discount nonneg ltOne n history⟩
  exact (game_finiteValue_nonneg G prior policy discount nonneg 0 history).trans (le_ciSup hbdd 0)

private theorem game_discountedValue_le_bound (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) (ltOne : discount < 1) (history : PlayerHistory) :
    G.discountedValue prior policy discount history ≤ (1 - discount)⁻¹ :=
  ciSup_le fun n => game_finiteValue_le_bound G prior policy discount nonneg ltOne n history

private theorem game_tendsto_finiteValue (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) (ltOne : discount < 1) (history : PlayerHistory) :
    Tendsto (fun n => G.finiteValue prior policy discount n history) atTop
      (𝓝 (G.discountedValue prior policy discount history)) :=
  tendsto_atTop_ciSup (game_finiteValue_mono G prior policy discount nonneg history)
    ⟨(1 - discount)⁻¹, by
      rintro _ ⟨n, rfl⟩
      exact game_finiteValue_le_bound G prior policy discount nonneg ltOne n history⟩

private theorem game_discountedValue_bellman (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) (ltOne : discount < 1) (history : PlayerHistory) :
    G.discountedValue prior policy discount history =
      ∑ a : Bool, (policy history a).toReal *
        gameActionValue G prior discount (G.discountedValue prior policy discount) history a := by
  have hlim1 : Tendsto (fun n => G.finiteValue prior policy discount (n + 1) history) atTop
      (𝓝 (G.discountedValue prior policy discount history)) :=
    (game_tendsto_finiteValue G prior policy discount nonneg ltOne history).comp
      (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun n => G.finiteValue prior policy discount (n + 1) history) atTop
      (𝓝 (∑ a : Bool, (policy history a).toReal *
        gameActionValue G prior discount (G.discountedValue prior policy discount) history a)) := by
    have hact (a : Bool) : Tendsto (fun n =>
        ∑ opp : Bool, G.predictReal prior history opp *
          ((G.payoff a opp : ℝ) +
            discount * G.finiteValue prior policy discount n
              (history ++ [(a, G.percept a opp)]))) atTop
        (𝓝 (gameActionValue G prior discount (G.discountedValue prior policy discount)
          history a)) := by
      unfold gameActionValue
      rw [Fintype.sum_bool]
      have hterm (opp : Bool) : Tendsto (fun n =>
          G.predictReal prior history opp *
            ((G.payoff a opp : ℝ) +
              discount * G.finiteValue prior policy discount n
                (history ++ [(a, G.percept a opp)]))) atTop
          (𝓝 (G.predictReal prior history opp *
            ((G.payoff a opp : ℝ) +
              discount * G.discountedValue prior policy discount
                (history ++ [(a, G.percept a opp)])))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_const_nhds.mul
            (game_tendsto_finiteValue G prior policy discount nonneg ltOne _)))
      simpa only [Fintype.sum_bool] using (hterm true).add (hterm false)
    have hsum :=
      ((tendsto_const_nhds (x := (policy history true).toReal)).mul (hact true)).add
      ((tendsto_const_nhds (x := (policy history false).toReal)).mul (hact false))
    simpa only [Antagonistic2x2Game.finiteValue, Fintype.sum_bool] using hsum
  exact tendsto_nhds_unique hlim1 hlim2

private theorem game_finiteValue_congr_from (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (p₁ p₂ : Policy Bool Bool) (discount : ℝ)
    (k : ℕ) (agree : ∀ h : PlayerHistory, k ≤ h.length → p₁ h = p₂ h) :
    ∀ n (h : PlayerHistory), k ≤ h.length →
      G.finiteValue prior p₁ discount n h = G.finiteValue prior p₂ discount n h := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro h hlen
    unfold Antagonistic2x2Game.finiteValue
    rw [agree h hlen]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.sum_congr rfl
    intro opp _
    rw [ih _ (by simpa using Nat.le_succ_of_le hlen)]

private theorem game_discountedValue_forceAt (G : Antagonistic2x2Game) {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (discount : ℝ)
    (nonneg : 0 ≤ discount) (ltOne : discount < 1)
    (history : PlayerHistory) (action : Bool) :
    G.discountedValue prior (SemimeasurePrior.forceAt policy history action) discount history =
      gameActionValue G prior discount (G.discountedValue prior policy discount)
        history action := by
  classical
  have agree : ∀ h : PlayerHistory, history.length + 1 ≤ h.length →
      SemimeasurePrior.forceAt policy history action h = policy h := by
    intro h hlen
    have hne : h ≠ history := by
      intro heq; rw [heq] at hlen; omega
    simp [SemimeasurePrior.forceAt, hne]
  have hafter (h : PlayerHistory) (hlen : history.length + 1 ≤ h.length) :
      G.discountedValue prior (SemimeasurePrior.forceAt policy history action) discount h =
        G.discountedValue prior policy discount h := by
    unfold Antagonistic2x2Game.discountedValue
    congr 1
    funext n
    exact game_finiteValue_congr_from G prior _ _ discount _ agree n h hlen
  rw [game_discountedValue_bellman G prior _ discount nonneg ltOne history]
  have hat : SemimeasurePrior.forceAt policy history action history = PMF.pure action := by
    simp [SemimeasurePrior.forceAt]
  rw [hat, Finset.sum_eq_single action]
  · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, gameActionValue]
    apply Finset.sum_congr rfl
    intro opp _
    rw [hafter _ (by simp)]
  · intro a _ ha
    rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul]
  · simp

/-! ## Counter-path construction and main proof -/

private def gameCounterPath (G : Antagonistic2x2Game) (choose : PlayerHistory → Bool) :
    ℕ → PlayerHistory
  | 0 => []
  | n + 1 =>
    let h := gameCounterPath G choose n
    let a := choose h
    h ++ [(a, G.percept a (G.counterMove a))]

private theorem game_ofPureOpponent_counterPath (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) (n : ℕ) :
    G.historyMass (OpponentSemimeasure.ofPureOpponent fun h => G.counterMove (choose h))
      (gameCounterPath G choose n) = 1 := by
  induction n with
  | zero => simp [gameCounterPath, game_historyMass_nil]
  | succ n ih =>
    rw [gameCounterPath, game_historyMass_append, ih]
    simp [OpponentSemimeasure.ofPureOpponent]

private theorem computable_bool_fun (f : Bool → Bool) : _root_.Computable f := by
  cases hf : f false <;> cases ht : f true
  · exact (Computable.const false).of_eq fun b => by cases b <;> simp [hf, ht]
  · exact Computable.id.of_eq fun b => by cases b <;> simp [hf, ht]
  · exact Primrec.not.to_comp.of_eq fun b => by cases b <;> simp [hf, ht]
  · exact (Computable.const true).of_eq fun b => by cases b <;> simp [hf, ht]

private theorem game_tendsto_predict_counter (G : Antagonistic2x2Game)
    (choose : PlayerHistory → Bool) (idx : ℕ)
    (hker : programOpponentPrior.kernel idx =
      OpponentSemimeasure.ofPureOpponent fun h => G.counterMove (choose h))
    (hwpos : 0 < programOpponentPrior.weight idx) :
    Tendsto (fun n => G.predictReal programOpponentPrior (gameCounterPath G choose n)
      (G.counterMove (choose (gameCounterPath G choose n)))) atTop (𝓝 1) := by
  let ev : ℕ → ℝ≥0∞ := fun n => G.evidence programOpponentPrior (gameCounterPath G choose n)
  have hweight_le (n : ℕ) : programOpponentPrior.weight idx ≤ ev n := by
    change programOpponentPrior.weight idx ≤
      ∑' i, programOpponentPrior.weight i *
        G.historyMass (programOpponentPrior.kernel i) (gameCounterPath G choose n)
    simpa only [hker, game_ofPureOpponent_counterPath, mul_one] using
      (le_tsum (fun i => programOpponentPrior.weight i *
        G.historyMass (programOpponentPrior.kernel i) (gameCounterPath G choose n)) idx)
  have hanti : Antitone ev := by
    apply antitone_nat_of_succ_le
    intro n
    change G.evidence programOpponentPrior (gameCounterPath G choose (n + 1)) ≤
      G.evidence programOpponentPrior (gameCounterPath G choose n)
    rw [gameCounterPath, game_evidence_append]
    have hsum := game_nextMass_sum_le G programOpponentPrior (gameCounterPath G choose n)
    cases G.counterMove (choose (gameCounterPath G choose n))
    · exact le_self_add.trans hsum
    · exact le_add_self.trans hsum
  have hlim_pos : 0 < ⨅ n, ev n := hwpos.trans_le (le_iInf hweight_le)
  have hlim_ne_top : (⨅ n, ev n) ≠ ⊤ :=
    ((iInf_le ev 0).trans_lt ((game_evidence_le_one G programOpponentPrior _).trans_lt
      ENNReal.one_lt_top)).ne
  have hconv := tendsto_atTop_iInf hanti
  have hshift := hconv.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n =>
      G.nextMass programOpponentPrior (gameCounterPath G choose n)
        (G.counterMove (choose (gameCounterPath G choose n))) /
      G.evidence programOpponentPrior (gameCounterPath G choose n)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, ev, gameCounterPath, game_evidence_append,
      ENNReal.div_self hlim_pos.ne' hlim_ne_top] using
      (ENNReal.Tendsto.div hshift (Or.inl hlim_pos.ne') hconv (Or.inl hlim_ne_top))
  simpa only [Function.comp_def, Antagonistic2x2Game.predictReal, ENNReal.toReal_one] using
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hratio

theorem antagonistic2x2_no_computable_uniform_bayes_response
    (G : Antagonistic2x2Game) (policy : Policy Bool Bool) (hcomp : policy.Computable)
    (discount ε : ℝ) (hnonneg : 0 ≤ discount) (hltOne : discount < 1)
    (herrNonneg : 0 ≤ ε) (herrSmall : ε + ε / ((1 / 4) * (1 - discount)) < G.gap) :
    ∃ (history : PlayerHistory) (action : Bool),
      0 < policy.historyMass history * G.evidence programOpponentPrior history ∧
      G.discountedValue programOpponentPrior policy discount history + ε <
      G.discountedValue programOpponentPrior
        (SemimeasurePrior.forceAt policy history action) discount history := by
  obtain ⟨select, hselect, hmass⟩ := hcomp.exists_pure_selector
  let choose : PlayerHistory → Bool := fun h => select h.encode
  have hmass' (h : PlayerHistory) : (1 / 4 : ℝ) ≤ (policy h (choose h)).toReal := by
    have hcard : Fintype.card Bool = 2 := rfl
    simpa [choose, hcard, show (2 * 2 : ℝ) = 4 by norm_num] using hmass h
  let oppMove : PlayerHistory → Bool := fun h => G.counterMove (choose h)
  have hoppComp : Policy.Computable (fun h => PMF.pure (oppMove h)) := by
    have hsel : _root_.Computable (fun code => G.counterMove (select code)) :=
      (computable_bool_fun G.counterMove).comp hselect
    exact Policy.computable_pure (fun code => G.counterMove (select code)) hsel
  obtain ⟨idx, hker, hwpos⟩ := programOpponentPrior_covers oppMove hoppComp
  let path := gameCounterPath G choose
  let value : ℕ → ℝ := fun n => G.discountedValue programOpponentPrior policy discount (path n)
  let selected : ℕ → ℝ := fun n =>
    gameActionValue G programOpponentPrior discount
      (G.discountedValue programOpponentPrior policy discount) (path n) (choose (path n))
  let other : ℕ → ℝ := fun n =>
    gameActionValue G programOpponentPrior discount
      (G.discountedValue programOpponentPrior policy discount) (path n) (!(choose (path n)))
  let predicted : ℕ → ℝ := fun n =>
    G.predictReal programOpponentPrior (path n) (G.counterMove (choose (path n)))
  let bestFloor : ℕ → ℝ := fun n => predicted n * G.gap
  let mass : ℕ → ℝ := fun n => (policy (path n) (choose (path n))).toReal
  let bound : ℝ := (1 - discount)⁻¹
  have hBpos : 0 < bound := inv_pos.mpr (sub_pos.mpr hltOne)
  have hBstep : 1 + discount * bound = bound := by
    have hne : 1 - discount ≠ 0 := (sub_pos.mpr hltOne).ne'
    dsimp [bound]
    field_simp
    ring
  have hpred_tend : Tendsto predicted atTop (𝓝 1) :=
    game_tendsto_predict_counter G choose idx hker hwpos
  have hbest_tend : Tendsto bestFloor atTop (𝓝 G.gap) := by
    simpa only [one_mul] using hpred_tend.mul tendsto_const_nhds
  have hbounded (n : ℕ) : value n ≤ bound :=
    game_discountedValue_le_bound G programOpponentPrior policy discount hnonneg hltOne (path n)
  have hmass_upper (n : ℕ) : mass n ≤ 1 := by
    have h1 : policy (path n) (choose (path n)) ≤ 1 := PMF.coe_le_one _ _
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
  have hmixture (n : ℕ) : value n = mass n * selected n + (1 - mass n) * other n := by
    have hbell := game_discountedValue_bellman G programOpponentPrior policy discount
      hnonneg hltOne (path n)
    have hsum1 := policy_toReal_sum_one policy (path n)
    dsimp only [value, selected, other, mass]
    rw [hbell]
    cases hc : choose (path n)
    · rw [Fintype.sum_bool] at hsum1 ⊢
      have hother_m : (policy (path n) true).toReal = 1 - (policy (path n) false).toReal := by
        linarith
      rw [hother_m]
      simp [add_comm]
    · rw [Fintype.sum_bool] at hsum1 ⊢
      have hother_m : (policy (path n) false).toReal = 1 - (policy (path n) true).toReal := by
        linarith
      rw [hother_m]
      simp
  have hother_lower (n : ℕ) : bestFloor n ≤ other n := by
    dsimp only [bestFloor, other, predicted, gameActionValue]
    let opp := G.counterMove (choose (path n))
    have hterm_nonneg (b : Bool) : 0 ≤ G.predictReal programOpponentPrior (path n) b *
        ((G.payoff (!(choose (path n))) b : ℝ) +
          discount * G.discountedValue programOpponentPrior policy discount
            (path n ++ [(!(choose (path n)), G.percept (!(choose (path n))) b)])) := by
      refine mul_nonneg (game_predictReal_nonneg G programOpponentPrior (path n) b) ?_
      have hp : (0 : ℝ) ≤ (G.payoff (!(choose (path n))) b : ℝ) := by
        exact_mod_cast G.payoff_nonneg _ _
      exact add_nonneg hp (mul_nonneg hnonneg
        (game_discountedValue_nonneg G programOpponentPrior policy discount hnonneg hltOne _))
    have hsingle : G.predictReal programOpponentPrior (path n) opp *
        ((G.payoff (!(choose (path n))) opp : ℝ) +
          discount * G.discountedValue programOpponentPrior policy discount
            (path n ++ [(!(choose (path n)), G.percept (!(choose (path n))) opp)])) ≤
        ∑ b : Bool, G.predictReal programOpponentPrior (path n) b *
          ((G.payoff (!(choose (path n))) b : ℝ) +
            discount * G.discountedValue programOpponentPrior policy discount
              (path n ++ [(!(choose (path n)), G.percept (!(choose (path n))) b)])) :=
      Finset.single_le_sum (fun b _ => hterm_nonneg b) (Finset.mem_univ opp)
    have hgap_le : G.gap ≤ (G.payoff (!(choose (path n))) opp : ℝ) +
        discount * G.discountedValue programOpponentPrior policy discount
          (path n ++ [(!(choose (path n)), G.percept (!(choose (path n))) opp)]) := by
      have hg := G.deviation_gain (choose (path n))
      have hv := game_discountedValue_nonneg G programOpponentPrior policy discount hnonneg hltOne
        (path n ++ [(!(choose (path n)), G.percept (!(choose (path n))) opp)])
      linarith [mul_nonneg hnonneg hv]
    exact (mul_le_mul_of_nonneg_left hgap_le
      (game_predictReal_nonneg G programOpponentPrior (path n) opp)).trans hsingle
  have hsel_upper (n : ℕ) : selected n ≤ discount * value (n + 1) + (1 - predicted n) * bound := by
    dsimp only [selected, value, predicted, gameActionValue]
    let a := choose (path n)
    let opp := G.counterMove a
    have hpair (f : Bool → ℝ) : (∑ b : Bool, f b) = f opp + f (!opp) := by
      cases opp <;> rw [Fintype.sum_bool] <;> simp [add_comm]
    rw [hpair]
    have hzero : (G.payoff a opp : ℝ) = 0 := by exact_mod_cast G.counter_zero a
    have hpred_le1 : G.predictReal programOpponentPrior (path n) opp ≤ 1 := by
      have hs := game_predictReal_sum_le G programOpponentPrior (path n)
      have hnn := game_predictReal_nonneg G programOpponentPrior (path n) (!opp)
      cases h : opp <;> simp only [h, Bool.not_false, Bool.not_true] at hnn ⊢ <;> linarith
    have hother_pred : G.predictReal programOpponentPrior (path n) (!opp) ≤
        1 - G.predictReal programOpponentPrior (path n) opp := by
      have hs := game_predictReal_sum_le G programOpponentPrior (path n)
      cases opp <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
    have hnext_path : path n ++ [(a, G.percept a opp)] = path (n + 1) := rfl
    have hfirst_le : G.predictReal programOpponentPrior (path n) opp *
        ((G.payoff a opp : ℝ) + discount * G.discountedValue programOpponentPrior policy discount
          (path n ++ [(a, G.percept a opp)])) ≤
        discount * G.discountedValue programOpponentPrior policy discount (path (n + 1)) := by
      rw [hzero, zero_add, hnext_path]
      have hv_nn := game_discountedValue_nonneg G programOpponentPrior policy discount hnonneg
        hltOne (path (n + 1))
      exact (mul_le_mul_of_nonneg_right hpred_le1 (mul_nonneg hnonneg hv_nn)).trans_eq (one_mul _)
    have hsecond_le : G.predictReal programOpponentPrior (path n) (!opp) *
        ((G.payoff a (!opp) : ℝ) + discount * G.discountedValue programOpponentPrior policy discount
          (path n ++ [(a, G.percept a (!opp))])) ≤
        (1 - G.predictReal programOpponentPrior (path n) opp) * bound := by
      have hpay : (G.payoff a (!opp) : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a (!opp)
      have hv_le := game_discountedValue_le_bound G programOpponentPrior policy discount hnonneg
        hltOne (path n ++ [(a, G.percept a (!opp))])
      have hval_le : (G.payoff a (!opp) : ℝ) +
          discount * G.discountedValue programOpponentPrior policy discount
            (path n ++ [(a, G.percept a (!opp))]) ≤ bound := by
        calc
          _ ≤ 1 + discount * bound := add_le_add hpay (mul_le_mul_of_nonneg_left hv_le hnonneg)
          _ = bound := hBstep
      calc
        G.predictReal programOpponentPrior (path n) (!opp) *
            ((G.payoff a (!opp) : ℝ) +
              discount * G.discountedValue programOpponentPrior policy discount
                (path n ++ [(a, G.percept a (!opp))]))
          ≤ G.predictReal programOpponentPrior (path n) (!opp) * bound :=
            mul_le_mul_of_nonneg_left hval_le
              (game_predictReal_nonneg G programOpponentPrior (path n) (!opp))
        _ ≤ (1 - G.predictReal programOpponentPrior (path n) opp) * bound :=
            mul_le_mul_of_nonneg_right hother_pred hBpos.le
    exact add_le_add hfirst_le hsecond_le
  obtain ⟨n, hgain⟩ := not_uniformly_optimal_on_counter_path value selected other predicted
    bestFloor mass discount bound (1 / 4) ε G.gap hnonneg hltOne (by norm_num) herrNonneg
    herrSmall hbounded (fun k => hmass' (path k)) hmass_upper hmixture hpred_tend hbest_tend
    hother_lower hsel_upper
  refine ⟨path n, !(choose (path n)), ?_, ?_⟩
  · have hpmass : 0 < policy.historyMass (path n) := by
      clear hgain
      induction n with
      | zero => simp [path, gameCounterPath, Policy.historyMass]
      | succ k ih =>
        rw [show path (k + 1) = path k ++ [(choose (path k),
          G.percept (choose (path k)) (G.counterMove (choose (path k))))] from rfl]
        simp only [Policy.historyMass, List.reverseRecOn_concat]
        have hstep_pos : 0 < policy (path k) (choose (path k)) := by
          have hr : (0 : ℝ) < (policy (path k) (choose (path k))).toReal :=
            (show (0 : ℝ) < 1 / 4 by norm_num).trans_le (hmass' (path k))
          exact (ENNReal.toReal_pos_iff.mp hr).1
        exact ENNReal.mul_pos ih.ne' hstep_pos.ne'
    have hev_pos : 0 < G.evidence programOpponentPrior (path n) := by
      have hle : programOpponentPrior.weight idx ≤ G.evidence programOpponentPrior (path n) := by
        change programOpponentPrior.weight idx ≤
          ∑' i, programOpponentPrior.weight i *
            G.historyMass (programOpponentPrior.kernel i) (path n)
        simpa only [hker, oppMove, path, game_ofPureOpponent_counterPath, mul_one] using
          (le_tsum (fun i => programOpponentPrior.weight i *
            G.historyMass (programOpponentPrior.kernel i) (path n)) idx)
      exact hwpos.trans_le hle
    exact ENNReal.mul_pos hpmass.ne' hev_pos.ne'
  · rw [game_discountedValue_forceAt G programOpponentPrior policy discount hnonneg hltOne]
    exact hgain


end GrainOfTruth.Games
