import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.ApproxBoundary
import Library.GrainOfTruth.Paper3.ZeroSumGen
import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability

/-! Packaged from `Library/got-batch18/A3LOCAL/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `actual_play_local`). Paper 3 directive. -/

namespace GrainOfTruth.Games.ActualPlayLocal

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ApproxBoundary
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- Total-variation distance between the true next-column law `ν(·|h)` and the posterior
predictive `q_P(·|h)` (same definition as in `KLMERGE`). -/
noncomputable def tvPred {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (h : History (Fin m) (Fin n)) : ℝ :=
  (1 / 2) * ∑ b : Fin n, |(ν.moveMass h b).toReal - G.predictReal P h b|

/-- Played-value prediction gap `D(h) = |V_P(π; h) − V_ν(π; h)|` in matching pennies: the
subjective value of `π` under prior `P` versus its true value against kernel `ν`. -/
noncomputable def simGap {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (ν : FiniteOpponentSemimeasure 2 2) (π : Policy (Fin 2) (Fin 2)) (δ : ℝ)
    (h : History (Fin 2) (Fin 2)) : ℝ :=
  |matchingPenniesGame.normalizedValue P π δ h -
    matchingPenniesGame.normalizedValue (pointPriorOf ν) π δ h|

/-- `ν` is the threshold-`1/2` opponent `C_{1/2}` for `π` (row reward `1[a = b]`): whenever the row
plays `1` with probability `> 1/2` the column plays `0`, whenever `< 1/2` it plays `1`; at exact ties
`ν` is unconstrained (the oracle's randomization). -/
def ThresholdHalf (π : Policy (Fin 2) (Fin 2)) (ν : FiniteOpponentSemimeasure 2 2) : Prop :=
  ∀ h : History (Fin 2) (Fin 2),
    ((1 / 2 : ℝ) < (π h 1).toReal → ν.moveMass h 0 = 1) ∧
    ((π h 1).toReal < 1 / 2 → ν.moveMass h 1 = 1)

/-- `A3LOCAL` (Paper 3, directive A3 steps L4 and L2), matching pennies, measure prior `P`,
measure kernel `ν`, arbitrary row policy `π`, `0 ≤ δ < 1`:
(1) (simulation recursion) at every `ν`-consistent positive-evidence history,
    `D(h) ≤ d(h) + δ·E_{π×ν}[D(child)]`;
(2) (stage inequality) if `ν` is the threshold-`1/2` opponent of `π` and `π` is `ε`-optimal under `P`
    at a `ν`-consistent positive-evidence history `h` where `π` does not tie (`π(1|h) ≠ 1/2`), then
    `(1 − δ)/2 − ε ≤ (1 − δ)·d(h) + D(h)`. -/
def A3LocalStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (δ : ℝ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) → 0 ≤ δ → δ < 1 →
    (∀ h : History (Fin 2) (Fin 2),
      0 < matchingPenniesGame.historyMass ν h → 0 < matchingPenniesGame.evidence P h →
      simGap P ν π δ h ≤ tvPred matchingPenniesGame P ν h +
        δ * ∑ a : Fin 2, ∑ b : Fin 2, (π h a).toReal * (ν.moveMass h b).toReal *
          simGap P ν π δ (finiteChild matchingPenniesGame h a b)) ∧
    (ThresholdHalf π ν → ∀ (ε : ℝ) (h : History (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.historyMass ν h → 0 < matchingPenniesGame.evidence P h →
      (∀ ρ : Policy (Fin 2) (Fin 2), matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + ε) →
      (π h 1).toReal ≠ 1 / 2 →
      (1 - δ) / 2 - ε ≤ (1 - δ) * tvPred matchingPenniesGame P ν h + simGap P ν π δ h)

namespace Proof

open RewardableZeroCounterGame Filter
open scoped Topology
open GrainOfTruth.Games.ApproxBoundary.Proof (point_evidence point_predict predict_sum
  trunc trunc_step trunc_tendsto tv)
open GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof
  (average bellman normalized_bounds uniform uniform_value child_pos move_finite)

local notation "MP" => matchingPenniesGame
local notation "child" => finiteChild matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)

variable {Index : Type} {P : FiniteSemimeasurePrior 2 2 Index}
variable {ν : FiniteOpponentSemimeasure 2 2} {π : Pol} {δ : ℝ}

private theorem simulation_step (hν : IsMeasureKernel ν)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (h : Hist) (hh : 0 < (MP).historyMass ν h) (he : 0 < (MP).evidence P h) :
    simGap P ν π δ h ≤ tvPred MP P ν h +
      δ * ∑ a : Fin 2, ∑ b : Fin 2, (π h a).toReal * (ν.moveMass h b).toReal *
        simGap P ν π δ (child h a b) := by
  let Q := pointPriorOf ν
  let p := (MP).predictReal P h
  let q := (MP).predictReal Q h
  let f (a b : Fin 2) :=
    (1 - δ) * ((MP).payoff a b : ℝ) + δ * (MP).normalizedValue P π δ (child h a b)
  let g (a b : Fin 2) :=
    (1 - δ) * ((MP).payoff a b : ℝ) + δ * (MP).normalizedValue Q π δ (child h a b)
  let C (a : Fin 2) := ∑ b : Fin 2, q b * simGap P ν π δ (child h a b)
  have hp : ∑ b, p b = 1 := predict_sum hm h he
  have hq : ∑ b, q b = 1 :=
    predict_sum (P := Q) (fun _ => hν) h (by simpa only [Q, point_evidence] using hh)
  have hq' (b : Fin 2) : q b = (ν.moveMass h b).toReal := point_predict (G := MP) hh b
  have hswap (a : Fin 2) :
      |(∑ b, p b * f a b) - ∑ b, q b * f a b| ≤ tvPred MP P ν h := by
    apply tv p q _ _ (hp.trans hq.symm)
    · have hsum : (∑ b, |p b - q b|) = ∑ b, |(ν.moveMass h b).toReal - (MP).predictReal P h b| :=
        Finset.sum_congr rfl fun b _ => by rw [hq', abs_sub_comm]
      rw [hsum, tvPred]
      ring_nf
      exact le_rfl
    · intro b
      exact GrainOfTruth.Games.ZeroSumGen.Proof.stage_bounds (G := MP) hd hd'
        (normalized_bounds P π hd hd' (child h a b)) a b
  have hcontinue (a : Fin 2) :
      |(∑ b, q b * f a b) - ∑ b, q b * g a b| ≤ δ * C a := by
    dsimp only [C]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have hdiff : f a b - g a b = δ *
        ((MP).normalizedValue P π δ (child h a b) - (MP).normalizedValue Q π δ (child h a b)) := by
      dsimp [f, g]
      ring
    rw [← mul_sub, hdiff, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ q b from
      ENNReal.toReal_nonneg), abs_of_nonneg hd]
    unfold simGap
    change q b * (δ * _) ≤ δ * (q b * _)
    rw [mul_left_comm]
  unfold simGap
  rw [bellman P π hd hd' h, bellman (pointPriorOf ν) π hd hd' h]
  change |(∑ a, (π h a).toReal * ∑ b, p b * f a b) -
    ∑ a, (π h a).toReal * ∑ b, q b * g a b| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : Fin 2, (π h a).toReal * (tvPred MP P ν h + δ * C a) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact (abs_sub_le _ (∑ b, q b * f a b) _).trans (add_le_add (hswap a) (hcontinue a))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
      congr 1
      simp_rw [mul_left_comm ((π h _).toReal) δ, ← Finset.mul_sum]
      simp only [C, hq', simGap, Finset.mul_sum, mul_assoc]

private theorem move_sum (hν : IsMeasureKernel ν) (h : Hist) :
    (ν.moveMass h 0).toReal + (ν.moveMass h 1).toReal = 1 := by
  have hs : (∑ b : Fin 2, (ν.moveMass h b).toReal) = 1 := by
    rw [← ENNReal.toReal_sum, hν h, ENNReal.toReal_one]
    exact fun b _ => move_finite ν h b
  simpa only [Fin.sum_univ_two] using hs

private theorem threshold_reward (hν : IsMeasureKernel ν) (ht : ThresholdHalf π ν) (h : Hist) :
    average (pointPriorOf ν) π h (fun a b => ((MP).payoff a b : ℝ)) ≤ 1 / 2 := by
  have hr := finite_policy_toReal_sum π h
  rw [Fin.sum_univ_two] at hr
  have hc := move_sum hν h
  simp [average, Fin.sum_univ_two, matchingPenniesGame]
  change (π h 0).toReal * (MP).predictReal (pointPriorOf ν) h 0 +
    (π h 1).toReal * (MP).predictReal (pointPriorOf ν) h 1 ≤ _
  by_cases hh : 0 < (MP).historyMass ν h
  · rw [point_predict hh 0, point_predict hh 1]
    rcases lt_trichotomy (π h 1).toReal (1 / 2 : ℝ) with hlo | heq | hhi
    · have h1 : (ν.moveMass h 1).toReal = 1 := by rw [(ht h).2 hlo, ENNReal.toReal_one]
      have h0 : (ν.moveMass h 0).toReal = 0 := by linarith
      simpa [h0, h1] using hlo.le
    · rw [heq]
      have hr0 : (π h 0).toReal = 1 / 2 := by linarith
      rw [hr0, ← mul_add, hc, mul_one]
      norm_num
    · have h0 : (ν.moveMass h 0).toReal = 1 := by rw [(ht h).1 hhi, ENNReal.toReal_one]
      have h1 : (ν.moveMass h 1).toReal = 0 := by linarith
      simp only [h0, h1, mul_one, mul_zero, add_zero]
      linarith
  · have hz : (MP).historyMass ν h = 0 := le_antisymm (le_of_not_gt hh) bot_le
    have hq (b : Fin 2) : (MP).predictReal (pointPriorOf ν) h b = 0 := by
      rw [predictReal, point_evidence, hz, div_eq_mul_inv, ENNReal.toReal_mul]
      simp
    rw [hq, hq]
    norm_num

private theorem threshold_value (hν : IsMeasureKernel ν) (ht : ThresholdHalf π ν)
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    (MP).normalizedValue (pointPriorOf ν) π δ h ≤ 1 / 2 := by
  let Q := pointPriorOf ν
  have htrunc (k : ℕ) (u : Hist) : trunc MP Q π δ k u ≤ 1 / 2 := by
    induction k generalizing u with
    | zero => norm_num [trunc, finiteValue]
    | succ k ih =>
      rw [trunc_step]
      calc
        _ ≤ ∑ a : Fin 2, (π u a).toReal * ∑ b : Fin 2, (MP).predictReal Q u b *
              ((1 - δ) * ((MP).payoff a b : ℝ) + δ * (1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (child u a b)) hd) _
        _ = (1 - δ) * average Q π u (fun a b => ((MP).payoff a b : ℝ)) +
              δ / 2 * ∑ b, (MP).predictReal Q u b := by
          unfold average
          simp only [Fin.sum_univ_two]
          have hr : (π u 0).toReal + (π u 1).toReal = 1 := by
            simpa only [Fin.sum_univ_two] using finite_policy_toReal_sum π u
          linear_combination
            (δ / 2 * ((MP).predictReal Q u 0 + (MP).predictReal Q u 1)) * hr
        _ ≤ 1 / 2 := by
          linarith [mul_le_mul_of_nonneg_left (threshold_reward hν ht u) (sub_nonneg.mpr hd'.le),
            mul_le_mul_of_nonneg_left (finite_predictReal_sum_le MP Q u)
              (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 2))]
  exact le_of_tendsto (trunc_tendsto (G := MP) (P := Q) π hd hd' h)
    (Eventually.of_forall fun k => htrunc k h)

private theorem pure_tv (hν : IsMeasureKernel ν) (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (h : Hist) (he : 0 < (MP).evidence P h) (b : Fin 2) (hb : ν.moveMass h b = 1) :
    (MP).predictReal P h b = 1 - tvPred MP P ν h := by
  have hc := move_sum hν h
  have hp := predict_sum hm h he
  rw [Fin.sum_univ_two] at hp
  have hp0 : 0 ≤ (MP).predictReal P h 0 := ENNReal.toReal_nonneg
  have hp1 : 0 ≤ (MP).predictReal P h 1 := ENNReal.toReal_nonneg
  unfold tvPred
  rw [Fin.sum_univ_two]
  have hb_cases : b = 0 ∨ b = 1 := by fin_cases b <;> decide
  rcases hb_cases with rfl | rfl
  · have h0 : (ν.moveMass h 0).toReal = 1 := by rw [hb, ENNReal.toReal_one]
    have h1 : (ν.moveMass h 1).toReal = 0 := by linarith
    rw [h0, h1, abs_of_nonneg (show 0 ≤ 1 - (MP).predictReal P h 0 by linarith),
      abs_of_nonpos (show 0 - (MP).predictReal P h 1 ≤ 0 by linarith)]
    linarith
  · have h1 : (ν.moveMass h 1).toReal = 1 := by rw [hb, ENNReal.toReal_one]
    have h0 : (ν.moveMass h 0).toReal = 0 := by linarith
    rw [h0, h1, abs_of_nonpos (show 0 - (MP).predictReal P h 0 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ 1 - (MP).predictReal P h 1 by linarith)]
    linarith

private theorem pure_reward (p : Fin 2 → ℝ) (b : Fin 2) :
    (∑ c : Fin 2, p c * ((MP).payoff b c : ℝ)) = p b := by
  rw [Finset.sum_eq_single b]
  · simp [matchingPenniesGame]
  · intro c _ hc
    simp [matchingPenniesGame, Ne.symm hc]
  · simp

private theorem deviation_value (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) (he : 0 < (MP).evidence P h) (b : Fin 2) :
    (MP).normalizedValue P (ChronologicalPrior.forceAction uniform h b) δ h =
      (1 - δ) * (MP).predictReal P h b + δ / 2 := by
  classical
  let ρ := ChronologicalPrior.forceAction uniform h b
  have hafter (k : ℕ) (u : Hist) (hu : h.length < u.length) :
      trunc MP P ρ δ k u = trunc MP P uniform δ k u := by
    induction k generalizing u with
    | zero => simp [trunc, finiteValue]
    | succ k ih =>
      have hne : u ≠ h := fun e => (Nat.ne_of_lt hu) (congrArg List.length e.symm)
      rw [trunc_step, trunc_step]
      simp only [ρ, ChronologicalPrior.forceAction, ite_eq_right hne]
      refine Finset.sum_congr rfl fun a _ => congrArg ((uniform u a).toReal * ·) ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih _ (by simpa [finiteChild] using Nat.lt_succ_of_lt hu)]
  have hvalue (u : Hist) (hu : h.length < u.length) :
      (MP).normalizedValue P ρ δ u = (MP).normalizedValue P uniform δ u := by
    have hl := trunc_tendsto (G := MP) (P := P) ρ hd hd' u
    simp_rw [hafter _ u hu] at hl
    exact tendsto_nhds_unique hl (trunc_tendsto uniform hd hd' u)
  have hhere : ρ h = PMF.pure b := by simp [ρ, ChronologicalPrior.forceAction]
  change (MP).normalizedValue P ρ δ h = _
  rw [bellman P ρ hd hd' h, average, Finset.sum_eq_single b]
  · rw [hhere, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hq := predict_sum hm h he
    calc
      _ = ∑ c : Fin 2, (MP).predictReal P h c *
            ((1 - δ) * ((MP).payoff b c : ℝ) + δ * (1 / 2 : ℝ)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rcases (show 0 ≤ (MP).predictReal P h c from ENNReal.toReal_nonneg).eq_or_lt with hz | hc
        · rw [← hz, zero_mul, zero_mul]
        · rw [hvalue _ (by simp [finiteChild]), uniform_value P hm hd hd' _ (child_pos P b he hc)]
      _ = (1 - δ) * (MP).predictReal P h b + δ / 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm ((MP).predictReal P h _)
          (1 - δ), mul_assoc (1 - δ)]
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hq, one_mul]
        rw [pure_reward]
        ring
  · intro a _ ha
    rw [hhere, PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul]
  · simp

private theorem stage_inequality (hν : IsMeasureKernel ν)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (ht : ThresholdHalf π ν) (ε : ℝ) (h : Hist) (he : 0 < (MP).evidence P h)
    (hopt : ∀ ρ : Pol, (MP).normalizedValue P ρ δ h ≤ (MP).normalizedValue P π δ h + ε)
    (hne : (π h 1).toReal ≠ 1 / 2) :
    (1 - δ) / 2 - ε ≤ (1 - δ) * tvPred MP P ν h + simGap P ν π δ h := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, ν.moveMass h b = 1 := by
    rcases lt_or_gt_of_ne hne with hlo | hhi
    · exact ⟨1, (ht h).2 hlo⟩
    · exact ⟨0, (ht h).1 hhi⟩
  have hdev := hopt (ChronologicalPrior.forceAction uniform h b)
  rw [deviation_value hm hd hd' h he b, pure_tv hν hm h he b hb] at hdev
  have hcap := threshold_value hν ht hd hd' h
  have hgap := le_abs_self ((MP).normalizedValue P π δ h -
    (MP).normalizedValue (pointPriorOf ν) π δ h)
  change _ ≤ simGap P ν π δ h at hgap
  linarith

end Proof

theorem actual_play_local : A3LocalStatement := by
  intro Index P ν π δ hν hm hd hd'
  refine ⟨Proof.simulation_step hν hm hd hd', ?_⟩
  intro ht ε h _ he hopt hne
  exact Proof.stage_inequality hν hm hd hd' ht ε h he hopt hne

end GrainOfTruth.Games.ActualPlayLocal
