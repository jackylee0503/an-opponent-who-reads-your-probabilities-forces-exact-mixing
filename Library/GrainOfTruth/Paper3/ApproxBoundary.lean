import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability
import Library.GrainOfTruth.Paper3.OracleMismatchImpossibility

namespace GrainOfTruth.Games.ApproxBoundary

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.OracleMismatchImpossibility

/-- Point prior placing total weight `1` on a single opponent kernel `ν`. -/
noncomputable def pointPriorOf {m n : ℕ} (ν : FiniteOpponentSemimeasure m n) :
    FiniteSemimeasurePrior m n Unit where
  kernel _ := ν
  weight _ := 1
  total_le_one := by simp

/-- Consistent-history `η`-accuracy (total variation `≤ η`) of measure prior `P` for measure
kernel `ν` in finite game `G`, quantified strictly over `ν`-consistent histories
(`0 < G.historyMass ν h`). -/
def EtaAccurateOn {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n) (η : ℝ) : Prop :=
  ∀ h : History (Fin m) (Fin n), 0 < G.historyMass ν h →
    0 < G.evidence P h ∧
    (∑ b : Fin n, |G.predictReal P h b - (ν.moveMass h b).toReal|) ≤ 2 * η

/-- `ε`-Bayes-optimality at every positive-evidence history in game `G`. -/
def EpsOptimalGame {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (δ ε : ℝ) (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
    0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε

/-- Paper 3 Pillar 3 (`APPROXBOUNDARY`): `η`-accurate predictions require `η = o(1 - δ)`.
1. (Steelman Simulation Upper Bound — General `m × n` Games) For every finite game `G`,
   measure prior `P`, and measure kernel `ν` with `EtaAccurateOn G P ν η`, for every `δ ∈ [0, 1)`,
   every policy `ρ`, and every `ν`-consistent history `h`,
   `|G.normalizedValue P ρ δ h - G.normalizedValue (pointPriorOf ν) ρ δ h| ≤ η / (1 - δ)`;
   consequently every `ε`-Bayes-optimal `π` under `(P, δ)` is an `(ε + 2 * η / (1 - δ))`-best
   response against `ν` at every `ν`-consistent history.
2. (Rate-Sharp `θ`-Family Recurrent Patient-Agent Lower Bound in 2×2 Matching Pennies)
   For every `θ ∈ (0, 1)` and `η ∈ (0, θ / 6)` with `δ := 1 - η`, there exist full-support
   measure kernels `μ, ν` with `EtaAccurateOn matchingPenniesGame (pointPriorOf μ) ν (θ * (1 - δ))`
   and an exact Bayes-optimal policy `π₀` for `(pointPriorOf μ, δ)`, such that for EVERY exact
   Bayes-optimal policy `π` for `(pointPriorOf μ, δ)` and EVERY horizon `T : ℕ`, there exist an
   on-path history `h` (`T ≤ h.length`, `0 < π.historyMass h`, `0 < matchingPenniesGame.historyMass ν h`)
   and a deviating policy `ρ` with true regret strictly exceeding `θ / 40` at `h`.
3. (Worst-Case Non-Commuting Limits Corollary) For every `η > 0`, `θ ∈ (0, 1)`, and
   `δ ∈ (max (1 - θ / 6) (1 - η / θ), 1)`, there exist full-support measure kernels `μ, ν` with
   `EtaAccurateOn matchingPenniesGame (pointPriorOf μ) ν η` and persistent on-path regret
   `> θ / 40` at arbitrarily large lengths `T` for every exact Bayes-optimal `π` under
   `(pointPriorOf μ, δ)`. -/
def ApproxBoundaryStatement : Prop :=
  (∀ (m n : ℕ) (G : RewardableZeroCounterGame m n) (Index : Type)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (η δ : ℝ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    IsMeasureKernel ν →
    0 ≤ η → 0 ≤ δ → δ < 1 →
    EtaAccurateOn G P ν η →
    (∀ (ρ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)),
      0 < G.historyMass ν h →
        |G.normalizedValue P ρ δ h - G.normalizedValue (pointPriorOf ν) ρ δ h| ≤
          η / (1 - δ)) ∧
    (∀ (ε : ℝ) (π ρ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)),
      0 ≤ ε → EpsOptimalGame G P δ ε π → 0 < G.historyMass ν h →
        G.normalizedValue (pointPriorOf ν) ρ δ h ≤
          G.normalizedValue (pointPriorOf ν) π δ h + ε + 2 * η / (1 - δ))) ∧
  (∀ (θ η : ℝ), 0 < θ → θ < 1 → 0 < η → η < θ / 6 →
    let δ : ℝ := 1 - η
    ∃ (μ ν : FiniteOpponentSemimeasure 2 2),
      IsMeasureKernel μ ∧ IsMeasureKernel ν ∧
      (∀ h : History (Fin 2) (Fin 2),
        0 < matchingPenniesGame.historyMass ν h → 0 < matchingPenniesGame.historyMass μ h) ∧
      EtaAccurateOn matchingPenniesGame (pointPriorOf μ) ν (θ * (1 - δ)) ∧
      (∃ π₀ : Policy (Fin 2) (Fin 2),
        EpsOptimalGame matchingPenniesGame (pointPriorOf μ) δ 0 π₀) ∧
      (∀ (π : Policy (Fin 2) (Fin 2)) (T : ℕ),
        EpsOptimalGame matchingPenniesGame (pointPriorOf μ) δ 0 π →
        ∃ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
          T ≤ h.length ∧
          0 < π.historyMass h ∧
          0 < matchingPenniesGame.historyMass ν h ∧
          matchingPenniesGame.normalizedValue (pointPriorOf ν) π δ h + θ / 40 <
            matchingPenniesGame.normalizedValue (pointPriorOf ν) ρ δ h)) ∧
  (∀ (η θ δ : ℝ), 0 < η → 0 < θ → θ < 1 →
    max (1 - θ / 6) (1 - η / θ) < δ → δ < 1 →
    ∃ (μ ν : FiniteOpponentSemimeasure 2 2),
      IsMeasureKernel μ ∧ IsMeasureKernel ν ∧
      (∀ h : History (Fin 2) (Fin 2),
        0 < matchingPenniesGame.historyMass ν h → 0 < matchingPenniesGame.historyMass μ h) ∧
      EtaAccurateOn matchingPenniesGame (pointPriorOf μ) ν η ∧
      (∃ π₀ : Policy (Fin 2) (Fin 2),
        EpsOptimalGame matchingPenniesGame (pointPriorOf μ) δ 0 π₀) ∧
      (∀ (π : Policy (Fin 2) (Fin 2)) (T : ℕ),
        EpsOptimalGame matchingPenniesGame (pointPriorOf μ) δ 0 π →
        ∃ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
          T ≤ h.length ∧
          0 < π.historyMass h ∧
          0 < matchingPenniesGame.historyMass ν h ∧
          matchingPenniesGame.normalizedValue (pointPriorOf ν) π δ h + θ / 40 <
            matchingPenniesGame.normalizedValue (pointPriorOf ν) ρ δ h))

namespace Proof

open RewardableZeroCounterGame Filter
open scoped Topology

variable {m n : ℕ} {Index : Type} {G : RewardableZeroCounterGame m n}
variable {P : FiniteSemimeasurePrior m n Index} {ν : FiniteOpponentSemimeasure m n}

theorem mass_step (h : History (Fin m) (Fin n)) (a : Fin m) (b : Fin n) :
    G.historyMass ν (finiteChild G h a b) = G.historyMass ν h * ν.moveMass h b := by
  simp [finiteChild, historyMass, percept]

@[simp] theorem point_evidence (h : History (Fin m) (Fin n)) :
    G.evidence (pointPriorOf ν) h = G.historyMass ν h := by
  simp [evidence, pointPriorOf]

theorem point_predict {h : History (Fin m) (Fin n)} (hh : 0 < G.historyMass ν h)
    (b : Fin n) : G.predictReal (pointPriorOf ν) h b = (ν.moveMass h b).toReal := by
  have ht := ((finite_historyMass_le_one G ν h).trans_lt ENNReal.one_lt_top).ne
  rw [predictReal, point_evidence]
  have hn : G.nextMass (pointPriorOf ν) h b = G.historyMass ν h * ν.moveMass h b := by
    simp [nextMass, pointPriorOf]
  rw [hn, ENNReal.toReal_div, ENNReal.toReal_mul, mul_comm, mul_div_cancel_right₀]
  exact (ENNReal.toReal_pos_iff.mpr ⟨hh, (lt_top_iff_ne_top.mpr ht)⟩).ne'

theorem predict_sum (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : History (Fin m) (Fin n))
    (he : 0 < G.evidence P h) : (∑ b, G.predictReal P h b) = 1 := by
  have hs : (∑ b, G.nextMass P h b) = G.evidence P h := by
    unfold nextMass evidence
    calc
      _ = ∑' b : Fin n, ∑' i, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := by rw [tsum_fintype]
      _ = ∑' i, ∑' b : Fin n, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := tsum_comm
      _ = _ := tsum_congr fun i => by rw [tsum_fintype, ← Finset.mul_sum, hm i h, mul_one]
  have ht := ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
  have hq : (∑ b, G.nextMass P h b / G.evidence P h) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hs, ← div_eq_mul_inv, ENNReal.div_self he.ne' ht]
  unfold predictReal
  rw [← ENNReal.toReal_sum, hq, ENNReal.toReal_one]
  intro b hb
  exact ((Finset.single_le_sum (fun _ _ => zero_le) hb |>.trans_eq hq).trans_lt
    ENNReal.one_lt_top).ne

/-- Center the test function at one half, using the equal total masses. -/
theorem tv {ι : Type*} [Fintype ι] (p q f : ι → ℝ) (η : ℝ)
    (hs : ∑ i, p i = ∑ i, q i) (hd : ∑ i, |p i - q i| ≤ 2 * η)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |(∑ i, p i * f i) - ∑ i, q i * f i| ≤ η := by
  have hz : ∑ i, (p i - q i) * (1 / 2 : ℝ) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hs, sub_self, zero_mul]
  have he : (∑ i, p i * f i) - ∑ i, q i * f i =
      ∑ i, (p i - q i) * (f i - 1 / 2) := by
    conv_rhs => enter [2, i]; rw [mul_sub]
    rw [Finset.sum_sub_distrib, hz, sub_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |p i - q i| * (1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(hf i).1],
        by linarith [(hf i).2]⟩) (abs_nonneg _)
    _ ≤ η := by rw [← Finset.sum_mul]; linarith

noncomputable def trunc (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (ρ : Policy (Fin m) (Fin n)) (δ : ℝ) (k : ℕ) (h : History (Fin m) (Fin n)) :=
  (1 - δ) * G.finiteValue P ρ δ k h

theorem trunc_step (ρ : Policy (Fin m) (Fin n)) (δ : ℝ) (k : ℕ)
    (h : History (Fin m) (Fin n)) :
    trunc G P ρ δ (k + 1) h = ∑ a, (ρ h a).toReal * ∑ b, G.predictReal P h b *
      ((1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G h a b)) := by
  rw [trunc, finiteValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  dsimp [trunc, finiteChild]
  ring

theorem trunc_bounds (ρ : Policy (Fin m) (Fin n)) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ) (h : History (Fin m) (Fin n)) :
    0 ≤ trunc G P ρ δ k h ∧ trunc G P ρ δ k h ≤ 1 := by
  induction k generalizing h with
  | zero => simp [trunc, finiteValue]
  | succ k ih =>
    rw [trunc_step]
    have hb (a : Fin m) (b : Fin n) :
        0 ≤ (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G h a b) ∧
        (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G h a b) ≤ 1 := by
      have h₀ : (0 : ℝ) ≤ G.payoff a b := by exact_mod_cast G.payoff_nonneg a b
      have h₁ : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
      constructor
      · positivity [ (ih (finiteChild G h a b)).1 ]
      · nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd'.le),
          mul_le_mul_of_nonneg_left (ih (finiteChild G h a b)).2 hd]
    constructor
    · exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hb a b).1)
    · calc
        _ ≤ ∑ a : Fin m, (ρ h a).toReal * 1 := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb a b).2
            ENNReal.toReal_nonneg).trans (by
              change (∑ b, G.predictReal P h b * 1) ≤ 1
              simpa only [mul_one] using finite_predictReal_sum_le G P h)
        _ = 1 := by simp [finite_policy_toReal_sum]

theorem trunc_tendsto [NeZero m] [NeZero n] (ρ : Policy (Fin m) (Fin n)) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : History (Fin m) (Fin n)) :
    Tendsto (fun k => trunc G P ρ δ k h) atTop (𝓝 (G.normalizedValue P ρ δ h)) := by
  have hl : Tendsto (fun k : ℕ => G.normalizedValue P ρ δ h - δ ^ k)
      atTop (𝓝 (G.normalizedValue P ρ δ h)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').const_sub
      (G.normalizedValue P ρ δ h)
  exact hl.squeeze tendsto_const_nhds
    (fun k => sub_le_iff_le_add.mpr (finite_to_infinite_window G P ρ δ hd hd' k h).2)
    (fun k => (finite_to_infinite_window G P ρ δ hd hd' k h).1)

theorem simulation [NeZero m] [NeZero n] (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hν : IsMeasureKernel ν) {η δ : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ δ) (hd' : δ < 1)
    (acc : EtaAccurateOn G P ν η) (ρ : Policy (Fin m) (Fin n))
    (h : History (Fin m) (Fin n)) (hh : 0 < G.historyMass ν h) :
    |G.normalizedValue P ρ δ h - G.normalizedValue (pointPriorOf ν) ρ δ h| ≤
      η / (1 - δ) := by
  let Q := pointPriorOf ν
  let C := η / (1 - δ)
  have hc : 0 ≤ C := div_nonneg hη (sub_nonneg.mpr hd'.le)
  have hC : η + δ * C = C := by dsimp [C]; field_simp; ring
  have bound (k : ℕ) (u : History (Fin m) (Fin n)) (hu : 0 < G.historyMass ν u) :
      |trunc G P ρ δ k u - trunc G Q ρ δ k u| ≤ C := by
    induction k generalizing u with
    | zero => simpa [trunc, finiteValue] using hc
    | succ k ih =>
      rw [trunc_step, trunc_step, ← Finset.sum_sub_distrib]
      let p := G.predictReal P u
      let q := G.predictReal Q u
      let f (a : Fin m) (b : Fin n) :=
        (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G u a b)
      let g (a : Fin m) (b : Fin n) :=
        (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G Q ρ δ k (finiteChild G u a b)
      have hp := predict_sum hm u (acc u hu).1
      have hq : ∑ b, q b = 1 :=
        predict_sum (P := Q) (fun _ => hν) u (by simpa [Q] using hu)
      have hq' (b : Fin n) : q b = (ν.moveMass u b).toReal := point_predict hu b
      -- Swap the predictive weights first, then compare the continuations.
      have hv (a : Fin m) : |(∑ b, p b * f a b) - ∑ b, q b * f a b| ≤ η := by
        apply tv p q _ η (hp.trans hq.symm)
        · simpa only [p, hq'] using (acc u hu).2
        · intro b
          have h₀ : (0 : ℝ) ≤ G.payoff a b := by exact_mod_cast G.payoff_nonneg a b
          have h₁ : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
          have hb := trunc_bounds (G := G) (P := P) ρ hd hd' k (finiteChild G u a b)
          dsimp [f]
          constructor
          · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd'.le) h₀) (mul_nonneg hd hb.1)
          · linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd'.le),
              mul_le_mul_of_nonneg_left hb.2 hd]
      have hw (a : Fin m) : |(∑ b, q b * f a b) - ∑ b, q b * g a b| ≤ δ * C := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ b, q b * (δ * C) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have qnon : 0 ≤ q b := ENNReal.toReal_nonneg
            by_cases hz : q b = 0
            · simp [hz]
            have hchild : 0 < G.historyMass ν (finiteChild G u a b) := by
              rw [mass_step]
              exact pos_iff_ne_zero.mpr (mul_ne_zero hu.ne' (ENNReal.toReal_pos_iff.mp
                (by simpa only [hq'] using lt_of_le_of_ne qnon (Ne.symm hz))).1.ne')
            rw [← mul_sub, abs_mul, abs_of_nonneg qnon]
            apply mul_le_mul_of_nonneg_left _ qnon
            have he : f a b - g a b =
                δ * (trunc G P ρ δ k (finiteChild G u a b) -
                  trunc G Q ρ δ k (finiteChild G u a b)) := by dsimp [f, g]; ring
            rw [he, abs_mul, abs_of_nonneg hd]
            exact mul_le_mul_of_nonneg_left (ih _ hchild) hd
          _ = δ * C := by rw [← Finset.sum_mul, hq, one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ a, (ρ u a).toReal * C := by
          refine Finset.sum_le_sum fun a _ => ?_
          change |(ρ u a).toReal * (∑ b, p b * f a b) -
            (ρ u a).toReal * (∑ b, q b * g a b)| ≤ _
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← hC]
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          exact (abs_sub_le _ (∑ b, q b * f a b) _).trans (add_le_add (hv a) (hw a))
        _ = C := by rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul]
  exact le_of_tendsto (((trunc_tendsto (P := P) ρ hd hd' h).sub
    (trunc_tendsto (P := Q) ρ hd hd' h)).abs) (Eventually.of_forall fun k => bound k h hh)

theorem upper (m n : ℕ) (G : RewardableZeroCounterGame m n) (Index : Type)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n) (η δ : ℝ)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hν : IsMeasureKernel ν)
    (hη : 0 ≤ η) (hd : 0 ≤ δ) (hd' : δ < 1) (acc : EtaAccurateOn G P ν η) :
    (∀ (ρ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)),
      0 < G.historyMass ν h →
        |G.normalizedValue P ρ δ h - G.normalizedValue (pointPriorOf ν) ρ δ h| ≤
          η / (1 - δ)) ∧
    (∀ (ε : ℝ) (π ρ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)),
      0 ≤ ε → EpsOptimalGame G P δ ε π → 0 < G.historyMass ν h →
        G.normalizedValue (pointPriorOf ν) ρ δ h ≤
          G.normalizedValue (pointPriorOf ν) π δ h + ε + 2 * η / (1 - δ)) := by
  have sim (ρ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n))
      (hh : 0 < G.historyMass ν h) :
      |G.normalizedValue P ρ δ h - G.normalizedValue (pointPriorOf ν) ρ δ h| ≤
        η / (1 - δ) := by
    by_cases hn : n = 0
    · subst n
      have := hν h
      simp at this
    by_cases hz : m = 0
    · subst m
      have := finite_policy_toReal_sum ρ h
      simp at this
    have : NeZero m := ⟨hz⟩
    have : NeZero n := ⟨hn⟩
    exact simulation hm hν hη hd hd' acc ρ h hh
  refine ⟨sim, ?_⟩
  intro ε π ρ h _ opt hh
  have hπ := (abs_le.mp (sim π h hh)).2
  have hρ := (abs_le.mp (sim ρ h hh)).1
  have hop := opt h ρ (acc h hh).1
  rw [mul_div_assoc]
  linarith

local notation "MP" => matchingPenniesGame
local notation "child" => finiteChild matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)

inductive Phase
  | fork | trap | safe | cool (remaining : ℕ)
  deriving DecidableEq

def wait : ℕ → Phase
  | 0 => .fork
  | j + 1 => .cool j

def advance (L : ℕ) : Phase → Fin 2 → Fin 2 → Phase
  | .fork, a, _ => if a = 0 then .trap else .safe
  | .trap, _, b => if b = 0 then .trap else wait L
  | .safe, _, _ => .safe
  | .cool j, _, _ => wait j

def phase (L : ℕ) (h : Hist) : Phase :=
  h.foldl (fun s r => advance L s r.1 r.2.observation) .fork

@[simp] theorem phase_step (L : ℕ) (h : Hist) (a b : Fin 2) :
    phase L (child h a b) = advance L (phase L h) a b := by
  simp [phase, finiteChild, percept]

noncomputable def bias (p s : ℝ) : Phase → ℝ
  | .trap => p
  | .safe => s
  | _ => 1 / 2

theorem bias_bounds {p s : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (x : Phase) : bias p s x ∈ Set.Ioo (0 : ℝ) 1 := by
  cases x <;> first | exact hp | exact hs | norm_num [bias]

noncomputable def coin (p : ℝ) (b : Fin 2) : ℝ := if b = 0 then p else 1 - p

theorem coin_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b : Fin 2) :
    0 < coin p b := by
  fin_cases b <;> simp [coin, hp.1, sub_pos.mpr hp.2]

theorem coin_mass {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ b : Fin 2, ENNReal.ofReal (coin p b) = 1 := by
  rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (coin_pos hp 0).le (coin_pos hp 1).le]
  simp [coin]

noncomputable def kernel (L : ℕ) (p s : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    FiniteOpponentSemimeasure 2 2 where
  moveMass h b := ENNReal.ofReal (coin (bias p s (phase L h)) b)
  mass_le_one h := (coin_mass (bias_bounds hp hs (phase L h))).le

theorem kernel_measure (L : ℕ) {p s : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : IsMeasureKernel (kernel L p s hp hs) :=
  fun h => coin_mass (bias_bounds hp hs (phase L h))

theorem kernel_pos (L : ℕ) {p s : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (h : Hist) (b : Fin 2) :
    0 < (kernel L p s hp hs).moveMass h b :=
  ENNReal.ofReal_pos.mpr (coin_pos (bias_bounds hp hs _) b)

theorem support_imp {K K' : FiniteOpponentSemimeasure 2 2}
    (hK' : ∀ h b, 0 < K'.moveMass h b) (h : Hist) :
    0 < (MP).historyMass K h → 0 < (MP).historyMass K' h := by
  induction h using List.reverseRecOn with
  | nil => simp [historyMass]
  | append_singleton h r ih =>
    rcases r with ⟨a, y⟩
    simp only [historyMass, List.reverseRecOn_concat]
    by_cases hr : y.reward = ((MP).percept a y.observation).reward
    · simp only [ite_eq_left hr, pos_iff_ne_zero, mul_ne_zero_iff]
      exact fun hh => ⟨(ih (pos_iff_ne_zero.mpr hh.1)).ne', (hK' h y.observation).ne'⟩
    · simp [hr]

theorem live_step {K : FiniteOpponentSemimeasure 2 2}
    (hK : ∀ h b, 0 < K.moveMass h b) {h : Hist} (hh : 0 < (MP).historyMass K h)
    (a b : Fin 2) : 0 < (MP).historyMass K (child h a b) := by
  rw [mass_step, pos_iff_ne_zero]
  exact mul_ne_zero hh.ne' (hK h b).ne'

noncomputable def value (K : FiniteOpponentSemimeasure 2 2) (δ : ℝ) (ρ : Pol) (h : Hist) :=
  (MP).normalizedValue (pointPriorOf K) ρ δ h

noncomputable def mix (p x y : ℝ) := p * x + (1 - p) * y

theorem mix_mono {p x y u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : x ≤ u) (hy : y ≤ v) : mix p x y ≤ mix p u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'))

theorem mix_same (p x : ℝ) : mix p x x = x := by unfold mix; ring

theorem mix_shift (p x y c : ℝ) : mix p (x + c) (y + c) = mix p x y + c := by unfold mix; ring

noncomputable def actionValue (δ p : ℝ) (a : Fin 2) (x y : ℝ) :=
  (1 - δ) * (if a = 0 then p else 1 - p) + δ * mix p x y

theorem action_mono {δ p x y u v : ℝ} (a : Fin 2) (hd : 0 ≤ δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : x ≤ u) (hy : y ≤ v) :
    actionValue δ p a x y ≤ actionValue δ p a u v :=
  add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (mix_mono hp hp' hx hy) hd)

theorem action_shift (δ p : ℝ) (a : Fin 2) (x y c : ℝ) :
    actionValue δ p a (x + c) (y + c) = actionValue δ p a x y + δ * c := by
  unfold actionValue
  rw [mix_shift]
  ring

theorem row_one_sub (ρ : Pol) (h : Hist) : (ρ h 1).toReal = 1 - (ρ h 0).toReal := by
  have H := finite_policy_toReal_sum ρ h
  rw [Fin.sum_univ_two] at H
  linarith

theorem value_step (L : ℕ) {p s δ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (ρ : Pol) (h : Hist) (hh : 0 < (MP).historyMass (kernel L p s hp hs) h) :
    let V := value (kernel L p s hp hs) δ ρ
    let B := bias p s (phase L h)
    V h = mix (ρ h 0).toReal
      (actionValue δ B 0 (V (child h 0 0)) (V (child h 0 1)))
      (actionValue δ B 1 (V (child h 1 0)) (V (child h 1 1))) := by
  let K := kernel L p s hp hs
  have pred (b : Fin 2) : (MP).predictReal (pointPriorOf K) h b = coin (bias p s (phase L h)) b := by
    rw [point_predict hh]
    exact ENNReal.toReal_ofReal (coin_pos (bias_bounds hp hs _) b).le
  dsimp only [value]
  rw [GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.bellman _ ρ hd hd']
  unfold GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.average
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  rw [pred 0, pred 1]
  have pay00 : (MP).payoff 0 0 = 1 := by simp [matchingPenniesGame]
  have pay01 : (MP).payoff 0 1 = 0 := by simp [matchingPenniesGame]
  have pay10 : (MP).payoff 1 0 = 0 := by simp [matchingPenniesGame]
  have pay11 : (MP).payoff 1 1 = 1 := by simp [matchingPenniesGame]
  norm_num [coin, row_one_sub, actionValue, mix, pay00, pay01, pay10, pay11]
  ring

noncomputable def always (a : Fin 2) : Pol := fun _ => PMF.pure a

theorem value_pure_step (L : ℕ) {p s δ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (ρ : Pol) (h : Hist) (hh : 0 < (MP).historyMass (kernel L p s hp hs) h)
    (a : Fin 2) (ha : ρ h = PMF.pure a) :
    let V := value (kernel L p s hp hs) δ ρ
    V h = actionValue δ (bias p s (phase L h)) a (V (child h a 0)) (V (child h a 1)) := by
  dsimp only
  rw [value_step L hp hs hd hd' ρ h hh, ha]
  fin_cases a <;> simp [mix, PMF.pure_apply]

theorem value_bounds (K : FiniteOpponentSemimeasure 2 2) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (ρ : Pol) (h : Hist) :
    0 ≤ value K δ ρ h ∧ value K δ ρ h ≤ 1 :=
  GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.normalized_bounds _ ρ hd hd' h

/-- A nonnegative Bellman supersolution bounds every policy at positive-mass histories. -/
theorem value_upper (L : ℕ) {p s δ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (W : Phase → ℝ) (Wnonneg : ∀ x, 0 ≤ W x)
    (step : ∀ x a, actionValue δ (bias p s x) a
      (W (advance L x a 0)) (W (advance L x a 1)) ≤ W x)
    (ρ : Pol) (h : Hist) (hh : 0 < (MP).historyMass (kernel L p s hp hs) h) :
    value (kernel L p s hp hs) δ ρ h ≤ W (phase L h) := by
  let K := kernel L p s hp hs
  let V := value K δ ρ
  have H (k : ℕ) (u : Hist) (hu : 0 < (MP).historyMass K u) :
      V u ≤ W (phase L u) + δ ^ k := by
    induction k generalizing u with
    | zero => simpa using (value_bounds K hd hd' ρ u).2.trans (le_add_of_nonneg_left (Wnonneg _))
    | succ k ih =>
      rw [show V u = _ from value_step L hp hs hd hd' ρ u hu]
      have B := bias_bounds hp hs (phase L u)
      have A (a : Fin 2) : actionValue δ (bias p s (phase L u)) a
          (V (child u a 0)) (V (child u a 1)) ≤ W (phase L u) + δ ^ (k + 1) := by
        have hchild (b : Fin 2) := ih (child u a b) (live_step (kernel_pos L hp hs) hu a b)
        have H' := action_mono a hd B.1.le B.2.le (hchild 0) (hchild 1)
        simp only [phase_step, action_shift] at H'
        rw [pow_succ']
        exact H'.trans (add_le_add (step _ a) le_rfl)
      have hrow : (ρ u 0).toReal ≤ 1 := by linarith [row_one_sub ρ u,
        (ENNReal.toReal_nonneg (a := ρ u 1))]
      exact (mix_mono ENNReal.toReal_nonneg hrow (A 0) (A 1)).trans_eq (mix_same _ _)
  have lim : Tendsto (fun k : ℕ => W (phase L h) + δ ^ k) atTop (𝓝 (W (phase L h))) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').const_add (W (phase L h))
  exact ge_of_tendsto lim (Eventually.of_forall fun k => H k h hh)

/-- A bounded Bellman subsolution for constant action zero gives a lower bound. -/
theorem value_lower (L : ℕ) {p s δ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (W : Phase → ℝ) (Wle : ∀ x, W x ≤ 1)
    (step : ∀ x, W x ≤ actionValue δ (bias p s x) 0
      (W (advance L x 0 0)) (W (advance L x 0 1)))
    (h : Hist) (hh : 0 < (MP).historyMass (kernel L p s hp hs) h) :
    W (phase L h) ≤ value (kernel L p s hp hs) δ (always 0) h := by
  let K := kernel L p s hp hs
  let V := value K δ (always 0)
  have H (k : ℕ) (u : Hist) (hu : 0 < (MP).historyMass K u) :
      W (phase L u) + -(δ ^ k) ≤ V u := by
    induction k generalizing u with
    | zero =>
      have hn := (value_bounds K hd hd' (always 0) u).1
      simp only [pow_zero]
      linarith [Wle (phase L u)]
    | succ k ih =>
      rw [show V u = _ from value_pure_step L hp hs hd hd' (always 0) u hu 0 rfl]
      have B := bias_bounds hp hs (phase L u)
      have hchild (b : Fin 2) := ih (child u 0 b) (live_step (kernel_pos L hp hs) hu 0 b)
      have H' := action_mono 0 hd B.1.le B.2.le (hchild 0) (hchild 1)
      simp only [phase_step, action_shift, mul_neg] at H'
      rw [pow_succ']
      exact (add_le_add (step (phase L u)) le_rfl).trans H'
  have lim : Tendsto (fun k : ℕ => W (phase L h) + -(δ ^ k)) atTop (𝓝 (W (phase L h))) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').neg.const_add (W (phase L h))
  exact le_of_tendsto lim (Eventually.of_forall fun k => H k h hh)

noncomputable def lowerBarrier (s t : ℝ) : Phase → ℝ
  | .trap => t
  | .safe => s
  | _ => 1 / 2

noncomputable def upperBarrier (δ s t : ℝ) : Phase → ℝ
  | .trap => t
  | .safe => s
  | .fork => 1
  | .cool j => 1 / 2 + δ ^ (j + 1) / 2

@[simp] theorem lower_wait (s t : ℝ) (j : ℕ) : lowerBarrier s t (wait j) = 1 / 2 := by
  cases j <;> rfl

@[simp] theorem upper_wait (δ s t : ℝ) (j : ℕ) :
    upperBarrier δ s t (wait j) = 1 / 2 + δ ^ j / 2 := by
  cases j <;> norm_num [wait, upperBarrier]

theorem lower_estimate (L : ℕ) {p s t δ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (ht : 1 / 2 ≤ t) (ht' : t ≤ 1)
    (trap : t ≤ (1 - δ) * p + δ * mix p t (1 / 2))
    (h : Hist) (hh : 0 < (MP).historyMass (kernel L p s hp hs) h) :
    lowerBarrier s t (phase L h) ≤ value (kernel L p s hp hs) δ (always 0) h := by
  apply value_lower L hp hs hd hd' (lowerBarrier s t) _ _ h hh
  · intro x
    cases x <;> first | exact hs.2.le | exact ht' | norm_num [lowerBarrier]
  · intro x
    cases x <;> simp [advance, actionValue, bias, mix_same] <;> simp [lowerBarrier]
    · nlinarith [mul_nonneg hd (sub_nonneg.mpr ht)]
    · simpa only [one_div] using trap
    · ring_nf; exact le_rfl
    · ring_nf; exact le_rfl

theorem upper_estimate (L : ℕ) {p s t δ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hp₀ : 1 / 2 ≤ p) (hs₀ : 1 / 2 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (trap : (1 - δ) * p + δ * mix p t (1 / 2 + δ ^ L / 2) ≤ t)
    (ρ : Pol) (h : Hist) (hh : 0 < (MP).historyMass (kernel L p s hp hs) h) :
    value (kernel L p s hp hs) δ ρ h ≤ upperBarrier δ s t (phase L h) := by
  apply value_upper L hp hs hd hd' (upperBarrier δ s t) _ _ ρ h hh
  · intro x
    cases x <;> simp only [upperBarrier]
    all_goals first | exact ht | exact hs.1.le | positivity
  · intro x a
    cases x with
    | fork =>
      fin_cases a <;> simp [advance, actionValue, bias, upperBarrier, mix_same]
      · nlinarith [mul_le_mul_of_nonneg_left ht' hd]
      · nlinarith [mul_le_mul_of_nonneg_left hs.2.le hd]
    | trap =>
      fin_cases a <;> simp [advance, actionValue, bias] <;> simp [upperBarrier]
      · simpa only [one_div] using trap
      · rw [← one_div]
        exact (add_le_add (mul_le_mul_of_nonneg_left (show 1 - p ≤ p by linarith) (sub_nonneg.mpr hd'.le))
          le_rfl).trans trap
    | safe =>
      fin_cases a <;> simp [advance, actionValue, bias, upperBarrier, mix_same]
      · ring_nf; rfl
      · nlinarith [mul_nonneg (sub_nonneg.mpr hd'.le) (show 0 ≤ 2 * s - 1 by linarith)]
    | cool j =>
      fin_cases a <;> simp [advance, actionValue, bias, mix_same] <;> simp [upperBarrier, pow_succ] <;> ring_nf <;> exact le_rfl

theorem fork_action (δ : ℝ) (a : Fin 2) (c : ℝ) :
    actionValue δ (1 / 2) a c c = (1 - δ) / 2 + δ * c := by
  fin_cases a <;> norm_num [actionValue, mix_same] <;> ring

theorem fork_child (L : ℕ) {h : Hist} (hf : phase L h = .fork)
    (a b : Fin 2) :
    phase L (child h a b) = if a = 0 then Phase.trap else Phase.safe := by
  simp [hf, advance]

theorem on_path_fork (L : ℕ) (K : FiniteOpponentSemimeasure 2 2)
    (hK : ∀ h b, 0 < K.moveMass h b) (π : Pol)
    (forced : ∀ h, 0 < (MP).historyMass K h → phase L h = .fork → 0 < π h 0)
    (T : ℕ) :
    ∃ h : Hist, T ≤ h.length ∧ 0 < π.historyMass h ∧
      0 < (MP).historyMass K h ∧ phase L h = .fork := by
  let live (h : Hist) := 0 < π.historyMass h ∧ 0 < (MP).historyMass K h
  have extend {h : Hist} (hh : live h) {a : Fin 2} (ha : 0 < π h a) (b : Fin 2) :
      live (child h a b) := by
    refine ⟨?_, live_step hK hh.2 a b⟩
    rw [show π.historyMass (child h a b) = π.historyMass h * π h a by
      simp [finiteChild, Policy.historyMass], pos_iff_ne_zero]
    exact mul_ne_zero hh.1.ne' ha.ne'
  have length_step (h : Hist) (a b : Fin 2) : (child h a b).length = h.length + 1 := by
    simp [finiteChild]
  have finish (j : ℕ) (h : Hist) (hh : live h) (hf : phase L h = wait j) :
      ∃ u : Hist, h.length ≤ u.length ∧ live u ∧ phase L u = .fork := by
    induction j generalizing h with
    | zero => exact ⟨h, le_rfl, hh, hf⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.exists_row π h
      have hh' : phase L (child h a 0) = wait j := by simp [hf, wait, advance]
      obtain ⟨u, hlen, hlu, hfu⟩ := ih _ (extend hh ha 0) hh'
      exact ⟨u, (by rw [length_step] at hlen; omega), hlu, hfu⟩
  suffices H : ∃ h : Hist, T ≤ h.length ∧ live h ∧ phase L h = .fork by
    obtain ⟨h, ht, hl, hf⟩ := H
    exact ⟨h, ht, hl.1, hl.2, hf⟩
  induction T with
  | zero => exact ⟨[], Nat.le_refl _, by simp [live, Policy.historyMass, historyMass], rfl⟩
  | succ T ih =>
    obtain ⟨h, hlen, hl, hf⟩ := ih
    let u := child h 0 0
    have hu : live u := extend hl (forced h hl.2 hf) 0
    have huf : phase L u = .trap := by simp [u, hf, advance]
    obtain ⟨a, ha⟩ := GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.exists_row π u
    have hw : phase L (child u a 1) = wait L := by simp [huf, advance]
    obtain ⟨v, hv, hlv, hvf⟩ := finish L _ (extend hu ha 1) hw
    rw [length_step] at hv
    have hlu : u.length = h.length + 1 := length_step h 0 0
    exact ⟨v, by omega, hlv, hvf⟩

theorem force_after (K : FiniteOpponentSemimeasure 2 2) (δ : ℝ)
    (ρ : Pol) (h u : Hist) (a : Fin 2) (hu : h.length < u.length) :
    value K δ (ChronologicalPrior.forceAction ρ h a) u = value K δ ρ u := by
  have eq (k : ℕ) (w : Hist) (hw : h.length < w.length) :
      (MP).finiteValue (pointPriorOf K) (ChronologicalPrior.forceAction ρ h a) δ k w =
        (MP).finiteValue (pointPriorOf K) ρ δ k w := by
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      have hne : w ≠ h := fun H => (Nat.ne_of_gt hw) (congrArg List.length H)
      simp only [finiteValue, ChronologicalPrior.forceAction, ite_eq_right hne]
      refine Finset.sum_congr rfl fun r _ => congrArg ((ρ w r).toReal * ·) ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      have hc : h.length < (w ++ [(r, (MP).percept r b)]).length := by
        simpa using Nat.lt_succ_of_lt hw
      rw [ih _ hc]
  simp only [value, normalizedValue, discountedValue, eq _ _ hu]

theorem fork_forced (L : ℕ) {p s c δ : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hd : 0 < δ) (hd' : δ < 1) (hcs : s < c)
    (safe : ∀ ρ h, 0 < (MP).historyMass (kernel L p s hp hs) h → phase L h = .safe →
      value (kernel L p s hp hs) δ ρ h ≤ s)
    (trap : ∀ h, 0 < (MP).historyMass (kernel L p s hp hs) h → phase L h = .trap →
      c ≤ value (kernel L p s hp hs) δ (always 0) h)
    (π : Pol) (opt : EpsOptimalGame MP (pointPriorOf (kernel L p s hp hs)) δ 0 π)
    (h : Hist) (hh : 0 < (MP).historyMass (kernel L p s hp hs) h)
    (hf : phase L h = .fork) : (π h 0).toReal = 1 := by
  let K := kernel L p s hp hs
  let σ : Pol := ChronologicalPrior.forceAction π h 1
  let V (ρ : Pol) := value K δ ρ h
  have opt' (ρ : Pol) : V ρ ≤ V π := by
    simpa only [V, value, add_zero, point_evidence] using opt h ρ (point_evidence h ▸ hh)
  have succpos (a b : Fin 2) := live_step (kernel_pos L hp hs) hh a b
  have hσ : V σ ≤ (1 - δ) / 2 + δ * s := by
    unfold V
    rw [value_pure_step L hp hs hd.le hd' σ h hh 1 (by simp [σ, ChronologicalPrior.forceAction]),
      hf, show bias _ _ Phase.fork = (1 / 2 : ℝ) from rfl, ← fork_action δ 1 s]
    exact action_mono 1 hd.le (by norm_num) (by norm_num)
      (safe σ _ (succpos 1 0) (by simp [fork_child L hf]))
      (safe σ _ (succpos 1 1) (by simp [fork_child L hf]))
  have h0 : (1 - δ) / 2 + δ * c ≤ V (always 0) := by
    unfold V
    rw [value_pure_step L hp hs hd.le hd' (always 0) h hh 0 rfl, hf, show bias _ _ Phase.fork = (1 / 2 : ℝ) from rfl, ← fork_action δ 0 c]
    exact action_mono 0 hd.le (by norm_num) (by norm_num)
      (trap _ (succpos 0 0) (by simp [fork_child L hf]))
      (trap _ (succpos 0 1) (by simp [fork_child L hf]))
  have strict : V σ < V π := by
    exact hσ.trans_lt ((add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hcs hd)).trans_le
      (h0.trans (opt' (always 0))))
  have eq : V π = (π h 0).toReal * V (ChronologicalPrior.forceAction π h 0) +
      (π h 1).toReal * V σ := by
    simpa only [V, value, σ, Fin.sum_univ_two] using
      normalized_first_action MP (pointPriorOf K) π h δ hd.le hd'
  have hz : (π h 1).toReal = 0 := by
    by_contra hn
    have pos := lt_of_le_of_ne (ENNReal.toReal_nonneg (a := π h 1)) (Ne.symm hn)
    have h₀ := mul_le_mul_of_nonneg_left (opt' (ChronologicalPrior.forceAction π h 0))
      (ENNReal.toReal_nonneg (a := π h 0))
    have h₁ := mul_lt_mul_of_pos_left strict pos
    have H := add_lt_add_of_le_of_lt h₀ h₁
    have Hrow : (π h 0).toReal + (π h 1).toReal = 1 := by linarith [row_one_sub π h]
    rw [← eq, ← add_mul, Hrow, one_mul] at H
    exact (lt_irrefl _ H)
  linarith [row_one_sub π h]

def Recurrent (θ δ η : ℝ) : Prop :=
  ∃ (μ ν : FiniteOpponentSemimeasure 2 2),
    IsMeasureKernel μ ∧ IsMeasureKernel ν ∧
    (∀ h : Hist, 0 < (MP).historyMass ν h → 0 < (MP).historyMass μ h) ∧
    EtaAccurateOn MP (pointPriorOf μ) ν η ∧
    (∃ π₀ : Pol, EpsOptimalGame MP (pointPriorOf μ) δ 0 π₀) ∧
    (∀ (π : Pol) (T : ℕ), EpsOptimalGame MP (pointPriorOf μ) δ 0 π →
      ∃ (h : Hist) (ρ : Pol),
        T ≤ h.length ∧ 0 < π.historyMass h ∧ 0 < (MP).historyMass ν h ∧
        value ν δ π h + θ / 40 < value ν δ ρ h)

theorem recurrent (θ η : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) (hη : 0 < η) (hη' : η < θ / 6) :
    Recurrent θ (1 - η) (θ * (1 - (1 - η))) := by
  let δ : ℝ := 1 - η
  let k : ℝ := 1 - θ
  let p : ℝ := 1 - k * η
  -- Place the safe payoff strictly between the two certified trap bounds.
  let s : ℝ := 3 / 4 + θ / 18
  let c : ℝ := 3 / 4 + θ / 16
  let t : ℝ := 3 / 4 + θ / 64
  have hk : 0 < k ∧ k ≤ 1 := by dsimp [k]; constructor <;> linarith
  have hδ : 5 / 6 < δ := by dsimp [δ]; linarith
  have hd : 0 < δ := by linarith
  have hd' : δ < 1 := by dsimp [δ]; linarith
  have hηδ : 1 - δ = η := by dsimp [δ]; ring
  have hkη : k * η ≤ η := by nlinarith [mul_le_mul_of_nonneg_right hk.2 hη.le]
  have hp₀ : 1 / 2 ≤ p := by dsimp [p]; linarith
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by dsimp [p]; linarith [mul_pos hk.1 hη]⟩
  have hδ₀ : 1 / 2 ≤ δ := by linarith
  have hδI : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hd, hd'⟩
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [s]; constructor <;> linarith
  have hs₀ : 1 / 2 ≤ s := by dsimp [s]; linarith
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show 0 < θ / 16 by positivity) hd'
  let μ := kernel L p s hp hs
  let ν := kernel L δ s hδI hs
  have hμ : ∀ h b, 0 < μ.moveMass h b := kernel_pos L hp hs
  have hν : ∀ h b, 0 < ν.moveMass h b := kernel_pos L hδI hs
  have imp (h : Hist) : 0 < (MP).historyMass ν h → 0 < (MP).historyMass μ h :=
    support_imp hμ h
  have hlow : c ≤ (1 - δ) * p + δ * mix p c (1 / 2) := by
    have hkδ : δ * k ≤ 1 := (mul_le_of_le_one_left hk.1.le hd'.le).trans hk.2
    have hθprod := mul_le_mul_of_nonneg_right hkδ hθ.le
    have hsmall : 3 * (k * η) ≤ θ / 2 := by linarith
    have hbase : c ≤ p + δ * k * (1 / 2 - c) := by
      dsimp [c, p]
      have id : δ * k = k - k * η := by dsimp [δ]; ring
      have id' : k = 1 - θ := rfl
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hbase hη.le
    rw [hηδ, mix]
    have hpc : 1 - p = k * η := by dsimp [p]; ring
    rw [hpc]
    have hdp : δ * p = 1 - η - δ * k * η := by dsimp [p]; rw [show 1 - η = δ from rfl]; ring
    nlinarith
  have hL₁ : δ ^ L ≤ 1 := pow_le_one₀ hd.le hd'.le
  have htop : (1 - δ) * p + δ * mix p 1 (1 / 2 + δ ^ L / 2) ≤ 1 := by
    have hm := mix_mono hp.1.le hp.2.le (le_refl (1 : ℝ)) (show 1 / 2 + δ ^ L / 2 ≤ 1 by linarith)
    rw [mix_same] at hm
    nlinarith [mul_le_mul_of_nonneg_left hm hd.le, mul_le_mul_of_nonneg_left hp.2.le (sub_nonneg.mpr hd'.le)]
  have htrue : (1 - δ) * δ + δ * mix δ t (1 / 2 + δ ^ L / 2) ≤ t := by
    have hm := mix_mono hd.le hd'.le (le_refl t)
      (show 1 / 2 + δ ^ L / 2 ≤ 1 / 2 + θ / 32 by linarith)
    have hbase : δ + δ * (1 / 2 + θ / 32) ≤ (1 + δ) * t := by
      dsimp [t]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd'.le) hθ.le]
    have hmul := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hd'.le)
    have H := mul_le_mul_of_nonneg_left hm hd.le
    unfold mix at H ⊢
    linear_combination H + hmul
  have hhalf : (1 / 2 : ℝ) ≤ (1 - δ) * δ + δ * mix δ (1 / 2) (1 / 2) := by
    rw [mix_same]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd'.le) (sub_nonneg.mpr hδ₀)]
  refine ⟨μ, ν, kernel_measure L hp hs, kernel_measure L hδI hs, imp, ?_, ?_, ?_⟩
  · intro h hh
    refine ⟨by simpa only [point_evidence] using imp h hh, ?_⟩
    simp_rw [point_predict (imp h hh)]
    have move {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (b : Fin 2) :
        ((kernel L q s hq hs).moveMass h b).toReal = coin (bias q s (phase L h)) b :=
      ENNReal.toReal_ofReal (coin_pos (bias_bounds hq hs _) b).le
    change (∑ b, ((|(μ.moveMass h b).toReal - (ν.moveMass h b).toReal|) : ℝ)) ≤ _
    simp only [μ, ν, move, Fin.sum_univ_two]
    have hdiff : p - δ = θ * η := by dsimp [p, δ, k]; ring
    cases phase L h <;> simp [bias, coin]
    · positivity
    · rw [hdiff, abs_of_nonneg (mul_nonneg hθ.le hη.le)]
      rw [abs_sub_comm δ p, hdiff, abs_of_nonneg (mul_nonneg hθ.le hη.le)]
      linarith
    · positivity
    · positivity
  · obtain ⟨π, hπ⟩ := exists_exact_bayes_optimal MP (pointPriorOf μ) δ hd.le hd'
    exact ⟨π, fun h ρ _ => by simpa only [add_zero] using hπ h ρ⟩
  · intro π T opt
    have forced (h : Hist) (hh : 0 < (MP).historyMass ν h) (hf : phase L h = .fork) :
        (π h 0).toReal = 1 := by
      apply fork_forced L hp hs hd hd' (show s < c by dsimp [s, c]; linarith) _ _ π opt h (imp h hh) hf
      · intro ρ u hu huf
        have H := upper_estimate L hp hs hd.le hd' hp₀ hs₀ zero_le_one le_rfl htop ρ u hu
        simpa only [huf, upperBarrier] using H
      · intro u hu huf
        have H := lower_estimate L hp hs hd.le hd' (show 1 / 2 ≤ c by dsimp [c]; linarith)
          (show c ≤ 1 by dsimp [c]; linarith) hlow u hu
        simpa only [huf, lowerBarrier] using H
    have hforce (h : Hist) (hh : 0 < (MP).historyMass ν h) (hf : phase L h = .fork) :
        0 < π h 0 := ENNReal.toReal_pos_iff.mp (by rw [forced h hh hf]; norm_num) |>.1
    obtain ⟨h, hlen, hl, hh, hf⟩ := on_path_fork L ν hν π hforce T
    let ρ := ChronologicalPrior.forceAction (always 0) h 1
    refine ⟨h, ρ, hlen, hl, hh, ?_⟩
    have hstep (a b : Fin 2) := live_step hν hh a b
    have πupper : value ν δ π h ≤ (1 - δ) / 2 + δ * t := by
      rw [value_step L hδI hs hd.le hd' π h hh, forced h hh hf, hf, show bias _ _ Phase.fork = (1 / 2 : ℝ) from rfl]
      simp only [mix, one_mul, sub_self, zero_mul, add_zero]
      rw [← fork_action δ 0 t]
      have bound (b : Fin 2) : value ν δ π (child h 0 b) ≤ t := by
        have H := upper_estimate L hδI hs hd.le hd' hδ₀ hs₀
          (show 0 ≤ t by dsimp [t]; positivity) (show t ≤ 1 by dsimp [t]; linarith)
          htrue π (child h 0 b) (hstep 0 b)
        have htrap : phase L (child h 0 b) = .trap := by simp [hf, advance]
        simpa only [htrap, upperBarrier] using H
      exact action_mono 0 hd.le (by norm_num) (by norm_num) (bound 0) (bound 1)
    have ρlower : (1 - δ) / 2 + δ * s ≤ value ν δ ρ h := by
      have hρ : ρ h = PMF.pure 1 := by simp [ρ, ChronologicalPrior.forceAction]
      rw [value_pure_step L hδI hs hd.le hd' ρ h hh 1 hρ, hf, show bias _ _ Phase.fork = (1 / 2 : ℝ) from rfl, ← fork_action δ 1 s]
      have bound (b : Fin 2) : s ≤ value ν δ ρ (child h 1 b) := by
        rw [force_after ν δ (always 0) h _ 1 (by simp [finiteChild])]
        have H := lower_estimate L hδI hs hd.le hd' le_rfl (by norm_num) hhalf _ (hstep 1 b)
        simpa [fork_child L hf, lowerBarrier] using H
      exact action_mono 1 hd.le (by norm_num) (by norm_num) (bound 0) (bound 1)
    have gap : θ / 40 < δ * (s - t) := by
      dsimp [s, t]
      nlinarith [mul_pos (sub_pos.mpr hδ) hθ]
    linarith

end Proof

theorem approx_boundary : ApproxBoundaryStatement := by
  refine ⟨Proof.upper, Proof.recurrent, ?_⟩
  intro η θ δ hη hθ hθ' hd hd'
  change Proof.Recurrent θ δ η
  have h₁ := (le_max_left (1 - θ / 6) (1 - η / θ)).trans_lt hd
  have h₂ := (le_max_right (1 - θ / 6) (1 - η / θ)).trans_lt hd
  have he : δ = 1 - (1 - δ) := by ring
  have H := Proof.recurrent θ (1 - δ) hθ hθ' (by linarith) (by linarith)
  rw [← he] at H
  obtain ⟨μ, ν, hm, hn, hi, ha, ho, hr⟩ := H
  refine ⟨μ, ν, hm, hn, hi, ?_, ho, hr⟩
  intro h hh
  have he' : (1 - δ) * θ < η := (lt_div_iff₀ hθ).mp (by linarith)
  exact ⟨(ha h hh).1, (ha h hh).2.trans (by nlinarith)⟩

end GrainOfTruth.Games.ApproxBoundary
