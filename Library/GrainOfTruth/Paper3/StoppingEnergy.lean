import Library.GrainOfTruth.Paper3.ActualPlaySharp
import Library.GrainOfTruth.Paper3.FairResponse
import Library.GrainOfTruth.Paper3.MergeN

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

namespace Paper3.StoppingEnergy

/-- `GTWO` (Paper 3 continuation, target G2: stronger patience dependence), matching pennies.
Measure prior `P` dominating the measure kernel `ν` with constant `w`, ANY row policy `π`,
`0 ≤ δ < 1`, `b = 1 − δ`, `D = simGap P ν π δ` (played-value prediction gap
`|V_P(π;h) − V_ν(π;h)|`).
(i) Stopping-time energy bound: `E Σ_{t<k} D(H_t)² ≤ ln(1/w) / (2b)` at every horizon (improves the
    `b⁻²` obtained from the TV recursion `D ≤ d + δ E D` to `b⁻¹`).
(ii) F with the improved constant: if moreover `ν` is the threshold-`1/2` opponent of `π` and `π` is
    on-path `ε`-optimal under `P` (any `ε`), then
    `E Σ_{t<k} [b·|ν(1|H_t) − 1/2| − ε]_+² ≤ (b² + b⁻¹)·ln(1/w)`;
(iii) at `ε = 0`: `E Σ_{t<k} (ν(1|H_t) − 1/2)² ≤ (1 + b⁻³)·ln(1/w)`. -/
def G2Statement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (w : ℝ≥0∞) (δ : ℝ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame matchingPenniesGame P ν w →
    0 ≤ δ → δ < 1 →
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        (fun h => GrainOfTruth.Games.ActualPlayLocal.simGap P ν π δ h ^ 2) k [] ≤
      Real.log (1 / w.toReal) / (2 * (1 - δ))) ∧
    (GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν → ∀ ε : ℝ,
      EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
      (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
          (fun h => (max 0 ((1 - δ) * |(ν.moveMass h 1).toReal - 1 / 2| - ε)) ^ 2) k [] ≤
        ((1 - δ) ^ 2 + 1 / (1 - δ)) * Real.log (1 / w.toReal)) ∧
      (ε = 0 → ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
          (fun h => ((ν.moveMass h 1).toReal - 1 / 2) ^ 2) k [] ≤
        (1 + 1 / (1 - δ) ^ 3) * Real.log (1 / w.toReal)))

namespace Proof

open GrainOfTruth.Games ActualPlayLocal ActualPlayCount
open GrainOfTruth.Games.ApproxBoundary (pointPriorOf)
open RewardableZeroCounterGame Filter
open scoped Topology
open GrainOfTruth.Games.ApproxBoundary.Proof
  (point_evidence point_predict predict_sum trunc trunc_step trunc_tendsto tv mass_step)
open GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof
  (average bellman normalized_bounds uniform uniform_value child_pos move_finite)

local notation "MP" => matchingPenniesGame
local notation "child" => finiteChild matchingPenniesGame
local notation "Hist" => History (Fin 2) (Fin 2)
local notation "Pol" => Policy (Fin 2) (Fin 2)
local notation "Prior" => FiniteSemimeasurePrior 2 2

variable {Index : Type} {P : Prior Index}
variable {ν : FiniteOpponentSemimeasure 2 2} {π : Pol} {δ : ℝ}

private noncomputable def conditional (P : Prior Index) (π : Pol) (h : Hist)
    (a b : Fin 2) : ℝ := (π h a).toReal * (MP).predictReal P h b

private theorem conditional_sum (P : Prior Index) (π : Pol) (h : Hist)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (he : 0 < (MP).evidence P h) :
    ∑ a, ∑ b, conditional P π h a b = 1 := by
  simp only [conditional, ← Finset.mul_sum, predict_sum hm h he, mul_one,
    finite_policy_toReal_sum]

private abbrev Outcome : ℕ → Type
  | 0 => Unit
  | k + 1 => (Fin 2 × Fin 2) × Option (Outcome k)

private instance outcomeFintype (k : ℕ) : Fintype (Outcome k) := by
  induction k with
  | zero => change Fintype Unit; infer_instance
  | succ k ih => change Fintype ((Fin 2 × Fin 2) × Option (Outcome k)); infer_instance

-- At the depth limit the cut outcome pays zero. A stop pays the current stage reward.
private noncomputable def outcomeReward : (k : ℕ) → Outcome k → ℝ
  | 0, _ => 0
  | _k + 1, (ab, none) => (MP).payoff ab.1 ab.2
  | k + 1, (_, some u) => outcomeReward k u

private noncomputable def stopped (P : Prior Index) (π : Pol) (δ : ℝ) :
    (k : ℕ) → Hist → Outcome k → ℝ
  | 0, _, _ => 1
  | _k + 1, h, (ab, none) => conditional P π h ab.1 ab.2 * (1 - δ)
  | k + 1, h, (ab, some u) =>
      conditional P π h ab.1 ab.2 * (δ * stopped P π δ k (child h ab.1 ab.2) u)

private theorem sum_outcome_succ (k : ℕ) (f : Outcome (k + 1) → ℝ) :
    ∑ u, f u = ∑ a : Fin 2, ∑ b : Fin 2, (f ((a, b), none) +
      ∑ u : Outcome k, f ((a, b), some u)) := by
  change (∑ u : (Fin 2 × Fin 2) × Option (Outcome k), f u) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_option]

private theorem stopped_nonneg (P : Prior Index) (π : Pol) (hd : 0 ≤ δ) (hd' : δ < 1)
    (k : ℕ) (h : Hist) (u : Outcome k) : 0 ≤ stopped P π δ k h u := by
  induction k generalizing h with
  | zero => exact zero_le_one
  | succ k ih =>
    obtain ⟨⟨a, b⟩, _ | u⟩ := u
    · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (sub_nonneg.mpr hd'.le)
    · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg hd (ih _ u))

private theorem reward_bounds (k : ℕ) (u : Outcome k) :
    0 ≤ outcomeReward k u ∧ outcomeReward k u ≤ 1 := by
  induction k with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ k ih =>
    obtain ⟨⟨a, b⟩, _ | u⟩ := u
    · by_cases hab : a = b <;> simp [outcomeReward, matchingPenniesGame, hab]
    · exact ih u

private theorem stopped_sum (P : Prior Index) (π : Pol) (δ : ℝ)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (k : ℕ) (h : Hist)
    (he : 0 < (MP).evidence P h) : ∑ u, stopped P π δ k h u = 1 := by
  induction k generalizing h with
  | zero => change (∑ _ : Unit, (1 : ℝ)) = 1; simp
  | succ k ih =>
    rw [sum_outcome_succ, ← conditional_sum P π h hm he]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [stopped, ← Finset.mul_sum, ← mul_add]
    rcases (show 0 ≤ conditional P π h a b from
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · have hq : 0 < (MP).predictReal P h b := pos_of_mul_pos_right hp ENNReal.toReal_nonneg
      rw [ih _ (child_pos P a he hq)]
      ring

private theorem stopped_reward (P : Prior Index) (π : Pol) (δ : ℝ) (k : ℕ) (h : Hist) :
    (∑ u, stopped P π δ k h u * outcomeReward k u) = trunc MP P π δ k h := by
  induction k generalizing h with
  | zero => simp [stopped, outcomeReward, trunc, finiteValue]
  | succ k ih =>
    rw [sum_outcome_succ, trunc_step]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [stopped, outcomeReward, conditional, mul_assoc, ← Finset.mul_sum, ← mul_add]
    rw [ih]

private noncomputable def divergence {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

private theorem pinsker_test {A : Type} [Fintype A] (p q f : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : ∑ i, p i = 1)
    (hqs : ∑ i, q i = 1) (hs : ∀ i, 0 < p i → 0 < q i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ((∑ i, p i * f i) - ∑ i, q i * f i) ^ 2 ≤ divergence p q / 2 := by
  let e := (Fintype.equivFin A).symm
  have hpin := MergeN.kl_merge_n.1 _ (p ∘ e) (q ∘ e) (fun i => hp _) (fun i => hq _)
    ((e.sum_comp p).trans hps) ((e.sum_comp q).trans hqs) (fun i => hs _)
  change ((1 / 2 : ℝ) * ∑ i, |p (e i) - q (e i)|) ^ 2 ≤
    (∑ i, p (e i) * Real.log (p (e i) / q (e i))) / 2 at hpin
  rw [e.sum_comp (fun i => |p i - q i|),
    e.sum_comp (fun i => p i * Real.log (p i / q i))] at hpin
  have ht := tv p q f ((1 / 2) * ∑ i, |p i - q i|) (hps.trans hqs.symm)
    (by ring_nf; exact le_rfl) hf
  rw [← sq_abs ((∑ i, p i * f i) - ∑ i, q i * f i)]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans hpin

private theorem log_branch {x y s t : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hxy : 0 < x → 0 < y) (hst : 0 < s → 0 < t) :
    (x * s) * Real.log ((x * s) / (y * t)) =
      s * (x * Real.log (x / y)) + x * (s * Real.log (s / t)) := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx]
  rcases hs.eq_or_lt with hs | hs
  · simp [← hs]
  rw [mul_div_mul_comm, Real.log_mul (div_pos hx (hxy hx)).ne' (div_pos hs (hst hs)).ne']
  ring

private theorem stop_branch {A : Type} [Fintype A] (p q : A → ℝ) {x y δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (hx : 0 ≤ x)
    (hxy : 0 < x → 0 < y)
    (hp : ∀ i, 0 ≤ p i) (hps : 0 < x → ∑ i, p i = 1)
    (hs : 0 < x → ∀ i, 0 < p i → 0 < q i) :
    (x * (1 - δ)) * Real.log ((x * (1 - δ)) / (y * (1 - δ))) +
      (∑ i, (x * (δ * p i)) * Real.log ((x * (δ * p i)) / (y * (δ * q i)))) =
      x * Real.log (x / y) + δ * (x * divergence p q) := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx]
  rw [log_branch hx.le (sub_nonneg.mpr hd'.le) hxy (fun h => h)]
  simp only [div_self (sub_pos.mpr hd').ne', Real.log_one, mul_zero, add_zero]
  have hterm (i : A) :
      (x * (δ * p i)) * Real.log ((x * (δ * p i)) / (y * (δ * q i))) =
        (δ * p i) * (x * Real.log (x / y)) + x * (δ * (p i * Real.log (p i / q i))) := by
    rw [log_branch hx.le (mul_nonneg hd (hp i)) hxy
      (fun hi => mul_pos (pos_of_mul_pos_left hi (hp i)) (hs hx i (pos_of_mul_pos_right hi hd))),
      log_branch hd (hp i) (fun h => h) (hs hx i)]
    by_cases hz : δ = 0
    · simp [hz]
    · simp [div_self hz, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hps hx,
    mul_one, ← Finset.mul_sum, ← Finset.mul_sum, divergence]
  ring

private theorem dom_evidence {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    {h : Hist} (hh : 0 < (MP).historyMass ν h) : 0 < (MP).evidence P h :=
  (ENNReal.mul_pos hdom.1.ne' hh.ne').trans_le (hdom.2 h)

private theorem true_evidence {h : Hist} (hh : 0 < (MP).historyMass ν h) :
    0 < (MP).evidence (pointPriorOf ν) h := by simpa only [point_evidence] using hh

private noncomputable def stepWeight (ν : FiniteOpponentSemimeasure 2 2) (π : Pol)
    (h : Hist) (a b : Fin 2) : ℝ := (π h a).toReal * (ν.moveMass h b).toReal

private theorem true_weight {h : Hist} (hh : 0 < (MP).historyMass ν h) (a b : Fin 2) :
    conditional (pointPriorOf ν) π h a b = stepWeight ν π h a b := by
  rw [conditional, stepWeight, point_predict hh b]

private theorem true_child {h : Hist} (hh : 0 < (MP).historyMass ν h)
    {a b : Fin 2} (hx : 0 < stepWeight ν π h a b) :
    0 < (MP).historyMass ν (child h a b) := by
  have hb : 0 < (ν.moveMass h b).toReal := pos_of_mul_pos_right hx ENNReal.toReal_nonneg
  rw [mass_step]
  exact ENNReal.mul_pos hh.ne' (ENNReal.toReal_pos_iff.mp hb).1.ne'

private theorem step_support {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    {h : Hist} (hh : 0 < (MP).historyMass ν h) {a b : Fin 2}
    (hx : 0 < stepWeight ν π h a b) : 0 < conditional P π h a b := by
  have he := GrainOfTruth.Games.ZeroSumGen.Proof.evidence_real_pos
    (dom_evidence hdom (true_child hh hx))
  rw [← (finite_evidence_step MP P h a).1 b] at he
  exact mul_pos (pos_of_mul_pos_left hx ENNReal.toReal_nonneg)
    (pos_of_mul_pos_right he ENNReal.toReal_nonneg)

private theorem stopped_support {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    (hd : 0 ≤ δ) (k : ℕ) {h : Hist} (hh : 0 < (MP).historyMass ν h) (u : Outcome k)
    (hu : 0 < stopped (pointPriorOf ν) π δ k h u) : 0 < stopped P π δ k h u := by
  induction k generalizing h with
  | zero => exact zero_lt_one
  | succ k ih =>
    obtain ⟨⟨a, b⟩, _ | u⟩ := u
    · simp only [stopped, true_weight hh] at hu ⊢
      have hx : 0 < stepWeight ν π h a b := by
        rcases (show 0 ≤ stepWeight ν π h a b from
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
        · rw [← hz, zero_mul] at hu
          exact (lt_irrefl _ hu).elim
        · exact hp
      exact mul_pos (step_support hdom hh hx)
        (pos_of_mul_pos_right hu hx.le)
    · simp only [stopped, true_weight hh] at hu ⊢
      have hx : 0 < stepWeight ν π h a b := by
        rcases (show 0 ≤ stepWeight ν π h a b from
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
        · rw [← hz, zero_mul] at hu
          exact (lt_irrefl _ hu).elim
        · exact hp
      have hc := pos_of_mul_pos_right hu hx.le
      have hy := pos_of_mul_pos_right hc hd
      exact mul_pos (step_support hdom hh hx)
        (mul_pos (pos_of_mul_pos_left hc hy.le) (ih (true_child hh hx) u hy))

private noncomputable def expect (ν : FiniteOpponentSemimeasure 2 2) (π : Pol)
    (f : Hist → ℝ) (h : Hist) : ℝ :=
  ∑ a, ∑ b, stepWeight ν π h a b * f (child h a b)

private noncomputable def stageKL (P : Prior Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Pol) (h : Hist) : ℝ :=
  ∑ a, ∑ b, stepWeight ν π h a b *
    Real.log (stepWeight ν π h a b / conditional P π h a b)

private noncomputable def discountedKL (P : Prior Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Pol) (δ : ℝ) : ℕ → Hist → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun h => stageKL P ν π h + δ * expect ν π (discountedKL P ν π δ k) h

private theorem stopped_kl {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    (hν : IsMeasureKernel ν) (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ)
    (h : Hist) (hh : 0 < (MP).historyMass ν h) :
    divergence (stopped (pointPriorOf ν) π δ k h) (stopped P π δ k h) =
      discountedKL P ν π δ k h := by
  induction k generalizing h with
  | zero =>
    change (∑ _ : Unit, (1 : ℝ) * Real.log (1 / 1)) = 0
    simp
  | succ k ih =>
    rw [divergence, sum_outcome_succ]
    change _ = stageKL P ν π h + δ * expect ν π (discountedKL P ν π δ k) h
    unfold stageKL expect
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, stopped, true_weight hh]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    let u := child h a b
    have hnon : 0 ≤ stepWeight ν π h a b :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [stop_branch (stopped (pointPriorOf ν) π δ k u) (stopped P π δ k u)
      hd hd' hnon (step_support hdom hh) (stopped_nonneg _ _ hd hd' k u)
      (fun hx => stopped_sum _ _ _ (fun _ => hν) k u (true_evidence (true_child hh hx)))
      (fun hx => stopped_support hdom hd k (true_child hh hx))]
    rcases hnon.eq_or_lt with hz | hp
    · simp [← hz]
    · rw [ih _ (true_child hh hp)]

private theorem trunc_gap {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ) (h : Hist) (hh : 0 < (MP).historyMass ν h) :
    (trunc MP P π δ k h - trunc MP (pointPriorOf ν) π δ k h) ^ 2 ≤
      discountedKL P ν π δ k h / 2 := by
  have hp := pinsker_test (stopped (pointPriorOf ν) π δ k h) (stopped P π δ k h)
    (outcomeReward k) (stopped_nonneg _ _ hd hd' k h) (stopped_nonneg _ _ hd hd' k h)
    (stopped_sum _ _ _ (fun _ => hν) k h (true_evidence hh))
    (stopped_sum _ _ _ hP k h (dom_evidence hdom hh)) (stopped_support hdom hd k hh)
    (reward_bounds k)
  rw [stopped_reward, stopped_reward, stopped_kl hdom hν hd hd' k h hh] at hp
  convert hp using 1
  ring

private theorem expect_mono {f g : Hist → ℝ} {h : Hist}
    (hle : ∀ a b, 0 < stepWeight ν π h a b → f (child h a b) ≤ g (child h a b)) :
    expect ν π f h ≤ expect ν π g h := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rcases (show 0 ≤ stepWeight ν π h a b from
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (hle a b hp) hp.le

private theorem path_mono {Good : Hist → Prop}
    (hchild : ∀ h a b, Good h → 0 < stepWeight ν π h a b → Good (child h a b))
    {f g : Hist → ℝ} (hle : ∀ h, Good h → f h ≤ g h) (k : ℕ) (h : Hist) (hh : Good h) :
    pathSum MP ν π f k h ≤ pathSum MP ν π g k h := by
  induction k generalizing h with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_le_add (hle h hh) (expect_mono fun a b hp => ih _ (hchild h a b hh hp))

private theorem expect_linear (c d : ℝ) (f g : Hist → ℝ) (h : Hist) :
    expect ν π (fun j => c * f j + d * g j) h =
      c * expect ν π f h + d * expect ν π g h := by
  simp only [expect, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem path_linear (c d : ℝ) (f g : Hist → ℝ) (k : ℕ) (h : Hist) :
    pathSum MP ν π (fun j => c * f j + d * g j) k h =
      c * pathSum MP ν π f k h + d * pathSum MP ν π g k h := by
  induction k generalizing h with
  | zero => simp [pathSum]
  | succ k ih =>
    change c * f h + d * g h +
        expect ν π (pathSum MP ν π (fun j => c * f j + d * g j) k) h =
      c * (f h + expect ν π (pathSum MP ν π f k) h) +
        d * (g h + expect ν π (pathSum MP ν π g k) h)
    rw [funext ih, expect_linear]
    ring

private theorem path_scale (c : ℝ) (f : Hist → ℝ) (k : ℕ) (h : Hist) :
    pathSum MP ν π (fun j => c * f j) k h = c * pathSum MP ν π f k h := by
  simpa only [zero_mul, add_zero] using path_linear (ν := ν) (π := π) c 0 f f k h

private theorem path_expect (f : Hist → ℝ) (k : ℕ) (h : Hist) :
    pathSum MP ν π (expect ν π f) k h = expect ν π (pathSum MP ν π f k) h := by
  induction k generalizing h with
  | zero => simp [expect, pathSum]
  | succ k ih =>
    change expect ν π f h + expect ν π (pathSum MP ν π (expect ν π f) k) h =
      expect ν π (fun j => f j + expect ν π (pathSum MP ν π f k) j) h
    rw [funext ih]
    simpa only [one_mul] using
      (expect_linear (ν := ν) (π := π) 1 1 f (expect ν π (pathSum MP ν π f k)) h).symm

private theorem path_tendsto {f : ℕ → Hist → ℝ} {g : Hist → ℝ}
    (hf : ∀ h, Tendsto (fun n => f n h) atTop (nhds (g h))) (k : ℕ) (h : Hist) :
    Tendsto (fun n => pathSum MP ν π (f n) k h) atTop (nhds (pathSum MP ν π g k h)) := by
  induction k generalizing h with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    refine (hf h).add ?_
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (ih (child h a b)).const_mul _

private noncomputable def potential (P : Prior Index) (ν : FiniteOpponentSemimeasure 2 2)
    (w : ℝ≥0∞) (h : Hist) : ℝ :=
  Real.log (evidenceReal MP P h / (w.toReal * ((MP).historyMass ν h).toReal))

private theorem true_mass_pos {h : Hist} (hh : 0 < (MP).historyMass ν h) :
    0 < ((MP).historyMass ν h).toReal :=
  ENNReal.toReal_pos hh.ne' ((finite_historyMass_le_one MP ν h).trans_lt ENNReal.one_lt_top).ne

private theorem potential_nonneg {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    {h : Hist} (hh : 0 < (MP).historyMass ν h) : 0 ≤ potential P ν w h :=
  Real.log_nonneg ((le_div_iff₀ (mul_pos
    (GrainOfTruth.Games.ZeroSumGen.Proof.kernel_dom_pos hdom) (true_mass_pos hh))).2
      (by simpa using GrainOfTruth.Games.ZeroSumGen.Proof.kernel_dom_real hdom h))

private theorem potential_step {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    (hν : IsMeasureKernel ν) (h : Hist) (hh : 0 < (MP).historyMass ν h) :
    stageKL P ν π h + expect ν π (potential P ν w) h = potential P ν w h := by
  have hw := GrainOfTruth.Games.ZeroSumGen.Proof.kernel_dom_pos hdom
  have he := GrainOfTruth.Games.ZeroSumGen.Proof.evidence_real_pos (dom_evidence hdom hh)
  have heach (a b : Fin 2) (hx : 0 < stepWeight ν π h a b) :
      Real.log (stepWeight ν π h a b / conditional P π h a b) +
        potential P ν w (child h a b) = potential P ν w h := by
    have hr : 0 < (π h a).toReal := pos_of_mul_pos_left hx ENNReal.toReal_nonneg
    have hp : 0 < (ν.moveMass h b).toReal := pos_of_mul_pos_right hx ENNReal.toReal_nonneg
    have hq : 0 < (MP).predictReal P h b :=
      pos_of_mul_pos_right (step_support hdom hh hx) ENNReal.toReal_nonneg
    rw [stepWeight, conditional, mul_div_mul_left _ _ hr.ne']
    unfold potential
    rw [← (finite_evidence_step MP P h a).1 b, mass_step, ENNReal.toReal_mul,
      ← Real.log_mul (div_pos hp hq).ne'
        (div_pos (mul_pos he hq) (mul_pos hw (mul_pos (true_mass_pos hh) hp))).ne']
    congr 1
    field_simp [hw.ne', (true_mass_pos hh).ne', hp.ne', hq.ne']
  have htotal : ∑ a, ∑ b, stepWeight ν π h a b = 1 := by
    simp_rw [← true_weight hh]
    exact conditional_sum _ _ _ (fun _ => hν) (true_evidence hh)
  unfold stageKL expect
  simp only [← Finset.sum_add_distrib, ← mul_add]
  calc
    _ = ∑ a, ∑ b, stepWeight ν π h a b * potential P ν w h := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rcases (show 0 ≤ stepWeight ν π h a b from
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [heach a b hp]
    _ = _ := by simp only [← Finset.sum_mul, htotal, one_mul]

private theorem kl_budget {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    (hν : IsMeasureKernel ν) (k : ℕ) (h : Hist) (hh : 0 < (MP).historyMass ν h) :
    pathSum MP ν π (stageKL P ν π) k h ≤ potential P ν w h := by
  induction k generalizing h with
  | zero => exact potential_nonneg hdom hh
  | succ k ih =>
    change stageKL P ν π h + expect ν π (pathSum MP ν π (stageKL P ν π) k) h ≤ _
    have hnext : expect ν π (pathSum MP ν π (stageKL P ν π) k) h ≤
        expect ν π (potential P ν w) h := by
      exact expect_mono (ν := ν) (π := π) (h := h)
        (f := pathSum MP ν π (stageKL P ν π) k) (g := potential P ν w)
        (fun a b hp => ih (child h a b) (true_child (π := π) (a := a) (b := b) hh hp))
    calc
      _ ≤ stageKL P ν π h + expect ν π (potential P ν w) h :=
        add_le_add le_rfl hnext
      _ = potential P ν w h := potential_step (π := π) hdom hν h hh

private theorem nil_mass (ν : FiniteOpponentSemimeasure 2 2) : (MP).historyMass ν [] = 1 := by
  simp [historyMass]

private theorem nil_potential {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w) :
    potential P ν w [] ≤ Real.log (1 / w.toReal) := by
  have hw := GrainOfTruth.Games.ZeroSumGen.Proof.kernel_dom_pos hdom
  have he := GrainOfTruth.Games.ZeroSumGen.Proof.evidence_real_pos
    (dom_evidence hdom (h := []) (by simp [nil_mass]))
  simp only [potential, nil_mass, ENNReal.toReal_one, mul_one]
  exact Real.log_le_log (div_pos he hw)
    (div_le_div_of_nonneg_right
      (GrainOfTruth.Games.ZeroSumGen.Proof.evidence_real_le []) hw.le)

private theorem simulation_energy {w : ℝ≥0∞} (hdom : DominatesKernelGame MP P ν w)
    (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ) :
    pathSum MP ν π (fun h => simGap P ν π δ h ^ 2) k [] ≤
      Real.log (1 / w.toReal) / (2 * (1 - δ)) := by
  let L := Real.log (1 / w.toReal)
  let K := discountedKL P ν π δ
  have hh : 0 < (MP).historyMass ν [] := by simp [nil_mass]
  have hL : 0 ≤ L := (potential_nonneg hdom hh).trans (nil_potential hdom)
  have hb : 0 < 1 - δ := sub_pos.mpr hd'
  have hK (n : ℕ) (h : Hist) (hh : 0 < (MP).historyMass ν h) : 0 ≤ K n h := by
    have ht := trunc_gap (π := π) hdom hν hP hd hd' n h hh
    change _ ≤ K n h / 2 at ht
    linarith only [ht, sq_nonneg (trunc MP P π δ n h - trunc MP (pointPriorOf ν) π δ n h)]
  -- Moving the expectation through the path sum shifts the starting time by one.
  -- Each shifted path sum can still use the same uniform KL budget.
  have hbulk (n j : ℕ) : pathSum MP ν π (K n) j [] ≤ L / (1 - δ) := by
    induction n generalizing j with
    | zero =>
      have hz (h : Hist) (j : ℕ) : pathSum MP ν π (K 0) j h = 0 := by
        induction j generalizing h with
        | zero => rfl
        | succ j ih =>
          change K 0 h + expect ν π (pathSum MP ν π (K 0) j) h = 0
          rw [funext ih]
          simp [K, discountedKL, expect]
      rw [hz]
      exact div_nonneg hL hb.le
    | succ n ih =>
      change pathSum MP ν π (fun h => stageKL P ν π h + δ * expect ν π (K n) h) j [] ≤ _
      have hlin := path_linear (ν := ν) (π := π) 1 δ (stageKL P ν π)
        (expect ν π (K n)) j []
      simp only [one_mul] at hlin
      rw [hlin, path_expect]
      have htail : expect ν π (pathSum MP ν π (K n) j) [] ≤
          pathSum MP ν π (K n) (j + 1) [] :=
        le_add_of_nonneg_left (hK n [] hh)
      have hbase := (kl_budget (π := π) hdom hν j [] hh).trans (nil_potential hdom)
      calc
        _ ≤ L + δ * (L / (1 - δ)) :=
          add_le_add hbase (mul_le_mul_of_nonneg_left (htail.trans (ih (j + 1))) hd)
        _ = _ := by field_simp [hb.ne']; ring
  -- At a fixed outer horizon, the path sum is a finite sum of truncation gaps.
  have hfinite (n : ℕ) :
      pathSum MP ν π (fun h => (trunc MP P π δ n h -
        trunc MP (pointPriorOf ν) π δ n h) ^ 2) k [] ≤ L / (2 * (1 - δ)) := by
    calc
      _ ≤ pathSum MP ν π (fun h => (1 / 2) * K n h) k [] := by
        refine path_mono (Good := fun h => 0 < (MP).historyMass ν h)
          (fun h a b hgood hp => true_child hgood hp) (fun h hgood => ?_) k [] hh
        simpa [div_eq_mul_inv, mul_comm] using trunc_gap (π := π) hdom hν hP hd hd' n h hgood
      _ = (1 / 2) * pathSum MP ν π (K n) k [] := path_scale _ _ _ _
      _ ≤ (1 / 2) * (L / (1 - δ)) :=
        mul_le_mul_of_nonneg_left (hbulk n k) (by norm_num)
      _ = _ := by rw [div_mul_eq_div_div]; ring
  apply le_of_tendsto (path_tendsto (ν := ν) (π := π) (f := fun n h =>
    (trunc MP P π δ n h - trunc MP (pointPriorOf ν) π δ n h) ^ 2) (g := fun h =>
    simGap P ν π δ h ^ 2) ?_ k []) (Eventually.of_forall hfinite)
  intro h
  simpa only [simGap, sq_abs] using
    ((trunc_tendsto (G := MP) (P := P) π hd hd' h).sub
      (trunc_tendsto (G := MP) (P := pointPriorOf ν) π hd hd' h)).pow 2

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

private theorem mergeSqSum_eq_pathSum {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (ν : FiniteOpponentSemimeasure 2 2) (π : Policy (Fin 2) (Fin 2))
    (k : ℕ) (h : History (Fin 2) (Fin 2)) :
    ActualPlayMerge.mergeSqSum matchingPenniesGame P ν π k h =
      ActualPlayCount.pathSum matchingPenniesGame ν π
        (fun h => ActualPlayLocal.tvPred matchingPenniesGame P ν h ^ 2) k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
      simp only [ActualPlayMerge.mergeSqSum, ActualPlayCount.pathSum, ih]
      rfl

private theorem deviation_lower (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) (he : 0 < (MP).evidence P h) (a : Fin 2) :
    (1 - δ) * (MP).predictReal P h a + δ / 2 ≤
      (MP).normalizedValue P (ChronologicalPrior.forceAction uniform h a) δ h := by
  open GrainOfTruth.Games.ZeroSumGen.Proof in
  have hforce := force_lower (G := MP) (P := P) (uniform []) (c := 1 / 2) (floor := 1)
    hd hd' hm (fun b => by
      fin_cases b <;> norm_num [avg, row, uniform, matchingPenniesGame, Fin.sum_univ_two]) h he a a
    (by simp [matchingPenniesGame])
  have hpolicy : (fun _ : Hist => uniform []) = uniform := rfl
  simpa only [hpolicy, mul_one, ← mul_div_assoc] using hforce

private theorem prove : G2Statement := by
  intro Index P ν π w δ hν hP hdom hd hd'
  have hD := simulation_energy (π := π) hdom hν hP hd hd'
  refine ⟨hD, ?_⟩
  intro ht ε hopt
  let Good (h : Hist) := 0 < π.historyMass h ∧ 0 < (MP).historyMass ν h
  have hroot : Good [] := by simp [Good, Policy.historyMass, nil_mass]
  have hclosed (h : Hist) (a b : Fin 2) (hh : Good h) (hp : 0 < stepWeight ν π h a b) :
      Good (child h a b) := by
    refine ⟨?_, true_child hh.2 hp⟩
    rw [GrainOfTruth.Games.ZeroSumGen.Proof.policy_step]
    have ha : 0 < (π h a).toReal := pos_of_mul_pos_left hp ENNReal.toReal_nonneg
    exact ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
  let d := tvPred MP P ν
  let D := simGap P ν π δ
  let b := 1 - δ
  have hb : 0 < b := sub_pos.mpr hd'
  let f (h : Hist) := max 0 (b * |(ν.moveMass h 1).toReal - 1 / 2| - ε)
  let L := Real.log (1 / w.toReal)
  have hbudget (k : ℕ) : pathSum MP ν π (fun h => d h ^ 2) k [] ≤ L / 2 := by
    change pathSum MP ν π (fun h => tvPred MP P ν h ^ 2) k [] ≤ L / 2
    rw [← mergeSqSum_eq_pathSum P ν π k []]
    exact (MergeN.kl_merge_n.2 2 2 MP Index P ν π w k hν hP hdom).2
  have hlocal (h : Hist) (hh : Good h) : f h ≤ b * d h + D h := by
    have he := dom_evidence hdom hh.2
    have hr := move_sum hν h
    have hq := predict_sum hP h he
    rw [Fin.sum_univ_two] at hq
    have hdiff : (ν.moveMass h 0).toReal - (MP).predictReal P h 0 =
        -((ν.moveMass h 1).toReal - (MP).predictReal P h 1) := by linarith
    have htv : d h = |(ν.moveMass h 1).toReal - (MP).predictReal P h 1| := by
      dsimp [d, tvPred]
      rw [Fin.sum_univ_two, hdiff, abs_neg]
      ring
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, (ν.moveMass h a).toReal =
        1 / 2 + |(ν.moveMass h 1).toReal - 1 / 2| := by
      by_cases hhalf : (1 / 2 : ℝ) ≤ (ν.moveMass h 1).toReal
      · exact ⟨1, by rw [abs_of_nonneg (sub_nonneg.mpr hhalf)]; ring⟩
      · exact ⟨0, by rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hhalf))]; linarith⟩
    have hpred (a : Fin 2) : (ν.moveMass h a).toReal - (MP).predictReal P h a ≤ d h := by
      fin_cases a
      · change (ν.moveMass h 0).toReal - (MP).predictReal P h 0 ≤ d h
        rw [hdiff, htv, ← abs_neg ((ν.moveMass h 1).toReal - (MP).predictReal P h 1)]
        exact le_abs_self _
      · change (ν.moveMass h 1).toReal - (MP).predictReal P h 1 ≤ d h
        rw [htv]
        exact le_abs_self _
    have hlower := mul_le_mul_of_nonneg_left (hpred a) hb.le
    rw [ha] at hlower
    have hdev := (deviation_lower hP hd hd' h he a).trans
      (hopt h (ChronologicalPrior.forceAction uniform h a) hh.1 he)
    have hcap := threshold_value hν ht hd hd' h
    have hgap := le_abs_self ((MP).normalizedValue P π δ h -
      (MP).normalizedValue (pointPriorOf ν) π δ h)
    change _ ≤ D h at hgap
    refine max_le (add_nonneg (mul_nonneg hb.le (htv ▸ abs_nonneg _)) (abs_nonneg _)) ?_
    have hsum : b * (1 / 2 : ℝ) + δ / 2 = 1 / 2 := by dsimp [b]; ring
    change b * (MP).predictReal P h a + δ / 2 ≤ _ at hdev
    linarith only [hlower, hdev, hcap, hgap, hsum]
  have hfirst (k : ℕ) : pathSum MP ν π (fun h => f h ^ 2) k [] ≤ (b ^ 2 + 1 / b) * L := by
    calc
      _ ≤ pathSum MP ν π (fun h => (2 * b ^ 2) * d h ^ 2 + 2 * D h ^ 2) k [] := by
        refine path_mono hclosed (fun h hh => ?_) k [] hroot
        refine (pow_le_pow_left₀ (le_max_left _ _) (hlocal h hh) 2).trans ?_
        nlinarith only [sq_nonneg (b * d h - D h)]
      _ = (2 * b ^ 2) * pathSum MP ν π (fun h => d h ^ 2) k [] +
          2 * pathSum MP ν π (fun h => D h ^ 2) k [] := path_linear _ _ _ _ _ _
      _ ≤ (2 * b ^ 2) * (L / 2) + 2 * (L / (2 * b)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hbudget k) (by positivity))
          (mul_le_mul_of_nonneg_left (hD k) (by norm_num))
      _ = _ := by field_simp [hb.ne']
  refine ⟨hfirst, ?_⟩
  intro hε k
  have hsq (h : Hist) : f h ^ 2 = b ^ 2 * ((ν.moveMass h 1).toReal - 1 / 2) ^ 2 := by
    dsimp [f]
    rw [hε, sub_zero, max_eq_right (mul_nonneg hb.le (abs_nonneg _)), mul_pow, sq_abs]
  have hk := hfirst k
  simp_rw [hsq] at hk
  rw [path_scale] at hk
  have hcoeff : b ^ 2 * ((1 + 1 / b ^ 3) * L) = (b ^ 2 + 1 / b) * L := by
    field_simp [hb.ne']
  rw [← hcoeff] at hk
  exact le_of_mul_le_mul_left hk (pow_pos hb 2)

end Proof

theorem stopping_energy : G2Statement := Proof.prove

end Paper3.StoppingEnergy
