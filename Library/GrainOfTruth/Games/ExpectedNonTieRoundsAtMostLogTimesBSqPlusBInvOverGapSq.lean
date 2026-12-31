import Library.GrainOfTruth.Paper3.ActualPlayTie

namespace GrainOfTruth.Games.ExpectedNonTieRoundsAtMostLogTimesBSqPlusBInvOverGapSq

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

namespace Aux_target

-- Finite Pinsker inequality from Paper3.MergeN.
def FinitePinskerStatement : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ), (∀ b, 0 ≤ p b) → (∀ b, 0 ≤ q b) →
    ∑ b, p b = 1 → ∑ b, q b = 1 → (∀ b, 0 < p b → 0 < q b) →
    ((1 / 2) * ∑ b, |p b - q b|) ^ 2 ≤ (∑ b, p b * Real.log (p b / q b)) / 2

private theorem sum_support {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (h : 0 < ∑ i ∈ s, p i) : 0 < ∑ i ∈ s, q i := by
  apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hq i)
  intro heq
  have hqzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hq i).mp heq.symm
  have hpzero : ∀ i ∈ s, p i = 0 := by
    intro i hi
    apply le_antisymm _ (hp i)
    exact le_of_not_gt fun hpi => (hs i hpi).ne' (hqzero i hi)
  have := Finset.sum_eq_zero hpzero
  linarith

private theorem log_sum {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i) :
    (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, p i * Real.log (p i / q i) := by
  let P := ∑ i ∈ s, p i
  let Q := ∑ i ∈ s, q i
  change P * Real.log (P / Q) ≤ _
  obtain hP | hP := (show 0 ≤ P from Finset.sum_nonneg fun i _ => hp i).eq_or_lt
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hP.symm
    rw [← hP, zero_mul, Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])]
  have hQ : 0 < Q := sum_support s p q hp hq hs hP
  -- The linear lower bounds sum to zero after normalizing by P / Q.
  have hterm (i : ι) : p i - (P / Q) * q i ≤
      p i * (Real.log (p i / q i) - Real.log (P / Q)) := by
    obtain hi | hi := (hp i).eq_or_lt
    · simpa [← hi] using (mul_nonneg (div_nonneg hP.le hQ.le) (hq i))
    have hj := hs i hi
    have h := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos (div_pos hi hj) (div_pos hP hQ))) hi.le
    rw [Real.log_div (div_pos hi hj).ne' (div_pos hP hQ).ne'] at h
    convert h using 1
    field_simp [hi.ne', hj.ne', hP.ne', hQ.ne']
  have h := Finset.sum_le_sum fun i (_ : i ∈ s) => hterm i
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  change P - (P / Q) * Q ≤ (∑ i ∈ s, p i * Real.log (p i / q i)) -
    P * Real.log (P / Q) at h
  rw [div_mul_cancel₀ _ hQ.ne', sub_self] at h
  exact sub_nonneg.mp h

-- The binary merging proof in ActualPlayMerge uses this Bernoulli argument.
private theorem weighted_log_div (x y : ℝ) (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_div hx hy, mul_sub]

private noncomputable def bernoulliKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

private theorem sub_le_weighted_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  obtain rfl | hx := hx.eq_or_lt
  · simpa using hy.le
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [Real.log_div hy.ne' hx.ne',
      show x * (y / x - 1) = y - x by field_simp [hx.ne']] at h
    rw [weighted_log_div x y hy.ne']
    linarith

private theorem log_ratio_lower {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    2 * (x - y) / (x + y) ≤ Real.log (x / y) := by
  have h := Real.le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hy.le)
  rw [show 1 + (x - y) / y = x / y by field_simp [hy.ne']; ring] at h
  convert h using 1
  field_simp [hy.ne', (show 0 < x + y by linarith).ne']
  ring

private noncomputable def logOdds (x : ℝ) : ℝ := Real.log x - Real.log (1 - x)

private theorem logOdds_lower {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hxy : y ≤ x) :
    4 * (x - y) ≤ logOdds x - logOdds y := by
  have hs : 0 < x + y := add_pos hx.1 hy.1
  have ht : 0 < 2 - (x + y) := by linarith [hx.2, hy.2]
  have hu : 0 < 1 - x := sub_pos.mpr hx.2
  have hv : 0 < 1 - y := sub_pos.mpr hy.2
  have h₀ := log_ratio_lower hy.1 hxy
  have h₁ := log_ratio_lower hu (sub_le_sub_left hxy 1)
  rw [Real.log_div hx.1.ne' hy.1.ne'] at h₀
  rw [Real.log_div hv.ne' hu.ne',
    show 1 - y - (1 - x) = x - y by ring,
    show 1 - y + (1 - x) = 2 - (x + y) by ring] at h₁
  calc
    4 * (x - y) ≤ 4 * (x - y) / ((x + y) * (2 - (x + y))) := by
      apply (le_div_iff₀ (mul_pos hs ht)).2
      exact mul_le_of_le_one_right (by linarith) (by nlinarith [sq_nonneg (x + y - 1)])
    _ = 2 * (x - y) / (x + y) + 2 * (x - y) / (2 - (x + y)) := by
      field_simp [hs.ne', ht.ne']
      ring
    _ ≤ logOdds x - logOdds y := by dsimp [logOdds]; linarith

-- Each midpoint split halves the gap between the quadratic coefficient and 2.
private theorem bernoulliKL_bisection (j : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (1 - (1 / 2 : ℝ) ^ j) * (p - q) ^ 2 ≤ bernoulliKL p q := by
  induction j generalizing p q with
  | zero =>
    have h₀ := sub_le_weighted_log_div hp.1 hq.1
    have h₁ := sub_le_weighted_log_div (sub_nonneg.mpr hp.2) (sub_pos.mpr hq.2)
    simp only [pow_zero, sub_self, mul_zero, zero_mul, bernoulliKL]
    linarith
  | succ j ih =>
    let r := (p + q) / 2
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [r]; linarith [hp.1, hq.1], by dsimp [r]; linarith [hp.2, hq.2]⟩
    have hpr := ih hp hr
    have hrq := ih (p := r) ⟨hr.1.le, hr.2.le⟩ hq
    have hsplit : bernoulliKL p q = bernoulliKL p r + bernoulliKL r q +
        (p - r) * (logOdds r - logOdds q) := by
      unfold bernoulliKL logOdds
      simp only [weighted_log_div _ _ hq.1.ne', weighted_log_div _ _ hr.1.ne',
        weighted_log_div _ _ (sub_pos.mpr hq.2).ne',
        weighted_log_div _ _ (sub_pos.mpr hr.2).ne']
      ring
    have hcross : 4 * (p - r) * (r - q) ≤ (p - r) * (logOdds r - logOdds q) := by
      by_cases h : q ≤ r
      · have hh := mul_le_mul_of_nonneg_left (logOdds_lower hr hq h)
          (show 0 ≤ p - r by dsimp [r] at h ⊢; linarith)
        linarith
      · have hh := mul_le_mul_of_nonneg_left (logOdds_lower hq hr (le_of_not_ge h))
          (show 0 ≤ r - p by dsimp [r] at h ⊢; linarith)
        linarith
    calc
      _ = 2 * (1 - (1 / 2 : ℝ) ^ j) * (p - r) ^ 2 +
          2 * (1 - (1 / 2 : ℝ) ^ j) * (r - q) ^ 2 + 4 * (p - r) * (r - q) := by
        rw [pow_succ]
        dsimp [r]
        ring
      _ ≤ _ := by rw [hsplit]; linarith

private theorem bernoulli_pinsker {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hs₀ : 0 < p → 0 < q) (hs₁ : 0 < 1 - p → 0 < 1 - q) :
    2 * (p - q) ^ 2 ≤ bernoulliKL p q := by
  obtain hq₀ | hq₀ := hq.1.lt_or_eq
  · obtain hq₁ | hq₁ := hq.2.lt_or_eq
    · have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
      have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim)).mul
          (tendsto_const_nhds (x := (p - q) ^ 2))
      apply le_of_tendsto (by simpa only [sub_zero, mul_one] using h)
      exact Filter.Eventually.of_forall fun j => bernoulliKL_bisection j hp ⟨hq₀, hq₁⟩
    · have heq : p = 1 := by
        by_contra h
        have := hs₁ (sub_pos.mpr (lt_of_le_of_ne hp.2 h))
        linarith
      simp [heq, hq₁, bernoulliKL]
  · have heq : p = 0 := by
      by_contra h
      have := hs₀ (lt_of_le_of_ne hp.1 (Ne.symm h))
      linarith
    simp [heq, ← hq₀, bernoulliKL]

private theorem finite_pinsker : FinitePinskerStatement := by
  classical
  intro n p q hp hq hps hqs hs
  let A : Finset (Fin n) := Finset.univ.filter fun i => q i ≤ p i
  let B : Finset (Fin n) := Finset.univ.filter fun i => ¬ q i ≤ p i
  have hsplit (f : Fin n → ℝ) : ∑ i ∈ A, f i + ∑ i ∈ B, f i = ∑ i, f i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i ≤ p i) f
  let x := ∑ i ∈ A, p i
  let y := ∑ i ∈ A, q i
  have hpB : ∑ i ∈ B, p i = 1 - x := by linarith [hsplit p]
  have hqB : ∑ i ∈ B, q i = 1 - y := by linarith [hsplit q]
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => hp i, ?_⟩
    exact sub_nonneg.mp (hpB ▸ Finset.sum_nonneg fun i (_ : i ∈ B) => hp i)
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => hq i, ?_⟩
    exact sub_nonneg.mp (hqB ▸ Finset.sum_nonneg fun i (_ : i ∈ B) => hq i)
  have hsA : 0 < x → 0 < y := sum_support A p q hp hq hs
  have hsB : 0 < 1 - x → 0 < 1 - y := by
    rw [← hpB, ← hqB]
    exact sum_support B p q hp hq hs
  have hA : (∑ i ∈ A, |p i - q i|) = x - y := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
  have hB : (∑ i ∈ B, |p i - q i|) = x - y := by
    calc
      _ = ∑ i ∈ B, (q i - p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (Finset.mem_filter.mp hi).2)), neg_sub]
      _ = _ := by rw [Finset.sum_sub_distrib, hqB, hpB]; ring
  have htv : (1 / 2 : ℝ) * (∑ i, |p i - q i|) = x - y := by
    rw [← hsplit (fun i => |p i - q i|), hA, hB]
    ring
  have hkA : x * Real.log (x / y) ≤ ∑ i ∈ A, p i * Real.log (p i / q i) :=
    log_sum A p q hp hq hs
  have hkB := log_sum B p q hp hq hs
  rw [hpB, hqB] at hkB
  have hk := add_le_add hkA hkB
  rw [hsplit] at hk
  have hb := bernoulli_pinsker hx hy hsA hsB
  unfold bernoulliKL at hb
  rw [htv]
  linarith

-- Discounted stopping and the simulation bound from Paper3.StoppingEnergy.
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
  have hpin := finite_pinsker _ (p ∘ e) (q ∘ e) (fun i => hp _) (fun i => hq _)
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

end Aux_target

open Aux_target ActualPlayCount ActualPlayLocal

/-- `GrainOfTruth.Games.ActualPlayTie.A3TieStatement` with `(1 - δ)⁻¹` in place of `1 / (1 - δ) ^ 2`
in the constant; the hypotheses and the counted quantity are unchanged. -/
theorem target :
    ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
      (π : Policy (Fin 2) (Fin 2)) (w : ℝ≥0∞) (δ ε : ℝ),
      IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
      DominatesKernelGame matchingPenniesGame P ν w →
      GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν →
      0 ≤ δ → δ < 1 → ε < (1 - δ) / 2 →
      EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
      ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
          ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
        Real.log (1 / w.toReal) * ((1 - δ) ^ 2 + (1 - δ)⁻¹) / ((1 - δ) / 2 - ε) ^ 2 := by
  intro Index P ν π w δ ε hν hP hdom ht hd hd' hε hopt k
  let Good (h : History (Fin 2) (Fin 2)) :=
    0 < π.historyMass h ∧ 0 < matchingPenniesGame.historyMass ν h
  have hroot : Good [] := by simp [Good, Policy.historyMass, nil_mass]
  have hclosed (h : History (Fin 2) (Fin 2)) (a b : Fin 2) (hh : Good h)
      (hp : 0 < stepWeight ν π h a b) : Good (finiteChild matchingPenniesGame h a b) := by
    refine ⟨?_, true_child hh.2 hp⟩
    rw [GrainOfTruth.Games.ZeroSumGen.Proof.policy_step]
    have ha : 0 < (π h a).toReal := pos_of_mul_pos_left hp ENNReal.toReal_nonneg
    exact ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
  let d := tvPred matchingPenniesGame P ν
  let D := simGap P ν π δ
  let b := 1 - δ
  let g := b / 2 - ε
  let L := Real.log (1 / w.toReal)
  have hb : 0 < b := sub_pos.mpr hd'
  have hg : 0 < g := sub_pos.mpr hε
  have hbudget : pathSum matchingPenniesGame ν π (fun h => d h ^ 2) k [] ≤ L / 2 := by
    rw [← mergeSqSum_eq_pathSum P ν π k []]
    exact (ActualPlayMerge.kl_merge 2 matchingPenniesGame Index P ν π w k hν hP hdom).2
  have hD := simulation_energy (π := π) hdom hν hP hd hd' k
  have hlocal := (actual_play_local Index P ν π δ hν hP hd hd').2 ht ε
  apply (le_div_iff₀ (pow_pos hg 2)).mpr
  rw [mul_comm, ← path_scale]
  calc
    _ ≤ pathSum matchingPenniesGame ν π (fun h => (2 * b ^ 2) * d h ^ 2 + 2 * D h ^ 2) k [] := by
      refine path_mono hclosed (fun h hh => ?_) k [] hroot
      by_cases hnt : (π h 1).toReal ≠ 1 / 2
      · rw [Set.indicator_of_mem (show h ∈ {j | (π j 1).toReal ≠ 1 / 2} from hnt), mul_one]
        have he := dom_evidence hdom hh.2
        have hgap : g ≤ b * d h + D h :=
          hlocal h hh.2 he (fun ρ => hopt h ρ hh.1 he) hnt
        refine (pow_le_pow_left₀ hg.le hgap 2).trans ?_
        nlinarith only [sq_nonneg (b * d h - D h)]
      · rw [Set.indicator_of_notMem (show h ∉ {j | (π j 1).toReal ≠ 1 / 2} from hnt), mul_zero]
        positivity
    _ = (2 * b ^ 2) * pathSum matchingPenniesGame ν π (fun h => d h ^ 2) k [] +
          2 * pathSum matchingPenniesGame ν π (fun h => D h ^ 2) k [] := path_linear _ _ _ _ _ _
    _ ≤ (2 * b ^ 2) * (L / 2) + 2 * (L / (2 * b)) :=
      add_le_add (mul_le_mul_of_nonneg_left hbudget (by positivity))
        (mul_le_mul_of_nonneg_left hD (by norm_num))
    _ = L * (b ^ 2 + b⁻¹) := by field_simp [hb.ne']

end GrainOfTruth.Games.ExpectedNonTieRoundsAtMostLogTimesBSqPlusBInvOverGapSq
