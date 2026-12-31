import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.ApproxBoundary
import Library.GrainOfTruth.Paper3.ZeroSumGen

/-! Packaged from `Library/got-batch17/KLMERGE/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `kl_merge`). Paper 3 directive. -/

namespace GrainOfTruth.Games.ActualPlayMerge

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ApproxBoundary
open GrainOfTruth.Games.ZeroSumGen

/-- Total-variation distance between the true next-column law `ν(·|h)` and the posterior
predictive `q_P(·|h)` (`predictReal`). -/
noncomputable def tvPred {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (h : History (Fin m) (Fin n)) : ℝ :=
  (1 / 2) * ∑ b : Fin n, |(ν.moveMass h b).toReal - G.predictReal P h b|

/-- Expected sum of squared one-step prediction TV errors over the next `k` rounds, starting at
history `h`, under the true process `π × ν`. -/
noncomputable def mergeSqSum {m n : ℕ} (G : RewardableZeroCounterGame m n) {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (π : Policy (Fin m) (Fin n)) : ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, h => tvPred G P ν h ^ 2 +
      ∑ a : Fin m, ∑ b : Fin n, (π h a).toReal * (ν.moveMass h b).toReal *
        mergeSqSum G P ν π k (finiteChild G h a b)

/-- `KLMERGE` (Paper 3, directive A3 step L3): finite-horizon KL/Pinsker merging bound for binary
opponent moves. If the measure prior `P` dominates the measure kernel `ν` with constant `w`, then for
every row policy `π` and horizon `k`:
(1) (conditional form) from every history `h` with positive `ν`-mass, the expected sum of squared
    one-step prediction TV errors along `π × ν` is at most `½·log(evidence(h) / (w·ν(h)))`;
(2) (root form) from `[]` it is at most `log(1/w)/2`, uniformly in `k`. -/
def KLMergeStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : RewardableZeroCounterGame m 2) (Index : Type)
    (P : FiniteSemimeasurePrior m 2 Index) (ν : FiniteOpponentSemimeasure m 2)
    (π : Policy (Fin m) (Fin 2)) (w : ℝ≥0∞) (k : ℕ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame G P ν w →
    (∀ h : History (Fin m) (Fin 2), 0 < (G.historyMass ν h).toReal →
      mergeSqSum G P ν π k h ≤
        Real.log ((G.evidence P h).toReal / (w.toReal * (G.historyMass ν h).toReal)) / 2) ∧
    mergeSqSum G P ν π k [] ≤ Real.log (1 / w.toReal) / 2

namespace Proof

open RewardableZeroCounterGame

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

private theorem binary_pinsker (p q : Fin 2 → ℝ) (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b)
    (hps : ∑ b, p b = 1) (hqs : ∑ b, q b = 1) (hs : ∀ b, 0 < p b → 0 < q b) :
    ((1 / 2) * ∑ b, |p b - q b|) ^ 2 ≤ (∑ b, p b * Real.log (p b / q b)) / 2 := by
  simp only [Fin.sum_univ_two] at hps hqs ⊢
  have hp₁ : p 1 = 1 - p 0 := by linarith
  have hq₁ : q 1 = 1 - q 0 := by linarith
  have h := bernoulli_pinsker
    (p := p 0) (q := q 0)
    ⟨hp 0, by linarith [hp 1]⟩ ⟨hq 0, by linarith [hq 1]⟩ (hs 0)
    (by simpa only [← hp₁, ← hq₁] using hs 1)
  rw [hp₁, hq₁, show 1 - p 0 - (1 - q 0) = -(p 0 - q 0) by ring, abs_neg,
    show (1 / 2 : ℝ) * (|p 0 - q 0| + |p 0 - q 0|) = |p 0 - q 0| by ring, sq_abs]
  unfold bernoulliKL at h
  linarith

private theorem predict_sum {m : ℕ} {Index : Type} (G : RewardableZeroCounterGame m 2)
    (P : FiniteSemimeasurePrior m 2 Index) (h : History (Fin m) (Fin 2))
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (he : 0 < G.evidence P h) :
    ∑ b, G.predictReal P h b = 1 := by
  have hs : (∑ b, G.nextMass P h b) = G.evidence P h := by
    unfold nextMass evidence
    calc
      _ = ∑' b : Fin 2, ∑' i, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := by rw [tsum_fintype]
      _ = ∑' i, ∑' b : Fin 2, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := tsum_comm
      _ = _ := tsum_congr fun i => by rw [tsum_fintype, ← Finset.mul_sum, hm i h, mul_one]
  have hq : (∑ b, G.nextMass P h b / G.evidence P h) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hs, ← div_eq_mul_inv,
      ENNReal.div_self he.ne' ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne]
  unfold predictReal
  rw [← ENNReal.toReal_sum, hq, ENNReal.toReal_one]
  intro b hb
  exact ((Finset.single_le_sum (fun _ _ => zero_le) hb |>.trans_eq hq).trans_lt
    ENNReal.one_lt_top).ne

private theorem conditional_bound {m : ℕ} [NeZero m] {Index : Type}
    (G : RewardableZeroCounterGame m 2) (P : FiniteSemimeasurePrior m 2 Index)
    (ν : FiniteOpponentSemimeasure m 2) (π : Policy (Fin m) (Fin 2)) (w : ℝ≥0∞)
    (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i))
    (hdom : DominatesKernelGame G P ν w) :
    ∀ k h, 0 < (G.historyMass ν h).toReal →
      mergeSqSum G P ν π k h ≤
        Real.log ((G.evidence P h).toReal / (w.toReal * (G.historyMass ν h).toReal)) / 2 := by
  let H h := (G.historyMass ν h).toReal
  let E h := (G.evidence P h).toReal
  let R h := Real.log (E h / (w.toReal * H h))
  have hwtop : w ≠ ⊤ := by
    have hw : w ≤ G.evidence P [] := by simpa [historyMass] using hdom.2 []
    exact (hw.trans_lt ((finite_evidence_le_one G P []).trans_lt ENNReal.one_lt_top)).ne
  have hw : 0 < w.toReal := ENNReal.toReal_pos hdom.1.ne' hwtop
  have hle (h) : w.toReal * H h ≤ E h := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
      (hdom.2 h)
  have he (h) (hh : 0 < H h) : 0 < E h := (mul_pos hw hh).trans_le (hle h)
  have hchild (h) (a : Fin m) (b : Fin 2) :
      H (finiteChild G h a b) = H h * (ν.moveMass h b).toReal := by
    simp [H, finiteChild, historyMass, percept, ENNReal.toReal_mul]
  intro k
  induction k with
  | zero =>
    intro h hh
    change 0 ≤ R h / 2
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ (mul_pos hw hh)).2 (by simpa using hle h)))
      (by norm_num)
  | succ k ih =>
    intro h hh
    let p (b : Fin 2) := (ν.moveMass h b).toReal
    let q (b : Fin 2) := G.predictReal P h b
    have hps : ∑ b, p b = 1 := by
      dsimp [p]
      rw [← ENNReal.toReal_sum, hν h, ENNReal.toReal_one]
      intro b hb
      exact ((Finset.single_le_sum (fun _ _ => zero_le) hb |>.trans_eq (hν h)).trans_lt
        ENNReal.one_lt_top).ne
    have hqs : ∑ b, q b = 1 := predict_sum G P h hP (by
      exact (ENNReal.toReal_pos_iff.mp (he h hh)).1.bot_lt)
    have hqchild (a : Fin m) (b : Fin 2) :
        E (finiteChild G h a b) = E h * q b :=
      ((finite_evidence_step G P h a).1 b).symm
    have hs (b) (hb : 0 < p b) : 0 < q b := by
      have hpchild : 0 < H (finiteChild G h 0 b) := by
        rw [hchild]
        exact mul_pos hh hb
      have hprod := he _ hpchild
      rw [hqchild] at hprod
      exact pos_of_mul_pos_right hprod (he h hh).le
    have hpin : tvPred G P ν h ^ 2 ≤ (∑ b, p b * Real.log (p b / q b)) / 2 :=
      binary_pinsker p q (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
        hps hqs hs
    -- The log ratio telescopes on positive-probability branches.
    have hstep (a : Fin m) (b : Fin 2) :
        p b * mergeSqSum G P ν π k (finiteChild G h a b) ≤
          p b * ((R h - Real.log (p b / q b)) / 2) := by
      by_cases hp : p b = 0
      · simp [hp]
      have hp' : 0 < p b := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      have hpchild : 0 < H (finiteChild G h a b) := by
        rw [hchild]
        exact mul_pos hh hp'
      have hR : R (finiteChild G h a b) = R h - Real.log (p b / q b) := by
        dsimp only [R]
        rw [hqchild, hchild]
        change Real.log (E h * q b / (w.toReal * (H h * p b))) = _
        rw [show E h * q b / (w.toReal * (H h * p b)) =
            (E h / (w.toReal * H h)) / (p b / q b) by
              field_simp [hw.ne', (ne_of_gt hh), hp, (hs b hp').ne']]
        exact Real.log_div (div_pos (he h hh) (mul_pos hw hh)).ne'
          (div_pos hp' (hs b hp')).ne'
      apply mul_le_mul_of_nonneg_left _ hp'.le
      rw [← hR]
      exact ih _ hpchild
    have hsum : (∑ b, p b * ((R h - Real.log (p b / q b)) / 2)) =
        R h / 2 - (∑ b, p b * Real.log (p b / q b)) / 2 := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul]
      ring
    change tvPred G P ν h ^ 2 +
      (∑ a : Fin m, ∑ b : Fin 2, (π h a).toReal * p b *
        mergeSqSum G P ν π k (finiteChild G h a b)) ≤ R h / 2
    have htail :
        (∑ a : Fin m, ∑ b : Fin 2, (π h a).toReal * p b *
          mergeSqSum G P ν π k (finiteChild G h a b)) ≤
          R h / 2 - (∑ b, p b * Real.log (p b / q b)) / 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      calc
        _ ≤ ∑ a : Fin m, (π h a).toReal *
            (∑ b, p b * ((R h - Real.log (p b / q b)) / 2)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun b _ => hstep a b) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, finite_policy_toReal_sum, one_mul, hsum]
    linarith

end Proof

theorem kl_merge : KLMergeStatement := by
  intro m _ G Index P ν π w k hν hP hdom
  have hc := Proof.conditional_bound G P ν π w hν hP hdom k
  refine ⟨hc, ?_⟩
  have hroot : G.historyMass ν [] = 1 := by simp [RewardableZeroCounterGame.historyMass]
  have hwle : w ≤ G.evidence P [] := by simpa [hroot] using hdom.2 []
  have hetop : G.evidence P [] ≠ ⊤ :=
    ((finite_evidence_le_one G P []).trans_lt ENNReal.one_lt_top).ne
  have hw : 0 < w.toReal :=
    ENNReal.toReal_pos hdom.1.ne' (ne_top_of_le_ne_top hetop hwle)
  have he : 0 < (G.evidence P []).toReal :=
    ENNReal.toReal_pos (hdom.1.trans_le hwle).ne' hetop
  have he₁ : (G.evidence P []).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (finite_evidence_le_one G P [])
  have hbound := hc [] (by simp [hroot])
  rw [hroot, ENNReal.toReal_one, mul_one] at hbound
  exact hbound.trans (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos he hw) (div_le_div_of_nonneg_right he₁ hw.le)) (by norm_num))

end GrainOfTruth.Games.ActualPlayMerge
