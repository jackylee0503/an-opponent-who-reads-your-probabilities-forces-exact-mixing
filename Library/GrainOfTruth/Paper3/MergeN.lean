import Library.GrainOfTruth.Paper3.ActualPlaySharp

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

namespace GrainOfTruth.Games.MergeN

/-- Finite Pinsker inequality: for probability vectors `p, q` on `Fin n` with `supp p ⊆ supp q`,
`TV(p,q)² ≤ KL(p‖q)/2`, `TV = ½ Σ|p − q|`, natural logarithm. -/
def FinitePinskerStatement : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ), (∀ b, 0 ≤ p b) → (∀ b, 0 ≤ q b) →
    ∑ b, p b = 1 → ∑ b, q b = 1 → (∀ b, 0 < p b → 0 < q b) →
    ((1 / 2) * ∑ b, |p b - q b|) ^ 2 ≤ (∑ b, p b * Real.log (p b / q b)) / 2

/-- `KLMERGEN` (Paper 3 continuation, shared lemma for G1 on finite games and for G2). The KLMERGE
bound (`ActualPlayMerge.kl_merge`, stated for binary columns) for an arbitrary finite number `n` of
opponent moves, together with the finite Pinsker inequality it rests on. -/
def KLMergeNStatement : Prop :=
  FinitePinskerStatement ∧
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n) (Index : Type)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (π : Policy (Fin m) (Fin n)) (w : ℝ≥0∞) (k : ℕ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame G P ν w →
    (∀ h : History (Fin m) (Fin n), 0 < (G.historyMass ν h).toReal →
      GrainOfTruth.Games.ActualPlayMerge.mergeSqSum G P ν π k h ≤
        Real.log ((G.evidence P h).toReal / (w.toReal * (G.historyMass ν h).toReal)) / 2) ∧
    GrainOfTruth.Games.ActualPlayMerge.mergeSqSum G P ν π k [] ≤ Real.log (1 / w.toReal) / 2

namespace Proof

open GrainOfTruth.Games.ActualPlayMerge RewardableZeroCounterGame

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

private theorem predict_sum {m n : ℕ} {Index : Type} (G : RewardableZeroCounterGame m n)
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n))
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (he : 0 < G.evidence P h) :
    ∑ b, G.predictReal P h b = 1 := by
  have hs : (∑ b, G.nextMass P h b) = G.evidence P h := by
    unfold nextMass evidence
    calc
      _ = ∑' b : Fin n, ∑' i, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := by rw [tsum_fintype]
      _ = ∑' i, ∑' b : Fin n, P.weight i * G.historyMass (P.kernel i) h *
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

private theorem conditional_bound {m n : ℕ} [NeZero m] {Index : Type}
    (G : RewardableZeroCounterGame m n) (P : FiniteSemimeasurePrior m n Index)
    (ν : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n)) (w : ℝ≥0∞)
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
  have hchild (h) (a : Fin m) (b : Fin n) :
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
    let p (b : Fin n) := (ν.moveMass h b).toReal
    let q (b : Fin n) := G.predictReal P h b
    have hps : ∑ b, p b = 1 := by
      dsimp [p]
      rw [← ENNReal.toReal_sum, hν h, ENNReal.toReal_one]
      intro b hb
      exact ((Finset.single_le_sum (fun _ _ => zero_le) hb |>.trans_eq (hν h)).trans_lt
        ENNReal.one_lt_top).ne
    have hqs : ∑ b, q b = 1 := predict_sum G P h hP (by
      exact (ENNReal.toReal_pos_iff.mp (he h hh)).1.bot_lt)
    have hqchild (a : Fin m) (b : Fin n) :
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
      finite_pinsker n p q (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
        hps hqs hs
    -- The log ratio telescopes on positive-probability branches.
    have hstep (a : Fin m) (b : Fin n) :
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
      (∑ a : Fin m, ∑ b : Fin n, (π h a).toReal * p b *
        mergeSqSum G P ν π k (finiteChild G h a b)) ≤ R h / 2
    have htail :
        (∑ a : Fin m, ∑ b : Fin n, (π h a).toReal * p b *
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

theorem kl_merge_n : KLMergeNStatement := by
  refine ⟨Proof.finite_pinsker, ?_⟩
  intro m n _ _ G Index P ν π w k hν hP hdom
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

end GrainOfTruth.Games.MergeN
