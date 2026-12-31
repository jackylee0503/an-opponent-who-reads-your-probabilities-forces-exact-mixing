import Paper.Section4
import Paper.Section5
import Library.ExactMixing.NoComputableStrategyFromTheCapLemma
import Library.ExactMixing.RateAtTheCriticalError
import Library.ExactMixing.AboveTheCriticalError
import Library.GrainOfTruth.Games.ExpectedNonTieRoundsAtMostLogTimesBSqPlusBInvOverGapSq
import Library.GrainOfTruth.Paper3.PathMeasure
import Library.GrainOfTruth.Paper3.EndpointRate

/-! # Section 1. The results

Theorem 1.7, on the learner with a reflective oracle, is in `Paper/Section6.lean`. -/

namespace Paper

open scoped ENNReal BigOperators Topology
open GrainOfTruth GrainOfTruth.Games GrainOfTruth.Games.Finite
open H4MeasurePrior (IsMeasureKernel)
open ExactMixing (Fits Reads depth)
open Leaning (ReaderAt)
open Paper3.PathMeasure.PathAS (kernelOfPMF pathMeasure histOf)

/-! ## Programs -/

/-- `π` is computable from `X`: one program with access to `X` computes `π(a ∣ h)` from `h`, `a` and `k` with error at most
`2^(-k)`. -/
abbrev ComputableFrom (X : ℕ → Bool) (π : Strategy) : Prop := H5Abstract.DetEst (H5Corollaries.oracleClass X) π

/-- `P` gives positive weight to every deterministic opponent that is computable from `X`. -/
abbrev CoversAllFrom {Index : Type} (X : ℕ → Bool) (P : Prior Index) : Prop :=
  H5Abstract.CoversPureIn (H5Corollaries.oracleClass X) P

/-- **Theorem 1.2.** -/
theorem theorem_1_2 (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hε : 0 ≤ ε) (hε' : ε < 1 / 2) (X : ℕ → Bool)
    {Index : Type} (P : Prior Index) (hP : Proper P) (hX : CoversAllFrom X P) (π : Strategy) (hπ : ComputableFrom X π) :
    ¬ EpsOptimal P δ ε π := fun H => by
  obtain ⟨h, ρ, hh, hb⟩ := NoComputableStrategy.no_strategy_from_an_oracle X P hP hX δ ε hδ hδ' hε hε' π hπ
  exact (H h ρ hh).not_gt hb

/-- **Theorem 1.2** for ordinary programs. -/
theorem theorem_1_2_programs (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hε : 0 ≤ ε) (hε' : ε < 1 / 2)
    {Index : Type} (P : Prior Index) (hP : Proper P) (hcov : H4MeasurePrior.CoversComputablePureOpponents P)
    (π : Strategy) (hπ : Policy.Computable π) : ¬ EpsOptimal P δ ε π := fun H => by
  obtain ⟨h, ρ, hh, hb⟩ := NoComputableStrategy.no_computable_strategy P hP hcov δ ε hδ hδ' hε hε' π hπ
  exact (H h ρ hh).not_gt hb

/-! ## Exact mixing -/

/-- **Theorem 1.3.** The reader is the opponent `i` of the prior, and `w` is his weight. -/
theorem theorem_1_3 (δ ε t : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (ht : ε < t) (ht' : t < 1 - ε)
    {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (hopt : EpsOptimal P δ ε π)
    (s : Hist) (hs : Fits s) (i : Index) (hi : 0 < P.weight i) (hν : Reads π (fun _ => t) s (P.kernel i))
    (L : ℕ) (hL : 0 < L) (hpow : δ ^ L ≤ (min t (1 - t) - ε) / 4) :
    ∃ h, s <+: h ∧ (π h 1).toReal = t ∧ h.length < s.length + depth (P.weight i) (min t (1 - t) - ε) L ∧
      prob (P.kernel i) h = 1 ∧ P.weight i ≤ belief P h := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := ExactMixing.fixed_threshold Index P π s t δ ε L i hP ht ht' hδ hδ' hL hpow hopt
    (ExactMixing.replay_mass _ s hs) hi hν
  exact ⟨h, h1, h5, h2, h3, h4⟩

/-- For every past and every rational threshold between `ε` and `1 - ε`, the prior gives positive weight to a reader. -/
abbrev HasAllReaders {Index : Type} (P : Prior Index) (π : Strategy) (ε : ℝ) : Prop :=
  ∀ (s : Hist) (t : ℚ), Fits s → ε < t → (t : ℝ) < 1 - ε → ∃ i, 0 < P.weight i ∧ Reads π (fun _ => (t : ℝ)) s (P.kernel i)

/-- **Corollary 1.4**, first part. -/
theorem corollary_1_4 (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy)
    (hopt : EpsOptimal P δ ε π) (hread : HasAllReaders P π ε)
    (s : Hist) (hs : Fits s) (t : ℚ) (ht : ε < t) (ht' : (t : ℝ) < 1 - ε) :
    {h : Hist | s <+: h ∧ 0 < belief P h ∧ (π h 1).toReal = t}.Infinite := by
  intro fin
  obtain ⟨n, hn⟩ := (fin.image List.length).bddAbove
  obtain ⟨h, h1, h2, h3, h4⟩ := ExactMixing.every_level Index P π δ ε hP hδ hδ' hopt hread s hs t ht ht' (n + 1)
  have := hn ⟨h, ⟨h1, h3, h4⟩, rfl⟩
  omega

/-- **Corollary 1.4**, second part. No finite set contains all the probabilities that `π` uses, after any past. -/
theorem corollary_1_4_no_finite_set (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hε : ε < 1 / 2) {Index : Type} (P : Prior Index)
    (hP : Proper P) (π : Strategy) (hopt : EpsOptimal P δ ε π) (hread : HasAllReaders P π ε) (s : Hist) (hs : Fits s) :
    {p : ℝ | ∃ h : Hist, s <+: h ∧ (π h 1).toReal = p}.Infinite :=
  ExactMixing.no_finite_set Index P π δ ε hP hδ hδ' hε hopt hread s hs

/-! ## Every threshold -/

/-- **Theorem 1.5.** The number `C` depends only on `δ`, `t` and `ε`. -/
theorem theorem_1_5 (δ t ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (ht : 0 < t) (ht' : t < 1) (hε : 0 ≤ ε)
    (hε' : ε < min t (1 - t) * (1 - δ) ^ 2 / 2) :
    ∃ C : ℝ, ∀ {Index : Type} (P : Prior Index) (π : Strategy) (ν : Opponent) (w : ℝ≥0∞), Proper P → IsMeasureKernel ν →
      EpsOptimalOnPath P δ ε π → ReaderAt t π ν → Contains P ν w → ∀ k, misses π ν t k ≤ C * Real.log (1 / w.toReal) := by
  have hb : 0 < 1 - δ := sub_pos.mpr hδ'
  have hm : 0 < min t (1 - t) := lt_min ht (sub_pos.mpr ht')
  have h1 : ε / (min t (1 - t) * (1 - δ)) < (1 - δ) / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (1 - δ) / 2 * (min t (1 - t) * (1 - δ)) = min t (1 - t) * (1 - δ) ^ 2 / 2 by ring]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ((1 - δ) / 2 - ε / (min t (1 - t) * (1 - δ))) / (1 / 2 + ε) from div_pos (by linarith) (by linarith)) hδ'
  rw [lt_div_iff₀ (by linarith)] at hn
  exact ⟨_, fun P π ν w hP hν hopt hr hw k =>
    Leaning.every_threshold _ P ν π w t δ ε hν hP hw ht ht' hr hδ hδ' hε hopt n _ rfl (by linarith) k⟩

/-- **Theorem 1.5**, the number `C` for `ε = 0`. -/
theorem theorem_1_5_optimal (δ t : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (ht : 0 < t) (ht' : t < 1)
    {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (ν : Opponent) (hν : IsMeasureKernel ν) (w : ℝ≥0∞)
    (hopt : EpsOptimalOnPath P δ 0 π) (hr : ReaderAt t π ν) (hw : Contains P ν w) (n : ℕ) (hn : δ ^ n < 1 - δ) (k : ℕ) :
    misses π ν t k ≤
      2 * n / (1 - δ - δ ^ n) ^ 2 * (∑ i ∈ Finset.range n, (δ / min t (1 - t)) ^ (2 * i)) * Real.log (1 / w.toReal) :=
  (Leaning.every_threshold_optimal Index P ν π w t δ hν hP hw ht ht' hr hδ hδ' hopt n hn k).trans_eq (by ring)

/-! ## The fair coin -/

section FairCoin

variable {Index : Type} (P : Prior Index) (π : Strategy) (ν : Opponent) (w : ℝ≥0∞) (δ ε : ℝ)

/-- **Theorem 1.6(a)**, the bound. -/
theorem theorem_1_6_a (hP : Proper P) (hν : IsMeasureKernel ν) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hopt : EpsOptimalOnPath P δ ε π)
    (hr : ReaderAt (1 / 2) π ν) (hw : Contains P ν w) (hε : ε < (1 - δ) / 2) (k : ℕ) :
    misses π ν (1 / 2) k ≤ ((1 - δ) ^ 2 + (1 - δ)⁻¹) / ((1 - δ) / 2 - ε) ^ 2 * Real.log (1 / w.toReal) :=
  (ExpectedNonTieRoundsAtMostLogTimesBSqPlusBInvOverGapSq.target Index P ν π w δ ε hν hP hw hr hδ hδ' hε hopt k).trans_eq
    (by ring)

/-- **Theorem 1.6(a)**, with probability `1`. The opponent is given by `σ`, `pathMeasure π σ` is the law of the infinite play,
and `histOf ω n` is the history before round `n`. -/
theorem theorem_1_6_a_almost_surely (σ : Strategy) (hP : Proper P) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hopt : EpsOptimalOnPath P δ ε π) (hr : ReaderAt (1 / 2) π (kernelOfPMF σ)) (hw : Contains P (kernelOfPMF σ) w)
    (hε : ε < (1 - δ) / 2) : ∀ᵐ ω ∂(pathMeasure π σ), {n : ℕ | (π (histOf ω n) 1).toReal ≠ 1 / 2}.Finite :=
  (Paper3.PathMeasure.path_measure_corollaries Index P π σ w δ ε hP hw hr hδ hδ' hopt).1 hε

/-- **Theorem 1.6(b)**, the squares. -/
theorem theorem_1_6_b (hP : Proper P) (hν : IsMeasureKernel ν) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hopt : EpsOptimalOnPath P δ ((1 - δ) / 2) π) (hr : ReaderAt (1 / 2) π ν) (hw : Contains P ν w) (k : ℕ) :
    expectedSum π ν (fun h => ((π h 1).toReal - 1 / 2) ^ 2) k ≤ (1 + 1 / (1 - δ) ^ 3) * Real.log (1 / w.toReal) :=
  Leaning.boundary Index P ν π w δ hν hP hw hr hδ hδ' hopt k

/-- **Theorem 1.6(b)**, with probability `1` her probabilities converge to `1/2`. -/
theorem theorem_1_6_b_almost_surely (σ : Strategy) (hP : Proper P) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hopt : EpsOptimalOnPath P δ ((1 - δ) / 2) π) (hr : ReaderAt (1 / 2) π (kernelOfPMF σ))
    (hw : Contains P (kernelOfPMF σ) w) :
    ∀ᵐ ω ∂(pathMeasure π σ), Filter.Tendsto (fun n => (π (histOf ω n) 1).toReal) Filter.atTop (𝓝 (1 / 2)) :=
  (Paper3.PathMeasure.path_measure_corollaries Index P π σ w δ _ hP hw hr hδ hδ' hopt).2.2.2 rfl

/-- **Theorem 1.6(b)**, if `w = 1` she never leans. -/
theorem theorem_1_6_b_never (hP : Proper P) (hν : IsMeasureKernel ν) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hopt : EpsOptimalOnPath P δ ((1 - δ) / 2) π) (hr : ReaderAt (1 / 2) π ν) (hw : Contains P ν 1) :
    (∀ h : Hist, 0 < π.historyMass h → 0 < prob ν h → (π h 1).toReal = 1 / 2) ∧ ∀ k, misses π ν (1 / 2) k = 0 :=
  (Paper3.EqualityBoundary.equality_w_one Index P ν π 1 δ _ hν hP hw hr hδ hδ' hopt).2.2 rfl rfl

end FairCoin

/-- **Theorem 1.6(b)**, the order `k / log k`. The number `C` depends only on `δ` and `w`. -/
theorem theorem_1_6_b_order (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (w : ℝ≥0∞) :
    ∃ C : ℝ, ∀ (Index : Type) (P : Prior Index) (ν : Opponent) (π : Strategy), IsMeasureKernel ν → Proper P →
      Contains P ν w → ReaderAt (1 / 2) π ν → EpsOptimalOnPath P δ ((1 - δ) / 2) π →
      ∀ k : ℕ, 2 ≤ k → misses π ν (1 / 2) k ≤ C * (k / Real.log k) :=
  Leaning.rate δ hδ hδ' w

/-- **Theorem 1.6(b)**, this order is reached. The prior consists of one opponent `μ`. -/
theorem theorem_1_6_b_reached (δ w : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hw : 0 < w) (hw' : w < 1) :
    ∃ (π : Strategy) (μ ν : Opponent), IsMeasureKernel μ ∧ IsMeasureKernel ν ∧ ReaderAt (1 / 2) π ν ∧
      Contains (only μ) ν (ENNReal.ofReal w) ∧ EpsOptimal (only μ) δ ((1 - δ) / 2) π ∧
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → c * (k / Real.log k) ≤ misses π ν (1 / 2) k := by
  obtain ⟨π, μ, ν, hμ, hν, -, -, hr, hc, -, hopt, ⟨c, hc0, K, hK⟩, -⟩ :=
    Paper3.EndpointRate.endpoint_rate δ w hδ hδ' hw hw'
  refine ⟨π, μ, ν, hμ, hν, hr, hc, hopt, c / 2, by positivity, max K 2, fun k hk => ?_⟩
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (le_max_right K 2).trans hk
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hle : Real.log (k + 2) ≤ 2 * Real.log k := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    exact Real.log_le_log (by linarith) (by nlinarith)
  refine le_trans ?_ (hK k ((le_max_left K 2).trans hk))
  rw [show c / 2 * (k / Real.log k) = c * k / (2 * Real.log k) by field_simp]
  exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith)) hle

/-- **Theorem 1.6(c).** The prior consists of the reader alone. -/
theorem theorem_1_6_c (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hε : (1 - δ) / 2 < ε) :
    ∃ (π : Strategy) (ν : Opponent), IsMeasureKernel ν ∧ ReaderAt (1 / 2) π ν ∧ Contains (only ν) ν 1 ∧
      EpsOptimal (only ν) δ ε π ∧ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * k ≤ misses π ν (1 / 2) k :=
  AboveTheCriticalError.leans_in_a_fixed_share δ ε hδ hδ' hε

end Paper
