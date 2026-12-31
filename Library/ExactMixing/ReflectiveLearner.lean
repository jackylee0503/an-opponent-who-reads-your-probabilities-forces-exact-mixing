import Library.GrainOfTruth.Paper3.LiteralHeadlinesNonneg
import Library.GrainOfTruth.Games.ExpectedNonTieRoundsAtMostLogTimesBSqPlusBInvOverGapSq
import Library.ExactMixing.EveryThreshold

/-! Paper 3, Section 6: the learner who is a program with a reflective oracle, with the bound of Section 5 on how often she leans.
It is `Paper3.LiteralEndToEnd.literal_headlines_nonneg` with a smaller constant for the
threshold `1/2`, and with a bound for every other rational threshold. -/

namespace ReflectiveLearner

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open Paper3.LiteralS2A.LiteralOracle
open Paper3.LiteralS2H Paper3.LiteralS2H.LiteralBridgeMP

/-- The opponent that a program gives is a measure: the oracle fills in what is missing. -/
theorem kernel_measure (cr : Nat.Partrec.Code → List Bool → ℝ) (T : Nat.Partrec.Code) :
    IsMeasureKernel (machKernel cr T) := fun _ => bern_sum _

/-- Every program has a positive weight. -/
theorem weight_pos (T : Nat.Partrec.Code) : 0 < wt T := by
  exact ENNReal.pow_pos (by norm_num) _

theorem learner : KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
    ∃ (O : Query → ℝ) (cr : Nat.Partrec.Code → List Bool → ℝ) (A : Nat.Partrec.Code)
      (M : History (Fin 2) (Fin 2) → ℚ → Nat.Partrec.Code),
      IsStepReflective O ∧ (∀ T y, Cross O T y (cr T y)) ∧
      (∀ h, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
      (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)) (hu : u.length < s.length) (b : Fin 2),
        (machKernel cr (M s t)).moveMass u b = if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0) ∧
      (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)), s.length ≤ u.length →
        (policyOf O A u 1).toReal < t → (machKernel cr (M s t)).moveMass u 1 = 1) ∧
      (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)), s.length ≤ u.length →
        (t : ℝ) < (policyOf O A u 1).toReal → (machKernel cr (M s t)).moveMass u 0 = 1) ∧
      (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)), 0 < matchingPenniesGame.evidence (zeta cr) h →
        matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
          matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h) ∧
      (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ),
        matchingPenniesGame.historyMass (machKernel cr (M s t)) s = 1 → 0 < t → t < 1 →
        ∃ h, s <+: h ∧ (policyOf O A h 1).toReal = t) ∧
      (∀ (T : Nat.Partrec.Code), Leaning.ReaderAt (1 / 2) (policyOf O A) (machKernel cr T) → ∀ k : ℕ,
        GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (machKernel cr T) (policyOf O A)
          ({h | (policyOf O A h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
        4 * (1 + 1 / (1 - (δ : ℝ)) ^ 3) * Real.log (1 / (wt T).toReal)) ∧
      (∀ (T : Nat.Partrec.Code) (t : ℝ), 0 < t → t < 1 → Leaning.ReaderAt t (policyOf O A) (machKernel cr T) →
        ∀ n : ℕ, (δ : ℝ) ^ n < 1 - δ → ∀ k : ℕ,
        GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (machKernel cr T) (policyOf O A)
          ({h | (policyOf O A h 1).toReal ≠ t}.indicator (fun _ => (1 : ℝ))) k [] ≤
        2 * n * (∑ i ∈ Finset.range n, ((δ : ℝ) / min t (1 - t)) ^ (2 * i)) / (1 - δ - (δ : ℝ) ^ n) ^ 2 *
          Real.log (1 / (wt T).toReal)) := by
  intro hK δ hδ hδ'
  obtain ⟨O, cr, A, M, -, hS, hcr, hA, hrep, hbel, habv, hopt, hhit, -⟩ :=
    Paper3.LiteralEndToEnd.literal_headlines_nonneg hK δ hδ hδ'
  have hd : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hd' : (δ : ℝ) < 1 := by exact_mod_cast hδ'
  have hdom (T : Nat.Partrec.Code) : GrainOfTruth.Games.ZeroSumGen.DominatesKernelGame matchingPenniesGame (zeta cr)
      (machKernel cr T) (wt T) := ⟨weight_pos _, fun h => _root_.le_tsum
    (f := fun T => (zeta cr).weight T * matchingPenniesGame.historyMass ((zeta cr).kernel T) h) T⟩
  refine ⟨O, cr, A, M, hS, hcr, hA, hrep, hbel, habv, hopt, hhit, fun T hT k => ?_, fun T t ht0 ht1 hT n hn k =>
    Leaning.every_threshold_optimal _ (zeta cr) (machKernel cr T) (policyOf O A) (wt T) t δ (kernel_measure cr _)
      (fun T => kernel_measure cr T) (hdom T) ht0 ht1 hT hd hd' (fun h ρ _ he => by simpa using hopt h ρ he) n hn k⟩
  have hb : 0 < 1 - (δ : ℝ) := sub_pos.mpr hd'
  have H := GrainOfTruth.Games.ExpectedNonTieRoundsAtMostLogTimesBSqPlusBInvOverGapSq.target _ (zeta cr)
    (machKernel cr T) (policyOf O A) (wt T) δ 0 (kernel_measure cr _) (fun T => kernel_measure cr T) (hdom T) hT hd hd'
    (by linarith) (fun h ρ _ he => by simpa using hopt h ρ he) k
  refine H.trans_eq ?_
  generalize 1 - (δ : ℝ) = b at hb ⊢
  have hb' := hb.ne'
  rw [sub_zero]
  field_simp
  ring

/-- The reader that the learner's list contains for every threshold is a reader in the sense of `ReaderAt`. -/
theorem listed (O : Query → ℝ) (cr : Nat.Partrec.Code → List Bool → ℝ) (A : Nat.Partrec.Code)
    (M : History (Fin 2) (Fin 2) → ℚ → Nat.Partrec.Code) (t : ℚ)
    (hbel : ∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)), s.length ≤ u.length →
      (policyOf O A u 1).toReal < t → (machKernel cr (M s t)).moveMass u 1 = 1)
    (habv : ∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)), s.length ≤ u.length →
      (t : ℝ) < (policyOf O A u 1).toReal → (machKernel cr (M s t)).moveMass u 0 = 1) :
    Leaning.ReaderAt t (policyOf O A) (machKernel cr (M [] t)) := fun h =>
  ⟨fun hh => habv [] t h (Nat.zero_le _) hh, fun hh => hbel [] t h (Nat.zero_le _) hh⟩

end ReflectiveLearner

#print axioms ReflectiveLearner.learner
