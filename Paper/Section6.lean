import Paper.Section2
import Library.ExactMixing.ReflectiveLearner

/-! # Section 6. A learner who can do it

| Paper | Lean | File in `Library/GrainOfTruth/Paper3/` |
|---|---|---|
| program | `Nat.Partrec.Code`, run with coins and oracle answers | `LiteralS2A.lean` |
| query, oracle | `Query`, a function `O : Query → ℝ` | `LiteralS2A.lean` |
| `λ_T(i ∣ x)` | `outProb O T x i` | `LiteralS2A.lean` |
| Definition 6.1 | `IsStepReflective O` | `LiteralS2H.lean` |
| the numbers `θ_T(x)` | `θ` with `Cross O T x (θ T x)` | `LiteralS2H.lean` |
| the opponent of `T`, the weight of `T`, the prior `ζ_O` | `machKernel θ T`, `wt T`, `zeta θ` | `LiteralS2H.lean` |
| `π_A` | `policyOf O A` | `LiteralS2H.lean` |
| the theorem of Kakutani, Fan and Glicksberg | `KFG` | `LiteralS2A.lean` | -/

namespace Paper

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open Paper3.LiteralS2A.LiteralOracle Paper3.LiteralS2H.LiteralBridgeMP
open ExactMixing (Fits Reads)
open Leaning (ReaderAt)

/-- **Theorem 1.7.** The first two conditions say that `O` is reflective with the numbers `θ`, the third that `A` halts with
probability `1` on every history. Then come (a), (b) and the two bounds of (c). -/
theorem theorem_1_7 (kfg : KFG) (δ : ℚ) (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    ∃ (O : Query → ℝ) (θ : Nat.Partrec.Code → List Bool → ℝ) (A : Nat.Partrec.Code),
      IsStepReflective O ∧ (∀ T y, Cross O T y (θ T y)) ∧
      (∀ h, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
      EpsOptimal (zeta θ) δ 0 (policyOf O A) ∧
      (∀ (s : Hist) (t : ℚ), Fits s → 0 < t → t < 1 →
        (∃ T, 0 < (zeta θ).weight T ∧ Reads (policyOf O A) (fun _ => (t : ℝ)) s ((zeta θ).kernel T)) ∧
        ∃ h, s <+: h ∧ (policyOf O A h 1).toReal = t) ∧
      (∀ (T : Nat.Partrec.Code) (t : ℝ), 0 < t → t < 1 → ReaderAt t (policyOf O A) ((zeta θ).kernel T) →
        ∀ n : ℕ, (δ : ℝ) ^ n < 1 - δ → ∀ k : ℕ, misses (policyOf O A) ((zeta θ).kernel T) t k ≤
          2 * n / (1 - δ - (δ : ℝ) ^ n) ^ 2 * (∑ i ∈ Finset.range n, ((δ : ℝ) / min t (1 - t)) ^ (2 * i)) *
            Real.log (1 / ((zeta θ).weight T).toReal)) ∧
      ∀ T : Nat.Partrec.Code, ReaderAt (1 / 2) (policyOf O A) ((zeta θ).kernel T) → ∀ k : ℕ,
        misses (policyOf O A) ((zeta θ).kernel T) (1 / 2) k ≤
          4 * (1 + 1 / (1 - (δ : ℝ)) ^ 3) * Real.log (1 / ((zeta θ).weight T).toReal) := by
  obtain ⟨O, θ, A, M, hO, hθ, hA, past, below, above, opt, hit, half, every⟩ := ReflectiveLearner.learner kfg δ hδ hδ'
  have reads (s : Hist) (t : ℚ) : Reads (policyOf O A) (fun _ => (t : ℝ)) s (machKernel θ (M s t)) :=
    ⟨fun u hu => by rw [past s t u hu, ite_eq_left rfl], fun u hu => ⟨below s t u hu, above s t u hu⟩⟩
  exact ⟨O, θ, A, hO, hθ, hA, fun h ρ hh => by simpa using opt h ρ hh,
    fun s t hs ht ht' => ⟨⟨M s t, ReflectiveLearner.weight_pos _, reads s t⟩,
      hit s t (reader_plays_past (reads s t) hs) ht ht'⟩,
    fun T t ht ht' hr n hn k => (every T t ht ht' hr n hn k).trans_eq (by simp only [zeta]; ring), half⟩

/-- The opponent of every program has probabilities that add up to `1`. -/
theorem programs_proper (θ : Nat.Partrec.Code → List Bool → ℝ) : Proper (zeta θ) := ReflectiveLearner.kernel_measure θ

end Paper
