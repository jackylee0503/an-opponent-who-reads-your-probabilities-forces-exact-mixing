import Paper.Section2
import Library.GrainOfTruth.Paper3.MutualGeneralBinv

/-! # Section 7. Two learners

The definitions for finite games with rational rewards in `[0,1]` are in `Library/GrainOfTruth/Paper3/MutualGeneralBinv.lean`, in
the namespace `Paper3.MutualGeneralBinv.Paper3.General.PGame`. They are those of Section 2, word for word. -/

namespace Paper

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior (IsMeasureKernel)
open Paper3.MutualGeneralBinv.Paper3.General

/-- The strategy of one player, seen as an opponent by the other. -/
noncomputable abbrev asOpponent {m n : ℕ} (π : Policy (Fin n) (Fin m)) : FiniteOpponentSemimeasure m n := Games.ZeroSumGen.p1AsOppGen π

/-- `G(p, q)` at the history `h`: what the two players together could still gain in this round. -/
noncomputable abbrev gap {m n : ℕ} [NeZero m] [NeZero n] (u : PGame m n) (π₁ : Policy (Fin m) (Fin n))
    (π₂ : Policy (Fin n) (Fin m)) (h : History (Fin m) (Fin n)) : ℝ := u.saddleGap π₁ (asOpponent π₂) h

/-- **Theorem 7.1.** The number `v` with the mixed actions `p` and `q` exists by the minimax theorem. -/
theorem theorem_7_1 {m n : ℕ} [NeZero m] [NeZero n] (u : PGame m n) (u' : PGame n m)
    (hu : ∀ a c, u'.payoff c a = 1 - u.payoff a c) (v : ℝ)
    (hp : ∃ p : PMF (Fin m), ∀ c, v ≤ ∑ a, (p a).toReal * (u.payoff a c : ℝ))
    (hq : ∃ q : PMF (Fin n), ∀ a, 1 - v ≤ ∑ c, (q c).toReal * (u'.payoff c a : ℝ))
    {I₁ I₂ : Type} (P₁ : FiniteSemimeasurePrior m n I₁) (P₂ : FiniteSemimeasurePrior n m I₂)
    (hP₁ : ∀ i, IsMeasureKernel (P₁.kernel i)) (hP₂ : ∀ i, IsMeasureKernel (P₂.kernel i))
    (π₁ : Policy (Fin m) (Fin n)) (π₂ : Policy (Fin n) (Fin m)) (w₁ w₂ : ℝ≥0∞)
    (hw₁ : u.Dominates P₁ (asOpponent π₂) w₁) (hw₂ : u'.Dominates P₂ (asOpponent π₁) w₂)
    (δ ε₁ ε₂ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (h₁ : u.EpsOptimalOnPath P₁ δ ε₁ π₁) (h₂ : u'.EpsOptimalOnPath P₂ δ ε₂ π₂) (k : ℕ) :
    u.pathSum (asOpponent π₂) π₁ (fun h => max 0 ((1 - δ) * gap u π₁ π₂ h - ε₁ - ε₂) ^ 2) k [] ≤
      2 * ((1 - δ) ^ 2 + 1 / (1 - δ)) * Real.log (1 / (w₁.toReal * w₂.toReal)) :=
  Paper3.MutualGeneralBinv.mutual_general_binv m n u u' v I₁ I₂ P₁ P₂ π₁ π₂ w₁ w₂ δ ε₁ ε₂ hu hp hq hP₁ hP₂ hδ hδ' hw₁ hw₂ h₁ h₂ k

end Paper
