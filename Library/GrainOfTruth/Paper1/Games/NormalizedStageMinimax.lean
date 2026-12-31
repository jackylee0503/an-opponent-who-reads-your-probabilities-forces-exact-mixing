/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.Antagonistic2x2
import Mathlib.Tactic.Linarith

/-! # Normalized Stage Minimax Helper Lemma (`Antagonistic2x2Game`)

Promoted from verified `TARGET-008` (`COROLLARY` helper lemma; external gate `PASS`,
994 declarations, standard axioms only; Opus Red-Team confirmed no spec gaming and
rejected standalone research novelty, classifying it as a 1-round building block).

Shows that in any `G : Antagonistic2x2Game`, `G.counterMove` is injective and against any
normalized opponent move distribution `p : Bool → ℝ`, some pure action earns at least `G.gap / 2`.
-/

@[expose] public section

namespace GrainOfTruth.Games

theorem antagonistic2x2_counterMove_ne (G : Antagonistic2x2Game) :
    G.counterMove false ≠ G.counterMove true := by
  intro h
  have hgain : G.gap ≤ (G.payoff true (G.counterMove false) : ℝ) :=
    G.deviation_gain false
  rw [h, G.counter_zero true, Rat.cast_zero] at hgain
  exact G.gap_pos.not_ge hgain

theorem antagonistic2x2_normalized_stage_minimax (G : Antagonistic2x2Game) (p : Bool → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hsum : p false + p true = 1) :
    ∃ a : Bool,
      G.gap / 2 ≤ p false * (G.payoff a false : ℝ) + p true * (G.payoff a true : ℝ) := by
  have hinj : Function.Injective G.counterMove := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact (antagonistic2x2_counterMove_ne G hab).elim
    · exact (antagonistic2x2_counterMove_ne G hab.symm).elim
    · rfl
  have hhalf : ∃ b : Bool, 1 / 2 ≤ p b := by
    by_cases h : 1 / 2 ≤ p false
    · exact ⟨false, h⟩
    · exact ⟨true, by linarith [lt_of_not_ge h]⟩
  obtain ⟨b, hb⟩ := hhalf
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj b
  have hgain : G.gap ≤ (G.payoff (!c) b : ℝ) :=
    hc ▸ G.deviation_gain c
  have hweighted : G.gap / 2 ≤ p b * (G.payoff (!c) b : ℝ) := by
    calc
      G.gap / 2 = (1 / 2) * G.gap := by ring
      _ ≤ p b * G.gap := mul_le_mul_of_nonneg_right hb G.gap_pos.le
      _ ≤ p b * (G.payoff (!c) b : ℝ) := mul_le_mul_of_nonneg_left hgain (hp b)
  have hnonneg (d : Bool) : 0 ≤ p d * (G.payoff (!c) d : ℝ) :=
    mul_nonneg (hp d) (by exact_mod_cast G.payoff_nonneg (!c) d)
  refine ⟨!c, ?_⟩
  cases b
  · exact hweighted.trans (le_add_of_nonneg_right (hnonneg true))
  · exact hweighted.trans (le_add_of_nonneg_left (hnonneg false))

end GrainOfTruth.Games
