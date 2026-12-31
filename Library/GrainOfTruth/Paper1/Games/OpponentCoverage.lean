/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.SimultaneousSemimeasure

/-! # Opponent-strategy coverage in matching pennies

Covering all computable deterministic opponents in matching pennies supplies the adversarial
counterstrategy against any computable policy.
-/

@[expose] public section

namespace GrainOfTruth.MatchingPennies

open scoped ENNReal

/-- The kernel induced by a pure opponent who observes the common completed history. -/
noncomputable def OpponentSemimeasure.ofPureOpponent (move : PlayerHistory → Bool) :
    OpponentSemimeasure where
  moveMass history action := if action = move history then 1 else 0
  mass_le_one history := by cases move history <;> simp

/-- Covering the computable opponents of this fixed matching-pennies game supplies the
counter for every computable policy. The other mixture components may be semimeasures. -/
theorem SemimeasurePrior.no_computable_response_of_opponent_coverage {Index : Type*}
    (prior : SemimeasurePrior Index) (policy : Policy Bool Bool) (computable : policy.Computable)
    (covers : ∀ move : PlayerHistory → Bool,
      Policy.Computable (fun history => PMF.pure (move history)) →
        ∃ i, prior.kernel i = OpponentSemimeasure.ofPureOpponent move ∧ 0 < prior.weight i)
    (discount ε : ℝ) (nonnegative : 0 ≤ discount) (ltOne : discount < 1)
    (errorNonnegative : 0 ≤ ε) (errorSmall : ε + ε / ((1 / 4) * (1 - discount)) < 1) :
    ∃ history action, 0 < policy.historyMass history * prior.evidence history ∧
      (prior.discountedEvaluation policy discount nonnegative ltOne).value history + ε <
      (prior.discountedEvaluation (SemimeasurePrior.forceAt policy history action) discount
        nonnegative ltOne).value history := by
  apply prior.no_computable_uniform_bayes_response policy computable _ discount ε nonnegative
    ltOne errorNonnegative errorSmall
  intro choose hchoose
  obtain ⟨select, hselect, agrees⟩ := hchoose.exists_selector_eq
  have hnot : Policy.Computable (fun history => PMF.pure (!(choose history))) := by
    simpa only [agrees] using Policy.computable_pure (fun code => !(select code))
      (Primrec.not.to_comp.comp hselect)
  obtain ⟨i, kernel, positive⟩ := covers (fun history => !(choose history)) hnot
  exact ⟨i, kernel, positive⟩

end GrainOfTruth.MatchingPennies
