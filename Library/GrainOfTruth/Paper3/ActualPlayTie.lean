import Library.GrainOfTruth.Paper3.ActualPlayMerge
import Library.GrainOfTruth.Paper3.ActualPlayLocal
import Library.GrainOfTruth.Paper3.ActualPlayCount

/-! Packaged from `Library/got-batch20/A3TIE/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `actual_play_tie`). Paper 3 directive A3 main theorem. -/

namespace GrainOfTruth.Games.ActualPlayTie

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- `A3TIE` (Paper 3, directive A3 main theorem, finite-horizon expectation form). Matching pennies,
measure prior `P` dominating the measure kernel `ν` with constant `w`, `ν` the threshold-`1/2`
opponent of the row policy `π` (`C_{1/2}`), `0 ≤ δ < 1`, `ε < (1 − δ)/2`, and `π` on-path
`ε`-Bayes-optimal under `P`. Then at every horizon `k` the expected number of NON-TIE rounds
(`π(1|h) ≠ 1/2`) along the true play `π × ν` from the root is at most
`log(1/w)·((1−δ)² + (1−δ)⁻²)/((1−δ)/2 − ε)²`, uniformly in `k`.
(The almost-sure "eventually exact tie" statement is a corollary of this uniform expectation bound.) -/
def A3TieStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (w : ℝ≥0∞) (δ ε : ℝ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame matchingPenniesGame P ν w →
    GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν →
    0 ≤ δ → δ < 1 → ε < (1 - δ) / 2 →
    EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
    ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
      Real.log (1 / w.toReal) * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) / ((1 - δ) / 2 - ε) ^ 2

namespace Proof

open GrainOfTruth.Games
open GrainOfTruth.Games.ApproxBoundary (pointPriorOf)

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

private theorem prove : A3TieStatement := by
  intro Index P ν π w δ ε hν hP hdom hthreshold hδ0 hδ1 hε hopt
  let Good : Set (History (Fin 2) (Fin 2)) :=
    {h | 0 < π.historyMass h ∧ 0 < matchingPenniesGame.historyMass ν h ∧
      0 < matchingPenniesGame.evidence P h}
  let NT : Set (History (Fin 2) (Fin 2)) := {h | (π h 1).toReal ≠ 1 / 2}
  let d := ActualPlayLocal.tvPred matchingPenniesGame P ν
  let D := ActualPlayLocal.simGap P ν π δ
  let g := (1 - δ) / 2 - ε
  let B := Real.log (1 / w.toReal) / 2
  have hroot : [] ∈ Good := by
    refine ⟨?_, ?_, hdom.1.trans_le ?_⟩
    · simpa only [Policy.historyMass, List.reverseRecOn_nil] using (zero_lt_one : (0 : ℝ≥0∞) < 1)
    · simpa only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_nil]
        using (zero_lt_one : (0 : ℝ≥0∞) < 1)
    · simpa only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_nil, mul_one]
        using hdom.2 []
  have hchild (h : History (Fin 2) (Fin 2)) (a b : Fin 2) (hh : h ∈ Good)
      (ha : 0 < (π h a).toReal) (hb : 0 < (ν.moveMass h b).toReal) :
      finiteChild matchingPenniesGame h a b ∈ Good := by
    have hπ : 0 < π.historyMass (finiteChild matchingPenniesGame h a b) := by
      rw [GrainOfTruth.Games.ZeroSumGen.Proof.policy_step]
      exact ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne'
    have hmass : 0 < matchingPenniesGame.historyMass ν
        (finiteChild matchingPenniesGame h a b) := by
      rw [GrainOfTruth.Games.ApproxBoundary.Proof.mass_step]
      exact ENNReal.mul_pos hh.2.1.ne' (ENNReal.toReal_pos_iff.mp hb).1.ne'
    exact ⟨hπ, hmass, (ENNReal.mul_pos hdom.1.ne' hmass.ne').trans_le (hdom.2 _)⟩
  have hbounds (h : History (Fin 2) (Fin 2)) : 0 ≤ D h ∧ D h ≤ 1 := by
    have hp := GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.normalized_bounds
      P π hδ0 hδ1 h
    have hq := GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof.normalized_bounds
      (pointPriorOf ν) π hδ0 hδ1 h
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [hp.1, hq.2]
    · linarith [hp.2, hq.1]
  have hlocal := ActualPlayLocal.actual_play_local Index P ν π δ hν hP hδ0 hδ1
  have hbudget (k : ℕ) :
      ActualPlayCount.pathSum matchingPenniesGame ν π (fun h => d h ^ 2) k [] ≤ B := by
    change ActualPlayCount.pathSum matchingPenniesGame ν π
      (fun h => ActualPlayLocal.tvPred matchingPenniesGame P ν h ^ 2) k [] ≤ B
    rw [← mergeSqSum_eq_pathSum P ν π k []]
    exact (ActualPlayMerge.kl_merge 2 matchingPenniesGame Index P ν π w k hν hP hdom).2
  have hcount := ActualPlayCount.actual_play_count 2 2 matchingPenniesGame ν π
    Good NT d D δ g B [] hδ0 hδ1 (sub_pos.mpr hε) hroot hchild
    (fun h _ => hbounds h)
    (fun h hh => hlocal.1 h hh.2.1 hh.2.2)
    (fun h hh hnt => hlocal.2 hthreshold ε h hh.2.1 hh.2.2
      (fun ρ => hopt h ρ hh.1 hh.2.2) hnt)
    hbudget
  intro k
  have hscale : 2 * B = Real.log (1 / w.toReal) := by
    dsimp [B]
    ring
  simpa only [hscale, NT, g] using hcount k

end Proof

theorem actual_play_tie : A3TieStatement := Proof.prove

end GrainOfTruth.Games.ActualPlayTie
