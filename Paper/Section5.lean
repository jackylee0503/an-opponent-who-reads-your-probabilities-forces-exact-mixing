import Paper.Section2
import Library.GrainOfTruth.Paper3.StoppingEnergy

/-! # Section 5. How often the learner misses -/

namespace Paper

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games GrainOfTruth.Games.Finite
open H4MeasurePrior (IsMeasureKernel)
open GrainOfTruth.Games.MatchingPenniesDiscountCountability (matchingPenniesGame)
open Leaning (ReaderAt)

/-- **Lemma 5.1**, the predictions. -/
theorem lemma_5_1_d {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (ν : Opponent) (hν : IsMeasureKernel ν)
    (w : ℝ≥0∞) (hw : Contains P ν w) (k : ℕ) :
    expectedSum π ν (fun h => d P ν h ^ 2) k ≤ 1 / 2 * Real.log (1 / w.toReal) := by
  have := (ActualPlayMerge.kl_merge 2 matchingPenniesGame Index P ν π w k hν hP hw).2
  rw [Leaning.Count.Aux_target.mergeSqSum_eq_pathSum P ν π k []] at this
  exact this.trans_eq (by ring)

/-- **Lemma 5.1**, the value of her own strategy. -/
theorem lemma_5_1_D {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (ν : Opponent) (hν : IsMeasureKernel ν)
    (w : ℝ≥0∞) (hw : Contains P ν w) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (k : ℕ) :
    expectedSum π ν (fun h => D P ν π δ h ^ 2) k ≤ 1 / (2 * (1 - δ)) * Real.log (1 / w.toReal) :=
  ((Paper3.StoppingEnergy.stopping_energy Index P ν π w δ hν hP hw hδ hδ').1 k).trans_eq (by ring)

/-- What the learner hopes to win above the fair coin, up to `ε`. -/
noncomputable abbrev x {Index : Type} (P : Prior Index) (π : Strategy) (δ ε : ℝ) (h : Hist) : ℝ := value P π δ h + ε - 1 / 2

/-- The history `h` followed by one more round. -/
noncomputable abbrev next (h : Hist) (a c : Fin 2) : Hist := finiteChild matchingPenniesGame h a c

/-- **Lemma 5.2.** It is enough that `h` is possible and that `π` is `ε`-optimal there. -/
theorem lemma_5_2 {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (ν : Opponent) (hν : IsMeasureKernel ν)
    (δ ε t : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hε : 0 ≤ ε) (ht : 0 < t) (ht' : t < 1) (hr : ReaderAt t π ν)
    (h : Hist) (hh : 0 < belief P h) (hopt : ∀ ρ : Strategy, value P ρ δ h ≤ value P π δ h + ε) :
    ∃ σ : Fin 2 → ℝ, (∀ a, 0 ≤ σ a) ∧ ∑ a, σ a = 1 ∧ (∀ a, min t (1 - t) * σ a ≤ (π h a).toReal) ∧
      x P π δ ε h + (if (π h 1).toReal ≠ t then (1 - δ) / 2 else 0) ≤
        d P ν h + δ * (∑ a, σ a * ∑ c, (ν.moveMass h c).toReal * x P π δ ε (next h a c)) + ε / min t (1 - t) :=
  Leaning.hope_step hν hP hδ hδ' ht ht' hr hε h hh hopt

/-- **Lemma 5.3.** -/
theorem lemma_5_3 {Index : Type} (P : Prior Index) (hP : Proper P) (π : Strategy) (ν : Opponent) (hν : IsMeasureKernel ν)
    (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1) (hr : ReaderAt (1 / 2) π ν) (h : Hist) (hνh : 0 < prob ν h) (hh : 0 < belief P h)
    (hopt : ∀ ρ : Strategy, value P ρ δ h ≤ value P π δ h + ε) (lean : (π h 1).toReal ≠ 1 / 2) :
    (1 - δ) / 2 - ε + (1 - δ) * |(π h 1).toReal - 1 / 2| ≤ (1 - δ) * d P ν h + D P ν π δ h :=
  (by ring : _ = (1 - δ) * (1 / 2 + |(π h 1).toReal - 1 / 2|) - ε).trans_le
    (Leaning.tilt_step hν hP hδ hδ' hr ε h hνh hh hopt lean)

end Paper
