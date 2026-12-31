import Library.ExactMixing.EveryThreshold
import Library.ExactMixing.ForcedExactMixing

/-! # Section 2. The setting

The words of the paper in Lean. To judge the theorems one has to read only these definitions and the statements in the other
files of this folder.

| Paper | Lean | File in `Library/` |
|---|---|---|
| matching pennies | `matchingPenniesGame` | `GrainOfTruth/Paper3/MatchingPenniesDiscountCountability.lean` |
| history, strategy | `Hist`, `Strategy` | here; `History`, `Policy` in `GrainOfTruth/Paper1/Core/Model.lean` |
| opponent, prior | `Opponent`, `Prior` | here; `GrainOfTruth/Paper1/Games/FiniteGames.lean` |
| the probabilities of an opponent add up to 1 | `IsMeasureKernel` | `GrainOfTruth/Paper2/H4MeasurePrior.lean` |
| `ν(h)`, `P(h)`, `P(c ∣ h)`, `V_P(π, h)` | `prob`, `belief`, `predict`, `value` | here |
| `ε`-optimal at every possible history | `EpsOptimal` | here |
| ... at every possible history on her own path | `EpsOptimalOnPath` | here |
| `P(h) ≥ w ν(h)` for all `h`, with `w > 0` | `Contains` | here |
| reader with threshold `t` from `s` | `Reads` | `ExactMixing/ForcedExactMixing.lean` |
| reader with threshold `t` from the start | `ReaderAt` | `ExactMixing/EveryThreshold.lean` |
| expected sum over the first `k` rounds | `expectedSum` | here |
| expected number of misses of `t` in the first `k` rounds | `misses` | here |
| `d(h)`, `D(h)` | `d`, `D` | here |

A history of this code also records the reward of every round. `Fits s` says that the rewards written down in `s` are those of
the game. A history that does not fit has probability `0`. The weights of a prior may add up to less than `1`. -/

namespace Paper

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games GrainOfTruth.Games.Finite
open H4MeasurePrior (IsMeasureKernel)
open GrainOfTruth.Games.MatchingPenniesDiscountCountability (matchingPenniesGame)
open ExactMixing (Fits Reads)
open Leaning (ReaderAt)

/-- A finite list of rounds. -/
abbrev Hist := History (Fin 2) (Fin 2)

/-- A strategy `π` gives for every history the probabilities of the two actions. `π(1 ∣ h)` is `(π h 1).toReal`. -/
abbrev Strategy := Policy (Fin 2) (Fin 2)

abbrev Opponent := FiniteOpponentSemimeasure 2 2

abbrev Prior (Index : Type) := FiniteSemimeasurePrior 2 2 Index

/-- `ν(h)`: the probability that `ν` plays the opponent's actions in `h`. -/
noncomputable abbrev prob (ν : Opponent) (h : Hist) : ℝ≥0∞ := matchingPenniesGame.historyMass ν h

/-- `P(h)`. The history is possible if this is positive. -/
noncomputable abbrev belief {Index : Type} (P : Prior Index) (h : Hist) : ℝ≥0∞ := matchingPenniesGame.evidence P h

/-- `P(c ∣ h)`. -/
noncomputable abbrev predict {Index : Type} (P : Prior Index) (h : Hist) (c : Fin 2) : ℝ := matchingPenniesGame.predictReal P h c

/-- `V_P(π, h)`, normalized so that winning every round is worth `1`. -/
noncomputable abbrev value {Index : Type} (P : Prior Index) (π : Strategy) (δ : ℝ) (h : Hist) : ℝ :=
  matchingPenniesGame.normalizedValue P π δ h

/-- The prior that consists of `ν` alone. -/
noncomputable abbrev only (ν : Opponent) : Prior Unit := ApproxBoundary.pointPriorOf ν

/-- All opponents in the prior have probabilities that add up to `1`. -/
abbrev Proper {Index : Type} (P : Prior Index) : Prop := ∀ i, IsMeasureKernel (P.kernel i)

/-- `ε`-optimal at every possible history. -/
abbrev EpsOptimal {Index : Type} (P : Prior Index) (δ ε : ℝ) (π : Strategy) : Prop :=
  ∀ (h : Hist) (ρ : Strategy), 0 < belief P h → value P ρ δ h ≤ value P π δ h + ε

/-- `ε`-optimal at every possible history in which every action of hers has positive probability under `π`. -/
abbrev EpsOptimalOnPath {Index : Type} (P : Prior Index) (δ ε : ℝ) (π : Strategy) : Prop :=
  ZeroSumGen.EpsOptimalOnPathGame matchingPenniesGame P δ ε π

/-- `w > 0`, and `P(h) ≥ w ν(h)` for all `h`. -/
abbrev Contains {Index : Type} (P : Prior Index) (ν : Opponent) (w : ℝ≥0∞) : Prop :=
  ZeroSumGen.DominatesKernelGame matchingPenniesGame P ν w

/-- The expectation of `∑ j < k, f (H_j)` when `π` plays against `ν`, by recursion over `k`. -/
noncomputable abbrev expectedSum (π : Strategy) (ν : Opponent) (f : Hist → ℝ) (k : ℕ) : ℝ :=
  ActualPlayCount.pathSum matchingPenniesGame ν π f k []

/-- The expected number of `j < k` with `π(1 ∣ H_j) ≠ t`. For `t = 1/2` this is `S_k`. -/
noncomputable abbrev misses (π : Strategy) (ν : Opponent) (t : ℝ) (k : ℕ) : ℝ :=
  expectedSum π ν ({h | (π h 1).toReal ≠ t}.indicator fun _ => 1) k

/-- The error of the prediction for the next round. `d_eq` says that it is `|P(1 ∣ h) - ν(1 ∣ h)|`. -/
noncomputable abbrev d {Index : Type} (P : Prior Index) (ν : Opponent) (h : Hist) : ℝ :=
  ActualPlayLocal.tvPred matchingPenniesGame P ν h

/-- `|V_P(π, h) - V_ν(π, h)|`. -/
noncomputable abbrev D {Index : Type} (P : Prior Index) (ν : Opponent) (π : Strategy) (δ : ℝ) (h : Hist) : ℝ :=
  ActualPlayLocal.simGap P ν π δ h

/-- In matching pennies the learner wins `1` if the actions are equal, and `0` otherwise. -/
theorem pennies (a c : Fin 2) : matchingPenniesGame.payoff a c = if a = c then 1 else 0 := rfl

theorem d_eq {Index : Type} (P : Prior Index) (ν : Opponent) (hP : Proper P) (hν : IsMeasureKernel ν) (h : Hist)
    (hh : 0 < belief P h) : d P ν h = |predict P h 1 - (ν.moveMass h 1).toReal| := by
  have h1 := Leaning.move_sum hν h
  have h2 := ApproxBoundary.Proof.predict_sum hP h hh
  rw [Fin.sum_univ_two] at h2
  have h3 : (ν.moveMass h 0).toReal - predict P h 0 = predict P h 1 - (ν.moveMass h 1).toReal := by linarith
  change 1 / 2 * ∑ b : Fin 2, |(ν.moveMass h b).toReal - predict P h b| = _
  rw [Fin.sum_univ_two, h3, abs_sub_comm (ν.moveMass h 1).toReal]
  ring

/-- To be `ε`-optimal at every possible history is more than to be so on her own path. -/
theorem onPath {Index : Type} {P : Prior Index} {δ ε : ℝ} {π : Strategy} (h : EpsOptimal P δ ε π) : EpsOptimalOnPath P δ ε π :=
  fun u ρ _ hu => h u ρ hu

/-- For an opponent in the prior, `w` can be his weight. -/
theorem contains_of_weight {Index : Type} (P : Prior Index) (i : Index) (hi : 0 < P.weight i) :
    Contains P (P.kernel i) (P.weight i) :=
  ⟨hi, fun h => _root_.le_tsum (f := fun j => P.weight j * matchingPenniesGame.historyMass (P.kernel j) h) i⟩

/-- A reader from the empty history is a reader from the start. -/
theorem reads_nil (π : Strategy) (t : ℝ) (ν : Opponent) : Reads π (fun _ => t) [] ν ↔ ReaderAt t π ν :=
  ⟨fun H h => ⟨(H.2 h (Nat.zero_le _)).2, (H.2 h (Nat.zero_le _)).1⟩,
    fun H => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun h _ => ⟨(H h).2, (H h).1⟩⟩⟩

/-- A reader from `s` makes `s` possible. -/
theorem reader_plays_past {π : Strategy} {t : Hist → ℝ} {s : Hist} {ν : Opponent} (hν : Reads π t s ν) (hs : Fits s) :
    prob ν s = 1 := by
  suffices ∀ u, u <+: s → matchingPenniesGame.historyMass ν u = 1 from this s List.prefix_rfl
  intro u
  induction u using List.reverseRecOn with
  | nil => intro _; simp [RewardableZeroCounterGame.historyMass]
  | append_singleton v r ih =>
    intro hu
    have hv := ih ((List.prefix_append v [r]).trans hu)
    have hr : r ∈ s := hu.subset (by simp)
    have hl : v.length < s.length := by simpa using hu.length_le
    have hget : s[v.length] = r := by
      obtain ⟨x, rfl⟩ := hu
      simp
    have hm := hν.1 v hl
    simp only [List.get_eq_getElem, hget] at hm
    simp only [RewardableZeroCounterGame.historyMass, List.reverseRecOn_concat] at hv ⊢
    rw [hv, ite_eq_left (hs r hr), one_mul, hm]

end Paper
