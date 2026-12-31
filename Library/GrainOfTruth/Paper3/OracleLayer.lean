import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability
import Library.GrainOfTruth.Paper2.H4MeasurePrior

/-! Packaged from `Library/got-batch23/OLINST/root.lean` (proof verbatim; only namespaced and the
headline `target` renamed to `semantic_interface_consistent`). Paper 3 oracle layer: SEMANTIC INTERFACE CONSISTENCY only
(every field of `ThresholdSemantics π` is a hypothesis; optimality of `π` is not included). -/

namespace GrainOfTruth.Games.OracleLayer

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability

/-- Oracle semantic layer for Paper 3 (matching pennies), relative to a same-oracle row strategy `π`
(`p(h) = π(1|h)`). Every field is a HYPOTHESIS transcribing a WHLT 2025 (arXiv 2508.16245 v1) fact:
* `ζ`, `ζ_measure`: the universal completed opponent prior (Thm 20's `ζ = λ̄^O_Q`, completed ⇒ measure).
* `thr s t`: the completed column kernel of the program `C_t^s` that replays the column moves of the
  prefix `s` and then calls `O_1(T_π, h, t)` once (LEDGER_0 §5). Proper ⇒ measure (`thr_measure`).
* `thr_replay`: hard-coding of `s`. `thr_below`/`thr_above`: step-oracle sign law (Def 7/32 with
  completion C3: `q_1 = p(h)`): `p < t ⇒` column `1`, `p > t ⇒` column `0`; at `p = t` unconstrained.
* `wt`, `wt_pos`, `dom`: Thm 20 dominance `ζ ≥ w_{C_t^s} · C_t^s` with a fixed positive weight.
NOT included: optimality of `π` (Thm 18) — the reflective fixed point, kept as a separate hypothesis. -/
structure ThresholdSemantics (π : Policy (Fin 2) (Fin 2)) where
  Index : Type
  ζ : FiniteSemimeasurePrior 2 2 Index
  ζ_measure : ∀ i, IsMeasureKernel (ζ.kernel i)
  thr : History (Fin 2) (Fin 2) → ℚ → FiniteOpponentSemimeasure 2 2
  thr_measure : ∀ s t, IsMeasureKernel (thr s t)
  thr_replay : ∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2))
    (hu : u.length < s.length) (b : Fin 2),
    (thr s t).moveMass u b = if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0
  thr_below : ∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)),
    s.length ≤ u.length → (π u 1).toReal < t → (thr s t).moveMass u 1 = 1
  thr_above : ∀ (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)),
    s.length ≤ u.length → (t : ℝ) < (π u 1).toReal → (thr s t).moveMass u 0 = 1
  wt : History (Fin 2) (Fin 2) → ℚ → ℝ≥0∞
  wt_pos : ∀ s t, 0 < wt s t
  dom : ∀ s t (h : History (Fin 2) (Fin 2)),
    wt s t * matchingPenniesGame.historyMass (thr s t) h ≤ matchingPenniesGame.evidence ζ h

/-- `OLINST` (Paper 3, oracle layer, semantic non-vacuity): for EVERY row strategy `π` the oracle
semantic layer is inhabited — e.g. by threshold kernels that break ties by a fair coin and the
countable mixture prior over all `(s, t)` with summable positive weights. -/
def OLInstStatement : Prop :=
  ∀ π : Policy (Fin 2) (Fin 2), Nonempty (ThresholdSemantics π)

namespace Proof

noncomputable def moveMass (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2))
    (b : Fin 2) : ℝ≥0∞ := by
  classical
  exact
    if hu : u.length < s.length then
      if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0
    else if (π u 1).toReal < (t : ℝ) then
      if b = 1 then 1 else 0
    else if (t : ℝ) < (π u 1).toReal then
      if b = 0 then 1 else 0
    else 2⁻¹

theorem moveMass_sum (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t : ℚ) (u : History (Fin 2) (Fin 2)) :
    ∑ b : Fin 2, moveMass π s t u b = 1 := by
  classical
  by_cases hu : u.length < s.length
  · simp [moveMass, hu]
  · by_cases hlt : (π u 1).toReal < (t : ℝ)
    · simp [moveMass, hu, hlt]
    · by_cases hgt : (t : ℝ) < (π u 1).toReal
      · simp [moveMass, hu, hlt, hgt]
      · simpa only [moveMass, dite_eq_right hu, ite_eq_right hlt, ite_eq_right hgt,
          Fin.sum_univ_two]
          using ENNReal.inv_two_add_inv_two

noncomputable def thresholdKernel (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t : ℚ) : FiniteOpponentSemimeasure 2 2 :=
  ⟨moveMass π s t, fun u => (moveMass_sum π s t u).le⟩

end Proof

theorem semantic_interface_consistent : OLInstStatement := by
  intro π
  let : Countable (Percept (Fin 2)) :=
    Function.Injective.countable (f := fun percept => (percept.observation, percept.reward)) (by
      intro a b hab
      cases a
      cases b
      simpa using hab)
  let Index := History (Fin 2) (Fin 2) × ℚ
  let : Countable Index := inferInstanceAs (Countable (History (Fin 2) (Fin 2) × ℚ))
  obtain ⟨weight, hpos, hsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero Index
  let prior : FiniteSemimeasurePrior 2 2 Index :=
    ⟨fun i => Proof.thresholdKernel π i.1 i.2, weight, hsum.le⟩
  refine ⟨{
    Index := Index
    ζ := prior
    ζ_measure := fun i => Proof.moveMass_sum π i.1 i.2
    thr := Proof.thresholdKernel π
    thr_measure := Proof.moveMass_sum π
    thr_replay := ?_
    thr_below := ?_
    thr_above := ?_
    wt := fun s t => weight (s, t)
    wt_pos := fun s t => hpos (s, t)
    dom := ?_
  }⟩
  · intro s t u hu b
    simp [Proof.thresholdKernel, Proof.moveMass, hu]
  · intro s t u hle hlt
    simp [Proof.thresholdKernel, Proof.moveMass, not_lt.mpr hle, hlt]
  · intro s t u hle hgt
    simp [Proof.thresholdKernel, Proof.moveMass, not_lt.mpr hle, lt_asymm hgt, hgt]
  · intro s t h
    exact le_tsum (fun i : Index =>
      weight i * matchingPenniesGame.historyMass (Proof.thresholdKernel π i.1 i.2) h)
      (s, t)

end GrainOfTruth.Games.OracleLayer
