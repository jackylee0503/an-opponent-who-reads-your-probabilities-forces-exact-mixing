import Library.GrainOfTruth.Paper3.LiteralBridgeFinal

/-! End-to-end literal headlines (Paper 3 continuation). `Paper3.LiteralBridgeFinal.literal_bridge`
returns `LitBridge δ ∧ ReflectiveBridge δ`, where the second conjunct is an independent existential.
Here the threshold semantics is built from the SAME `O, cr, A, M` that witness `LitBridge`, and the
headlines (a), (b) of `OracleConditional.oracle_conditional` are stated for the literal agent
`policyOf O A` against the literal threshold machines `M s t`. -/

open scoped ENNReal
open GrainOfTruth GrainOfTruth.Games.Finite
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open Paper3.LiteralS2A.LiteralOracle
open Paper3.LiteralS2H Paper3.LiteralS2H.LiteralBridgeMP
open GrainOfTruth.Games.OracleLayer GrainOfTruth.Games.OracleConditional

namespace Paper3.LiteralEndToEnd

/-- The threshold semantics of the literal agent `policyOf O A`, built from the machine kernels of the
threshold codes `M s t`, the literal universal prior `zeta cr` and the prior weights `wt (M s t)`. The
three hypotheses are exactly the threshold-machine clauses of `LitBridge`. -/
noncomputable def litSemantics (O : Query → ℝ) (cr : Nat.Partrec.Code → List Bool → ℝ)
    (A : Nat.Partrec.Code) (M : Hist → ℚ → Nat.Partrec.Code)
    (hrep : ∀ (s : Hist) (t : ℚ) (u : Hist) (hu : u.length < s.length) (b : Fin 2),
      (machKernel cr (M s t)).moveMass u b =
        if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0)
    (hbel : ∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
      (policyOf O A u 1).toReal < t → (machKernel cr (M s t)).moveMass u 1 = 1)
    (habv : ∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
      (t : ℝ) < (policyOf O A u 1).toReal → (machKernel cr (M s t)).moveMass u 0 = 1) :
    ThresholdSemantics (policyOf O A) where
  Index := Nat.Partrec.Code
  ζ := zeta cr
  ζ_measure := fun T h => bern_sum (cr T (enc h))
  thr := fun s t => machKernel cr (M s t)
  thr_measure := fun s t h => bern_sum (cr (M s t) (enc h))
  thr_replay := hrep
  thr_below := hbel
  thr_above := habv
  wt := fun s t => LiteralBridgeMP.wt (M s t)
  wt_pos := fun s t => pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  dom := fun s t h =>
    le_tsum
      (fun T : Nat.Partrec.Code => LiteralBridgeMP.wt T *
        matchingPenniesGame.historyMass (machKernel cr T) h)
      (M s t)

/-- **Literal headlines, end to end.** Assuming only KFG, for every rational `0 < δ < 1` there are a
reflective (and step reflective) oracle `O` with completion `cr`, an a.s.-halting agent code `A`, and
threshold codes `M s t` (replay `s`, then play `1` surely where `π_A(1|u) < t` and `0` surely where
`π_A(1|u) > t`) such that the literal policy `π_A = policyOf O A` is globally exactly Bayes-optimal
under the literal universal prior `zeta cr`, and for THAT agent and THOSE machines:
(a) for every prefix `s` valid for `M s t` and every rational `t ∈ (0,1)` some `h ⊒ s` has
    `π_A(1|h) = t` exactly;
(b) against the threshold machine `M [] (1/2)`, the expected number of non-tie rounds of actual play
    is at most `log(1/w)·((1−δ)² + (1−δ)⁻²)/((1−δ)/2)²` at every horizon, `w = wt (M [] (1/2))`. -/
theorem literal_headlines :
    KFG → ∀ δ : ℚ, 0 < δ → δ < 1 →
      ∃ (O : Query → ℝ) (cr : Nat.Partrec.Code → List Bool → ℝ) (A : Nat.Partrec.Code)
        (M : Hist → ℚ → Nat.Partrec.Code),
        IsReflective O ∧ IsStepReflective O ∧ (∀ T y, Cross O T y (cr T y)) ∧
        (∀ h : Hist, outProb O A (enc h) true + outProb O A (enc h) false = 1) ∧
        (∀ (s : Hist) (t : ℚ) (u : Hist) (hu : u.length < s.length) (b : Fin 2),
          (machKernel cr (M s t)).moveMass u b =
            if b = (s.get ⟨u.length, hu⟩).2.observation then 1 else 0) ∧
        (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
          (policyOf O A u 1).toReal < t → (machKernel cr (M s t)).moveMass u 1 = 1) ∧
        (∀ (s : Hist) (t : ℚ) (u : Hist), s.length ≤ u.length →
          (t : ℝ) < (policyOf O A u 1).toReal → (machKernel cr (M s t)).moveMass u 0 = 1) ∧
        (∀ (h : Hist) (ρ : Policy (Fin 2) (Fin 2)),
          0 < matchingPenniesGame.evidence (zeta cr) h →
          matchingPenniesGame.normalizedValue (zeta cr) ρ (δ : ℝ) h ≤
            matchingPenniesGame.normalizedValue (zeta cr) (policyOf O A) (δ : ℝ) h) ∧
        (∀ (s : Hist) (t : ℚ),
          matchingPenniesGame.historyMass (machKernel cr (M s t)) s = 1 → 0 < t → t < 1 →
          ∃ h : Hist, s <+: h ∧ (policyOf O A h 1).toReal = t) ∧
        (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame
            (machKernel cr (M [] (1 / 2))) (policyOf O A)
            ({h | (policyOf O A h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
          Real.log (1 / (LiteralBridgeMP.wt (M [] (1 / 2))).toReal) *
            ((1 - (δ : ℝ)) ^ 2 + 1 / (1 - (δ : ℝ)) ^ 2) / ((1 - (δ : ℝ)) / 2) ^ 2) := by
  intro hK δ hδ0 hδ1
  obtain ⟨O, hR, hS, cr, hcr, A, M, hA, hrep, hbel, habv, hopt⟩ :=
    (Paper3.LiteralBridgeFinal.literal_bridge hK δ hδ0.le hδ1).1
  have hhead := oracle_conditional (policyOf O A) (litSemantics O cr A M hrep hbel habv) (δ : ℝ)
    (by exact_mod_cast hδ0) (by exact_mod_cast hδ1) hopt
  exact ⟨O, cr, A, M, hR, hS, hcr, hA, hrep, hbel, habv, hopt, hhead.1, hhead.2⟩

end Paper3.LiteralEndToEnd

