import Library.GrainOfTruth.Paper3.LiteralS2F
import Library.GrainOfTruth.Paper3.LiteralS2H
import Library.GrainOfTruth.Paper3.SamplerLiteral

/-! Composition of the S2 chain (Paper 3 continuation). `LiteralS2H` and `SamplerLiteral` were proved
with `S2FStatement` (their own verbatim copy of the S2F statement) as a premise; `LiteralS2F` proves
that statement. The copies are syntactically identical definitions over identical copies of the
header definitions, so they are definitionally equal and the composition is by `exact`. -/

namespace Paper3.LiteralBridgeFinal

open Paper3.LiteralS2A.LiteralOracle

/-- The S2F statement of `LiteralS2H` holds (it is the statement proved in `LiteralS2F`). -/
theorem s2f_for_s2h : Paper3.LiteralS2H.S2FStatement := by
  exact Paper3.LiteralS2F.optimal_agent

/-- The S2F statement of `SamplerLiteral` holds. -/
theorem s2f_for_tlit : Paper3.SamplerLiteral.S2FStatement := by
  exact Paper3.LiteralS2F.optimal_agent

/-- **Literal bridge (S2, final).** Assuming only KFG, for every rational `0 ≤ δ < 1` the literal
machine-level bridge holds (reflective + step reflective oracle on all `Nat.Partrec.Code` machines,
halting optimal agent code, threshold machine codes, optimality under the literal universal prior
`ζ^O`), and it yields the semantic `ReflectiveBridge δ` used by the conditional headlines. -/
theorem literal_bridge :
    KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
      Paper3.LiteralS2H.LitBridge δ ∧ GrainOfTruth.Games.OracleConditional.ReflectiveBridge (δ : ℝ) :=
  Paper3.LiteralS2H.literal_bridge_of_agent s2f_for_s2h

/-- **T non-vacuity (final).** Assuming only KFG, for every rational `0 ≤ δ < 1` the same-O sampler
algebra is inhabited by the literal instance with `π` globally exactly optimal. -/
theorem sampler_literal :
    KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
      ∃ (O : Query → ℝ) (cr : Nat.Partrec.Code → List Bool → ℝ) (A : Nat.Partrec.Code),
        Paper3.SamplerLiteral.LiteralBridgeMP.IsStepReflective O ∧
        (∀ T y, Paper3.SamplerLiteral.LiteralBridgeMP.Cross O T y (cr T y)) ∧
        ∃ S : Paper3.SamplerLiteral.SameO.SamplerAlgebra
            (Paper3.SamplerLiteral.LiteralBridgeMP.policyOf O A),
          Paper3.SamplerLiteral.SameO.Optimal S (δ : ℝ) ∧
          ∀ h : GrainOfTruth.History (Fin 2) (Fin 2),
            GrainOfTruth.Games.Finite.RewardableZeroCounterGame.evidence
                GrainOfTruth.Games.MatchingPenniesDiscountCountability.matchingPenniesGame S.ζ h =
              GrainOfTruth.Games.Finite.RewardableZeroCounterGame.evidence
                GrainOfTruth.Games.MatchingPenniesDiscountCountability.matchingPenniesGame
                (Paper3.SamplerLiteral.LiteralBridgeMP.zeta cr) h :=
  Paper3.SamplerLiteral.sampler_literal_of_agent s2f_for_tlit

end Paper3.LiteralBridgeFinal
