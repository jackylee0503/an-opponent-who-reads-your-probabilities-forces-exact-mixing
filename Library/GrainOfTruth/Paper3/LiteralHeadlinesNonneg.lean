import Library.GrainOfTruth.Paper3.LiteralEndToEndHeadlines

/-! Paper 3: the oracle-conditional headlines with `0 ≤ δ` (the original statement assumed `0 < δ`,
but the proof uses only `0 ≤ δ`), and the end-to-end literal headlines for rational `0 ≤ δ < 1`. -/

namespace GrainOfTruth.Games.OracleConditional
open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.OracleLayer

/-- Same as `OLCondStatement` but with `0 ≤ δ` instead of `0 < δ`. -/
def OLCondStatementNonneg : Prop :=
  ∀ (π : Policy (Fin 2) (Fin 2)) (S : ThresholdSemantics π) (δ : ℝ),
    0 ≤ δ → δ < 1 → GloballyOptimal S δ →
    (∀ (s : History (Fin 2) (Fin 2)) (t : ℚ),
      matchingPenniesGame.historyMass (S.thr s t) s = 1 → 0 < t → t < 1 →
      ∃ h : History (Fin 2) (Fin 2), s <+: h ∧ (π h 1).toReal = t) ∧
    (∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame (S.thr [] (1 / 2)) π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
      Real.log (1 / (S.wt [] (1 / 2)).toReal) * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) /
        ((1 - δ) / 2) ^ 2)


theorem oracle_conditional_nonneg : OLCondStatementNonneg := by
  intro π S δ hδ0 hδ1 hopt
  have hopt_zero (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2))
      (he : 0 < matchingPenniesGame.evidence S.ζ h) :
      matchingPenniesGame.normalizedValue S.ζ ρ δ h ≤
        matchingPenniesGame.normalizedValue S.ζ π δ h + 0 := by
    simpa only [add_zero] using hopt h ρ he
  constructor
  · intro s t hs ht0 ht1
    have ht0' : 0 < (t : ℝ) := by exact_mod_cast ht0
    have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
    have hgap : 0 < (1 - max (t : ℝ) (1 - t)) / 4 :=
      div_pos (sub_pos.mpr (max_lt_iff.mpr ⟨ht1', by linarith⟩)) (by norm_num)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hgap hδ1
    have htail : δ ^ (n + 1) ≤ ((1 - max (t : ℝ) (1 - t)) - 0) / 4 := by
      rw [pow_succ, sub_zero]
      exact (mul_le_of_le_one_right (pow_nonneg hδ0 _) hδ1.le).trans hn.le
    obtain ⟨h, hsh, _, htie⟩ :=
      GrainOfTruth.Games.ForcedMixing.forced_mixing S.Index S.ζ π s (t : ℝ) δ 0
        (S.wt s t) (n + 1) S.ζ_measure le_rfl ht0' (by simpa only [sub_zero] using ht1')
        hδ0 hδ1 (Nat.succ_pos n) htail hopt_zero
        (Proof.replay_historyMass_one S s t hs) (S.wt_pos s t)
        (fun u hsu _ hu hne => by
          have hmass := Proof.threshold_historyMass_one S s t u hsu hu hne
          simpa only [hmass, mul_one] using S.dom s t u)
    exact ⟨h, hsh, htie⟩
  · have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    have hthreshold :
        GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π (S.thr [] (1 / 2)) := by
      intro h
      constructor
      · intro hh
        exact S.thr_above [] (1 / 2) h (Nat.zero_le _) (by rwa [hhalf])
      · intro hh
        exact S.thr_below [] (1 / 2) h (Nat.zero_le _) (by rwa [hhalf])
    have hgap : 0 < (1 - δ) / 2 := div_pos (sub_pos.mpr hδ1) (by norm_num)
    simpa only [sub_zero] using
      GrainOfTruth.Games.ActualPlayTie.actual_play_tie S.Index S.ζ (S.thr [] (1 / 2))
        π (S.wt [] (1 / 2)) δ 0 (S.thr_measure [] (1 / 2)) S.ζ_measure
        ⟨S.wt_pos [] (1 / 2), S.dom [] (1 / 2)⟩ hthreshold hδ0 hδ1 hgap
        (fun h ρ _ he => hopt_zero h ρ he)


end GrainOfTruth.Games.OracleConditional

open scoped ENNReal
open GrainOfTruth GrainOfTruth.Games.Finite
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open Paper3.LiteralS2A.LiteralOracle
open Paper3.LiteralS2H Paper3.LiteralS2H.LiteralBridgeMP
open GrainOfTruth.Games.OracleLayer GrainOfTruth.Games.OracleConditional

namespace Paper3.LiteralEndToEnd

/-- `literal_headlines` for every rational `0 ≤ δ < 1` (including `δ = 0`). -/
theorem literal_headlines_nonneg :
    KFG → ∀ δ : ℚ, 0 ≤ δ → δ < 1 →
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
    (Paper3.LiteralBridgeFinal.literal_bridge hK δ hδ0 hδ1).1
  have hhead := oracle_conditional_nonneg (policyOf O A) (litSemantics O cr A M hrep hbel habv) (δ : ℝ)
    (by exact_mod_cast hδ0) (by exact_mod_cast hδ1) hopt
  exact ⟨O, cr, A, M, hR, hS, hcr, hA, hrep, hbel, habv, hopt, hhead.1, hhead.2⟩

end Paper3.LiteralEndToEnd
