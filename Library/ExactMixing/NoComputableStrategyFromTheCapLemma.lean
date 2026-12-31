import Library.GrainOfTruth.Paper2.H5AbstractImpossibility
import Library.GrainOfTruth.Paper2.H5Corollaries
import Library.GrainOfTruth.Paper3.ForcedMixing

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.DetCapCollapse

/-! What papers 1 and 2 say about matching pennies, from one lemma of paper 3 (`det_cap_collapse`).
Check it in a clone of grain-of-truth-series: `lake env lean THIS_FILE`. It uses only the three standard axioms.
Not covered: games other than matching pennies, priors that are not measures, and a failure on the learner's own path. -/

namespace NoComputableStrategy

/-- `0` if the code is at least one half, `1` otherwise. -/
def against (q : RationalCode) : Fin 2 :=
  bif decide (Encodable.encode q.1 % 2 = 0) && decide (q.2.succ ≤ Encodable.encode q.1) then 0 else 1

theorem against_primrec : Primrec against := by
  have hc : Primrec (fun q : RationalCode => Encodable.encode q.1) := Primrec.encode.comp Primrec.fst
  exact Primrec.cond (Primrec.and.comp
    (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2)) (Primrec.const 0)).decide
    (Primrec.nat_le.comp (Primrec.succ.comp Primrec.snd) hc).decide) (Primrec.const 0) (Primrec.const 1)

theorem against_spec (q : RationalCode) :
    (against q = 0 ∧ (1 : ℝ) / 2 ≤ (q.value : ℝ)) ∨ (against q = 1 ∧ (q.value : ℝ) ≤ 1 / 2) := by
  rcases q with ⟨z, d⟩
  have hd : (0 : ℝ) < (d.succ : ℝ) := by positivity
  have hv : ((RationalCode.value (z, d) : ℚ) : ℝ) = (z : ℝ) / (d.succ : ℝ) := by
    simp [RationalCode.value]
  rw [hv]
  cases z with
  | negSucc j =>
    right
    have hodd : ¬ (2 * j + 1) % 2 = 0 := by omega
    refine ⟨?_, ?_⟩
    · change (bif decide ((2 * j + 1) % 2 = 0) && _ then (0 : Fin 2) else 1) = 1
      simp [hodd]
    · have : (Int.negSucc j : ℝ) / (d.succ : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show Int.negSucc j ≤ 0 by omega)) hd.le
      linarith
  | ofNat j =>
    have he : against (Int.ofNat j, d) = if d.succ ≤ 2 * j then 0 else 1 := by
      change (bif decide ((2 * j) % 2 = 0) && decide (d.succ ≤ 2 * j) then (0 : Fin 2) else 1) = _
      by_cases h : d.succ ≤ 2 * j <;> simp [h]
    have hj : ((Int.ofNat j : ℤ) : ℝ) = (j : ℝ) := by simp
    rw [he, hj]
    by_cases h : d.succ ≤ 2 * j
    · left
      refine ⟨ite_eq_left h, ?_⟩
      rw [div_le_div_iff₀ (by norm_num) hd]
      have : (d.succ : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast h
      linarith
    · right
      refine ⟨ite_eq_right h, ?_⟩
      rw [div_le_div_iff₀ hd (by norm_num)]
      have : 2 * (j : ℝ) ≤ (d.succ : ℝ) := by exact_mod_cast (not_le.mp h).le
      linarith

/-- The heart of papers 1 and 2 for matching pennies, from the tool lemma of paper 3: no strategy
that a closed class can estimate is `ε`-optimal at every history, for any `ε < 1/2`, any discount
factor and any prior of measures that covers the pure opponents of the class. -/
theorem no_estimable_strategy (C : H5Abstract.ClosedClass) {Index : Type}
    (P : FiniteSemimeasurePrior 2 2 Index)
    (hP : ∀ i, H4MeasurePrior.IsMeasureKernel (P.kernel i))
    (hcov : H5Abstract.CoversPureIn C P) (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hε : 0 ≤ ε) (hε' : ε < 1 / 2)
    (π : Policy (Fin 2) (Fin 2)) (hπ : H5Abstract.DetEst C π) :
    ∃ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h ∧
      matchingPenniesGame.normalizedValue P π δ h + ε <
        matchingPenniesGame.normalizedValue P ρ δ h := by
  obtain ⟨approx, hmem, happ⟩ := hπ
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 - ε by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hk' : (1 : ℝ) / 2 ^ k < 1 / 2 - ε := by simpa [one_div, inv_pow] using hk
  let move : EncodedHistory (Fin 2) (Fin 2) → Fin 2 := fun u => against (approx (u, 1, k))
  have hmove : C.mem move := C.comp (C.of_computable against_primrec.to_comp)
    (C.comp hmem (C.of_computable (f := fun u : EncodedHistory (Fin 2) (Fin 2) => (u, (1 : Fin 2), k))
      (Computable.pair Computable.id (Computable.const (1, k)))))
  obtain ⟨i, hi, hker⟩ := hcov move hmove
  let opp : History (Fin 2) (Fin 2) → Fin 2 := fun h => move h.encode
  let c : ℝ := 1 / 2 + 1 / 2 ^ k
  have hhard : hardcodeOpp [] opp = opp := by funext u; simp [hardcodeOpp]
  have hgap : ε < 1 - c := by dsimp [c]; linarith
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ((1 - c) - ε) / 4 by linarith) hδ'
  have hL : δ ^ (L₀ + 1) ≤ ((1 - c) - ε) / 4 := by
    rw [pow_succ]
    nlinarith [pow_nonneg hδ L₀]
  obtain ⟨h, ρ, -, -, he, hb⟩ := det_cap_collapse 2 2 matchingPenniesGame 1
    (fun b => ⟨b, by simp [matchingPenniesGame]⟩) Index P π opp [] c δ ε (P.weight i) (L₀ + 1) hP
    (by linarith) hε hgap hδ hδ' (Nat.succ_pos _) hL
    (by simp [RewardableZeroCounterGame.historyMass])
    (fun u _ _ _ => by
      have hsum : (π u 0).toReal + (π u 1).toReal = 1 := by
        have hmass : π u 0 + π u 1 = 1 := by
          simpa [tsum_fintype, Fin.sum_univ_two] using (π u).tsum_coe
        rw [← ENNReal.toReal_add (PMF.apply_ne_top (π u) 0) (PMF.apply_ne_top (π u) 1),
          hmass, ENNReal.toReal_one]
      have ha := abs_le.mp (happ u 1 k)
      rcases against_spec (approx (u.encode, 1, k)) with ⟨h0, hv⟩ | ⟨h1, hv⟩
      · have : opp u = 0 := h0
        simp only [this, Fin.sum_univ_two, matchingPenniesGame, c]
        norm_num
        have := ha.2
        norm_num at this
        linarith
      · have : opp u = 1 := h1
        simp only [this, Fin.sum_univ_two, matchingPenniesGame, c]
        norm_num
        have := ha.1
        norm_num at this
        linarith)
    hi
    (fun u _ _ hu => by
      rw [hhard] at hu
      calc P.weight i = P.weight i * matchingPenniesGame.historyMass (P.kernel i) u := by
            rw [hker]; change _ = _ * matchingPenniesGame.historyMass (ofPureOpponent opp) u
            rw [hu, mul_one]
        _ ≤ matchingPenniesGame.evidence P u :=
            ENNReal.le_tsum (f := fun j => P.weight j * matchingPenniesGame.historyMass (P.kernel j) u) i)
  exact ⟨h, ρ, he, hb⟩

/-- The strategies that a program computes with the help of an oracle `X`. -/
theorem no_strategy_from_an_oracle (X : ℕ → Bool) {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (hP : ∀ i, H4MeasurePrior.IsMeasureKernel (P.kernel i))
    (hcov : H5Abstract.CoversPureIn (H5Corollaries.oracleClass X) P) (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hε : 0 ≤ ε) (hε' : ε < 1 / 2)
    (π : Policy (Fin 2) (Fin 2)) (hπ : H5Abstract.DetEst (H5Corollaries.oracleClass X) π) :
    ∃ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h ∧
      matchingPenniesGame.normalizedValue P π δ h + ε <
        matchingPenniesGame.normalizedValue P ρ δ h :=
  no_estimable_strategy (H5Corollaries.oracleClass X) P hP hcov δ ε hδ hδ' hε hε' π hπ

/-- Paper 1's case: the strategies that a program computes. -/
theorem no_computable_strategy {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (hP : ∀ i, H4MeasurePrior.IsMeasureKernel (P.kernel i))
    (hcov : H4MeasurePrior.CoversComputablePureOpponents P) (δ ε : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hε : 0 ≤ ε) (hε' : ε < 1 / 2)
    (π : Policy (Fin 2) (Fin 2)) (hπ : Policy.Computable π) :
    ∃ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h ∧
      matchingPenniesGame.normalizedValue P π δ h + ε <
        matchingPenniesGame.normalizedValue P ρ δ h :=
  no_estimable_strategy H5Corollaries.computableClass P hP hcov δ ε hδ hδ' hε hε' π hπ

end NoComputableStrategy

#print axioms NoComputableStrategy.no_estimable_strategy
#print axioms NoComputableStrategy.no_computable_strategy
#print axioms NoComputableStrategy.no_strategy_from_an_oracle
