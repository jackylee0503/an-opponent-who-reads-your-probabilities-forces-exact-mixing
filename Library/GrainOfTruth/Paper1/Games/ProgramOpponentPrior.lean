/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.OpponentCoverage
public import Mathlib.Computability.PartrecCode
import Mathlib.Tactic.NormNum

/-! # Explicit universal semimeasure prior in simultaneous Matching Pennies

Promoted from verified Target #001 (`non_vacuity_witness` + `target_proof`).
Constructs the canonical `Nat.Partrec.Code`-indexed simultaneous opponent semimeasure prior
`programOpponentPrior` with fixed computable geometric weights `2^(-1 - n)` and proves that
no computable randomized policy is uniformly `ε`-Bayes-optimal across reachable positive-evidence
histories for any `δ ∈ [0, 1)` and `ε + ε / ((1/4) * (1 - δ)) < 1`.
-/

@[expose] public section

namespace GrainOfTruth.MatchingPennies

open scoped ENNReal

/-- Decode a partial-recursive program output on an encoded player history as a Boolean move;
non-halting programs contribute zero move mass (termination), yielding a genuine simultaneous
opponent semimeasure without action-spy termination tricks. -/
noncomputable def programOpponentKernel (program : Nat.Partrec.Code) : OpponentSemimeasure where
  moveMass history move := by
    classical
    let out : Part Bool :=
      (program.eval (Encodable.encode history.encode)).bind fun n =>
        (Encodable.decode (α := Bool) n : Part Bool)
    exact if move ∈ out then 1 else 0
  mass_le_one history := by
    classical
    dsimp only
    set out : Part Bool :=
      (program.eval (Encodable.encode history.encode)).bind fun n =>
        (Encodable.decode (α := Bool) n : Part Bool)
    rcases Part.eq_none_or_eq_some out with hnone | ⟨b, hsome⟩
    · simp [hnone]
    · cases b <;> simp [hsome]

/-- Canonical universal semimeasure prior over partial-recursive opponent programs in Matching
Pennies with fixed geometric weights `2^(-1 - n)` chosen independently of `δ` and `ε`. -/
noncomputable def programOpponentPrior : SemimeasurePrior ℕ where
  kernel n := programOpponentKernel
    ((Encodable.decode (α := Nat.Partrec.Code) n).getD Nat.Partrec.Code.zero)
  weight n := (2 : ℝ≥0∞) ^ (-1 - n : ℤ)
  total_le_one := ENNReal.tsum_two_zpow_neg_add_one.le

theorem programOpponentPrior_computable_weights :
    ∃ weights : ℕ → RationalCode, _root_.Computable weights ∧
      ∀ n, ((weights n).value : ℝ) = (programOpponentPrior.weight n).toReal := by
  let denominator : ℕ → ℕ := Nat.rec 2 fun _ d => d * 2
  have hprim : Primrec denominator :=
    Primrec.nat_rec₁ 2 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂
  have hpow (n : ℕ) : denominator n = 2 ^ (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change denominator n * 2 = 2 ^ (n + 1 + 1)
      rw [ih]
      exact (pow_succ 2 (n + 1)).symm
  refine ⟨fun n => (1, denominator n - 1), ?_, ?_⟩
  · exact ((Primrec.const 1).pair (Primrec.nat_sub.comp hprim (Primrec.const 1))).to_comp
  · intro n
    have hpos : 0 < (2 : ℕ) ^ (n + 1) := pow_pos (by decide) _
    have hsucc : ((2 : ℕ) ^ (n + 1) - 1).succ = 2 ^ (n + 1) := by omega
    have hexp : (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) := by omega
    have hw : (programOpponentPrior.weight n).toReal = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      change ((2 : ℝ≥0∞) ^ (-1 - (n : ℤ))).toReal = _
      rw [hexp, ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow]
      norm_num
    rw [hw]
    norm_num [RationalCode.value, hpow, hsucc, one_div]

theorem programOpponentPrior_covers (move : PlayerHistory → Bool)
    (hmove : Policy.Computable (fun history => PMF.pure (move history))) :
    ∃ n : ℕ, programOpponentPrior.kernel n = OpponentSemimeasure.ofPureOpponent move ∧
      0 < programOpponentPrior.weight n := by
  obtain ⟨select, hselect, agrees⟩ := hmove.exists_selector_eq
  let partialOut : EncodedHistory Bool Bool →. Bool := select
  have hrec : Nat.Partrec (fun n =>
      Part.bind (Encodable.decode (α := EncodedHistory Bool Bool) n : Part _)
        fun input => (partialOut input).map Encodable.encode) := hselect
  obtain ⟨program, hcode⟩ := Nat.Partrec.Code.exists_code.mp hrec
  refine ⟨Encodable.encode program, ?_, ENNReal.zpow_pos (by norm_num) (by simp) _⟩
  have hkernel : programOpponentPrior.kernel (Encodable.encode program) =
      programOpponentKernel program := by
    simp [programOpponentPrior]
  rw [hkernel]
  cases h : programOpponentKernel program with
  | mk mm hm =>
    have heq : mm = (OpponentSemimeasure.ofPureOpponent move).moveMass := by
      funext history b
      have heval : program.eval (Encodable.encode history.encode) =
          Part.some (Encodable.encode (select history.encode)) := by
        rw [hcode]
        simp [partialOut, Encodable.encodek]
      have hmm : mm history b = (programOpponentKernel program).moveMass history b := by
        rw [h]
      rw [hmm]
      dsimp [programOpponentKernel, OpponentSemimeasure.ofPureOpponent]
      rw [heval]
      simp [Encodable.encodek, agrees]
    cases h2 : OpponentSemimeasure.ofPureOpponent move with
    | mk mm2 hm2 =>
      rw [h2] at heq
      subst heq
      rfl

theorem programOpponentPrior_no_computable_uniform_bayes_response
    (policy : Policy Bool Bool) (computable : policy.Computable)
    (discount ε : ℝ) (nonnegative : 0 ≤ discount) (ltOne : discount < 1)
    (errorNonnegative : 0 ≤ ε) (errorSmall : ε + ε / ((1 / 4) * (1 - discount)) < 1) :
    ∃ (history : PlayerHistory) (action : Bool),
      0 < policy.historyMass history * programOpponentPrior.evidence history ∧
      (programOpponentPrior.discountedEvaluation policy discount nonnegative ltOne).value
        history + ε <
      (programOpponentPrior.discountedEvaluation
        (SemimeasurePrior.forceAt policy history action) discount nonnegative ltOne).value
        history :=
  SemimeasurePrior.no_computable_response_of_opponent_coverage
    programOpponentPrior policy computable programOpponentPrior_covers
    discount ε nonnegative ltOne errorNonnegative errorSmall

end GrainOfTruth.MatchingPennies
