/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.LengthPrior
public import Library.GrainOfTruth.Paper1.Games.RandomizedLengthPrior
import Library.GrainOfTruth.Paper1.Games.NormalizedStageMinimax

/-! # Full T3 for all computable randomized policies under the length prior `P_len`

Promoted from verified TARGET-017 (gate PASS SUBSTANTIVE, Opus PASS SUBSTANTIVE x2;
sprint 20261205-0402, commit 15906f5).

Main results:
* `t3_full_proof : T3FullStatement` — for the fixed constructor-tree length prior `P_len`,
  for every `G : Antagonistic2x2Game` there is `ε̄ > 0` such that for every `δ ∈ [0, 1)` and
  every computable, possibly randomized, policy `π` (with NO support or vanishing restriction),
  there is a reachable history (positive `π`-mass and positive evidence) at which some policy
  beats `π` by more than `ε̄` in normalized value `(1 - δ) * V`.
* `t3_full_non_vacuity : T3FullNonVacuityStatement` — concrete alternating-policy witness.

Proof outline (`research/drafts/T3/20261205-0050/synthesis.md` §1–2):
1. Construct a single computable block-replay opponent `K` with square marker rounds `j^2`
   and an `a`-stage minimizer `base` + mixture detector `detect` on offsets `1..j`.
2. On the marker-restricted replay tree `MarkerTree`, evidence has a positive infimum `c > 0`,
   yielding a marker history `h` with `c / e(h) > 1 - a` and `δ^(j+1) < a`.
3. Detected branch (`detected_mixture_loss`): if any reachable history in the block triggers
   `detect`, reward the minority action and subsequent pure selector while punishing first
   deviation with `base` through the rest of the block.
4. Undetected branch (`undetected_safe_value` + `marker_wrapper_gain`): otherwise safe-action
   continuation value is `< 4a`, while the fixed square-marker truncation wrapper `Q_□`
   supplies persistent continuation mass `≥ λ · g · β > 15a` for constant `!s`.
-/

@[expose] public section

namespace GrainOfTruth.Games.FullLengthPrior

open scoped ENNReal
open GrainOfTruth.MatchingPennies GrainOfTruth.Games
open Nat.Partrec (Code)
open GrainOfTruth.Games.LengthPrior (LengthKraft programLengthPrior HasComputablePositiveWeights
  normalizedValue componentFinite nonVacuityGame lengthWeight_total)
open GrainOfTruth.Games.RandomizedLengthPrior (evidenceReal stageReward wrapperFactor
  witnessCoin witnessHistory)

/-- An alternating randomized policy (outside both TARGET-015 classes) has a concrete loss. -/
def T3FullNonVacuityStatement : Prop :=
  ∃ (kraft : LengthKraft) (G : Antagonistic2x2Game) (π : Policy Bool Bool),
    0 < G.gap ∧ G.gap = 1 / 32 ∧
    G.payoff false false = 1 ∧ G.payoff true true = 1 / 32 ∧
    G.counterMove false = true ∧ G.counterMove true = false ∧
    let P := programLengthPrior kraft
    let h : PlayerHistory := [(true, G.percept true false)]
    let ρ : Policy Bool Bool := fun _ => PMF.pure false
    HasComputablePositiveWeights P ∧
    π.Computable ∧
    (∀ u : PlayerHistory, if u.length % 2 = 0 then π u = PMF.pure true
      else π u false = 1 / 64) ∧
    0 < π.historyMass h ∧ 0 < G.evidence P h ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      normalizedValue G P π δ h + 1 / 16 < normalizedValue G P ρ δ h

/-- Uniform loss for every computable randomized policy under the fixed length prior. -/
def T3FullStatement : Prop :=
  ∃ kraft : LengthKraft,
    let P := programLengthPrior kraft
    ∀ G : Antagonistic2x2Game,
      ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
          ∀ π : Policy Bool Bool, π.Computable →
            ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              normalizedValue G P π δ h + ε < normalizedValue G P ρ δ h

abbrev Enc := EncodedHistory Bool Bool

def marker (n : ℕ) : Prop := Nat.sqrt n ^ 2 = n

instance (n : ℕ) : Decidable (marker n) :=
  inferInstanceAs (Decidable (Nat.sqrt n ^ 2 = n))

def child (G : Antagonistic2x2Game) (h : PlayerHistory) (a b : Bool) : PlayerHistory :=
  h ++ [(a, G.percept a b)]

def markerCut (u : Enc) : Enc :=
  match (List.range u.length).find? (fun i =>
      decide (marker i) && (u[i]?).any (fun r => decide (0 < r.2.2.1))) with
  | none => u
  | some i => u.take i

def squareTruncation (n : ℕ) : ℕ :=
  Encodable.encode (markerCut ((Encodable.decode (α := Enc) n).getD []))

def markerClean (h : PlayerHistory) : Prop :=
  ∀ (i : ℕ) (round : Bool × Percept Bool),
    marker i → h[i]? = some round → round.2.reward = 0

def safeAction (G : Antagonistic2x2Game) (b : Bool) : Bool :=
  if G.counterMove false = b then false else true

def minorMass (π : Policy Bool Bool) (h : PlayerHistory) : ℝ :=
  min (π h false).toReal (π h true).toReal

def firstDetection (detect : Enc → Option Bool) (u : Enc) : Option ℕ :=
  let j := Nat.sqrt u.length
  let base := j ^ 2
  ((List.range (min (u.length - base) j)).map (fun i => base + i + 1)).find?
    (fun i => (detect (u.take i)).isSome)

def designated (detect : Enc → Option Bool) (select : Enc → Bool)
    (start : ℕ) (u : Enc) : Bool :=
  if u.length = start then (detect u).getD (select u) else select u

def aligned (pick : Enc → Bool) (start : ℕ) (u : Enc) : Bool :=
  (List.range u.length).all (fun i =>
    decide (i < start) || (u[i]?).any (fun r => r.1 == pick (u.take i)))

def blockReplay (G : Antagonistic2x2Game) (base : Enc → Bool)
    (detect : Enc → Option Bool) (select : Enc → Bool) (u : Enc) : Bool :=
  match firstDetection detect u with
  | none => base u
  | some i =>
    let pick := designated detect select i
    if aligned pick i u then G.counterMove (!(pick u)) else base u

inductive MarkerTree (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (move : PlayerHistory → Bool) : PlayerHistory → Prop
  | root : MarkerTree G π move []
  | next {h : PlayerHistory} {a : Bool} :
      MarkerTree G π move h → 0 < π h a →
      (marker h.length → a = safeAction G (move h)) →
      MarkerTree G π move (child G h a (move h))

noncomputable def replayValue (G : Antagonistic2x2Game) (move : PlayerHistory → Bool)
    (σ : Policy Bool Bool) (δ : ℝ) (N : ℕ) (h : PlayerHistory) : ℝ :=
  (1 - δ) * componentFinite G (OpponentSemimeasure.ofPureOpponent move) σ δ N h

private theorem decide_int_pos_primrec : Primrec (fun z : ℤ => decide (0 < z)) := by
  have hencode : Primrec (Encodable.encode : ℤ → ℕ) := Primrec.encode
  refine (Primrec.and.comp
    ((Primrec.eq.comp (Primrec.nat_mod.comp hencode (Primrec.const 2))
      (Primrec.const 0)).decide)
    ((Primrec.nat_lt.comp (Primrec.const 0) hencode).decide)).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change (decide ((2 * n) % 2 = 0) && decide (0 < 2 * n)) = decide (0 < (n : ℤ))
    have hpos : (0 < 2 * n) ↔ (0 < (n : ℤ)) := by omega
    simp [hpos]
  | negSucc n =>
    change (decide ((2 * n + 1) % 2 = 0) && decide (0 < 2 * n + 1)) =
      decide (0 < Int.negSucc n)
    have hneg : ¬ 0 < Int.negSucc n := by omega
    simp [hneg]

private theorem markerCut_primrec : Primrec markerCut := by
  let qualifies (u : Enc) (i : ℕ) : Bool :=
    decide (marker i) && (u[i]?).any (fun r => decide (0 < r.2.2.1))
  have hmarker : Primrec (fun i => decide (marker i)) := by
    simpa only [marker, pow_two, id_eq] using
      (Primrec.eq.comp (Primrec.nat_mul.comp Primrec.nat_sqrt Primrec.nat_sqrt)
        Primrec.id).decide
  have hpositive : Primrec (fun r : Bool × Bool × RationalCode => decide (0 < r.2.2.1)) :=
    decide_int_pos_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hany : Primrec (fun o : Option (Bool × Bool × RationalCode) =>
      o.any (fun r => decide (0 < r.2.2.1))) :=
    (Primrec.option_getD.comp (Primrec.option_map₁ hpositive) (Primrec.const false)).of_eq
      (fun o => by cases o <;> rfl)
  have hqualifies : Primrec₂ qualifies :=
    Primrec.and.comp₂ (hmarker.comp₂ Primrec₂.right) (hany.comp₂ Primrec.list_getElem?)
  have hindex := Primrec.list_findIdx (Primrec.list_range.comp Primrec.list_length) hqualifies
  refine (Primrec.list_take.comp hindex Primrec.id).of_eq fun u => ?_
  change u.take ((List.range u.length).findIdx (qualifies u)) =
    match (List.range u.length).find? (qualifies u) with
    | none => u
    | some i => u.take i
  let i := (List.range u.length).findIdx (qualifies u)
  rw [List.find?_eq_getElem?_findIdx]
  change u.take i = match (List.range u.length)[i]? with
    | none => u
    | some j => u.take j
  by_cases hi : i < u.length
  · rw [List.getElem?_range hi]
  · have hle : i ≤ u.length := by simpa [i] using
      (List.findIdx_le_length (xs := List.range u.length) (p := qualifies u))
    have heq : i = u.length := le_antisymm hle (Nat.le_of_not_gt hi)
    simp [heq]

theorem exists_square_truncation :
    ∃ Q : Code, ∀ n : ℕ, Q.eval n = Part.some (squareTruncation n) := by
  have hdecode : Primrec (fun n => (Encodable.decode (α := Enc) n).getD []) :=
    Primrec.option_getD.comp (Primrec.decode (α := Enc)) (Primrec.const [])
  have htruncation : Primrec squareTruncation :=
    Primrec.encode.comp (markerCut_primrec.comp hdecode)
  obtain ⟨Q, hQ⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp htruncation.to_comp.partrec)
  exact ⟨Q, fun n => congrFun hQ n⟩

private theorem marker_test_of_clean_round (h u : PlayerHistory)
    (hh : markerClean h) {i : ℕ} {round : Bool × Percept Bool}
    (hu : u[i]? = some round) (hi : h[i]? = some round) :
    ¬ (decide (marker i) && (u.encode[i]?).any (fun r => decide (0 < r.2.2.1))) := by
  by_cases hm : marker i
  · simp [History.encode, List.getElem?_map, hu, RationalCode.encode, hh i round hm hi]
  · simp [hm]

theorem square_truncation_prefix (h u : PlayerHistory)
    (hh : markerClean h) (hu : u <+: h) :
    squareTruncation (Encodable.encode u.encode) = Encodable.encode u.encode := by
  rw [squareTruncation, Encodable.encodek, Option.getD_some]
  unfold markerCut
  have hfind : (List.range u.encode.length).find? (fun i =>
      decide (marker i) && (u.encode[i]?).any (fun r => decide (0 < r.2.2.1))) = none := by
    apply List.find?_eq_none.mpr
    intro i hi
    have hil : i < u.length := by simpa [History.encode] using (List.mem_range.mp hi)
    exact marker_test_of_clean_round h u hh (List.getElem?_eq_getElem hil)
      (List.prefix_iff_getElem?.mp hu i hil)
  rw [hfind]

theorem square_truncation_after_win (h : PlayerHistory) (round : Bool × Percept Bool)
    (hh : markerClean h) (hm : marker h.length) (hr : 0 < round.2.reward)
    (tail : PlayerHistory) :
    squareTruncation (Encodable.encode ((h ++ [round]) ++ tail).encode) =
      Encodable.encode h.encode := by
  let u := (h ++ [round]) ++ tail
  change squareTruncation (Encodable.encode u.encode) = _
  rw [squareTruncation, Encodable.encodek, Option.getD_some]
  unfold markerCut
  have hlen : h.length < u.encode.length := by simp [u, History.encode]
  have hwin : u[h.length]? = some round := by simp [u]
  have hnum : 0 < round.2.reward.num :=
    lt_of_le_of_ne (Rat.num_nonneg.mpr hr.le) (Ne.symm (Rat.num_eq_zero.not.mpr hr.ne'))
  have hfind : (List.range u.encode.length).find? (fun i =>
      decide (marker i) && (u.encode[i]?).any (fun r => decide (0 < r.2.2.1))) =
      some h.length := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨?_, h.length, by simpa using hlen, by simp, ?_⟩
    · simp [hm, History.encode, List.getElem?_map, hwin, RationalCode.encode, hnum]
    · intro i hi
      simp only [List.getElem_range, Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      exact marker_test_of_clean_round h u hh
        (by simp [u, List.append_assoc, List.getElem?_append_left hi])
        (List.getElem?_eq_getElem hi)
  rw [hfind]
  change Encodable.encode (u.encode.take h.length) = Encodable.encode h.encode
  congr 1
  have he : u.encode = h.encode ++ History.encode ([round] ++ tail) := by
    simp [u, History.encode, List.append_assoc]
  rw [he, ← show h.encode.length = h.length by simp [History.encode]]
  simp

private theorem detector_threshold_primrec (num den : ℕ) (hn : 0 < num) (hd : 0 < den) :
    Primrec (fun z : RationalCode => decide ((num : ℚ) / den ≤ z.value)) := by
  -- The natural encoding of an integer is even exactly when the integer is nonnegative.
  have hnum := Primrec.encode.comp (Primrec.fst : Primrec (Prod.fst : RationalCode → ℤ))
  refine (Primrec.and.comp
    ((Primrec.eq.comp (Primrec.nat_mod.comp hnum (Primrec.const 2))
      (Primrec.const 0)).decide)
    ((Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.const (2 * num)) (Primrec.succ.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const den) hnum)).decide)).of_eq ?_
  rintro ⟨z, d⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [RationalCode.value, div_le_div_iff₀ (by exact_mod_cast hd) (by positivity)]
  cases z with
  | ofNat k =>
    change (decide ((2 * k) % 2 = 0) && decide (2 * num * d.succ ≤ den * (2 * k))) =
      true ↔ (num : ℚ) * d.succ ≤ (k : ℚ) * den
    simp only [Nat.mul_mod_right, decide_true, Bool.true_and, decide_eq_true_eq]
    have h : (2 * num * d.succ ≤ den * (2 * k)) ↔
        (2 : ℚ) * num * d.succ ≤ den * (2 * k) := by exact_mod_cast Iff.rfl
    rw [h]
    constructor <;> intro H <;> linarith only [H]
  | negSucc k =>
    change (decide ((2 * k + 1) % 2 = 0) && decide _) = true ↔ _
    have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hz : (Int.negSucc k : ℚ) ≤ 0 := by
      exact_mod_cast (show Int.negSucc k ≤ 0 by omega)
    have hp : (0 : ℚ) < (num : ℚ) * d.succ := mul_pos (by exact_mod_cast hn) (by positivity)
    simp only [hodd, decide_false, Bool.false_and, reduceCtorEq, false_iff]
    exact not_le.mpr ((mul_nonpos_of_nonpos_of_nonneg hz (by positivity)).trans_lt hp)

theorem exists_detector (π : Policy Bool Bool) (hπ : π.Computable) (a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1 / 16) :
    ∃ detect : Enc → Option Bool, _root_.Computable detect ∧
      (∀ h d, detect (History.encode h) = some d →
        0 < π h d ∧ (π h d).toReal ≤ 3 / 4) ∧
      (∀ h, detect (History.encode h) = none → minorMass π h < a) := by
  obtain ⟨approx, happrox, herror⟩ := hπ
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / a)
  let den : ℕ := 2 ^ n
  have hden : 0 < den := by positivity
  have hdenReal : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hlarge : (4 : ℝ) / a < (den : ℝ) :=
    hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hsmall : (1 : ℝ) / den ≤ a / 4 := by
    have h := (div_lt_iff₀ ha).mp hlarge
    apply (div_le_iff₀ hdenReal).mpr
    linarith only [h, show a / 4 * (den : ℝ) = (den : ℝ) * a / 4 by ring]
  have hp : (0 : ℝ) < 1 / den := by positivity
  have hdouble : (2 : ℝ) / den = 2 * (1 / (den : ℝ)) := by ring
  let estimate (u : Enc) (d : Bool) := approx (u, d, n)
  let test (u : Enc) (d : Bool) : Bool :=
    decide ((2 : ℚ) / den ≤ (estimate u d).value) &&
      !(decide ((5 : ℚ) / 8 ≤ (estimate u d).value))
  have htest (d : Bool) : _root_.Computable (fun u => test u d) := by
    have he : _root_.Computable (fun u => estimate u d) :=
      happrox.comp (Computable.id.pair (Computable.const (d, n)))
    exact Primrec.and.to_comp.comp
      ((detector_threshold_primrec 2 den (by decide) hden).to_comp.comp he)
      (Primrec.not.to_comp.comp
        ((detector_threshold_primrec 5 8 (by decide) (by decide)).to_comp.comp he))
  let detect (u : Enc) : Option Bool :=
    bif test u false then some false else bif test u true then some true else none
  have htest_spec (h : PlayerHistory) (d : Bool) :
      test h.encode d = true ↔
        (2 : ℝ) / den ≤ ((estimate h.encode d).value : ℝ) ∧
          ((estimate h.encode d).value : ℝ) < 5 / 8 := by
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le]
    have hlo : (((2 : ℚ) / den : ℚ) : ℝ) = (2 : ℝ) / den := by
      push_cast
      rfl
    have hhi : (((5 : ℚ) / 8 : ℚ) : ℝ) = (5 : ℝ) / 8 := by norm_num
    rw [← hlo, ← hhi, Rat.cast_le, Rat.cast_lt]
  have herr (h : PlayerHistory) (d : Bool) :
      |((estimate h.encode d).value : ℝ) - (π h d).toReal| ≤ (1 : ℝ) / den := by
    simpa [estimate, den] using herror h d n
  refine ⟨detect, Computable.cond (htest false) (Computable.const (some false))
    (Computable.cond (htest true) (Computable.const (some true)) (Computable.const none)), ?_, ?_⟩
  · intro h d hd
    have hpass : test h.encode d = true := by
      cases d <;> cases hf : test h.encode false <;> cases ht : test h.encode true <;>
        simp_all [detect]
    obtain ⟨hlo, hhi⟩ := (htest_spec h d).mp hpass
    obtain ⟨hl, hu⟩ := abs_le.mp (herr h d)
    have hpos : 0 < (π h d).toReal := by linarith only [hlo, hu, hp, hdouble]
    exact ⟨pos_iff_ne_zero.mpr (fun hz => by simp [hz] at hpos),
      by linarith only [hhi, hl, hsmall, ha1]⟩
  · intro h hnone
    by_contra! hminor
    have hm := le_min_iff.mp hminor
    have hmass : π h true + π h false = 1 := by
      simpa only [tsum_fintype, Fintype.sum_bool] using (π h).tsum_coe
    have hsum : (π h true).toReal + (π h false).toReal = 1 := by
      rw [← ENNReal.toReal_add ((π h).apply_ne_top true) ((π h).apply_ne_top false),
        hmass, ENNReal.toReal_one]
    obtain ⟨d, hda, hdh⟩ : ∃ d : Bool, a ≤ (π h d).toReal ∧
        (π h d).toReal ≤ 1 / 2 := by
      by_cases hf : (π h false).toReal ≤ 1 / 2
      · exact ⟨false, hm.1, hf⟩
      · exact ⟨true, hm.2, by linarith only [hsum, hf]⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (herr h d)
    have hpass := (htest_spec h d).mpr
      ⟨by linarith only [hl, hda, hdouble, hsmall, hp],
        by linarith only [hu, hdh, hsmall, ha1]⟩
    cases d <;> cases hf : test h.encode false <;> cases ht : test h.encode true <;>
      simp_all [detect]

theorem counter_column (G : Antagonistic2x2Game) (b : Bool) :
    G.counterMove (safeAction G b) = b := by
  have hn := antagonistic2x2_counterMove_ne G
  unfold safeAction
  split
  · assumption
  · cases b <;> cases hf : G.counterMove false <;> cases ht : G.counterMove true <;>
      simp_all

theorem stage_min_le_minor (G : Antagonistic2x2Game) (π : Policy Bool Bool) (h : PlayerHistory) :
    min (stageReward G π h false) (stageReward G π h true) ≤ minorMass π h := by
  have hmin (b : Bool) :
      min (stageReward G π h false) (stageReward G π h true) ≤ stageReward G π h b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hbound (a : Bool) : stageReward G π h (G.counterMove a) ≤ (π h (!a)).toReal := by
    have hpayoff : (G.payoff (!a) (G.counterMove a) : ℝ) ≤ 1 := by
      exact_mod_cast G.payoff_le_one (!a) (G.counterMove a)
    have hmul := mul_le_mul_of_nonneg_left hpayoff (ENNReal.toReal_nonneg (a := π h (!a)))
    cases a <;> simpa [stageReward, G.counter_zero] using hmul
  exact le_min ((hmin _).trans (hbound true)) ((hmin _).trans (hbound false))

theorem safe_positive (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (h : PlayerHistory) (b : Bool) (a : ℝ) (ha : a ≤ G.gap / 16)
    (hb : stageReward G π h b ≤ minorMass π h + a) :
    G.gap / 4 < (π h (safeAction G b)).toReal := by
  generalize hs : safeAction G b = s
  have hcolumn : G.counterMove s = b := by rw [← hs, counter_column]
  have hzero : G.payoff s b = 0 := hcolumn ▸ G.counter_zero s
  have hgain : G.gap ≤ (G.payoff (!s) b : ℝ) := hcolumn ▸ G.deviation_gain s
  have hpayoff : (G.payoff (!s) b : ℝ) ≤ 1 := by
    exact_mod_cast G.payoff_le_one (!s) b
  have hgap := G.gap_pos
  have hgap1 := hgain.trans hpayoff
  have htotal : (π h true).toReal + (π h false).toReal = 1 := by
    have hmass : π h true + π h false = 1 := by
      simpa only [tsum_fintype, Fintype.sum_bool] using (π h).tsum_coe
    rw [← ENNReal.toReal_add ((π h).apply_ne_top true) ((π h).apply_ne_top false),
      hmass, ENNReal.toReal_one]
  have hsum : (π h s).toReal + (π h (!s)).toReal = 1 := by
    cases s <;> simpa only [Bool.not_false, Bool.not_true, add_comm] using htotal
  have hstage : stageReward G π h b = (π h (!s)).toReal * (G.payoff (!s) b : ℝ) := by
    cases s <;> simp [stageReward, hzero]
  have hminor : minorMass π h ≤ (π h s).toReal := by
    cases s
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hlower := mul_le_mul_of_nonneg_left hgain (ENNReal.toReal_nonneg (a := π h (!s)))
  rw [← hstage] at hlower
  by_contra! hsmall
  have hlarge : 3 / 4 ≤ (π h (!s)).toReal := by linarith only [hsum, hsmall, hgap1]
  have hbound := mul_le_mul_of_nonneg_right hlarge hgap.le
  linarith only [hbound, hlower, hb, hminor, hsmall, ha, hgap]

theorem block_replay_computable (G : Antagonistic2x2Game) (base : Enc → Bool)
    (detect : Enc → Option Bool) (select : Enc → Bool)
    (hb : _root_.Computable base) (hd : _root_.Computable detect)
    (hs : _root_.Computable select) :
    _root_.Computable (blockReplay G base detect select) := by
  have hlen : Primrec (fun u : Enc => u.length) := Primrec.list_length
  have hsqrt : Primrec (fun u : Enc => Nat.sqrt u.length) := Primrec.nat_sqrt.comp hlen
  have hsq : Primrec (fun u : Enc => Nat.sqrt u.length ^ 2) :=
    (Primrec.nat_mul.comp hsqrt hsqrt).of_eq fun u => by simp [sq]
  have hrem : Primrec (fun u : Enc => u.length - Nat.sqrt u.length ^ 2) :=
    Primrec.nat_sub.comp hlen hsq
  have hlimit :
      Primrec (fun u : Enc => min (u.length - Nat.sqrt u.length ^ 2) (Nat.sqrt u.length)) :=
    (Primrec.cond (Primrec.nat_le.comp hrem hsqrt).decide hrem hsqrt).of_eq fun u => by
      by_cases h : u.length - Nat.sqrt u.length ^ 2 ≤ Nat.sqrt u.length <;> simp [min_def, h]
  have hfirst : _root_.Computable (firstDetection detect) := by
    let idx : Enc × ℕ × Option ℕ → ℕ := fun p => Nat.sqrt p.1.length ^ 2 + p.2.1 + 1
    have hidx : _root_.Computable idx :=
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (hsq.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const 1)).to_comp
    have htake : _root_.Computable (fun p : Enc × ℕ × Option ℕ => p.1.take (idx p)) :=
      Primrec.list_take.to_comp.comp hidx Computable.fst
    have hhit :
        _root_.Computable (fun p : Enc × ℕ × Option ℕ => (detect (p.1.take (idx p))).isSome) :=
      Primrec.option_isSome.to_comp.comp (hd.comp htake)
    have hstep : Computable₂ (fun (u : Enc) (st : ℕ × Option ℕ) =>
        Option.casesOn (motive := fun _ => Option ℕ) st.2
          (cond (detect (u.take (Nat.sqrt u.length ^ 2 + st.1 + 1))).isSome
            (some (Nat.sqrt u.length ^ 2 + st.1 + 1)) none)
          Option.some) :=
      Computable.option_casesOn (Computable.snd.comp Computable.snd)
        (Computable.cond hhit (Computable.option_some.comp hidx) (Computable.const none))
        (Computable.option_some.comp Computable.snd).to₂
    have hrec := Computable.nat_rec hlimit.to_comp (Computable.const (none : Option ℕ)) hstep
    have heq (u : Enc) (n : ℕ) :
        Nat.rec (motive := fun _ => Option ℕ) none
          (fun y ih => Option.casesOn ih
            (cond (detect (u.take (Nat.sqrt u.length ^ 2 + y + 1))).isSome
              (some (Nat.sqrt u.length ^ 2 + y + 1)) none)
            Option.some) n =
        ((List.range n).map (fun i => Nat.sqrt u.length ^ 2 + i + 1)).find?
          (fun i => (detect (u.take i)).isSome) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [ih, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.find?_append, List.find?_cons, List.find?_nil]
        cases ((List.range n).map (fun i => Nat.sqrt u.length ^ 2 + i + 1)).find?
            (fun i => (detect (u.take i)).isSome) with
        | some k => rfl
        | none =>
          cases (detect (u.take (Nat.sqrt u.length ^ 2 + n + 1))).isSome <;> rfl
    exact hrec.of_eq fun u => heq u _
  have hdesig : Computable₂ (designated detect select) := by
    have hcond : _root_.Computable (fun p : ℕ × Enc => decide (p.2.length = p.1)) :=
      ((Primrec.eq.comp (hlen.comp Primrec.snd) Primrec.fst).decide).to_comp
    have hdet : _root_.Computable (fun p : ℕ × Enc => (detect p.2).getD (select p.2)) :=
      Computable.option_getD (hd.comp Computable.snd) (hs.comp Computable.snd)
    have hsel : _root_.Computable (fun p : ℕ × Enc => select p.2) :=
      hs.comp Computable.snd
    exact (Computable.cond hcond hdet hsel).of_eq fun p => by
      by_cases h : p.2.length = p.1 <;> simp [designated, h]
  have haligned : Computable₂ (fun (start : ℕ) (u : Enc) =>
      aligned (designated detect select start) start u) := by
    have hstart : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool => q.1.1) :=
      Computable.fst.comp Computable.fst
    have hu : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool => q.1.2) :=
      Computable.snd.comp Computable.fst
    have hi : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hih : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool => q.2.2) :=
      Computable.snd.comp Computable.snd
    have hlt : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool => decide (q.2.1 < q.1.1)) :=
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).decide.to_comp
    have hget : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool => q.1.2[q.2.1]?) :=
      Computable.list_getElem?.comp hu hi
    have hpick : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool =>
        designated detect select q.1.1 (q.1.2.take q.2.1)) :=
      hdesig.comp hstart (Primrec.list_take.to_comp.comp hi hu)
    have hmatch : Computable₂ (fun (q : (ℕ × Enc) × ℕ × Bool)
        (r : Bool × Bool × RationalCode) =>
        r.1 == designated detect select q.1.1 (q.1.2.take q.2.1)) :=
      ((Primrec₂.to_comp Primrec.eq.decide).comp (Computable.fst.comp Computable.snd)
        (hpick.comp Computable.fst)).of_eq fun p => by
          dsimp only
          cases p.2.1 <;> cases designated detect select p.1.1.1 (p.1.1.2.take p.1.2.1) <;> rfl
    have hany : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool =>
        Option.casesOn (motive := fun _ => Bool) (q.1.2[q.2.1]?) false
          (fun r => r.1 == designated detect select q.1.1 (q.1.2.take q.2.1))) :=
      Computable.option_casesOn hget (Computable.const false) hmatch
    have hcheck : _root_.Computable (fun q : (ℕ × Enc) × ℕ × Bool =>
        decide (q.2.1 < q.1.1) || Option.casesOn (motive := fun _ => Bool) (q.1.2[q.2.1]?) false
          (fun r => r.1 == designated detect select q.1.1 (q.1.2.take q.2.1))) :=
      Primrec.or.to_comp.comp hlt hany
    have hstep : Computable₂ (fun (p : ℕ × Enc) (st : ℕ × Bool) =>
        st.2 && (decide (st.1 < p.1) ||
          Option.casesOn (motive := fun _ => Bool) (p.2[st.1]?) false
            (fun r => r.1 == designated detect select p.1 (p.2.take st.1)))) :=
      Primrec.and.to_comp.comp hih hcheck
    have hrec := Computable.nat_rec (hlen.comp Primrec.snd).to_comp (Computable.const true) hstep
    have heq (start : ℕ) (u : Enc) (n : ℕ) :
        Nat.rec (motive := fun _ => Bool) true
          (fun i ih => ih && (decide (i < start) || Option.casesOn (u[i]?) false
            (fun r => r.1 == designated detect select start (u.take i)))) n =
        (List.range n).all (fun i =>
          decide (i < start) || (u[i]?).any
            (fun r => r.1 == designated detect select start (u.take i))) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [ih, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        cases u[n]? <;> rfl
    exact hrec.of_eq fun p => heq p.1 p.2 p.2.length
  have hcounter : _root_.Computable (fun b : Bool => G.counterMove (!b)) :=
    (Primrec.dom_finite (fun b : Bool => G.counterMove (!b))).to_comp
  have hsome : Computable₂ (fun (u : Enc) (i : ℕ) =>
      if aligned (designated detect select i) i u then
        G.counterMove (!(designated detect select i u))
      else base u) :=
    (Computable.cond (haligned.comp Computable.snd Computable.fst)
      (hcounter.comp (hdesig.comp Computable.snd Computable.fst))
      (hb.comp Computable.fst)).of_eq fun p => by
        dsimp only
        cases aligned (designated detect select p.2) p.2 p.1 <;> rfl
  exact (Computable.option_casesOn hfirst hb hsome).of_eq fun u => by
    cases h : firstDetection detect u <;> simp [blockReplay, h]

theorem block_replay_at_marker (G : Antagonistic2x2Game) (base : Enc → Bool)
    (detect : Enc → Option Bool) (select : Enc → Bool) (u : Enc) (hm : marker u.length) :
    blockReplay G base detect select u = base u := by
  unfold marker at hm
  simp [blockReplay, firstDetection, hm]

theorem marker_tree_invariants (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (move : PlayerHistory → Bool) (h : PlayerHistory) (hh : MarkerTree G π move h) :
    0 < π.historyMass h ∧ markerClean h ∧
      G.historyMass (OpponentSemimeasure.ofPureOpponent move) h = 1 := by
  induction hh with
  | root =>
    simp [Policy.historyMass, markerClean, Antagonistic2x2Game.historyMass]
  | @next h a _ ha hsafe ih =>
    obtain ⟨hpos, hclean, hmass⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have hmul : 0 < π.historyMass h * π h a :=
        pos_iff_ne_zero.mpr (mul_ne_zero hpos.ne' ha.ne')
      simpa [child, Policy.historyMass] using hmul
    · intro i round hi hround
      unfold child at hround
      by_cases hlt : i < h.length
      · rw [List.getElem?_append_left hlt] at hround
        exact hclean i round hi hround
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hlt),
          List.getElem?_singleton] at hround
        split at hround
        · rename_i hindex
          have heq : i = h.length := by omega
          rw [heq] at hi
          obtain rfl := Option.some.inj hround
          change G.payoff a (move h) = 0
          have hcounter : G.counterMove a = move h :=
            (hsafe hi).symm ▸ counter_column G (move h)
          exact hcounter ▸ G.counter_zero a
        · contradiction
    · simp only [child, Antagonistic2x2Game.historyMass, List.reverseRecOn_concat,
        Antagonistic2x2Game.percept]
      change G.historyMass (OpponentSemimeasure.ofPureOpponent move) h *
        (OpponentSemimeasure.ofPureOpponent move).moveMass h (move h) = 1
      rw [hmass]
      simp [OpponentSemimeasure.ofPureOpponent]

theorem marker_tree_evidence_floor (k : LengthKraft) (G : Antagonistic2x2Game)
    (π : Policy Bool Bool) (move : PlayerHistory → Bool)
    (hm : Policy.Computable (fun h => PMF.pure (move h))) :
    let e := evidenceReal G (programLengthPrior k)
    ∃ c : ℝ, 0 < c ∧ (∀ h, MarkerTree G π move h → c ≤ e h) ∧
      ∀ a : ℝ, 0 < a → ∃ h, MarkerTree G π move h ∧ 1 - a < c / e h := by
  let P := programLengthPrior k
  let e := evidenceReal G P
  let E := e '' {h | MarkerTree G π move h}
  change ∃ c : ℝ, 0 < c ∧ (∀ h, MarkerTree G π move h → c ≤ e h) ∧
    ∀ a : ℝ, 0 < a → ∃ h, MarkerTree G π move h ∧ 1 - a < c / e h
  obtain ⟨i, hi, _⟩ := programOpponentPrior_covers move hm
  have hKi : P.kernel i = OpponentSemimeasure.ofPureOpponent move := hi
  have hw : 0 < P.weight i := (LengthPrior.lengthWeight_computable k).2 i
  have hwfinite : P.weight i ≠ ⊤ :=
    ((le_tsum P.weight i).trans_lt (P.total_le_one.trans_lt ENNReal.one_lt_top)).ne
  have hfloor (h : PlayerHistory) (hh : MarkerTree G π move h) :
      (P.weight i).toReal ≤ e h := by
    have hmass := (marker_tree_invariants G π move h hh).2.2
    have hterm : P.weight i ≤ G.evidence P h := by
      simpa only [Antagonistic2x2Game.evidence, hKi, hmass, mul_one] using
        le_tsum (fun j => P.weight j * G.historyMass (P.kernel j) h) i
    have he : G.evidence P h ≤ 1 := by
      unfold Antagonistic2x2Game.evidence
      refine (tsum_le_tsum fun j => ?_).trans P.total_le_one
      apply mul_le_of_le_one_right'
      change G.historyMass (programOpponentKernel (Code.ofNatCode j)) h ≤ 1
      rcases LengthPrior.programKernel_historyMass_zero_or_one G (Code.ofNatCode j) h with
        hzero | hone
      · simp [hzero]
      · simp [hone]
    exact ENNReal.toReal_mono (he.trans_lt ENNReal.one_lt_top).ne hterm
  have hne : E.Nonempty := ⟨e [], [], MarkerTree.root, rfl⟩
  have hlower : ∀ x ∈ E, (P.weight i).toReal ≤ x := by
    rintro _ ⟨h, hh, rfl⟩
    exact hfloor h hh
  have hbdd : BddBelow E := ⟨(P.weight i).toReal, hlower⟩
  let c := sInf E
  have hc : 0 < c := (ENNReal.toReal_pos hw.ne' hwfinite).trans_le (le_csInf hne hlower)
  have hlo (h : PlayerHistory) (hh : MarkerTree G π move h) : c ≤ e h :=
    csInf_le hbdd ⟨h, hh, rfl⟩
  refine ⟨c, hc, hlo, ?_⟩
  intro a ha
  obtain ⟨_, ⟨h, hh, rfl⟩, hclose⟩ := Real.lt_sInf_add_pos hne (mul_pos hc ha)
  have hmul := mul_le_mul_of_nonneg_left (hlo h hh) ha.le
  refine ⟨h, hh, (lt_div_iff₀ (hc.trans_le (hlo h hh))).2 ?_⟩
  linarith

theorem tree_late_marker (k : LengthKraft) (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (move : PlayerHistory → Bool) (c a δ : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hs : ∀ h, marker h.length → 0 < π h (safeAction G (move h)))
    (hf : ∀ h, MarkerTree G π move h → c ≤ evidenceReal G (programLengthPrior k) h)
    (hn : ∃ h, MarkerTree G π move h ∧ 1 - a < c / evidenceReal G (programLengthPrior k) h) :
    ∃ (h : PlayerHistory) (j : ℕ), MarkerTree G π move h ∧ 1 ≤ j ∧ h.length = j ^ 2 ∧
      1 - a < c / evidenceReal G (programLengthPrior k) h ∧ δ ^ (j + 1) < a := by
  obtain ⟨h, hh, hnear⟩ := hn
  let e := evidenceReal G (programLengthPrior k)
  have extend (n : ℕ) : ∃ u, MarkerTree G π move u ∧
      u.length = h.length + n ∧ e u ≤ e h := by
    induction n with
    | zero => exact ⟨h, hh, by simp, le_rfl⟩
    | succ n ih =>
      obtain ⟨u, hu, hlen, he⟩ := ih
      have haction : ∃ d, 0 < π u d ∧ (marker u.length → d = safeAction G (move u)) := by
        by_cases hm : marker u.length
        · exact ⟨safeAction G (move u), hs u hm, fun _ => rfl⟩
        · obtain ⟨d, hd⟩ := (π u).support_nonempty
          exact ⟨d, ((π u).apply_pos_iff d).2 hd, fun hm' => (hm hm').elim⟩
      obtain ⟨d, hd, hm⟩ := haction
      have hsum : (∑ b : Bool, e (child G u d b)) ≤ e u :=
        (RandomizedLengthPrior.evidence_step G (programLengthPrior k) u d).2
      have hstep : e (child G u d (move u)) ≤ e u :=
        (Finset.single_le_sum (f := fun b => e (child G u d b))
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (move u))).trans hsum
      exact ⟨child G u d (move u), MarkerTree.next hu hd hm,
        by simp [child, hlen, Nat.add_assoc], hstep.trans he⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha hδ1
  let j := h.length + N + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hsq : h.length ≤ j ^ 2 := calc
    h.length ≤ j := by dsimp [j]; omega
    _ = j * 1 := (Nat.mul_one j).symm
    _ ≤ j ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left j hj
  obtain ⟨u, hu, hlen, he⟩ := extend (j ^ 2 - h.length)
  refine ⟨u, j, hu, hj, by omega, ?_, ?_⟩
  · exact hnear.trans_le (div_le_div_of_nonneg_left hc.le (hc.trans_le (hf u hu)) he)
  · exact (pow_le_pow_of_le_one hδ hδ1.le (show N ≤ j + 1 by dsimp [j]; omega)).trans_lt hN

def prefixWindow (G : Antagonistic2x2Game) (move : PlayerHistory → Bool)
    (σ : Policy Bool Bool) (S : Set PlayerHistory) (h : PlayerHistory) (N : ℕ) : Prop :=
  ∀ u ∈ S, h <+: u → u.length < h.length + N →
    ∀ a, 0 < σ u a → child G u a (move u) ∈ S

theorem finite_replay_transfer (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (move : PlayerHistory → Bool) (σ : Policy Bool Bool) (S : Set PlayerHistory)
    (c δ : ℝ) (hc : 0 < c) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hf : ∀ u ∈ S, c ≤ evidenceReal G P u) (h : PlayerHistory) (hh : h ∈ S)
    (N : ℕ) (hw : prefixWindow G move σ S h N) :
    let β := c / evidenceReal G P h
    let A := replayValue G move σ δ N h
    let F := (1 - δ) * G.finiteValue P σ δ N h
    β * A ≤ F ∧ F ≤ β * A + (1 - β) * (1 - δ ^ N) := by
  let E := evidenceReal G P
  let W (n : ℕ) (u : PlayerHistory) := E u * ((1 - δ) * G.finiteValue P σ δ n u)
  let A := replayValue G move σ δ
  let K := OpponentSemimeasure.ofPureOpponent move
  let p (u : PlayerHistory) (b : Bool) := (K.moveMass u b).toReal
  let r (a b : Bool) : ℝ := (1 - δ) * (G.payoff a b : ℝ)
  have hp (u : PlayerHistory) (b : Bool) :
      p u b = if b = move u then 1 else 0 := by
    by_cases hb : b = move u <;> simp [p, K, OpponentSemimeasure.ofPureOpponent, hb]
  have hpSum (u : PlayerHistory) : ∑ b : Bool, p u b = 1 := by
    simp only [hp, Fintype.sum_bool]
    cases move u <;> simp
  have hσSum (u : PlayerHistory) : ∑ a : Bool, (σ u a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => (σ u).apply_ne_top a)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (σ u).tsum_coe
  have hW (n : ℕ) (u : PlayerHistory) :
      W (n + 1) u = ∑ a : Bool, (σ u a).toReal * ∑ b : Bool,
        (E (child G u a b) * r a b + δ * W n (child G u a b)) := by
    simp only [W, Antagonistic2x2Game.finiteValue]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm (E u * (1 - δ)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have he := (RandomizedLengthPrior.evidence_step G P u a).1 b
    change E u * G.predictReal P u b = E (child G u a b) at he
    rw [← he]
    dsimp only [r, child]
    ring
  have hA (n : ℕ) (u : PlayerHistory) :
      A (n + 1) u = ∑ a : Bool, (σ u a).toReal * ∑ b : Bool,
        p u b * (r a b + δ * A n (child G u a b)) := by
    simp only [A, replayValue, componentFinite]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm (1 - δ), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    change (1 - δ) * (p u b * _) = p u b * ((1 - δ) * _ + δ * ((1 - δ) * _))
    dsimp only [child]
    ring
  -- The residual removes replay mass only from the opponent branch that follows replay.
  let R (n : ℕ) (u : PlayerHistory) (m : ℝ) := W n u - m * A n u
  have hR (n : ℕ) (u : PlayerHistory) (m : ℝ) :
      R (n + 1) u m = ∑ a : Bool, (σ u a).toReal * ∑ b : Bool,
        let v := child G u a b
        let mass := m * p u b
        (E v - mass) * r a b + δ * R n v mass := by
    simp only [R, hW, hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hd : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hbound (n : ℕ) (u : PlayerHistory) (m : ℝ)
      (hm : m = 0 ∨ (m = c ∧ u ∈ S ∧ prefixWindow G move σ S u n)) :
      0 ≤ R n u m ∧ R n u m ≤ (E u - m) * (1 - δ ^ n) := by
    induction n generalizing u m with
    | zero => simp [R, W, A, replayValue, Antagonistic2x2Game.finiteValue, componentFinite]
    | succ n ih =>
      let q := 1 - δ ^ (n + 1)
      have hq : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ hδ hδ1.le)
      have hstep (a : Bool) (ha : 0 < σ u a) :
          let term := fun b =>
            (E (child G u a b) - m * p u b) * r a b +
              δ * R n (child G u a b) (m * p u b)
          0 ≤ ∑ b : Bool, term b ∧ (∑ b : Bool, term b) ≤ (E u - m) * q := by
        let v := child G u a
        have hchild (b : Bool) : m * p u b = 0 ∨
            (m * p u b = c ∧ v b ∈ S ∧ prefixWindow G move σ S (v b) n) := by
          rcases hm with hm | ⟨hm, hu, hw⟩
          · exact Or.inl (by rw [hm, zero_mul])
          by_cases hb : b = move u
          · subst b
            have hv : v (move u) ∈ S := hw u hu List.prefix_rfl (by omega) a ha
            refine Or.inr ⟨by simp [hp, hm], hv, ?_⟩
            intro w hwS hvw hwLen d hdPos
            have huv : u <+: v (move u) := ⟨_, rfl⟩
            have hvLen : (v (move u)).length = u.length + 1 := by simp [v, child]
            exact hw w hwS (huv.trans hvw) (by omega) d hdPos
          · exact Or.inl (by simp [hp, hb])
        have hnonneg (b : Bool) : 0 ≤ E (v b) - m * p u b := by
          apply sub_nonneg.mpr
          rcases hchild b with hzero | ⟨heq, hv, _⟩
          · rw [hzero]
            exact ENNReal.toReal_nonneg
          · rw [heq]
            exact hf _ hv
        dsimp only
        constructor
        · refine Finset.sum_nonneg fun b _ => add_nonneg
            (mul_nonneg (hnonneg b) (mul_nonneg hd ?_))
            (mul_nonneg hδ (ih _ _ (hchild b)).1)
          exact_mod_cast G.payoff_nonneg a b
        · calc
            _ ≤ ∑ b : Bool, (E (v b) - m * p u b) * q := by
              refine Finset.sum_le_sum fun b _ => ?_
              have hpay : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
              have hreward : r a b ≤ 1 - δ := by
                simpa [r] using mul_le_mul_of_nonneg_left hpay hd
              calc
                _ ≤ (E (v b) - m * p u b) * (1 - δ) +
                    δ * ((E (v b) - m * p u b) * (1 - δ ^ n)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hreward (hnonneg b))
                    (mul_le_mul_of_nonneg_left (ih _ _ (hchild b)).2 hδ)
                _ = _ := by dsimp [q]; rw [pow_succ]; ring
            _ ≤ _ := by
              rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpSum, mul_one]
              exact mul_le_mul_of_nonneg_right
                (sub_le_sub_right (RandomizedLengthPrior.evidence_step G P u a).2 m) hq
      rw [hR]
      constructor
      · refine Finset.sum_nonneg fun a _ => ?_
        by_cases ha : 0 < σ u a
        · exact mul_nonneg ENNReal.toReal_nonneg (hstep a ha).1
        · simp [le_antisymm (le_of_not_gt ha) bot_le]
      · calc
          _ ≤ ∑ a : Bool, (σ u a).toReal * ((E u - m) * q) := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : 0 < σ u a
            · exact mul_le_mul_of_nonneg_left (hstep a ha).2 ENNReal.toReal_nonneg
            · simp [le_antisymm (le_of_not_gt ha) bot_le]
          _ = _ := by rw [← Finset.sum_mul, hσSum, one_mul]
  have he : 0 < E h := hc.trans_le (hf h hh)
  have hb := hbound N h c (Or.inr ⟨rfl, hh, hw⟩)
  change 0 ≤ E h * ((1 - δ) * G.finiteValue P σ δ N h) - c * A N h ∧
    E h * ((1 - δ) * G.finiteValue P σ δ N h) - c * A N h ≤
      (E h - c) * (1 - δ ^ N) at hb
  change c / E h * A N h ≤ (1 - δ) * G.finiteValue P σ δ N h ∧
    (1 - δ) * G.finiteValue P σ δ N h ≤ c / E h * A N h + (1 - c / E h) * (1 - δ ^ N)
  have hcancel : E h * (c / E h) = c := by field_simp
  constructor
  · apply (mul_le_mul_iff_right₀ he).mp
    rw [← mul_assoc, hcancel]
    linarith only [hb.1]
  · apply (mul_le_mul_iff_right₀ he).mp
    have hrest : E h * (1 - c / E h) = E h - c := by rw [mul_sub, mul_one, hcancel]
    rw [mul_add, ← mul_assoc (E h) (c / E h), hcancel,
      ← mul_assoc (E h) (1 - c / E h), hrest]
    linarith only [hb.2]

theorem finite_to_infinite_window (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (σ : Policy Bool Bool) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (N : ℕ) (h : PlayerHistory) :
    let F := (1 - δ) * G.finiteValue P σ δ N h
    F ≤ normalizedValue G P σ δ h ∧ normalizedValue G P σ δ h ≤ F + δ ^ N := by
  have hd : 0 < 1 - δ := sub_pos.mpr hδ1
  have hbdd (u : PlayerHistory) : BddAbove (Set.range (fun M => G.finiteValue P σ δ M u)) :=
    ⟨(1 - δ)⁻¹, by
      rintro _ ⟨M, rfl⟩
      exact LengthPrior.finiteValue_le_inv G P σ δ hδ hδ1 M u⟩
  have hσSum (u : PlayerHistory) : (∑ a : Bool, (σ u a).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => (σ u).apply_ne_top a)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (σ u).tsum_coe
  have hpredSum (u : PlayerHistory) : (∑ b : Bool, G.predictReal P u b) ≤ 1 := by
    by_cases h0 : G.evidence P u = 0
    · have hzero (b : Bool) : G.predictReal P u b = 0 := by
        by_cases hnm : G.nextMass P u b = 0 <;>
          simp [Antagonistic2x2Game.predictReal, h0, hnm]
      simp [hzero]
    · by_cases ht : G.evidence P u = ⊤
      · simp [Antagonistic2x2Game.predictReal, ht]
      · have hepos : 0 < evidenceReal G P u := ENNReal.toReal_pos h0 ht
        have hmul : evidenceReal G P u * (∑ b : Bool, G.predictReal P u b) ≤
            evidenceReal G P u * 1 := by
          rw [Finset.mul_sum, mul_one]
          simpa only [(RandomizedLengthPrior.evidence_step G P u false).1] using
            (RandomizedLengthPrior.evidence_step G P u false).2
        exact le_of_mul_le_mul_left hmul hepos
  have hnonneg (n : ℕ) (u : PlayerHistory) : 0 ≤ G.finiteValue P σ δ n u := by
    induction n generalizing u with
    | zero => simp [Antagonistic2x2Game.finiteValue]
    | succ n ih =>
      unfold Antagonistic2x2Game.finiteValue
      refine Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg (by exact_mod_cast G.payoff_nonneg a b) (mul_nonneg hδ (ih _))))
  have hdiff (n m : ℕ) (u : PlayerHistory) :
      (1 - δ) * G.finiteValue P σ δ m u ≤ (1 - δ) * G.finiteValue P σ δ n u + δ ^ n := by
    induction n generalizing m u with
    | zero =>
      simp only [Antagonistic2x2Game.finiteValue, mul_zero, pow_zero, zero_add]
      have hinv := LengthPrior.finiteValue_le_inv G P σ δ hδ hδ1 m u
      calc
        (1 - δ) * G.finiteValue P σ δ m u ≤ (1 - δ) * (1 - δ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hd.le
        _ = 1 := mul_inv_cancel₀ hd.ne'
    | succ n ih =>
      cases m with
      | zero =>
        simp only [Antagonistic2x2Game.finiteValue, mul_zero]
        exact add_nonneg (mul_nonneg hd.le (hnonneg (n + 1) u)) (pow_nonneg hδ (n + 1))
      | succ m =>
        have hstep (a b : Bool) :
            (1 - δ) * ((G.payoff a b : ℝ) +
                δ * G.finiteValue P σ δ m (u ++ [(a, G.percept a b)])) ≤
              (1 - δ) * ((G.payoff a b : ℝ) +
                δ * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)])) + δ ^ (n + 1) := by
          have htail := mul_le_mul_of_nonneg_left (ih m (u ++ [(a, G.percept a b)])) hδ
          calc
            (1 - δ) * ((G.payoff a b : ℝ) +
                δ * G.finiteValue P σ δ m (u ++ [(a, G.percept a b)]))
              = (1 - δ) * (G.payoff a b : ℝ) +
                  δ * ((1 - δ) * G.finiteValue P σ δ m (u ++ [(a, G.percept a b)])) := by ring
            _ ≤ (1 - δ) * (G.payoff a b : ℝ) +
                  δ * ((1 - δ) * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)]) + δ ^ n) :=
                add_le_add le_rfl htail
            _ = (1 - δ) * ((G.payoff a b : ℝ) +
                  δ * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)])) + δ ^ (n + 1) := by
                rw [pow_succ]; ring
        have hact (a : Bool) :
            (1 - δ) * ∑ b : Bool, G.predictReal P u b *
                ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ m (u ++ [(a, G.percept a b)])) ≤
              (1 - δ) * ∑ b : Bool, G.predictReal P u b *
                ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)])) +
                δ ^ (n + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          calc
            ∑ b : Bool, (1 - δ) * (G.predictReal P u b *
                ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ m (u ++ [(a, G.percept a b)])))
              ≤ ∑ b : Bool, (G.predictReal P u b *
                  ((1 - δ) * ((G.payoff a b : ℝ) +
                    δ * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)]))) +
                  G.predictReal P u b * δ ^ (n + 1)) := by
                refine Finset.sum_le_sum fun b _ => ?_
                rw [mul_left_comm (1 - δ), ← mul_add]
                exact mul_le_mul_of_nonneg_left (hstep a b) ENNReal.toReal_nonneg
            _ = (∑ b : Bool, (1 - δ) * (G.predictReal P u b *
                  ((G.payoff a b : ℝ) +
                    δ * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)])))) +
                  (∑ b : Bool, G.predictReal P u b) * δ ^ (n + 1) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                congr 1
                exact Finset.sum_congr rfl fun b _ => by ring
            _ ≤ _ := add_le_add le_rfl
                ((mul_le_mul_of_nonneg_right (hpredSum u) (pow_nonneg hδ (n + 1))).trans_eq
                  (one_mul _))
        rw [Antagonistic2x2Game.finiteValue, Antagonistic2x2Game.finiteValue,
          Finset.mul_sum, Finset.mul_sum]
        calc
          ∑ a : Bool, (1 - δ) * ((σ u a).toReal * ∑ b : Bool, G.predictReal P u b *
              ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ m (u ++ [(a, G.percept a b)])))
            ≤ ∑ a : Bool, ((σ u a).toReal * ((1 - δ) * ∑ b : Bool, G.predictReal P u b *
                ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)]))) +
                (σ u a).toReal * δ ^ (n + 1)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [mul_left_comm (1 - δ), ← mul_add]
              exact mul_le_mul_of_nonneg_left (hact a) ENNReal.toReal_nonneg
          _ = (∑ a : Bool, (1 - δ) * ((σ u a).toReal * ∑ b : Bool, G.predictReal P u b *
                ((G.payoff a b : ℝ) + δ * G.finiteValue P σ δ n (u ++ [(a, G.percept a b)])))) +
                (∑ a : Bool, (σ u a).toReal) * δ ^ (n + 1) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              congr 1
              exact Finset.sum_congr rfl fun a _ => by ring
          _ = _ := by rw [hσSum u, one_mul]
  constructor
  · exact mul_le_mul_of_nonneg_left (le_ciSup (hbdd h) N) hd.le
  · change (1 - δ) * (⨆ M, G.finiteValue P σ δ M h) ≤ _
    rw [Real.mul_iSup_of_nonneg hd.le]
    exact ciSup_le fun M => hdiff N M h

theorem detected_block_rules (G : Antagonistic2x2Game) (base : Enc → Bool)
    (detect : Enc → Option Bool) (select : Enc → Bool) (u : PlayerHistory) (j : ℕ)
    (hu : j ^ 2 < u.length ∧ u.length ≤ j ^ 2 + j)
    (hd : (detect u.encode).isSome = true)
    (hfirst : ∀ i, j ^ 2 < i → i < u.length → detect (History.encode (u.take i)) = none) :
    ∀ w : PlayerHistory, u <+: w → w.length < (j + 1) ^ 2 →
      firstDetection detect w.encode = some u.length := by
  let _ := (G, base, select)
  intro w huw hw
  obtain ⟨t, rfl⟩ := huw
  have hwEncLen : (u ++ t).encode.length = (u ++ t).length := by simp [History.encode]
  have hsqrt : Nat.sqrt (u ++ t).length = j :=
    (Nat.eq_sqrt'.2 ⟨by simp; omega, hw⟩).symm
  have htake (i : ℕ) (hi : i ≤ u.length) :
      (u ++ t).encode.take i = History.encode (u.take i) := by
    simp [History.encode, hi]
  unfold firstDetection
  simp only [hwEncLen, hsqrt]
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨?_, u.length - j ^ 2 - 1, ?_, ?_, ?_⟩
  · rw [htake u.length le_rfl, List.take_length]
    exact hd
  · simp only [List.length_map, List.length_range, List.length_append]
    omega
  · simp only [List.getElem_map, List.getElem_range]
    omega
  · intro r hr
    simp only [List.getElem_map, List.getElem_range]
    have hi : j ^ 2 + r + 1 ≤ u.length := by omega
    rw [htake _ hi, hfirst (j ^ 2 + r + 1) (by omega) (by omega)]
    rfl

theorem detected_replay_gain (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (base : Enc → Bool) (detect : Enc → Option Bool) (select : Enc → Bool)
    (u : PlayerHistory) (j : ℕ) (m v a δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 ≤ a) (hgap : v + a ≤ m)
    (hv : ∀ w, stageReward G π w (base w.encode) ≤ v + a)
    (hv0 : 0 ≤ v) (hm : ∀ d : Bool, m ≤ (G.payoff d (G.counterMove (!d)) : ℝ))
    (hu : u.length < (j + 1) ^ 2)
    (hfirst : ∀ w : PlayerHistory, u <+: w → w.length < (j + 1) ^ 2 →
      firstDetection detect w.encode = some u.length)
    (hminor : (π u (designated detect select u.length u.encode)).toReal ≤ 3 / 4) :
    let move := fun w : PlayerHistory => blockReplay G base detect select w.encode
    let ρ : Policy Bool Bool := fun w => PMF.pure (designated detect select u.length w.encode)
    let D := (j + 1) ^ 2 - u.length
    (1 - δ ^ D) * (m - v - a) / 4 ≤
      replayValue G move ρ δ D u - replayValue G move π δ D u := by
  intro move ρ D
  let pick := designated detect select u.length
  let R (σ : Policy Bool Bool) := replayValue G move σ δ
  let Q (n : ℕ) := 1 - δ ^ n
  let B := v + a
  have hB : 0 ≤ B := add_nonneg hv0 ha
  have hdiscount : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hQ (n : ℕ) : 0 ≤ Q n := sub_nonneg.mpr (pow_le_one₀ hδ hδ1.le)
  have hQstep (n : ℕ) : Q (n + 1) = (1 - δ) + δ * Q n := by
    simp only [Q, pow_succ]
    ring
  -- The new round is the only additional alignment check.
  have halign (w : PlayerHistory) (huw : u <+: w) (d b : Bool) :
      aligned pick u.length (child G w d b).encode = true ↔
        aligned pick u.length w.encode = true ∧ d = pick w.encode := by
    let l := w.encode
    let r := (d, (G.percept d b).observation, RationalCode.encode (G.percept d b).reward)
    have hlen : u.length ≤ l.length := by simpa [l, History.encode] using huw.length_le
    have hencode : (child G w d b).encode = l ++ [r] := by
      simp only [History.encode, child, List.map_append, List.map_cons, List.map_nil, l, r]
    rw [hencode]
    change aligned pick u.length (l ++ [r]) = true ↔
      aligned pick u.length l = true ∧ d = pick l
    simp only [aligned, List.length_append, List.length_singleton, List.range_succ, List.all_append,
      Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true]
    have hlast : (l ++ [r])[l.length]? = some r := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    rw [hlast, List.take_append_of_le_length le_rfl, List.take_length]
    simp only [show ¬ l.length < u.length from Nat.not_lt_of_ge hlen, decide_false,
      Bool.false_or, Option.any_some, beq_iff_eq]
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨hall, hd⟩
      refine ⟨fun i hi => ?_, hd⟩
      have hi' := List.mem_range.mp hi
      simpa only [List.getElem?_append_left hi', List.take_append_of_le_length hi'.le]
        using hall i hi
    · rintro ⟨hall, hd⟩
      refine ⟨fun i hi => ?_, hd⟩
      have hi' := List.mem_range.mp hi
      simpa only [List.getElem?_append_left hi', List.take_append_of_le_length hi'.le]
        using hall i hi
  have hmove (w : PlayerHistory) (huw : u <+: w) (hw : w.length < (j + 1) ^ 2) :
      move w = if aligned pick u.length w.encode then
        G.counterMove (!(pick w.encode)) else base w.encode := by
    simp only [move, blockReplay, hfirst w huw hw, pick]
  have hsum (σ : Policy Bool Bool) (w : PlayerHistory) :
      ∑ d : Bool, (σ w d).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun d _ => (σ w).apply_ne_top d)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (σ w).tsum_coe
  have hbool (f : Bool → ℝ) (d : Bool) : (∑ e : Bool, f e) = f d + f (!d) := by
    cases d <;> simp [add_comm]
  have hstep (σ : Policy Bool Bool) (n : ℕ) (w : PlayerHistory) :
      R σ (n + 1) w = ∑ d : Bool, (σ w d).toReal *
        ((1 - δ) * (G.payoff d (move w) : ℝ) + δ * R σ n (child G w d (move w))) := by
    simp only [R, replayValue, componentFinite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases hb : move w <;>
      simp [OpponentSemimeasure.ofPureOpponent, hb, child] <;> ring
  have hpure (n : ℕ) (w : PlayerHistory) :
      R ρ (n + 1) w = (1 - δ) * (G.payoff (pick w.encode) (move w) : ℝ) +
        δ * R ρ n (child G w (pick w.encode) (move w)) := by
    rw [hstep, hbool _ (pick w.encode)]
    cases hd : pick w.encode <;> simp [ρ, pick, ← hd, PMF.pure_apply]
  have hbounds (n : ℕ) (w : PlayerHistory) (huw : u <+: w)
      (hw : w.length + n ≤ (j + 1) ^ 2) :
      if aligned pick u.length w.encode then
        Q n * m ≤ R ρ n w ∧
          (π w (!(pick w.encode))).toReal * (Q n * (m - B)) ≤ R ρ n w - R π n w
      else R π n w ≤ Q n * B := by
    induction n generalizing w with
    | zero => simp [Q, R, replayValue, componentFinite]
    | succ n ih =>
      let next (d : Bool) := child G w d (move w)
      have hnext (d : Bool) := ih (next d) (huw.trans (show w <+: next d from ⟨_, rfl⟩))
        (by simp only [next, child, List.length_append, List.length_singleton]; omega)
      have hmoveW := hmove w huw (by omega)
      cases hA : aligned pick u.length w.encode with
      | false =>
        have hb : move w = base w.encode := by simpa [hA] using hmoveW
        have hbad (d : Bool) : R π n (next d) ≤ Q n * B := by
          have hd : aligned pick u.length (next d).encode = false := by
            cases he : aligned pick u.length (next d).encode
            · rfl
            · have := (halign w huw d (move w)).mp he
              simp [hA] at this
          simpa only [hd, Bool.false_eq_true, ↓reduceIte] using hnext d
        simp only [Bool.false_eq_true, ↓reduceIte]
        calc
          R π (n + 1) w ≤ ∑ d : Bool, (π w d).toReal *
              ((1 - δ) * (G.payoff d (move w) : ℝ) + δ * (Q n * B)) := by
            rw [hstep]
            exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbad d) hδ))
              ENNReal.toReal_nonneg
          _ = (1 - δ) * stageReward G π w (move w) + δ * (Q n * B) := by
            simp only [stageReward, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            rw [← Finset.sum_mul, hsum, one_mul]
            congr 1
            exact Finset.sum_congr rfl fun d _ => by ring
          _ ≤ Q (n + 1) * B := by
            rw [hb, hQstep, add_mul, mul_assoc]
            exact add_le_add (mul_le_mul_of_nonneg_left (hv w) hdiscount) le_rfl
      | true =>
        let d := pick w.encode
        let p := (π w (!d)).toReal
        let r := (1 - δ) * (G.payoff d (move w) : ℝ)
        let X := r + δ * R ρ n (next d)
        let Xπ := r + δ * R π n (next d)
        let Y := δ * R π n (next (!d))
        have hb : move w = G.counterMove (!d) := by simpa [hA, d] using hmoveW
        have hgoodA : aligned pick u.length (next d).encode = true :=
          (halign w huw d (move w)).mpr ⟨hA, rfl⟩
        have hbadA : aligned pick u.length (next (!d)).encode = false := by
          cases he : aligned pick u.length (next (!d)).encode
          · rfl
          · have hnot := ((halign w huw (!d) (move w)).mp he).2
            change (!d) = d at hnot
            cases d <;> simp at hnot
        have hgood := hnext d
        simp only [hgoodA, ↓reduceIte] at hgood
        have hbad := hnext (!d)
        simp only [hbadA, Bool.false_eq_true, ↓reduceIte] at hbad
        have hp : 0 ≤ p := ENNReal.toReal_nonneg
        have hdWeight : (π w d).toReal = 1 - p := by
          have h := hsum π w
          rw [hbool _ d] at h
          change (π w d).toReal + p = 1 at h
          linarith only [h]
        have hweight : 0 ≤ 1 - p := by rw [← hdWeight]; exact ENNReal.toReal_nonneg
        have hρ : R ρ (n + 1) w = X := hpure n w
        have hπ : R π (n + 1) w = (1 - p) * Xπ + p * Y := by
          rw [hstep, hbool _ d, hdWeight]
          have hz : (G.payoff (!d) (move w) : ℝ) = 0 := by
            rw [hb]
            exact_mod_cast G.counter_zero (!d)
          rw [hz, mul_zero, zero_add]
        have hX : Q (n + 1) * m ≤ X := by
          rw [hQstep, add_mul, mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left (hb.symm ▸ hm d) hdiscount)
            (mul_le_mul_of_nonneg_left hgood.1 hδ)
        have hXπ : Xπ ≤ X := by
          have hnonneg : 0 ≤ (π (next d) (!(pick (next d).encode))).toReal * (Q n * (m - B)) :=
            mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hQ n) (sub_nonneg.mpr hgap))
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (sub_nonneg.mp (hnonneg.trans hgood.2)) hδ)
        have hY : Y ≤ Q (n + 1) * B := by
          rw [hQstep, add_mul, mul_assoc]
          exact (mul_le_mul_of_nonneg_left hbad hδ).trans
            (le_add_of_nonneg_left (mul_nonneg hdiscount hB))
        simp only [↓reduceIte, hρ, hπ]
        refine ⟨hX, ?_⟩
        change p * (Q (n + 1) * (m - B)) ≤ X - ((1 - p) * Xπ + p * Y)
        calc
          _ ≤ p * (X - Y) := by
            rw [mul_sub (Q (n + 1))]
            exact mul_le_mul_of_nonneg_left (sub_le_sub hX hY) hp
          _ = X - ((1 - p) * X + p * Y) := by ring
          _ ≤ _ := sub_le_sub_left
            (add_le_add (mul_le_mul_of_nonneg_left hXπ hweight) le_rfl) _
  have huA : aligned pick u.length u.encode = true := by
    rw [aligned, List.all_eq_true]
    intro i hi
    have hi' : i < u.length := by simpa [History.encode] using List.mem_range.mp hi
    simp [hi']
  have huBound := hbounds D u List.prefix_rfl (by dsimp [D]; omega)
  simp only [huA, ↓reduceIte] at huBound
  have huProb := hsum π u
  rw [hbool _ (pick u.encode)] at huProb
  have huWrong : (1 / 4 : ℝ) ≤ (π u (!(pick u.encode))).toReal := by
    change (π u (pick u.encode)).toReal ≤ 3 / 4 at hminor
    linarith only [huProb, hminor]
  change Q D * (m - v - a) / 4 ≤ R ρ D u - R π D u
  calc
    _ = (1 / 4 : ℝ) * (Q D * (m - B)) := by dsimp [B]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right huWrong
      (mul_nonneg (hQ D) (sub_nonneg.mpr hgap))).trans huBound.2

private theorem marker_tree_prefix_evidence (G : Antagonistic2x2Game)
    (P : SemimeasurePrior ℕ) (π : Policy Bool Bool) (move : PlayerHistory → Bool)
    {u w : PlayerHistory} (hw : MarkerTree G π move w) (huw : u <+: w) :
    MarkerTree G π move u ∧ evidenceReal G P w ≤ evidenceReal G P u := by
  induction hw with
  | root =>
      have heq : u = [] := huw.eq_of_length_le (Nat.zero_le _)
      subst u
      exact ⟨MarkerTree.root, le_rfl⟩
  | @next w d hw hp hm ih =>
      by_cases hlen : u.length ≤ w.length
      · have hpre : w <+: child G w d (move w) := ⟨_, rfl⟩
        obtain ⟨hu, he⟩ := ih (List.prefix_of_prefix_length_le huw hpre hlen)
        have hsum := (RandomizedLengthPrior.evidence_step G P w d).2
        have hstep : evidenceReal G P (child G w d (move w)) ≤ evidenceReal G P w :=
          (Finset.single_le_sum (f := fun b => evidenceReal G P (child G w d b))
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (move w))).trans hsum
        exact ⟨hu, hstep.trans he⟩
      · have heq : u = child G w d (move w) := huw.eq_of_length_le (by
          simpa [child] using Nat.succ_le_of_lt (Nat.lt_of_not_ge hlen))
        subst u
        exact ⟨MarkerTree.next hw hp hm, le_rfl⟩

theorem detected_mixture_loss (k : LengthKraft) (G : Antagonistic2x2Game)
    (π : Policy Bool Bool) (base : Enc → Bool) (detect : Enc → Option Bool) (select : Enc → Bool)
    (h : PlayerHistory) (j : ℕ) (c m v a δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 < a)
    (ha1 : a ≤ 1 / 16) (haγ : a ≤ (m - v) / 32)
    (hv : ∀ w, stageReward G π w (base w.encode) ≤ v + a)
    (hv0 : 0 ≤ v) (hm : ∀ d : Bool, m ≤ (G.payoff d (G.counterMove (!d)) : ℝ))
    (hd : ∀ w d, detect w.encode = some d → 0 < π w d ∧ (π w d).toReal ≤ 3 / 4)
    (hs : ∀ w, 0 < π w (select w.encode)) :
    let P := programLengthPrior k
    let move := fun w : PlayerHistory => blockReplay G base detect select w.encode
    let hSafe := child G h (safeAction G (move h)) (move h)
    0 < c → (∀ w, MarkerTree G π move w → c ≤ evidenceReal G P w) →
    h.length = j ^ 2 → 1 - a < c / evidenceReal G P h → δ ^ (j + 1) < a →
    (∃ u, MarkerTree G π move u ∧ hSafe <+: u ∧ u.length ≤ j ^ 2 + j ∧
      (detect u.encode).isSome = true) →
    ∃ (u : PlayerHistory) (ρ : Policy Bool Bool), MarkerTree G π move u ∧
      normalizedValue G P π δ u + a * G.gap < normalizedValue G P ρ δ u := by
  classical
  intro P move hSafe hc hf hlen hnear htail hex
  let detected (w : PlayerHistory) : Prop :=
    MarkerTree G π move w ∧ hSafe <+: w ∧ w.length ≤ j ^ 2 + j ∧
      (detect w.encode).isSome = true
  have hexLen : ∃ n : ℕ, ∃ w, detected w ∧ w.length = n := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w.length, w, hw, rfl⟩
  obtain ⟨u, ⟨hu, hsu, hub, hdet⟩, hmin⟩ := Nat.find_spec hexLen
  have hSafeLen : hSafe.length = j ^ 2 + 1 := by simp [hSafe, child, hlen]
  have huLo : j ^ 2 < u.length := by
    have := hsu.length_le
    omega
  have hfirst (i : ℕ) (hi : j ^ 2 < i) (hiu : i < u.length) :
      detect (History.encode (u.take i)) = none := by
    cases hdTake : detect (History.encode (u.take i)) with
    | none => rfl
    | some d =>
        have hpre := List.take_prefix i u
        have htLen : (u.take i).length = i := by simp [List.length_take, min_eq_left hiu.le]
        have ht : detected (u.take i) :=
          ⟨(marker_tree_prefix_evidence G P π move hu hpre).1,
            List.prefix_take_iff.mpr ⟨hsu, by omega⟩, by omega, by simp [hdTake]⟩
        have hle := Nat.find_min' hexLen ⟨u.take i, ht, htLen⟩
        omega
  let D := (j + 1) ^ 2 - u.length
  have hnext : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  have huHi : u.length < (j + 1) ^ 2 := by omega
  have hD : j + 1 ≤ D := by dsimp [D]; omega
  have hpow : δ ^ D < a :=
    (pow_le_pow_of_le_one hδ hδ1.le hD).trans_lt htail
  let pick := designated detect select u.length
  let ρ : Policy Bool Bool := fun w => PMF.pure (pick w.encode)
  have huEnc : u.encode.length = u.length := by simp [History.encode]
  have hpick (w : PlayerHistory) (huw : u <+: w) : 0 < π w (pick w.encode) := by
    by_cases hw : w.length = u.length
    · have heq := huw.eq_of_length hw.symm
      subst w
      cases hdU : detect u.encode with
      | none => simp [hdU] at hdet
      | some d => simpa [pick, designated, huEnc, hdU] using (hd u d hdU).1
    · have hwEnc : w.encode.length ≠ u.length := by simpa [History.encode] using hw
      simpa [pick, designated, hwEnc] using hs w
  have hminor : (π u (pick u.encode)).toReal ≤ 3 / 4 := by
    cases hdU : detect u.encode with
    | none => simp [hdU] at hdet
    | some d => simpa [pick, designated, huEnc, hdU] using (hd u d hdU).2
  let S : Set PlayerHistory := {w | MarkerTree G π move w}
  have hwindow (σ : Policy Bool Bool)
      (hsupp : ∀ w : PlayerHistory, u <+: w → ∀ d, 0 < σ w d → 0 < π w d) :
      prefixWindow G move σ S u D := by
    intro w hw huw hwLen d hdPos
    have hwLo : j ^ 2 < w.length := huLo.trans_le huw.length_le
    have hwHi : w.length < (j + 1) ^ 2 := by dsimp [D] at hwLen; omega
    have hsqrt := Nat.eq_sqrt'.2 ⟨hwLo.le, hwHi⟩
    exact MarkerTree.next hw (hsupp w huw d hdPos) (fun hmark => by
      unfold marker at hmark
      rw [← hsqrt] at hmark
      omega)
  have hwρ : prefixWindow G move ρ S u D := hwindow ρ (by
    intro w huw d hdPos
    by_cases heq : d = pick w.encode
    · subst d
      exact hpick w huw
    · simp [ρ, PMF.pure_apply_of_ne _ _ heq] at hdPos)
  have hwπ : prefixWindow G move π S u D := hwindow π (fun _ _ _ hp => hp)
  have hbasePrefix : h <+: hSafe := ⟨_, rfl⟩
  have heMono := (marker_tree_prefix_evidence G P π move hu (hbasePrefix.trans hsu)).2
  have heu : 0 < evidenceReal G P u := hc.trans_le (hf u hu)
  let β := c / evidenceReal G P u
  have hβ : 1 - a < β :=
    hnear.trans_le (div_le_div_of_nonneg_left hc.le heu heMono)
  have hβ1 : β ≤ 1 := (div_le_one heu).2 (hf u hu)
  have hgain := detected_replay_gain G π base detect select u j m v a δ hδ hδ1 ha.le
    (by linarith only [ha, haγ]) hv hv0 hm huHi
    (detected_block_rules G base detect select u j ⟨huLo, hub⟩ hdet hfirst) hminor
  change (1 - δ ^ D) * (m - v - a) / 4 ≤
    replayValue G move ρ δ D u - replayValue G move π δ D u at hgain
  have hcost : (1 - β) * (1 - δ ^ D) ≤ 1 - β :=
    mul_le_of_le_one_right (sub_nonneg.mpr hβ1) (by linarith only [pow_nonneg hδ D])
  have hscaled : 3 * a ≤
      β * (replayValue G move ρ δ D u - replayValue G move π δ D u) := by
    have hβlow : (3 : ℝ) / 4 ≤ β := by linarith only [hβ, ha1]
    have hwindowLow : (3 : ℝ) / 4 ≤ 1 - δ ^ D := by linarith only [hpow, ha1]
    have hgapLow : 0 ≤ m - v - a := by linarith only [ha, haγ]
    have hprod := mul_le_mul_of_nonneg_right hwindowLow hgapLow
    have hfour : 4 * a ≤ replayValue G move ρ δ D u - replayValue G move π δ D u := by
      linarith only [ha, haγ, hgain, hprod]
    calc
      3 * a = (3 / 4) * (4 * a) := by ring
      _ ≤ β * (replayValue G move ρ δ D u - replayValue G move π δ D u) :=
        mul_le_mul hβlow hfour (by linarith only [ha]) (by positivity)
  have hgap1 : G.gap ≤ 1 := by
    have hpay : (G.payoff (!true) (G.counterMove true) : ℝ) ≤ 1 := by
      exact_mod_cast G.payoff_le_one (!true) (G.counterMove true)
    exact (G.deviation_gain true).trans hpay
  have hthreshold : a * G.gap ≤ a := mul_le_of_le_one_right ha.le hgap1
  have hπmix := (finite_replay_transfer G P move π S c δ hc hδ hδ1 hf u hu D hwπ).2
  have hρmix := (finite_replay_transfer G P move ρ S c δ hc hδ hδ1 hf u hu D hwρ).1
  have hπtail := (finite_to_infinite_window G P π δ hδ hδ1 D u).2
  have hρtail := (finite_to_infinite_window G P ρ δ hδ hδ1 D u).1
  change (1 - δ) * G.finiteValue P π δ D u ≤
    β * replayValue G move π δ D u + (1 - β) * (1 - δ ^ D) at hπmix
  change β * replayValue G move ρ δ D u ≤ (1 - δ) * G.finiteValue P ρ δ D u at hρmix
  refine ⟨u, ρ, hu, ?_⟩
  linarith only [hπmix, hρmix, hπtail, hρtail, hcost, hscaled, hthreshold, hβ, hpow]

theorem undetected_safe_value (k : LengthKraft) (G : Antagonistic2x2Game)
    (π : Policy Bool Bool) (base : Enc → Bool) (detect : Enc → Option Bool) (select : Enc → Bool)
    (h : PlayerHistory) (j : ℕ) (c a δ : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 < a)
    (hb : ∀ w, stageReward G π w (base w.encode) ≤ minorMass π w + a)
    (hd : ∀ w, detect w.encode = none → minorMass π w < a) :
    let P := programLengthPrior k
    let move := fun w : PlayerHistory => blockReplay G base detect select w.encode
    let s := safeAction G (move h)
    let hSafe := child G h s (move h)
    0 < c → (∀ w, MarkerTree G π move w → c ≤ evidenceReal G P w) →
    MarkerTree G π move h → MarkerTree G π move hSafe →
    1 ≤ j → h.length = j ^ 2 → 1 - a < c / evidenceReal G P h → δ ^ (j + 1) < a →
    (∀ u, MarkerTree G π move u → hSafe <+: u → u.length ≤ j ^ 2 + j →
      detect u.encode = none) →
    normalizedValue G P (SemimeasurePrior.forceAt π h s) δ h < 4 * a := by
  classical
  intro P move s hSafe hc hf hh hsafe hj hlen hnear htail hnone
  let σ := SemimeasurePrior.forceAt π h s
  let S : Set PlayerHistory := {w | MarkerTree G π move w}
  let R := replayValue G move σ δ
  have hSafeLen : hSafe.length = j ^ 2 + 1 := by simp [hSafe, child, hlen]
  have hfirst (w : PlayerHistory) (hw : w ∈ S) (hsw : hSafe <+: w)
      (hlenW : w.length ≤ j ^ 2 + j) : firstDetection detect w.encode = none := by
    have hlo := hsw.length_le
    have hnext : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
    have hsqrt : Nat.sqrt w.length = j :=
      (Nat.eq_sqrt'.2 ⟨by omega, by omega⟩).symm
    have henc : w.encode.length = w.length := by simp [History.encode]
    rw [firstDetection, henc, hsqrt, List.find?_eq_none]
    intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    have hrange := List.mem_range.mp hr
    let n := j ^ 2 + r + 1
    have hn : n ≤ w.length := by dsimp [n]; omega
    have htake : w.encode.take n = History.encode (w.take n) := by simp [History.encode]
    rw [show j ^ 2 + r + 1 = n from rfl, htake,
      hnone (w.take n) (marker_tree_prefix_evidence G P π move hw (List.take_prefix n w)).1
        (List.prefix_take_iff.mpr ⟨hsw, by dsimp [n]; omega⟩)
        (by simp [List.length_take, min_eq_left hn]; omega)]
    decide
  have hforce : σ h = PMF.pure s := by simp [σ, SemimeasurePrior.forceAt]
  have hagree (w : PlayerHistory) (hw : hSafe <+: w) : σ w = π w := by
    have hlength := hw.length_le
    have hne : w ≠ h := fun heq => by
      rw [heq, hlen, hSafeLen] at hlength
      omega
    simp [σ, SemimeasurePrior.forceAt, hne]
  have hwindow : prefixWindow G move σ S h (j + 1) := by
    intro w hw hpre hwlen d hdpos
    obtain ⟨t, rfl⟩ := hpre
    cases t with
    | nil =>
      simp only [List.append_nil, hforce] at hdpos ⊢
      by_cases heq : d = s
      · subst d
        exact hsafe
      · simp [PMF.pure_apply_of_ne _ _ heq] at hdpos
    | cons r t =>
      have hlo : j ^ 2 < (h ++ r :: t).length := by simp [hlen]
      have hnext : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      have hsqrt : Nat.sqrt (h ++ r :: t).length = j :=
        (Nat.eq_sqrt'.2 ⟨hlo.le, by rw [hlen] at hwlen; omega⟩).symm
      have hnot : ¬ marker (h ++ r :: t).length := by
        unfold marker
        rw [hsqrt]
        omega
      have hne : h ++ r :: t ≠ h := fun heq => by
        have := congrArg List.length heq
        omega
      have hpos : 0 < π (h ++ r :: t) d := by
        simpa [σ, SemimeasurePrior.forceAt, hne] using hdpos
      exact MarkerTree.next hw hpos (fun hm => (hnot hm).elim)
  have hrootPrefix : h <+: hSafe := ⟨_, rfl⟩
  have hstage (w : PlayerHistory) (hw : w ∈ S) (hwlen : w.length ≤ j ^ 2 + j)
      (hsw : w = h ∨ hSafe <+: w) : stageReward G σ w (move w) ≤ 2 * a := by
    rcases hsw with rfl | hsw
    · have hzero : G.payoff s (move w) = 0 := (counter_column G (move w)) ▸ G.counter_zero s
      rw [stageReward, hforce, Finset.sum_eq_single s]
      · simpa [hzero] using (show 0 ≤ 2 * a by positivity)
      · intro d _ hd
        simp [PMF.pure_apply_of_ne _ _ hd]
      · simp
    · have hm : move w = base w.encode := by simp [move, blockReplay, hfirst w hw hsw hwlen]
      have hs := hb w
      have hm' := hd w (hnone w hw hsw hwlen)
      unfold stageReward
      rw [hagree w hsw, hm]
      change stageReward G π w (base w.encode) ≤ 2 * a
      linarith only [hs, hm']
  have hstep (n : ℕ) (w : PlayerHistory) :
      R (n + 1) w = ∑ d : Bool, (σ w d).toReal *
        ((1 - δ) * (G.payoff d (move w) : ℝ) + δ * R n (child G w d (move w))) := by
    simp only [R, replayValue, componentFinite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases hm : move w <;>
      simp [OpponentSemimeasure.ofPureOpponent, hm, child] <;> ring
  have hsum (w : PlayerHistory) : ∑ d : Bool, (σ w d).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun d _ => (σ w).apply_ne_top d)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (σ w).tsum_coe
  have hdisc : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hbound (n : ℕ) (w : PlayerHistory) (hw : w ∈ S)
      (hpath : w = h ∨ hSafe <+: w) (horizon : w.length + n ≤ j ^ 2 + j + 1) :
      R n w ≤ 2 * a := by
    induction n generalizing w with
    | zero => simpa [R, replayValue, componentFinite] using (show 0 ≤ 2 * a by positivity)
    | succ n ih =>
      have hpre : h <+: w := hpath.elim (fun heq => heq ▸ List.prefix_refl h)
        (hrootPrefix.trans ·)
      calc
        R (n + 1) w ≤ ∑ d : Bool, (σ w d).toReal *
            ((1 - δ) * (G.payoff d (move w) : ℝ) + δ * (2 * a)) := by
          rw [hstep]
          refine Finset.sum_le_sum fun d _ => ?_
          by_cases hpos : 0 < σ w d
          · have hmem := hwindow w hw hpre (by omega) d hpos
            have hchildPath : hSafe <+: child G w d (move w) := by
              rcases hpath with rfl | hsw
              · rw [hforce] at hpos
                have hds : d = s := by
                  by_contra hne
                  simp [PMF.pure_apply_of_ne _ _ hne] at hpos
                subst d
                exact List.prefix_refl hSafe
              · exact hsw.trans ⟨_, rfl⟩
            have hrec := ih _ hmem (Or.inr hchildPath) (by simp [child]; omega)
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec hδ)) ENNReal.toReal_nonneg
          · rw [le_antisymm (le_of_not_gt hpos) bot_le, ENNReal.toReal_zero, zero_mul, zero_mul]
        _ = (1 - δ) * stageReward G σ w (move w) + δ * (2 * a) := by
          simp only [stageReward, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          rw [← Finset.sum_mul, hsum, one_mul]
          congr 1
          exact Finset.sum_congr rfl fun d _ => by ring
        _ ≤ (1 - δ) * (2 * a) + δ * (2 * a) :=
          add_le_add (mul_le_mul_of_nonneg_left (hstage w hw (by omega) hpath) hdisc) le_rfl
        _ = 2 * a := by ring
  let β := c / evidenceReal G P h
  have hepos : 0 < evidenceReal G P h := hc.trans_le (hf h hh)
  have hβ0 : 0 ≤ β := div_nonneg hc.le hepos.le
  have hβ1 : β ≤ 1 := (div_le_one hepos).2 (hf h hh)
  have hreplay : β * R (j + 1) h ≤ 2 * a :=
    (mul_le_mul_of_nonneg_left (hbound (j + 1) h hh (Or.inl rfl) (by omega)) hβ0).trans
      (mul_le_of_le_one_left (by positivity) hβ1)
  have hresidual : (1 - β) * (1 - δ ^ (j + 1)) ≤ 1 - β :=
    mul_le_of_le_one_right (sub_nonneg.mpr hβ1) (by linarith only [pow_nonneg hδ (j + 1)])
  have hmix := (finite_replay_transfer G P move σ S c δ hc hδ hδ1 hf h hh (j + 1) hwindow).2
  change (1 - δ) * G.finiteValue P σ δ (j + 1) h ≤
    β * R (j + 1) h + (1 - β) * (1 - δ ^ (j + 1)) at hmix
  have htrunc := (finite_to_infinite_window G P σ δ hδ hδ1 (j + 1) h).2
  change normalizedValue G P σ δ h < 4 * a
  change 1 - a < β at hnear
  linarith only [hreplay, hresidual, hmix, htrunc, hnear, htail]

theorem wrapped_safe_child (Q : Code)
    (hQ : ∀ n : ℕ, Q.eval n = Part.some (squareTruncation n))
    (k : LengthKraft) (G : Antagonistic2x2Game) (h : PlayerHistory) (s b : Bool)
    (hb : b = G.counterMove s) (hclean : markerClean h) (hmarker : marker h.length)
    (n : ℕ) (hn : G.historyMass ((programLengthPrior k).kernel n) (child G h s b) = 1) :
    let K := (programLengthPrior k).kernel (GrainOfTruth.Games.LengthPrior.wrapIdx Q n)
    G.historyMass K h = 1 ∧ K.moveMass h b = 1 ∧
      ∀ tail, K.moveMass (child G h (!s) b ++ tail) b = 1 := by
  let p := Code.ofNatCode n
  let wrapped := programOpponentKernel (Code.comp p Q)
  change G.historyMass (programOpponentKernel p) (child G h s b) = 1 at hn
  dsimp only [programLengthPrior]
  rw [LengthPrior.wrapIdx, ← Code.ofNatCode_eq, Denumerable.ofNat_encode]
  have hmove (u v : PlayerHistory) (d : Bool)
      (huv : squareTruncation (Encodable.encode u.encode) = Encodable.encode v.encode) :
      wrapped.moveMass u d = (programOpponentKernel p).moveMass v d := by
    have heval : (Code.comp p Q).eval (Encodable.encode u.encode) =
        p.eval (Encodable.encode v.encode) := by
      change (Q.eval (Encodable.encode u.encode)).bind (fun m => p.eval m) = _
      rw [hQ, huv, Part.bind_some]
    simp only [wrapped, programOpponentKernel]
    rw [heval]
  have hmass (u : PlayerHistory) (hu : u <+: h) :
      G.historyMass wrapped u = G.historyMass (programOpponentKernel p) u := by
    induction u using List.reverseRecOn with
    | nil => simp [Antagonistic2x2Game.historyMass]
    | append_singleton past round ih =>
      have hp : past <+: h := (show past <+: past ++ [round] from ⟨_, rfl⟩).trans hu
      simp only [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
      unfold Antagonistic2x2Game.historyMass at ih
      rw [ih hp, hmove past past _ (square_truncation_prefix h past hclean hp)]
  have hstep : G.historyMass (programOpponentKernel p) h *
      (programOpponentKernel p).moveMass h b = 1 := by
    simpa [child, Antagonistic2x2Game.historyMass, Antagonistic2x2Game.percept] using hn
  have hh : G.historyMass (programOpponentKernel p) h = 1 := by
    rcases LengthPrior.programKernel_historyMass_zero_or_one G p h with hz | ho
    · simp [hz] at hstep
    · exact ho
  have hcurrent : (programOpponentKernel p).moveMass h b = 1 := by
    simpa only [hh, one_mul] using hstep
  refine ⟨(hmass h (List.prefix_refl h)).trans hh, ?_, ?_⟩
  · exact (hmove h h b (square_truncation_prefix h h hclean (List.prefix_refl h))).trans hcurrent
  · intro tail
    have hreward : 0 < (G.percept (!s) b).reward := by
      change 0 < G.payoff (!s) b
      rw [hb]
      exact_mod_cast G.gap_pos.trans_le (G.deviation_gain s)
    exact (hmove _ h b (square_truncation_after_win h (!s, G.percept (!s) b)
      hclean hmarker hreward tail)).trans hcurrent

theorem wrapped_marker_value_lower (Q : Code)
    (hQ : ∀ n : ℕ, Q.eval n = Part.some (squareTruncation n))
    (k : LengthKraft) (G : Antagonistic2x2Game) (h : PlayerHistory) (s b : Bool)
    (hb : b = G.counterMove s) (hclean : markerClean h) (hmarker : marker h.length)
    (he : 0 < evidenceReal G (programLengthPrior k) h)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    let P := programLengthPrior k
    wrapperFactor Q * G.gap * (evidenceReal G P (child G h s b) / evidenceReal G P h) ≤
      normalizedValue G P (fun _ => PMF.pure (!s)) δ h := by
  let P := programLengthPrior k
  let ρ : Policy Bool Bool := fun _ => PMF.pure (!s)
  let u := child G h s b
  let e := evidenceReal G P h
  let p : ℕ → ℝ := fun n => (P.weight n * G.historyMass (P.kernel n) u).toReal
  have hmass (n : ℕ) : G.historyMass (P.kernel n) u = 0 ∨
      G.historyMass (P.kernel n) u = 1 :=
    LengthPrior.programKernel_historyMass_zero_or_one G (Code.ofNatCode n) u
  have hps : HasSum p (evidenceReal G P u) := by
    change HasSum p (∑' n, P.weight n * G.historyMass (P.kernel n) u).toReal
    have hfin : (∑' n, P.weight n * G.historyMass (P.kernel n) u) ≠ ⊤ := by
      apply ne_of_lt
      refine (tsum_le_tsum (g := P.weight) (fun n => ?_)).trans_lt
        (P.total_le_one.trans_lt ENNReal.one_lt_top)
      rcases hmass n with hz | ho
      · simp [hz]
      · simp [ho]
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.hasSum_toReal hfin
  have hdiscount : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hfactor : 0 ≤ wrapperFactor Q := by
    unfold wrapperFactor
    positivity
  have hfinite (N : ℕ) :
      (wrapperFactor Q * ((1 - δ ^ N) * G.gap)) * evidenceReal G P u ≤
        e * normalizedValue G P ρ δ h := by
    let f : ℕ → ℝ := fun i =>
      (P.weight i * G.historyMass (P.kernel i) h).toReal *
        ((1 - δ) * componentFinite G (P.kernel i) ρ δ N h)
    have hsum : HasSum f (e * ((1 - δ) * G.finiteValue P ρ δ N h)) := by
      simpa only [f, e, evidenceReal, mul_left_comm (1 - δ)] using
        (LengthPrior.weighted_finiteValue_eq G P ρ δ N h).mul_left (1 - δ)
    have hf (i : ℕ) : 0 ≤ f i :=
      mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hdiscount
          (LengthPrior.component_finite_bound G (P.kernel i) ρ δ hδ hδ1 N h).1)
    have hpoint (n : ℕ) :
        (wrapperFactor Q * ((1 - δ ^ N) * G.gap)) * p n ≤ f (LengthPrior.wrapIdx Q n) := by
      rcases hmass n with hz | ho
      · simpa only [p, hz, mul_zero, ENNReal.toReal_zero] using hf (LengthPrior.wrapIdx Q n)
      · obtain ⟨hm, hk, hpersist⟩ := wrapped_safe_child Q hQ k G h s b hb hclean hmarker n ho
        have hlower :=
          LengthPrior.componentFinite_wrapped_lower G (P.kernel (LengthPrior.wrapIdx Q n))
            h s b hb hk hpersist δ hδ hδ1 N
        have hweight :
            (P.weight (LengthPrior.wrapIdx Q n) *
                G.historyMass (P.kernel (LengthPrior.wrapIdx Q n)) h).toReal =
              wrapperFactor Q * p n := by
          rw [hm, mul_one]
          simp only [p, ho, mul_one]
          exact LengthPrior.wrapIdx_weight Q n
        change _ ≤ (P.weight (LengthPrior.wrapIdx Q n) *
          G.historyMass (P.kernel (LengthPrior.wrapIdx Q n)) h).toReal * _
        rw [hweight, mul_right_comm (wrapperFactor Q)]
        exact mul_le_mul_of_nonneg_left hlower (mul_nonneg hfactor ENNReal.toReal_nonneg)
    have hscaled := hps.mul_left (wrapperFactor Q * ((1 - δ ^ N) * G.gap))
    calc
      _ = ∑' n, (wrapperFactor Q * ((1 - δ ^ N) * G.gap)) * p n := hscaled.tsum_eq.symm
      _ ≤ ∑' n, f (LengthPrior.wrapIdx Q n) :=
        hscaled.summable.tsum_le_tsum hpoint
          (hsum.summable.comp_injective (LengthPrior.wrapIdx_injective Q))
      _ ≤ ∑' i, f i :=
        tsum_comp_le_tsum_of_inj hsum.summable hf (LengthPrior.wrapIdx_injective Q)
      _ = e * ((1 - δ) * G.finiteValue P ρ δ N h) := hsum.tsum_eq
      _ ≤ e * normalizedValue G P ρ δ h :=
        mul_le_mul_of_nonneg_left (finite_to_infinite_window G P ρ δ hδ hδ1 N h).1 he.le
  have hlim : Filter.Tendsto
      (fun N : ℕ => wrapperFactor Q * ((1 - δ ^ N) * G.gap) * evidenceReal G P u)
      Filter.atTop (nhds (wrapperFactor Q * G.gap * evidenceReal G P u)) := by
    simpa only [sub_zero, one_mul] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).const_sub (1 : ℝ)).mul_const
        G.gap).const_mul (wrapperFactor Q)).mul_const (evidenceReal G P u)
  have hbound := le_of_tendsto' hlim hfinite
  change wrapperFactor Q * G.gap * (evidenceReal G P u / e) ≤ normalizedValue G P ρ δ h
  rw [← mul_div_assoc]
  exact (div_le_iff₀ he).mpr (by simpa only [mul_comm e] using hbound)

theorem normalized_first_action (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (h : PlayerHistory) (s : Bool)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    let p := (π h s).toReal
    normalizedValue G P π δ h =
      p * normalizedValue G P (SemimeasurePrior.forceAt π h s) δ h +
        (1 - p) * normalizedValue G P (SemimeasurePrior.forceAt π h (!s)) δ h := by
  classical
  have hprob : (π h (!s)).toReal = 1 - (π h s).toReal := by
    have hsum : π h true + π h false = 1 := by
      simpa [tsum_fintype] using (π h).tsum_coe
    have hreal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at hreal
    cases s <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  have hcontinuation (d : Bool) (n : ℕ) (u : PlayerHistory)
      (hu : h.length < u.length) :
      G.finiteValue P (SemimeasurePrior.forceAt π h d) δ n u =
        G.finiteValue P π δ n u := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      have hne : u ≠ h := fun heq => (Nat.ne_of_lt hu) (congrArg List.length heq.symm)
      simp only [Antagonistic2x2Game.finiteValue, SemimeasurePrior.forceAt, ite_eq_right hne]
      apply Finset.sum_congr rfl
      intro act _
      congr 1
      apply Finset.sum_congr rfl
      intro opp _
      have hchild : h.length < (u ++ [(act, G.percept act opp)]).length := by simp; omega
      rw [← ih _ hchild]
  have hforced (d : Bool) (n : ℕ) :
      G.finiteValue P (SemimeasurePrior.forceAt π h d) δ (n + 1) h =
        ∑ opp : Bool, G.predictReal P h opp * ((G.payoff d opp : ℝ) +
          δ * G.finiteValue P π δ n (h ++ [(d, G.percept d opp)])) := by
    rw [Antagonistic2x2Game.finiteValue, Finset.sum_eq_single d]
    · have hhere : SemimeasurePrior.forceAt π h d h = PMF.pure d := by
        simp [SemimeasurePrior.forceAt]
      rw [hhere, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      apply Finset.sum_congr rfl
      intro opp _
      rw [← hcontinuation d n _ (by simp)]
    · intro other _ hne
      simp [SemimeasurePrior.forceAt, PMF.pure_apply_of_ne _ _ hne]
    · simp
  have hsplit (n : ℕ) :
      G.finiteValue P π δ (n + 1) h =
        (π h s).toReal * G.finiteValue P (SemimeasurePrior.forceAt π h s) δ (n + 1) h +
        (1 - (π h s).toReal) *
          G.finiteValue P (SemimeasurePrior.forceAt π h (!s)) δ (n + 1) h := by
    rw [← hprob, hforced, hforced, Antagonistic2x2Game.finiteValue, Fintype.sum_bool]
    cases s <;> simp only [Bool.not_false, Bool.not_true, add_comm]
  have hmono (σ : Policy Bool Bool) (u : PlayerHistory) :
      Monotone (fun n => G.finiteValue P σ δ n u) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing u with
    | zero =>
      simp only [Antagonistic2x2Game.finiteValue, mul_zero, add_zero]
      refine Finset.sum_nonneg fun act _ =>
        mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun opp _ => ?_)
      exact mul_nonneg ENNReal.toReal_nonneg (by exact_mod_cast G.payoff_nonneg act opp)
    | succ n ih =>
      simp only [Antagonistic2x2Game.finiteValue]
      refine Finset.sum_le_sum fun act _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine Finset.sum_le_sum fun opp _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) hδ)
  have hlim (σ : Policy Bool Bool) :
      Filter.Tendsto (fun n => G.finiteValue P σ δ (n + 1) h) Filter.atTop
        (nhds (G.discountedValue P σ δ h)) :=
    (tendsto_atTop_ciSup (hmono σ h)
      ⟨(1 - δ)⁻¹, by
        rintro _ ⟨n, rfl⟩
        exact LengthPrior.finiteValue_le_inv G P σ δ hδ hδ1 n h⟩).comp
        (Filter.tendsto_add_atTop_nat 1)
  have hmix := ((tendsto_const_nhds (x := (π h s).toReal)).mul
      (hlim (SemimeasurePrior.forceAt π h s))).add
      ((tendsto_const_nhds (x := 1 - (π h s).toReal)).mul
        (hlim (SemimeasurePrior.forceAt π h (!s))))
  change Filter.Tendsto (fun n => (π h s).toReal *
      G.finiteValue P (SemimeasurePrior.forceAt π h s) δ (n + 1) h +
      (1 - (π h s).toReal) * G.finiteValue P (SemimeasurePrior.forceAt π h (!s)) δ (n + 1) h)
      Filter.atTop _ at hmix
  simp only [← hsplit] at hmix
  have heq := tendsto_nhds_unique (hlim π) hmix
  dsimp only [normalizedValue]
  rw [heq]
  ring

theorem forced_action_gain (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (h : PlayerHistory) (s : Bool)
    (δ a : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (ha : 0 < a)
    (hp : G.gap / 4 < (π h s).toReal)
    (hF : normalizedValue G P (SemimeasurePrior.forceAt π h s) δ h < 4 * a)
    (hC : 15 * a < normalizedValue G P (fun _ => PMF.pure (!s)) δ h) :
    ∃ ρ : Policy Bool Bool,
      normalizedValue G P π δ h + a * G.gap < normalizedValue G P ρ δ h := by
  let F := normalizedValue G P (SemimeasurePrior.forceAt π h s) δ h
  let B := normalizedValue G P (SemimeasurePrior.forceAt π h (!s)) δ h
  let C := normalizedValue G P (fun _ => PMF.pure (!s)) δ h
  let p := (π h s).toReal
  let M := max B C
  have hp0 : 0 < p := (div_pos G.gap_pos (by norm_num)).trans hp
  have hp1 : p ≤ 1 := by
    simpa [p] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π h) s)
  have hCM : C ≤ M := le_max_right _ _
  have hBM : B ≤ M := le_max_left _ _
  have hdiff : 4 * a < M - F := by linarith
  have hgain : a * G.gap < p * (M - F) := by
    calc
      a * G.gap = (4 * a) * (G.gap / 4) := by ring
      _ < (4 * a) * p := mul_lt_mul_of_pos_left hp (by positivity)
      _ < p * (M - F) := by rw [mul_comm (4 * a)]; exact mul_lt_mul_of_pos_left hdiff hp0
  have hmix : normalizedValue G P π δ h = p * F + (1 - p) * B :=
    normalized_first_action G P π h s δ hδ hδ1
  have hlt : normalizedValue G P π δ h + a * G.gap < M := by
    have hother := mul_le_mul_of_nonneg_left hBM (sub_nonneg.mpr hp1)
    rw [hmix]
    linarith
  rcases lt_max_iff.mp hlt with hlt | hlt
  · exact ⟨SemimeasurePrior.forceAt π h (!s), hlt⟩
  · exact ⟨fun _ => PMF.pure (!s), hlt⟩

theorem game_parameters (Q : Code) (G : Antagonistic2x2Game) :
    ∃ m v a : ℝ, 0 ≤ v ∧ (∀ d : Bool, m ≤ (G.payoff d (G.counterMove (!d)) : ℝ)) ∧
      (∀ (π : Policy Bool Bool) h,
        min (stageReward G π h false) (stageReward G π h true) ≤ v) ∧
      0 < a ∧ a ≤ 1 / 16 ∧ a ≤ (m - v) / 32 ∧
        a ≤ G.gap / 16 ∧ a ≤ wrapperFactor Q * G.gap / 16 := by
  obtain ⟨m, v, hgap, hcolumn, hstage⟩ := RandomizedLengthPrior.antagonistic_stage_gap G
  have hstage_nonneg (b : Bool) : 0 ≤ stageReward G (fun _ => PMF.pure false) [] b := by
    unfold stageReward
    exact Finset.sum_nonneg fun d _ =>
      mul_nonneg ENNReal.toReal_nonneg (by exact_mod_cast G.payoff_nonneg d b)
  have hv : 0 ≤ v :=
    (le_min (hstage_nonneg false) (hstage_nonneg true)).trans
      (hstage (fun _ => PMF.pure false) [])
  have hgap_pos : 0 < G.gap ^ 2 / 2 := div_pos (pow_pos G.gap_pos 2) (by norm_num)
  have hmv : 0 < m - v := hgap_pos.trans_le hgap
  have hm : 0 < m := hv.trans_lt (sub_pos.mp hmv)
  have hwin (d : Bool) : m ≤ (G.payoff d (G.counterMove (!d)) : ℝ) := by
    obtain ⟨e, he⟩ := hcolumn (G.counterMove (!d))
    have hne : e ≠ !d := by
      rintro rfl
      rw [G.counter_zero, Rat.cast_zero] at he
      exact hm.not_ge he
    have hed : e = d := by cases e <;> cases d <;> simp_all
    simpa only [hed] using he
  have hQ : 0 < wrapperFactor Q := inv_pos.mpr (pow_pos (by norm_num) _)
  have ha₁ : (0 : ℝ) < 1 / 16 := by norm_num
  have ha₂ : 0 < (m - v) / 32 := div_pos hmv (by norm_num)
  have ha₃ : 0 < G.gap / 16 := div_pos G.gap_pos (by norm_num)
  have ha₄ : 0 < wrapperFactor Q * G.gap / 16 :=
    div_pos (mul_pos hQ G.gap_pos) (by norm_num)
  refine ⟨m, v, min (min (1 / 16) ((m - v) / 32))
    (min (G.gap / 16) (wrapperFactor Q * G.gap / 16)), hv, hwin, hstage, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄)
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem marker_wrapper_gain (Q : Code)
    (hQ : ∀ n : ℕ, Q.eval n = Part.some (squareTruncation n))
    (k : LengthKraft) (G : Antagonistic2x2Game) (h : PlayerHistory) (s b : Bool)
    (hb : b = G.counterMove s) (hclean : markerClean h) (hmarker : marker h.length)
    (he : 0 < evidenceReal G (programLengthPrior k) h)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (a c : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1 / 16) (haQ : a ≤ wrapperFactor Q * G.gap / 16)
    (hfloor : c ≤ evidenceReal G (programLengthPrior k) (child G h s b))
    (hratio : 1 - a < c / evidenceReal G (programLengthPrior k) h) :
    15 * a < normalizedValue G (programLengthPrior k) (fun _ => PMF.pure (!s)) δ h := by
  let P := programLengthPrior k
  have hwrap := wrapped_marker_value_lower Q hQ k G h s b hb hclean hmarker he δ hδ hδ1
  have hratioSafe : 1 - a < evidenceReal G P (child G h s b) / evidenceReal G P h :=
    hratio.trans_le (div_le_div_of_nonneg_right hfloor he.le)
  have hweight : 0 < wrapperFactor Q * G.gap := by linarith only [ha, haQ]
  have hthreshold : 15 * a ≤ wrapperFactor Q * G.gap * (1 - a) := by
    calc
      15 * a = (16 * a) * (15 / 16) := by ring
      _ ≤ (wrapperFactor Q * G.gap) * (1 - a) :=
        mul_le_mul (by linarith only [haQ]) (by linarith only [ha1])
          (by norm_num) hweight.le
  exact (hthreshold.trans_lt (mul_lt_mul_of_pos_left hratioSafe hweight)).trans_le hwrap

theorem marker_dichotomy (k : LengthKraft) (Q : Code)
    (hQ : ∀ n : ℕ, Q.eval n = Part.some (squareTruncation n))
    (G : Antagonistic2x2Game) (m v a : ℝ)
    (hv0 : 0 ≤ v) (hm : ∀ d : Bool, m ≤ (G.payoff d (G.counterMove (!d)) : ℝ))
    (hv : ∀ (π : Policy Bool Bool) h,
      min (stageReward G π h false) (stageReward G π h true) ≤ v)
    (ha : 0 < a) (ha1 : a ≤ 1 / 16) (haγ : a ≤ (m - v) / 32)
    (hag : a ≤ G.gap / 16) (haQ : a ≤ wrapperFactor Q * G.gap / 16)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (π : Policy Bool Bool) (hπ : π.Computable) :
    ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
      0 < π.historyMass h ∧ 0 < G.evidence (programLengthPrior k) h ∧
      normalizedValue G (programLengthPrior k) π δ h + a * G.gap <
        normalizedValue G (programLengthPrior k) ρ δ h := by
  classical
  obtain ⟨minMove, hminComp, hmin⟩ :=
    RandomizedLengthPrior.computable_stage_minimizer G π hπ (a / 2) (by positivity)
  obtain ⟨base, hbaseComp, hbaseEq⟩ := hminComp.exists_selector_eq
  obtain ⟨detect, hdetectComp, hdetect, hnone⟩ := exists_detector π hπ a ha ha1
  obtain ⟨select, hselectComp, hselect⟩ := hπ.exists_pure_selector
  let P := programLengthPrior k
  let move (w : PlayerHistory) := blockReplay G base detect select w.encode
  have hbase (w : PlayerHistory) :
      stageReward G π w (base w.encode) ≤
        min (stageReward G π w false) (stageReward G π w true) + a := by
    rw [hbaseEq]
    linarith only [hmin w]
  have hbaseMinor (w : PlayerHistory) :
      stageReward G π w (base w.encode) ≤ minorMass π w + a :=
    (hbase w).trans (add_le_add_left (stage_min_le_minor G π w) _)
  have hbaseValue (w : PlayerHistory) : stageReward G π w (base w.encode) ≤ v + a :=
    (hbase w).trans (add_le_add_left (hv π w) _)
  have hselectPos (w : PlayerHistory) : 0 < π w (select w.encode) := by
    have hpos : 0 < (π w (select w.encode)).toReal :=
      lt_of_lt_of_le (by norm_num) (hselect w)
    exact pos_iff_ne_zero.mpr (fun hz =>
      hpos.ne' ((congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero))
  have hsafeReal (w : PlayerHistory) (hw : marker w.length) :
      G.gap / 4 < (π w (safeAction G (move w))).toReal := by
    have hlen : marker w.encode.length := by simpa [History.encode] using hw
    have hmove : move w = base w.encode :=
      block_replay_at_marker G base detect select w.encode hlen
    exact (congrArg (fun b => G.gap / 4 < (π w (safeAction G b)).toReal) hmove).mpr
      (safe_positive G π w (base w.encode) a hag (hbaseMinor w))
  have hsafePos (w : PlayerHistory) (hw : marker w.length) :
      0 < π w (safeAction G (move w)) := by
    have hpos := (div_pos G.gap_pos (by norm_num : (0 : ℝ) < 4)).trans (hsafeReal w hw)
    exact pos_iff_ne_zero.mpr (fun hz =>
      hpos.ne' ((congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero))
  have hmoveComp : Policy.Computable (fun w => PMF.pure (move w)) :=
    Policy.computable_pure (blockReplay G base detect select)
      (block_replay_computable G base detect select hbaseComp hdetectComp hselectComp)
  obtain ⟨c, hc, hfloor, hnear⟩ := marker_tree_evidence_floor k G π move hmoveComp
  obtain ⟨h, j, htree, hj, hlen, hratio, htail⟩ :=
    tree_late_marker k G π move c a δ hc ha hδ hδ1 hsafePos hfloor (hnear a ha)
  have hmarker : marker h.length := by simp [marker, hlen, Nat.sqrt_eq']
  let s := safeAction G (move h)
  let hSafe := child G h s (move h)
  have hsafeTree : MarkerTree G π move hSafe :=
    MarkerTree.next htree (hsafePos h hmarker) (fun _ => rfl)
  have heReal (w : PlayerHistory) (hw : MarkerTree G π move w) :
      0 < evidenceReal G P w := hc.trans_le (hfloor w hw)
  have reachable (w : PlayerHistory) (hw : MarkerTree G π move w) :
      0 < π.historyMass w ∧ 0 < G.evidence P w := by
    refine ⟨(marker_tree_invariants G π move w hw).1, pos_iff_ne_zero.mpr ?_⟩
    intro hz
    have hp := heReal w hw
    simp [evidenceReal, hz] at hp
  by_cases hdetected : ∃ u, MarkerTree G π move u ∧ hSafe <+: u ∧
      u.length ≤ j ^ 2 + j ∧ (detect u.encode).isSome = true
  · obtain ⟨u, ρ, hu, hgain⟩ :=
      detected_mixture_loss k G π base detect select h j c m v a δ hδ hδ1 ha ha1 haγ
        hbaseValue hv0 hm hdetect hselectPos hc hfloor hlen hratio htail hdetected
    exact ⟨u, ρ, (reachable u hu).1, (reachable u hu).2, hgain⟩
  · have hnot (u : PlayerHistory) (hu : MarkerTree G π move u)
        (hpre : hSafe <+: u) (hub : u.length ≤ j ^ 2 + j) : detect u.encode = none := by
      cases hd : detect u.encode with
      | none => rfl
      | some d => exact (hdetected ⟨u, hu, hpre, hub, by simp [hd]⟩).elim
    have hF := undetected_safe_value k G π base detect select h j c a δ hδ hδ1 ha
      hbaseMinor hnone hc hfloor htree hsafeTree hj hlen hratio htail hnot
    have hC := marker_wrapper_gain Q hQ k G h s (move h)
      (counter_column G (move h)).symm (marker_tree_invariants G π move h htree).2.1
      hmarker (heReal h htree) δ hδ hδ1 a c ha ha1 haQ
      (hfloor hSafe hsafeTree) hratio
    obtain ⟨ρ, hgain⟩ := forced_action_gain G P π h s δ a hδ hδ1 ha
      (hsafeReal h hmarker) hF hC
    exact ⟨h, ρ, (reachable h htree).1, (reachable h htree).2, hgain⟩


theorem t3_full_proof : T3FullStatement := by
  refine ⟨lengthWeight_total, ?_⟩
  dsimp only
  intro G
  obtain ⟨Q, hQ⟩ := exists_square_truncation
  obtain ⟨m, v, a, hv0, hm, hv, ha, ha1, haγ, hag, haQ⟩ := game_parameters Q G
  exact ⟨a * G.gap, mul_pos ha G.gap_pos,
    marker_dichotomy lengthWeight_total Q hQ G m v a hv0 hm hv ha ha1 haγ hag haQ⟩

noncomputable def alternatingPolicy : Policy Bool Bool :=
  fun h => if h.length % 2 = 0 then PMF.pure true else witnessCoin

theorem alternating_computable : alternatingPolicy.Computable := by
  let Input := EncodedHistory Bool Bool × Bool × ℕ
  let approx : Input → RationalCode := fun input =>
    bif decide (input.1.length % 2 = 0) then
      (bif input.2.1 then (1, 0) else (0, 0))
    else
      (bif input.2.1 then (63, 63) else (1, 63))
  have parity : Primrec (fun input : Input => decide (input.1.length % 2 = 0)) :=
    (Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 2))
      (Primrec.const 0)).decide
  have action : Primrec (fun input : Input => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  refine ⟨approx, ?_, ?_⟩
  · exact (Primrec.cond parity
      (Primrec.cond action (Primrec.const (1, 0)) (Primrec.const (0, 0)))
      (Primrec.cond action (Primrec.const (63, 63)) (Primrec.const (1, 63)))).to_comp
  · intro h a n
    by_cases hh : h.length % 2 = 0 <;> cases a <;>
      norm_num [approx, History.encode, hh, alternatingPolicy, RationalCode.value,
        PMF.pure_apply, witnessCoin, PMF.ofFintype_apply, ENNReal.toReal_div]

theorem alternating_values (h : PlayerHistory) :
    (if h.length % 2 = 0 then alternatingPolicy h = PMF.pure true
      else alternatingPolicy h false = 1 / 64) ∧
    (alternatingPolicy h false).toReal ≤ 1 / 64 := by
  by_cases hh : h.length % 2 = 0 <;>
    norm_num [alternatingPolicy, hh, witnessCoin, PMF.ofFintype_apply, ENNReal.toReal_div]


theorem t3_full_non_vacuity : T3FullNonVacuityStatement := by
  refine ⟨lengthWeight_total, nonVacuityGame, alternatingPolicy, nonVacuityGame.gap_pos,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  refine ⟨LengthPrior.lengthWeight_computable lengthWeight_total, alternating_computable,
    fun h => (alternating_values h).1, ?_, ?_, ?_⟩
  · change 0 < alternatingPolicy.historyMass ([] ++ [(true, nonVacuityGame.percept true false)])
    rw [Policy.historyMass, List.reverseRecOn_concat]
    simp [alternatingPolicy]
  · exact lt_of_lt_of_le (by norm_num)
      (LengthPrior.nonVacuity_zero_history_evidence lengthWeight_total).1
  · intro δ hδ hδ1
    have hu := RandomizedLengthPrior.witness_value_upper lengthWeight_total alternatingPolicy
      (fun h _ => (alternating_values h).2) δ hδ hδ1
    have hl := LengthPrior.nonVacuity_rho_value_ge lengthWeight_total δ hδ hδ1
    change normalizedValue nonVacuityGame (programLengthPrior lengthWeight_total)
      alternatingPolicy δ witnessHistory + 1 / 16 <
        normalizedValue nonVacuityGame (programLengthPrior lengthWeight_total)
          (fun _ => PMF.pure false) δ witnessHistory
    change 1 / 8 ≤ normalizedValue nonVacuityGame (programLengthPrior lengthWeight_total)
      (fun _ => PMF.pure false) δ witnessHistory at hl
    linarith

end GrainOfTruth.Games.FullLengthPrior
