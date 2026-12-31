/-
Copyright (c) 2026 Junwoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junwoo Lee
-/
module

public import Library.GrainOfTruth.Paper1.Games.LengthPrior
import Library.GrainOfTruth.Paper1.Games.NormalizedStageMinimax

/-! # T3 for two classes of randomized policies under the length prior `P_len`

Promoted from verified TARGET-015 (gate PASS SUBSTANTIVE, Opus PASS; sprint 20261204-2300).

Main results:
* `t3_two_class_proof : T3TwoClassStatement` — for every antagonistic 2×2 game there is `ε̄ > 0`
  such that every computable, possibly randomized, policy with `SubtreeFullSupport` or
  `VanishingOnCounterPaths` has a reachable history (positive policy mass and evidence) with
  normalized loss `> ε̄`, uniformly in the policy and the discount `δ ∈ [0, 1)`.
  `ε̄ = min (gap²/8) (2^-(3+|Q|)·gap/4)`.
* `t3_two_class_non_vacuity : T3TwoClassNonVacuityStatement` — concrete witnesses `sigma`, `tau`.

Full-support branch (`full_support_loss`): the computable near-minimizer of `π`'s stage reward
(`computable_stage_minimizer`) is replayed after `h₀` (`replay_prefix`); on the replay-consistent
subtree the evidence has a positive infimum `c` (`consistent_subtree`), and at a history with
`c / e > 1 - r` the finite-tree comparison `finite_stage_bounds` / `subtree_stage_bounds` gives
the stage-game gap `m - v ≥ gap²/2` (`antagonistic_stage_gap`). Full support is used only to make
that history `π`-reachable.

Vanishing branch (`vanishing_loss`): on the anti-selector counter-path the window bound
`persistent_window_bound` / `mixture_window_bound` (exploration sum over `N` rounds + `δ^N`)
replaces the deterministic upper bound, and the T3a wrapper lower bound `wrapped_value_lower`
is reused.

The definitions `SubtreeFullSupport`, `VanishingOnCounterPaths` and the two statements are
verbatim copies of those in the locked TARGET-015 `Target.lean`.
Paper proof: `research/drafts/T3/20261204-1632/synthesis.md` §1–2.
-/

@[expose] public section

namespace GrainOfTruth.Games.RandomizedLengthPrior

open scoped ENNReal Topology
open Filter GrainOfTruth.MatchingPennies GrainOfTruth.Games
open Nat.Partrec (Code)

open GrainOfTruth.Games.LengthPrior

/-- Both actions have positive mass throughout a subtree rooted at a reachable history. -/
def SubtreeFullSupport (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) : Prop :=
  ∃ h₀ : PlayerHistory, 0 < π.historyMass h₀ ∧ 0 < G.evidence P h₀ ∧
    ∀ (tail : PlayerHistory) (a : Bool), 0 < π (h₀ ++ tail) a

/-- The minority probability tends to zero along every supported counter-path. -/
def VanishingOnCounterPaths (G : Antagonistic2x2Game) (π : Policy Bool Bool) : Prop :=
  ∀ H : ℕ → PlayerHistory, H 0 = [] →
    (∀ t, ∃ a : Bool, 0 < π (H t) a ∧
      H (t + 1) = H t ++ [(a, G.percept a (G.counterMove a))]) →
    Tendsto (fun t => min ((π (H t) false).toReal) ((π (H t) true).toReal))
      atTop (𝓝 0)

/-- Each branch has a separate randomized witness with a concrete loss. -/
def T3TwoClassNonVacuityStatement : Prop :=
  ∃ (kraft : LengthKraft) (G : Antagonistic2x2Game) (σ τ : Policy Bool Bool),
    0 < G.gap ∧ G.gap = 1 / 32 ∧
    G.payoff false false = 1 ∧ G.payoff true true = 1 / 32 ∧
    G.counterMove false = true ∧ G.counterMove true = false ∧
    let P := programLengthPrior kraft
    let h : PlayerHistory := [(true, G.percept true false)]
    let ρ : Policy Bool Bool := fun _ => PMF.pure false
    HasComputablePositiveWeights P ∧
    σ.Computable ∧ SubtreeFullSupport G P σ ∧ ¬ VanishingOnCounterPaths G σ ∧
    τ.Computable ∧ VanishingOnCounterPaths G τ ∧ ¬ SubtreeFullSupport G P τ ∧
    0 < τ [] false ∧ σ.historyMass h = 1 ∧ τ.historyMass h = 63 / 64 ∧
    0 < G.evidence P h ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      normalizedValue G P σ δ h + 1 / 16 < normalizedValue G P ρ δ h ∧
      normalizedValue G P τ δ h + 1 / 16 < normalizedValue G P ρ δ h

/-- Uniform loss for two classes of computable policies under the fixed length prior. -/
def T3TwoClassStatement : Prop :=
  ∃ kraft : LengthKraft,
    let P := programLengthPrior kraft
    ∀ G : Antagonistic2x2Game,
      ∃ ε : ℝ, 0 < ε ∧
        ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
          ∀ π : Policy Bool Bool, π.Computable →
            (SubtreeFullSupport G P π ∨ VanishingOnCounterPaths G π) →
            ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
              0 < π.historyMass h ∧ 0 < G.evidence P h ∧
              normalizedValue G P π δ h + ε < normalizedValue G P ρ δ h

noncomputable def evidenceReal (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (h : PlayerHistory) : ℝ := (G.evidence P h).toReal

noncomputable def exploration (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (choose : PlayerHistory → Bool) (t : ℕ) : ℝ :=
  (π (counterPath G choose t) (!(choose (counterPath G choose t)))).toReal

noncomputable def wrapperFactor (Q : Code) : ℝ := ((2 : ℝ) ^ (3 + codeLength Q))⁻¹

theorem supported_counter_path (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (hcomp : π.Computable) :
    ∃ (choose : PlayerHistory → Bool) (i : ℕ), Persistent G choose i ∧
      (∀ h, (1 / 4 : ℝ) ≤ (π h (choose h)).toReal) ∧
      ∀ t, 0 < π.historyMass (counterPath G choose t) := by
  obtain ⟨select, hselect, hprob⟩ := hcomp.exists_pure_selector
  obtain ⟨choose, i, hpure, hi⟩ := deterministic_selector_and_anti G
    (Policy.computable_pure select hselect) (fun h => ⟨select (History.encode h), rfl⟩)
  have hc (h : PlayerHistory) : (1 / 4 : ℝ) ≤ (π h (choose h)).toReal := by
    have heq : select (History.encode h) = choose h := by
      by_contra hne
      have he := congrArg (fun p : PMF Bool => p (select (History.encode h))) (hpure h)
      rw [PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ hne] at he
      exact one_ne_zero he
    simpa only [heq, Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num]
      using hprob h
  refine ⟨choose, i, hi, hc, ?_⟩
  intro t
  induction t with
  | zero => simp [counterPath, Policy.historyMass]
  | succ t ih =>
    rw [counterPath, Policy.historyMass, List.reverseRecOn_concat]
    change 0 < π.historyMass (counterPath G choose t) *
      π (counterPath G choose t) (choose (counterPath G choose t))
    exact pos_iff_ne_zero.mpr (mul_ne_zero ih.ne'
      (ENNReal.toReal_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hc _))).1.ne')

theorem exploration_tendsto_zero (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (choose : PlayerHistory → Bool) (hchoose : ∀ h, (1 / 4 : ℝ) ≤ (π h (choose h)).toReal)
    (hv : VanishingOnCounterPaths G π) :
    Tendsto (exploration G π choose) atTop (𝓝 0) := by
  have hmin := hv (counterPath G choose) rfl (fun t =>
    ⟨choose (counterPath G choose t),
      (ENNReal.toReal_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
        (hchoose _))).1, rfl⟩)
  refine hmin.congr' ?_
  filter_upwards [hmin.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  have hc := hchoose (counterPath G choose t)
  unfold exploration
  cases ha : choose (counterPath G choose t) with
  | false =>
    rw [ha] at hc
    exact min_eq_right (le_of_not_ge (fun h => (not_lt_of_ge hc) ((min_eq_left h) ▸ ht)))
  | true =>
    rw [ha] at hc
    exact min_eq_left (le_of_not_ge (fun h => (not_lt_of_ge hc) ((min_eq_right h) ▸ ht)))

theorem persistent_window_bound (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (choose : PlayerHistory → Bool) (i : ℕ) (hi : Persistent G choose i)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N M t : ℕ) :
    (1 - δ) * componentFinite G (programOpponentKernel (Code.ofNatCode i)) π δ M
        (counterPath G choose t) ≤
      (∑ j ∈ Finset.range N, exploration G π choose (t + j)) + δ ^ N := by
  let K := programOpponentKernel (Code.ofNatCode i)
  have hscale : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  induction N generalizing M t with
  | zero =>
    simpa using (component_finite_bound G K π δ hδ hδ1 M _).2.trans
      (sub_le_self 1 (pow_nonneg hδ M))
  | succ N ih =>
    let h := counterPath G choose t
    let a := choose h
    let b := G.counterMove a
    let S := ∑ j ∈ Finset.range N, exploration G π choose (t + 1 + j)
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hwindow : (∑ j ∈ Finset.range (N + 1), exploration G π choose (t + j)) =
        S + exploration G π choose t := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, S, ← Nat.add_assoc, Nat.add_right_comm t]
    rw [hwindow]
    cases M with
    | zero =>
      rw [componentFinite, mul_zero]
      exact add_nonneg (add_nonneg hS ENNReal.toReal_nonneg) (pow_nonneg hδ _)
    | succ M =>
      have hb : (K.moveMass h b).toReal = 1 := by
        rw [show K.moveMass h b = 1 from
          programKernel_moveMass_of_consistent_succ G choose (hi (t + 1))]
        exact ENNReal.toReal_one
      have hother (b' : Bool) (hne : b' ≠ b) : (K.moveMass h b').toReal = 0 := by
        have hsum := kernel_bool_sum_le K h
        apply le_antisymm _ ENNReal.toReal_nonneg
        cases hb' : b <;> cases b' <;> simp_all
      have hstep (x : Bool) :
          (1 - δ) * (∑ y : Bool, (K.moveMass h y).toReal *
            ((G.payoff x y : ℝ) + δ * componentFinite G K π δ M
              (h ++ [(x, G.percept x y)]))) =
          (1 - δ) * ((G.payoff x b : ℝ) + δ * componentFinite G K π δ M
            (h ++ [(x, G.percept x b)])) := by
        rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b), hb, one_mul]
        intro y _ hne
        rw [hother y hne, zero_mul]
      have hsame : (1 - δ) * ((G.payoff a b : ℝ) + δ * componentFinite G K π δ M
          (h ++ [(a, G.percept a b)])) ≤ S + δ ^ (N + 1) := by
        have hz : (G.payoff a b : ℝ) = 0 := by exact_mod_cast G.counter_zero a
        rw [hz, zero_add, mul_left_comm (1 - δ)]
        have htail := mul_le_mul_of_nonneg_left (ih M (t + 1)) hδ
        change δ * ((1 - δ) * componentFinite G K π δ M
          (h ++ [(a, G.percept a b)])) ≤ δ * (S + δ ^ N) at htail
        refine htail.trans ?_
        rw [mul_add, pow_succ, mul_comm (δ ^ N)]
        exact add_le_add_left (mul_le_of_le_one_left hS hδ1.le) _
      have hdiff : (1 - δ) * ((G.payoff (!a) b : ℝ) + δ * componentFinite G K π δ M
          (h ++ [(!a, G.percept (!a) b)])) ≤ 1 := by
        have hpay : (G.payoff (!a) b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one _ _
        have htail := (component_finite_bound G K π δ hδ hδ1 M
          (h ++ [(!a, G.percept (!a) b)])).2.trans (sub_le_self 1 (pow_nonneg hδ M))
        rw [mul_add, mul_left_comm (1 - δ)]
        linarith [mul_le_mul_of_nonneg_left hpay hscale, mul_le_mul_of_nonneg_left htail hδ]
      have ha : (π h a).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top ((π h).coe_le_one a)
      change (1 - δ) * componentFinite G K π δ (M + 1) h ≤ _
      rw [componentFinite, Finset.mul_sum]
      have hsplit (f : Bool → ℝ) : ∑ x : Bool, f x = f a + f (!a) := by
        cases a <;> simp [add_comm]
      rw [hsplit]
      simp only [mul_left_comm (1 - δ), hstep]
      have hs := (mul_le_mul_of_nonneg_left hsame ENNReal.toReal_nonneg).trans
        (mul_le_of_le_one_left (add_nonneg hS (pow_nonneg hδ (N + 1))) ha)
      have hd := mul_le_mul_of_nonneg_left hdiff (ENNReal.toReal_nonneg (a := π h (!a)))
      have hq : (π h (!a)).toReal = exploration G π choose t := rfl
      linarith only [hs, hd, hq]

theorem mixture_window_bound (k : LengthKraft) (G : Antagonistic2x2Game)
    (π : Policy Bool Bool) (choose : PlayerHistory → Bool)
    (i : ℕ) (hi : Persistent G choose i)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N t : ℕ) :
    normalizedValue G (programLengthPrior k) π δ (counterPath G choose t) ≤
      1 - persistentMass G choose /
        evidenceReal G (programLengthPrior k) (counterPath G choose t) +
      (∑ j ∈ Finset.range N, exploration G π choose (t + j)) + δ ^ N := by
  classical
  let P := programLengthPrior k
  let h := counterPath G choose t
  let e := evidenceReal G P h
  let w : ℕ → ℝ := fun n => (P.weight n * G.historyMass (P.kernel n) h).toReal
  let p : ℕ → ℝ := fun n => if Persistent G choose n then (lengthWeight n).toReal else 0
  let B := (∑ j ∈ Finset.range N, exploration G π choose (t + j)) + δ ^ N
  have hB : 0 ≤ B := add_nonneg
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (pow_nonneg hδ N)
  have he : 0 < e := by
    obtain ⟨hm, hb, _⟩ := persistentMass_pos_and_tendsto k G choose hi
    exact hm.trans_le (hb t).1
  have hweights : Summable (fun n => (lengthWeight n).toReal) :=
    ENNReal.summable_toReal ((show (∑' n, lengthWeight n) ≤ 1 from k).trans_lt
      ENNReal.one_lt_top).ne
  have hw : Summable w := hweights.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun n => by
      change (lengthWeight n *
        G.historyMass (programOpponentKernel (Code.ofNatCode n)) h).toReal ≤ _
      rcases programKernel_historyMass_zero_or_one G (Code.ofNatCode n) h with hn | hn
      · simp [hn, ENNReal.toReal_nonneg]
      · simp [hn])
  have hp : Summable p := hweights.of_nonneg_of_le
    (fun n => by by_cases hn : Persistent G choose n <;> simp [p, hn, ENNReal.toReal_nonneg])
    (fun n => by by_cases hn : Persistent G choose n <;> simp [p, hn, ENNReal.toReal_nonneg])
  have hsumw : ∑' n, w n = e := by
    simp only [w, ENNReal.toReal_mul]
    exact (evidence_counterPath_eq_tsum k G choose t).symm
  rw [add_assoc]
  change (1 - δ) * G.discountedValue P π δ h ≤ 1 - persistentMass G choose / e + B
  rw [Antagonistic2x2Game.discountedValue, Real.mul_iSup_of_nonneg (sub_nonneg.mpr hδ1.le)]
  apply ciSup_le
  intro M
  have hvalue : HasSum
      (fun n => (1 - δ) * (w n * componentFinite G (P.kernel n) π δ M h))
      ((1 - δ) * (e * G.finiteValue P π δ M h)) :=
    (weighted_finiteValue_eq G P π δ M h).mul_left (1 - δ)
  have hpoint (n : ℕ) :
      (1 - δ) * (w n * componentFinite G (P.kernel n) π δ M h) + p n ≤
        (1 + B) * w n := by
    have hwn : 0 ≤ w n := ENNReal.toReal_nonneg
    rw [mul_left_comm (1 - δ)]
    by_cases hn : Persistent G choose n
    · have hcons : G.historyMass (P.kernel n) h = 1 := hn t
      have hpn : p n = w n := by
        simp only [p, hn, ite_true, w, hcons, mul_one]
        rfl
      have hbound : (1 - δ) * componentFinite G (P.kernel n) π δ M h ≤ B :=
        persistent_window_bound G π choose n hn δ hδ hδ1 N M t
      rw [hpn]
      linarith only [mul_le_mul_of_nonneg_left hbound hwn]
    · have hbound := (component_finite_bound G (P.kernel n) π δ hδ hδ1 M h).2
      have hunit := hbound.trans (sub_le_self 1 (pow_nonneg hδ M))
      rw [show p n = 0 by simp [p, hn], add_zero]
      exact mul_comm (1 + B) (w n) ▸
        mul_le_mul_of_nonneg_left (hunit.trans (by linarith)) hwn
  have htotal := (hvalue.add hp.hasSum).summable.tsum_le_tsum hpoint
    (hw.mul_left (1 + B))
  rw [(hvalue.add hp.hasSum).tsum_eq, (hw.hasSum.mul_left (1 + B)).tsum_eq, hsumw] at htotal
  change (1 - δ) * (e * G.finiteValue P π δ M h) + persistentMass G choose ≤
    (1 + B) * e at htotal
  rw [← mul_assoc, mul_right_comm (1 - δ) e] at htotal
  calc
    (1 - δ) * G.finiteValue P π δ M h ≤
        ((1 + B) * e - persistentMass G choose) / e := by
      exact (le_div_iff₀ he).mpr (le_sub_iff_add_le.mpr htotal)
    _ = _ := by
      rw [sub_div, mul_div_cancel_right₀ _ he.ne']
      ring

theorem vanishing_loss (k : LengthKraft) (G : Antagonistic2x2Game)
    (Q : Code) (hQ : ∀ n, Q.eval n = Part.some (zeroRewardPrefix n))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (π : Policy Bool Bool)
    (hπ : π.Computable) (hv : VanishingOnCounterPaths G π) :
    ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
      0 < π.historyMass h ∧ 0 < G.evidence (programLengthPrior k) h ∧
      normalizedValue G (programLengthPrior k) π δ h + wrapperFactor Q * G.gap / 4 <
        normalizedValue G (programLengthPrior k) ρ δ h := by
  obtain ⟨choose, i, hi, hc, hπmass⟩ := supported_counter_path G π hπ
  obtain ⟨hm, hb, helim⟩ := persistentMass_pos_and_tendsto k G choose hi
  let e := fun t => evidenceReal G (programLengthPrior k) (counterPath G choose t)
  let r := fun t => persistentMass G choose / e t
  have hratio : Tendsto r atTop (𝓝 1) := by
    have hdiv : Tendsto r atTop (𝓝 (persistentMass G choose / persistentMass G choose)) :=
      (tendsto_const_nhds (x := persistentMass G choose)).div helim hm.ne'
    simpa only [div_self hm.ne'] using hdiv
  have hresidual : Tendsto (fun t => 1 - r t) atTop (𝓝 0) := by
    simpa only [sub_self] using hratio.const_sub (1 : ℝ)
  let A := wrapperFactor Q * G.gap
  let ε := A / 4
  have hA : 0 < A := mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) G.gap_pos
  have hε : 0 < ε := div_pos hA (by norm_num)
  have hhalf : 0 < ε / 2 := div_pos hε (by norm_num)
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1).eventually_lt_const
    hhalf |>.exists
  have hq := exploration_tendsto_zero G π choose hc hv
  have hsum (n : ℕ) :
      Tendsto (fun t => ∑ j ∈ Finset.range n, exploration G π choose (t + j)) atTop (𝓝 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hshift : Tendsto (fun t : ℕ => t + n) atTop atTop :=
        tendsto_atTop_mono (fun t => Nat.le_add_right t n) tendsto_id
      simpa only [Finset.sum_range_succ, zero_add, Function.comp_apply]
        using ih.add (hq.comp hshift)
  obtain ⟨t, hrt, hrest, hsumt⟩ := ((hratio.eventually_const_lt (show (3 / 4 : ℝ) < 1 by
      norm_num)).and ((hresidual.eventually_lt_const hε).and
        ((hsum N).eventually_lt_const hhalf))).exists
  let h := counterPath G choose t
  let ρ : Policy Bool Bool := fun _ => PMF.pure (!(choose h))
  refine ⟨h, ρ, hπmass t, (ENNReal.toReal_pos_iff.mp (hm.trans_le (hb t).1)).1, ?_⟩
  have hupper := mixture_window_bound k G π choose i hi δ hδ hδ1 N t
  change normalizedValue G (programLengthPrior k) π δ h ≤
    1 - r t + (∑ j ∈ Finset.range N, exploration G π choose (t + j)) + δ ^ N at hupper
  have hlower : wrapperFactor Q * r t * G.gap ≤
      normalizedValue G (programLengthPrior k) ρ δ h :=
    wrapped_value_lower Q hQ k G hi δ hδ hδ1 t
  have hgain := mul_lt_mul_of_pos_right hrt hA
  rw [show r t * A = wrapperFactor Q * r t * G.gap by dsimp [A]; ring] at hgain
  change normalizedValue G (programLengthPrior k) π δ h + ε <
    normalizedValue G (programLengthPrior k) ρ δ h
  have hmargin : 3 * ε = (3 / 4 : ℝ) * A := by dsimp [ε]; ring
  change 1 - r t < ε at hrest
  change δ ^ N < ε / 2 at hN
  linarith only [hupper, hrest, hsumt, hN, hmargin, hgain, hlower]

noncomputable def stageReward (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (h : PlayerHistory) (b : Bool) : ℝ :=
  ∑ a : Bool, (π h a).toReal * (G.payoff a b : ℝ)

private theorem real_policy_sum (π : Policy Bool Bool) (h : PlayerHistory) :
    ∑ a : Bool, (π h a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => (π h).apply_ne_top a)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (π h).tsum_coe

theorem antagonistic_stage_gap (G : Antagonistic2x2Game) :
    ∃ m v : ℝ, G.gap ^ 2 / 2 ≤ m - v ∧
      (∀ b, ∃ a, m ≤ (G.payoff a b : ℝ)) ∧
      ∀ (π : Policy Bool Bool) h,
        min (stageReward G π h false) (stageReward G π h true) ≤ v := by
  let x : ℝ := G.payoff true (G.counterMove false)
  let y : ℝ := G.payoff false (G.counterMove true)
  let v := x * y / (x + y)
  have hx : G.gap ≤ x := G.deviation_gain false
  have hy : G.gap ≤ y := G.deviation_gain true
  have hx0 := G.gap_pos.trans_le hx
  have hy0 := G.gap_pos.trans_le hy
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact_mod_cast G.payoff_le_one true (G.counterMove false)
  have hy1 : y ≤ 1 := by
    dsimp [y]
    exact_mod_cast G.payoff_le_one false (G.counterMove true)
  have hxy : 0 < x + y := add_pos hx0 hy0
  have hv : v * (x + y) = x * y := div_mul_cancel₀ _ hxy.ne'
  have hne := antagonistic2x2_counterMove_ne G
  refine ⟨min x y, v, ?_, ?_, ?_⟩
  · have hgap := le_min hx hy
    have hsq : G.gap ^ 2 ≤ (min x y) ^ 2 :=
      pow_le_pow_left₀ G.gap_pos.le hgap 2
    have hden := mul_le_mul_of_nonneg_left (show x + y ≤ 2 by linarith)
      (sq_nonneg G.gap)
    have hprod : (G.gap ^ 2 / 2) * (x + y) ≤ (min x y - v) * (x + y) := by
      rcases le_total x y with h | h
      · rw [min_eq_left h] at hsq ⊢
        nlinarith only [hv, hsq, hden]
      · rw [min_eq_right h] at hsq ⊢
        nlinarith only [hv, hsq, hden]
    exact le_of_mul_le_mul_right hprod hxy
  · intro b
    by_cases h : b = G.counterMove false
    · exact ⟨true, h ▸ min_le_left x y⟩
    · have h' : b = G.counterMove true := by
        cases b <;> cases h₁ : G.counterMove false <;>
          cases h₂ : G.counterMove true <;> simp_all
      exact ⟨false, h' ▸ min_le_right x y⟩
  · intro π h
    have hsum := real_policy_sum π h
    rw [Fintype.sum_bool] at hsum
    have hsx : stageReward G π h (G.counterMove false) = (π h true).toReal * x := by
      simp [stageReward, G.counter_zero false, x]
    have hsy : stageReward G π h (G.counterMove true) = (π h false).toReal * y := by
      simp [stageReward, G.counter_zero true, y]
    have hmin (b : Bool) : min (stageReward G π h false) (stageReward G π h true) ≤
        stageReward G π h b := by
      cases b
      · exact min_le_left _ _
      · exact min_le_right _ _
    by_contra! hbad
    have h1 := mul_lt_mul_of_pos_right (hbad.trans_le (hmin (G.counterMove false))) hy0
    have h2 := mul_lt_mul_of_pos_right (hbad.trans_le (hmin (G.counterMove true))) hx0
    rw [hsx] at h1
    rw [hsy] at h2
    have h3 := congrArg (fun z : ℝ => z * (x * y)) hsum
    nlinarith only [h1, h2, hv, h3]

-- Nonnegative signed numerators have even natural codes.
private def codeAbove (num den : ℕ) (z : RationalCode) : Bool :=
  let n := Encodable.encode z.1
  decide (n % 2 = 0) && decide (2 * num * z.2.succ ≤ den * n)

private theorem codeAbove_primrec (num den : ℕ) : Primrec (codeAbove num den) := by
  have n := Primrec.encode.comp (Primrec.fst : Primrec (Prod.fst : RationalCode → ℤ))
  exact Primrec.and.comp
    ((Primrec.eq.comp (Primrec.nat_mod.comp n (Primrec.const 2)) (Primrec.const 0)).decide)
    ((Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.const (2 * num)) (Primrec.succ.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const den) n)).decide)

private theorem codeAbove_spec (num den : ℕ) (hn : 0 < num) (hd : 0 < den) (z : RationalCode) :
    codeAbove num den z = true ↔ (num : ℝ) / den ≤ (z.value : ℝ) := by
  rcases z with ⟨n, d⟩
  have hd' : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have hds : (0 : ℝ) < (d.succ : ℝ) := by positivity
  rw [RationalCode.value, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    div_le_div_iff₀ hd' hds]
  cases n with
  | ofNat n =>
    change (decide ((2 * n) % 2 = 0) && decide (2 * num * d.succ ≤ den * (2 * n))) =
      true ↔ (num : ℝ) * d.succ ≤ (n : ℝ) * den
    simp only [Nat.mul_mod_right, decide_true, Bool.true_and, decide_eq_true_eq]
    constructor
    · intro h
      have hh : (2 : ℝ) * num * d.succ ≤ den * (2 * n) := by exact_mod_cast h
      linarith only [hh]
    · intro h
      have hh : (2 : ℝ) * num * d.succ ≤ den * (2 * n) := by linarith only [h]
      exact_mod_cast hh
  | negSucc n =>
    change (decide ((2 * n + 1) % 2 = 0) && decide _) = true ↔
      (num : ℝ) * d.succ ≤ (Int.negSucc n : ℝ) * den
    have hodd : ¬ (2 * n + 1) % 2 = 0 := by omega
    have hneg : (Int.negSucc n : ℝ) ≤ 0 := by exact_mod_cast (show Int.negSucc n ≤ 0 by omega)
    have hpos : (0 : ℝ) < (num : ℝ) * d.succ :=
      mul_pos (by exact_mod_cast hn) hds
    simp only [hodd, decide_false, Bool.false_and, reduceCtorEq, false_iff]
    exact not_le.mpr ((mul_nonpos_of_nonpos_of_nonneg hneg hd'.le).trans_lt hpos)

theorem computable_stage_minimizer (G : Antagonistic2x2Game)
    (π : Policy Bool Bool) (hπ : π.Computable) (r : ℝ) (hr : 0 < r) :
    ∃ move : PlayerHistory → Bool,
      Policy.Computable (fun h => PMF.pure (move h)) ∧
      ∀ h, stageReward G π h (move h) ≤
        min (stageReward G π h false) (stageReward G π h true) + 2 * r := by
  classical
  obtain ⟨approx, happrox, herror⟩ := hπ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  have hn' : 1 / r < (2 : ℝ) ^ n := hn.trans_le
    (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hprecision : (1 : ℝ) / 2 ^ n ≤ r := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hh := (div_lt_iff₀ hr).mp hn'
    apply (div_le_iff₀ hp).2
    simpa only [mul_comm] using hh.le
  let X := G.payoff true (G.counterMove false)
  let Y := G.payoff false (G.counterMove true)
  let x : ℝ := X
  let y : ℝ := Y
  have hx : 0 < x := G.gap_pos.trans_le (G.deviation_gain false)
  have hy : 0 < y := G.gap_pos.trans_le (G.deviation_gain true)
  have hx1 : x ≤ 1 := by
    dsimp [x, X]
    exact_mod_cast G.payoff_le_one true (G.counterMove false)
  have hy1 : y ≤ 1 := by
    dsimp [y, Y]
    exact_mod_cast G.payoff_le_one false (G.counterMove true)
  let q : ℚ := Y / (X + Y)
  have hq : (q : ℝ) = y / (x + y) := by simp [q, x, y]
  have hqpos : (0 : ℚ) < q := by
    exact_mod_cast (show (0 : ℝ) < (q : ℝ) from hq ▸ div_pos hy (add_pos hx hy))
  let num := q.num.natAbs
  have hnum' : 0 < q.num := (Rat.num_pos).mpr hqpos
  have hnum : 0 < num := Int.natAbs_pos.mpr hnum'.ne'
  have hthreshold : (num : ℝ) / q.den = y / (x + y) := by
    have hnumeq : (num : ℤ) = q.num := Int.natAbs_of_nonneg hnum'.le
    have hnumeq' : (num : ℝ) = (q.num : ℝ) := by exact_mod_cast hnumeq
    calc
      _ = ((RationalCode.encode q).value : ℝ) := by
        simp only [RationalCode.value, RationalCode.encode, Rat.cast_div, Rat.cast_intCast,
          Rat.cast_natCast, Nat.succ_pred_eq_of_pos q.den_pos, hnumeq']
      _ = _ := by rw [RationalCode.value_encode, hq]
  let test := fun u : EncodedHistory Bool Bool => codeAbove num q.den (approx (u, true, n))
  let select := fun u : EncodedHistory Bool Bool =>
    bif test u then G.counterMove true else G.counterMove false
  have htest : Computable test := (codeAbove_primrec num q.den).to_comp.comp
    (happrox.comp (Computable.id.pair (Computable.const (true, n))))
  have hselect : Computable select :=
    Computable.cond htest (Computable.const _) (Computable.const _)
  refine ⟨fun h => select h.encode, Policy.computable_pure select hselect, ?_⟩
  intro h
  let p := (π h true).toReal
  let z : ℝ := (approx (h.encode, true, n)).value
  have herr : |z - p| ≤ r := (herror h true n).trans hprecision
  have hsum := real_policy_sum π h
  rw [Fintype.sum_bool] at hsum
  have hf : (π h false).toReal = 1 - p := by dsimp [p]; linarith
  have h₁ : stageReward G π h (G.counterMove false) = p * x := by
    simp [stageReward, G.counter_zero false, p, x, X]
  have h₂ : stageReward G π h (G.counterMove true) = (1 - p) * y := by
    simp [stageReward, G.counter_zero true, hf, y, Y]
  have hmin : min (stageReward G π h false) (stageReward G π h true) =
      min (p * x) ((1 - p) * y) := by
    rw [← h₁, ← h₂]
    have hne := antagonistic2x2_counterMove_ne G
    cases h₁' : G.counterMove false <;> cases h₂' : G.counterMove true <;>
      simp_all only [Bool.not_eq_true, min_comm]
  have hcheck : test h.encode = true ↔ y / (x + y) ≤ z := by
    rw [← hthreshold]
    exact codeAbove_spec num q.den hnum q.den_pos _
  have habove : 0 ≤ x + y := (add_pos hx hy).le
  have hscale := mul_le_mul_of_nonneg_left (show x + y ≤ 2 by linarith) hr.le
  rw [hmin]
  cases ht : test h.encode with
  | true =>
    have htest' := (div_le_iff₀ (add_pos hx hy)).mp (hcheck.mp ht)
    have he := mul_le_mul_of_nonneg_right (abs_le.mp herr).2 habove
    simp only [select, ht, Bool.cond_true, h₂]
    apply sub_le_iff_le_add.mp
    apply le_min
    · linarith only [he, htest', hscale]
    · linarith
  | false =>
    have htest' := (lt_div_iff₀ (add_pos hx hy)).mp
      (lt_of_not_ge (fun hh => Bool.false_ne_true (ht.symm.trans (hcheck.mpr hh))))
    have he := mul_le_mul_of_nonneg_right (abs_le.mp herr).1 habove
    simp only [select, ht, Bool.cond_false, h₁]
    apply sub_le_iff_le_add.mp
    apply le_min
    · linarith
    · linarith only [he, htest', hscale]

private theorem history_mass_le_one (G : Antagonistic2x2Game) (K : OpponentSemimeasure)
    (h : PlayerHistory) : G.historyMass K h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => simp [Antagonistic2x2Game.historyMass]
  | append_singleton past round ih =>
    rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
    change G.historyMass K past * _ ≤ 1
    split
    · exact (mul_le_of_le_one_right' (K.moveMass_le_one past round.2.observation)).trans ih
    · simp

private theorem evidence_le_one (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (h : PlayerHistory) : G.evidence P h ≤ 1 :=
  (tsum_le_tsum fun i => mul_le_of_le_one_right' (history_mass_le_one G (P.kernel i) h)).trans
    P.total_le_one

theorem replay_prefix (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (h₀ : PlayerHistory) (he₀ : 0 < G.evidence P h₀)
    (move : PlayerHistory → Bool) (hm : Policy.Computable (fun h => PMF.pure (move h))) :
    ∃ replay : PlayerHistory → Bool,
      Policy.Computable (fun h => PMF.pure (replay h)) ∧
      G.historyMass (OpponentSemimeasure.ofPureOpponent replay) h₀ = 1 ∧
      ∀ tail, replay (h₀ ++ tail) = move (h₀ ++ tail) := by
  classical
  obtain ⟨select, hselect, hagree⟩ := hm.exists_selector_eq
  let select' (u : EncodedHistory Bool Bool) : Bool :=
    (h₀[u.length]?).elim (select u) (fun round => round.2.observation)
  have hcompute : Computable select' := by
    let obs := h₀.map (fun round => round.2.observation)
    have hget : Primrec (fun u : EncodedHistory Bool Bool => obs[u.length]?) :=
      Primrec.list_getElem?.comp (Primrec.const obs) Primrec.list_length
    have hc := (Primrec.option_getD :
      Primrec₂ (fun o : Option Bool => fun b => o.getD b)).to_comp.comp hget.to_comp hselect
    exact hc.of_eq fun u => by cases h : h₀[u.length]? <;> simp [select', obs, List.getElem?_map, h]
  let replay : PlayerHistory → Bool := fun u => select' u.encode
  refine ⟨replay, Policy.computable_pure select' hcompute, ?_, ?_⟩
  · have hmasses (u : PlayerHistory) (hpre : u <+: h₀) (hpos : 0 < G.evidence P u) :
        G.historyMass (OpponentSemimeasure.ofPureOpponent replay) u = 1 := by
      induction u using List.reverseRecOn with
      | nil => simp [Antagonistic2x2Game.historyMass]
      | append_singleton past round ih =>
        have hz : round.2.reward = (G.percept round.1 round.2.observation).reward := by
          by_contra hn
          simp [Antagonistic2x2Game.evidence, Antagonistic2x2Game.historyMass, hn] at hpos
        have hpre' : past <+: h₀ := (List.prefix_append past [round]).trans hpre
        have hle : G.evidence P (past ++ [round]) ≤ G.evidence P past := by
          apply tsum_le_tsum
          intro i
          have hmass : G.historyMass (P.kernel i) (past ++ [round]) =
              G.historyMass (P.kernel i) past * (P.kernel i).moveMass past round.2.observation := by
            simp [Antagonistic2x2Game.historyMass, hz]
          dsimp only
          rw [hmass, ← mul_assoc]
          exact mul_le_of_le_one_right' ((P.kernel i).moveMass_le_one past round.2.observation)
        have hround : h₀[past.length]? = some round := by
          obtain ⟨tail, rfl⟩ := hpre
          rw [List.append_assoc]
          simp
        have hmove : replay past = round.2.observation := by
          simp [replay, select', History.encode, hround]
        rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
        change G.historyMass (OpponentSemimeasure.ofPureOpponent replay) past * _ = 1
        rw [ih hpre' (hpos.trans_le hle)]
        simp [hz, OpponentSemimeasure.ofPureOpponent, hmove]
    exact hmasses h₀ (by exact ⟨[], by simp⟩) he₀
  · intro tail
    have hget : h₀[(h₀ ++ tail).encode.length]? = none := by
      apply List.getElem?_eq_none
      simp [History.encode]
    simpa [replay, select', hget] using hagree (h₀ ++ tail)

theorem consistent_subtree (k : LengthKraft) (G : Antagonistic2x2Game) (π : Policy Bool Bool)
    (h₀ : PlayerHistory) (hp₀ : 0 < π.historyMass h₀)
    (hs : ∀ (tail : PlayerHistory) (a : Bool), 0 < π (h₀ ++ tail) a)
    (move : PlayerHistory → Bool)
    (hm : Policy.Computable (fun h => PMF.pure (move h)))
    (hcons : G.historyMass (OpponentSemimeasure.ofPureOpponent move) h₀ = 1) :
    ∃ S : Set PlayerHistory, ∃ c : ℝ, 0 < c ∧ h₀ ∈ S ∧
      (∀ h ∈ S, h₀ <+: h ∧ 0 < π.historyMass h ∧
        c ≤ evidenceReal G (programLengthPrior k) h) ∧
      (∀ h ∈ S, ∀ a : Bool, h ++ [(a, G.percept a (move h))] ∈ S) ∧
      ∀ r : ℝ, 0 < r → ∃ h ∈ S, 1 - r < c / evidenceReal G (programLengthPrior k) h := by
  let K := OpponentSemimeasure.ofPureOpponent move
  let P := programLengthPrior k
  let S : Set PlayerHistory := {h | h₀ <+: h ∧ G.historyMass K h = 1}
  have hroot : h₀ ∈ S := ⟨(by exact ⟨[], by simp⟩), hcons⟩
  have hstep (h : PlayerHistory) (hh : h ∈ S) (a : Bool) :
      h ++ [(a, G.percept a (move h))] ∈ S := by
    exact ⟨hh.1.trans (List.prefix_append _ _), by
      rw [Antagonistic2x2Game.historyMass, List.reverseRecOn_concat]
      change G.historyMass K h * _ = 1
      rw [hh.2]
      simp [Antagonistic2x2Game.percept, K, OpponentSemimeasure.ofPureOpponent]⟩
  obtain ⟨i, hi, _⟩ := programOpponentPrior_covers move hm
  have hKi : P.kernel i = K := hi
  have hw : 0 < P.weight i := (lengthWeight_computable k).2 i
  have hfloor (u : PlayerHistory) (hu : u ∈ S) :
      (P.weight i).toReal ≤ evidenceReal G P u := by
    have hterm : P.weight i ≤ G.evidence P u := by
      have h := le_tsum (fun j => P.weight j * G.historyMass (P.kernel j) u) i
      simpa only [Antagonistic2x2Game.evidence, hKi, hu.2, mul_one] using h
    exact ENNReal.toReal_mono ((evidence_le_one G P u).trans_lt ENNReal.one_lt_top).ne hterm
  let E := evidenceReal G P '' S
  have hne : E.Nonempty := ⟨_, _, hroot, rfl⟩
  have hbdd : BddBelow E := ⟨(P.weight i).toReal, by
    rintro _ ⟨u, hu, rfl⟩
    exact hfloor u hu⟩
  let c := sInf E
  have hwfin : P.weight i ≠ ⊤ :=
    ((le_tsum P.weight i).trans_lt (P.total_le_one.trans_lt ENNReal.one_lt_top)).ne
  have hc : 0 < c := (ENNReal.toReal_pos hw.ne' hwfin).trans_le
    (le_csInf hne fun _ ⟨u, hu, heq⟩ => heq ▸ hfloor u hu)
  have hlo (u : PlayerHistory) (hu : u ∈ S) : c ≤ evidenceReal G P u :=
    csInf_le hbdd ⟨u, hu, rfl⟩
  have hp (tail : PlayerHistory) : 0 < π.historyMass (h₀ ++ tail) := by
    induction tail using List.reverseRecOn with
    | nil => simpa using hp₀
    | append_singleton past round ih =>
      rw [← List.append_assoc, Policy.historyMass, List.reverseRecOn_concat]
      exact ENNReal.mul_pos ih.ne' (hs past round.1).ne'
  refine ⟨S, c, hc, hroot, ?_, hstep, ?_⟩
  · intro u hu
    refine ⟨hu.1, ?_, hlo u hu⟩
    obtain ⟨tail, rfl⟩ := hu.1
    exact hp tail
  · intro r hr
    obtain ⟨_, ⟨u, hu, rfl⟩, hclose⟩ := Real.lt_sInf_add_pos hne (mul_pos hc hr)
    have he := hc.trans_le (hlo u hu)
    refine ⟨u, hu, (lt_div_iff₀ he).2 ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hlo u hu) hr.le
    linarith

theorem evidence_step (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (h : PlayerHistory) (a : Bool) :
    (∀ b : Bool, evidenceReal G P h * G.predictReal P h b =
      evidenceReal G P (h ++ [(a, G.percept a b)])) ∧
    (∑ b : Bool, evidenceReal G P (h ++ [(a, G.percept a b)])) ≤
      evidenceReal G P h := by
  have happ (b : Bool) : G.evidence P (h ++ [(a, G.percept a b)]) = G.nextMass P h b := by
    simp [Antagonistic2x2Game.evidence, Antagonistic2x2Game.nextMass,
      Antagonistic2x2Game.historyMass, Antagonistic2x2Game.percept, mul_assoc]
  have hsum : G.nextMass P h true + G.nextMass P h false ≤ G.evidence P h := by
    unfold Antagonistic2x2Game.nextMass Antagonistic2x2Game.evidence
    rw [← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_add, add_comm ((P.kernel i).moveMass h true)]
    exact mul_le_of_le_one_right' ((P.kernel i).mass_le_one h)
  have ht (u : PlayerHistory) : G.evidence P u ≠ ⊤ :=
    ((evidence_le_one G P u).trans_lt ENNReal.one_lt_top).ne
  constructor
  · intro b
    rw [evidenceReal, evidenceReal, happ, Antagonistic2x2Game.predictReal,
      ← ENNReal.toReal_mul, mul_comm]
    by_cases hz : G.evidence P h = 0
    · have hle : G.nextMass P h b ≤ G.evidence P h :=
        tsum_le_tsum fun i => mul_le_of_le_one_right' ((P.kernel i).moveMass_le_one h b)
      have hn : G.nextMass P h b = 0 := le_antisymm (hz ▸ hle) bot_le
      simp [hz, hn]
    · rw [ENNReal.div_mul_cancel hz (ht h)]
  · rw [Fintype.sum_bool]
    simp only [evidenceReal, happ]
    rw [← ENNReal.toReal_add (happ true ▸ ht _) (happ false ▸ ht _)]
    exact ENNReal.toReal_mono (ht h) hsum

private noncomputable def weightedNorm (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (δ : ℝ) (N : ℕ) (h : PlayerHistory) : ℝ :=
  evidenceReal G P h * ((1 - δ) * G.finiteValue P π δ N h)

private theorem weightedNorm_succ (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (δ : ℝ) (N : ℕ) (h : PlayerHistory) :
    weightedNorm G P π δ (N + 1) h =
      ∑ a : Bool, (π h a).toReal * ∑ b : Bool,
        let u := h ++ [(a, G.percept a b)]
        evidenceReal G P u * ((1 - δ) * (G.payoff a b : ℝ)) +
          δ * weightedNorm G P π δ N u := by
  simp only [weightedNorm, Antagonistic2x2Game.finiteValue]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hfactor (z : ℝ) :
      (evidenceReal G P h * (1 - δ)) * ((π h a).toReal * z) =
        (π h a).toReal * ((1 - δ) * (evidenceReal G P h * z)) := by ring
  -- Move the common factors inside the sum before using the evidence identity.
  rw [hfactor, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc (evidenceReal G P h), (evidence_step G P h a).1 b]
  ring

private theorem weightedNorm_bounds (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (N : ℕ) (h : PlayerHistory) :
    0 ≤ weightedNorm G P π δ N h ∧
      weightedNorm G P π δ N h ≤ evidenceReal G P h * (1 - δ ^ N) := by
  induction N generalizing h with
  | zero => simp [weightedNorm, Antagonistic2x2Game.finiteValue]
  | succ N ih =>
    rw [weightedNorm_succ]
    have hd := sub_nonneg.mpr hδ1.le
    have hq : 0 ≤ 1 - δ ^ (N + 1) := sub_nonneg.mpr
      (pow_le_one₀ hδ hδ1.le)
    constructor
    · refine Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun b _ => add_nonneg
          (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hd ?_))
          (mul_nonneg hδ (ih _).1))
      exact_mod_cast G.payoff_nonneg a b
    · calc
        _ ≤ ∑ a : Bool, (π h a).toReal * (evidenceReal G P h * (1 - δ ^ (N + 1))) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
            ENNReal.toReal_nonneg
          calc
            _ ≤ ∑ b : Bool, evidenceReal G P (h ++ [(a, G.percept a b)]) *
                (1 - δ ^ (N + 1)) := by
              refine Finset.sum_le_sum fun b _ => ?_
              dsimp only
              let u := h ++ [(a, G.percept a b)]
              have hup : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
              have hreward := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hd)
                (show 0 ≤ evidenceReal G P u from ENNReal.toReal_nonneg)
              have hv := mul_le_mul_of_nonneg_left (ih u).2 hδ
              change evidenceReal G P u * ((1 - δ) * _) +
                δ * weightedNorm G P π δ N u ≤ evidenceReal G P u * (1 - δ ^ (N + 1))
              rw [pow_succ]
              linarith only [hreward, hv]
            _ ≤ _ := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (evidence_step G P h a).2 hq
        _ = _ := by rw [← Finset.sum_mul, real_policy_sum, one_mul]

theorem finite_stage_bounds (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (move : PlayerHistory → Bool) (S : Set PlayerHistory) (c lo hi : ℝ)
    (hc : 0 ≤ c) (hfloor : ∀ h ∈ S, c ≤ evidenceReal G P h)
    (hstep : ∀ h ∈ S, ∀ a : Bool, h ++ [(a, G.percept a (move h))] ∈ S)
    (hstage : ∀ h ∈ S, lo ≤ stageReward G π h (move h) ∧ stageReward G π h (move h) ≤ hi)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (N : ℕ) (h : PlayerHistory) (hh : h ∈ S) :
    let e := evidenceReal G P h
    let V := (1 - δ) * G.finiteValue P π δ N h
    c * lo * (1 - δ ^ N) ≤ e * V ∧
      e * V ≤ (c * hi + (e - c)) * (1 - δ ^ N) := by
  classical
  change c * lo * (1 - δ ^ N) ≤ weightedNorm G P π δ N h ∧
    weightedNorm G P π δ N h ≤ (c * hi + (evidenceReal G P h - c)) * (1 - δ ^ N)
  induction N generalizing h with
  | zero => simp [weightedNorm, Antagonistic2x2Game.finiteValue]
  | succ N ih =>
    let q := 1 - δ ^ (N + 1)
    have hq : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ hδ hδ1.le)
    have hd := sub_nonneg.mpr hδ1.le
    let u (a b : Bool) := h ++ [(a, G.percept a b)]
    let E (a b : Bool) := evidenceReal G P (u a b)
    let w (a b : Bool) := weightedNorm G P π δ N (u a b)
    let r (a b : Bool) : ℝ := G.payoff a b
    let low (a : Bool) := c * ((1 - δ) * r a (move h)) + δ * (c * lo * (1 - δ ^ N))
    let high (a : Bool) := c * ((1 - δ) * r a (move h)) + δ * (c * hi * (1 - δ ^ N))
    have step (a : Bool) :
        low a ≤ ∑ b : Bool, (E a b * ((1 - δ) * r a b) + δ * w a b) ∧
        (∑ b : Bool, (E a b * ((1 - δ) * r a b) + δ * w a b)) ≤
          high a + (evidenceReal G P h - c) * q := by
      let good := move h
      let bad := !good
      have hsum (f : Bool → ℝ) : ∑ b : Bool, f b = f good + f bad := by
        dsimp only [bad]
        cases good <;> simp [add_comm]
      rw [hsum]
      have hE : c ≤ E a good := hfloor _ (hstep h hh a)
      have hr0 (b : Bool) : 0 ≤ r a b := by dsimp [r]; exact_mod_cast G.payoff_nonneg a b
      have hr1 (b : Bool) : r a b ≤ 1 := by dsimp [r]; exact_mod_cast G.payoff_le_one a b
      have hgood := ih _ (hstep h hh a)
      have hbad := weightedNorm_bounds G P π δ hδ hδ1 N (u a bad)
      have hmass := (evidence_step G P h a).2
      change ∑ b : Bool, E a b ≤ _ at hmass
      rw [hsum] at hmass
      have hrewardL := mul_le_mul_of_nonneg_right hE (mul_nonneg hd (hr0 good))
      have hrewardU := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr1 good) hd)
        (sub_nonneg.mpr hE)
      have hbadL := add_nonneg (mul_nonneg (show 0 ≤ E a bad from ENNReal.toReal_nonneg)
        (mul_nonneg hd (hr0 bad))) (mul_nonneg hδ hbad.1)
      have hbadU := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr1 bad) hd)
        (show 0 ≤ E a bad from ENNReal.toReal_nonneg)
      have hfutureL := mul_le_mul_of_nonneg_left hgood.1 hδ
      have hfutureU := mul_le_mul_of_nonneg_left hgood.2 hδ
      have hfutureBad := mul_le_mul_of_nonneg_left hbad.2 hδ
      have hres := mul_le_mul_of_nonneg_right hmass hq
      change δ * (c * lo * (1 - δ ^ N)) ≤ δ * w a good at hfutureL
      change δ * w a good ≤ δ * ((c * hi + (E a good - c)) * (1 - δ ^ N)) at hfutureU
      change δ * w a bad ≤ δ * (E a bad * (1 - δ ^ N)) at hfutureBad
      change 0 ≤ E a bad * _ + δ * w a bad at hbadL
      rw [add_mul] at hres
      dsimp only [low, high]
      change c * ((1 - δ) * r a good) + _ ≤ _ ∧
        _ ≤ c * ((1 - δ) * r a good) + _ + (evidenceReal G P h - c) * q
      constructor
      · linarith only [hrewardL, hfutureL, hbadL]
      · dsimp [q] at hres ⊢
        rw [pow_succ] at hres ⊢
        linarith only [hrewardU, hbadU, hfutureU, hfutureBad, hres]
    rw [weightedNorm_succ]
    have hlow := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset Bool)) =>
      mul_le_mul_of_nonneg_left (step a).1 (show 0 ≤ (π h a).toReal from ENNReal.toReal_nonneg))
    have hhigh := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset Bool)) =>
      mul_le_mul_of_nonneg_left (step a).2 (show 0 ≤ (π h a).toReal from ENNReal.toReal_nonneg))
    have htotal (x y : ℝ) :
        (∑ a : Bool, (π h a).toReal * (x * r a (move h) + y)) =
          x * stageReward G π h (move h) + y := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, real_policy_sum, one_mul,
        mul_left_comm ((π h _).toReal) x, ← Finset.mul_sum, stageReward, r]
    have hlow' : (∑ a : Bool, (π h a).toReal * low a) =
        (c * (1 - δ)) * stageReward G π h (move h) + δ * (c * lo * (1 - δ ^ N)) := by
      simpa only [low, mul_assoc] using htotal (c * (1 - δ)) (δ * (c * lo * (1 - δ ^ N)))
    have hhigh' :
        (∑ a : Bool, (π h a).toReal * (high a + (evidenceReal G P h - c) * q)) =
          (c * (1 - δ)) * stageReward G π h (move h) +
            (δ * (c * hi * (1 - δ ^ N)) + (evidenceReal G P h - c) * q) := by
      simpa only [high, mul_assoc, add_assoc] using
        htotal (c * (1 - δ)) (δ * (c * hi * (1 - δ ^ N)) + (evidenceReal G P h - c) * q)
    rw [hlow'] at hlow
    rw [hhigh'] at hhigh
    have hl := mul_le_mul_of_nonneg_left (hstage h hh).1 (mul_nonneg hc hd)
    have hu := mul_le_mul_of_nonneg_left (hstage h hh).2 (mul_nonneg hc hd)
    dsimp only [u, E, w, r, q] at hlow hhigh
    rw [pow_succ] at hhigh ⊢
    exact ⟨by linarith only [hlow, hl], by linarith only [hhigh, hu]⟩

theorem subtree_stage_bounds (G : Antagonistic2x2Game) (P : SemimeasurePrior ℕ)
    (π : Policy Bool Bool) (move : PlayerHistory → Bool) (S : Set PlayerHistory) (c lo hi : ℝ)
    (hc : 0 < c) (hfloor : ∀ h ∈ S, c ≤ evidenceReal G P h)
    (hstep : ∀ h ∈ S, ∀ a : Bool, h ++ [(a, G.percept a (move h))] ∈ S)
    (hstage : ∀ h ∈ S, lo ≤ stageReward G π h (move h) ∧ stageReward G π h (move h) ≤ hi)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (h : PlayerHistory) (hh : h ∈ S) :
    let e := evidenceReal G P h
    c * lo / e ≤ normalizedValue G P π δ h ∧
      normalizedValue G P π δ h ≤ (c * hi + (e - c)) / e := by
  let e := evidenceReal G P h
  have he : 0 < e := hc.trans_le (hfloor h hh)
  have hd : 0 < 1 - δ := sub_pos.mpr hδ1
  have hp (N : ℕ) := finite_stage_bounds G P π move S c lo hi hc.le hfloor hstep
    hstage δ hδ hδ1 N h hh
  have hpow : Tendsto (fun n : ℕ => δ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ1
  have hweight : Tendsto (fun n : ℕ => 1 - δ ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow (a := (1 : ℝ))
  have hbdd : BddAbove (Set.range (fun N => G.finiteValue P π δ N h)) := by
    refine ⟨(1 - δ)⁻¹, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact finiteValue_le_inv G P π δ hδ hδ1 N h
  have hhi : 0 ≤ c * hi + (e - c) := by
    have hnonneg : 0 ≤ stageReward G π h (move h) :=
      Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (by exact_mod_cast G.payoff_nonneg a (move h))
    exact add_nonneg (mul_nonneg hc.le (hnonneg.trans (hstage h hh).2))
      (sub_nonneg.mpr (hfloor h hh))
  change c * lo / e ≤ _ ∧ _ ≤ (c * hi + (e - c)) / e
  constructor
  · apply (div_le_iff₀ he).2
    have hlim : Tendsto (fun n : ℕ => c * lo * (1 - δ ^ n)) atTop (𝓝 (c * lo)) := by
      simpa using hweight.const_mul (c * lo)
    have hbound : c * lo ≤ e * normalizedValue G P π δ h := by
      apply le_of_tendsto hlim
      filter_upwards with n
      exact (hp n).1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_ciSup hbdd n) hd.le) he.le)
    simpa only [mul_comm] using hbound
  · apply (le_div_iff₀ he).2
    rw [mul_comm _ e]
    change e * ((1 - δ) * (⨆ n, G.finiteValue P π δ n h)) ≤ _
    rw [Real.mul_iSup_of_nonneg hd.le, Real.mul_iSup_of_nonneg he.le]
    apply ciSup_le
    intro n
    exact (hp n).2.trans (mul_le_of_le_one_right hhi (sub_le_self _ (pow_nonneg hδ _)))

theorem full_support_loss (k : LengthKraft) (G : Antagonistic2x2Game)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (π : Policy Bool Bool)
    (hπ : π.Computable) (hs : SubtreeFullSupport G (programLengthPrior k) π) :
    ∃ (h : PlayerHistory) (ρ : Policy Bool Bool),
      0 < π.historyMass h ∧ 0 < G.evidence (programLengthPrior k) h ∧
      normalizedValue G (programLengthPrior k) π δ h + G.gap ^ 2 / 8 <
        normalizedValue G (programLengthPrior k) ρ δ h := by
  classical
  obtain ⟨m, v, hgap, hbest, hmin⟩ := antagonistic_stage_gap G
  let r : ℝ := (m - v) / 8
  have hr : 0 < r := by
    have := pow_pos G.gap_pos 2
    dsimp [r]
    linarith
  obtain ⟨h₀, hp₀, he₀, hs₀⟩ := hs
  obtain ⟨move, hm, hmove⟩ := computable_stage_minimizer G π hπ r hr
  obtain ⟨replay, hreplay, hcons, hagree⟩ :=
    replay_prefix G (programLengthPrior k) h₀ he₀ move hm
  obtain ⟨S, c, hc, _, hS, hstep, hnear⟩ :=
    consistent_subtree k G π h₀ hp₀ hs₀ replay hreplay hcons
  obtain ⟨h, hh, hratio⟩ := hnear r hr
  let P := programLengthPrior k
  let e := evidenceReal G P h
  have hf : ∀ u ∈ S, c ≤ evidenceReal G P u := fun u hu => (hS u hu).2.2
  have he : 0 < e := hc.trans_le (hf h hh)
  have he' : 0 < G.evidence P h := by
    have hne : G.evidence P h ≠ 0 := fun hzero =>
      he.ne' (by simp [e, evidenceReal, hzero])
    exact pos_iff_ne_zero.mpr hne
  let ρ : Policy Bool Bool := fun u => PMF.pure ((hbest (replay u)).choose)
  have hp0 (u : PlayerHistory) (b : Bool) : 0 ≤ stageReward G π u b :=
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
      (by exact_mod_cast G.payoff_nonneg a b)
  have hv : 0 ≤ v := (le_min (hp0 h false) (hp0 h true)).trans (hmin π h)
  have hm1 : m ≤ 1 := (hbest false).choose_spec.trans
    (by exact_mod_cast G.payoff_le_one (hbest false).choose false)
  have hπbounds := subtree_stage_bounds G P π replay S c 0 (v + 2 * r) hc hf hstep
    (fun u hu => by
      obtain ⟨tail, rfl⟩ := (hS u hu).1
      rw [hagree]
      exact ⟨hp0 _ _, (hmove _).trans (add_le_add_left (hmin π _) _)⟩)
    δ hδ hδ1 h hh
  have hρbounds := subtree_stage_bounds G P ρ replay S c m 1 hc hf hstep
    (fun u _ => by
      let a := (hbest (replay u)).choose
      have hreward : stageReward G ρ u (replay u) = (G.payoff a (replay u) : ℝ) := by
        change (∑ b : Bool, (PMF.pure a b).toReal * _) = _
        rw [Finset.sum_eq_single a]
        · simp [PMF.pure_apply]
        · intro b _ hb
          simp [PMF.pure_apply, hb]
        · simp
      rw [hreward]
      exact ⟨(hbest (replay u)).choose_spec, by exact_mod_cast G.payoff_le_one a (replay u)⟩)
    δ hδ hδ1 h hh
  change 1 - r < c / e at hratio
  have hce : c / e ≤ 1 := (div_le_one he).2 (hf h hh)
  have hupper : normalizedValue G P π δ h ≤ v + 3 * r := by
    have hweighted := hπbounds.2
    change normalizedValue G P π δ h ≤ (c * (v + 2 * r) + (e - c)) / e at hweighted
    rw [add_div, sub_div, div_self he.ne', mul_comm c (v + 2 * r), mul_div_assoc] at hweighted
    have := mul_le_of_le_one_left (show 0 ≤ v + 2 * r by linarith) hce
    linarith
  have hlower : m - r ≤ normalizedValue G P ρ δ h := by
    have hweighted := hρbounds.1
    change c * m / e ≤ normalizedValue G P ρ δ h at hweighted
    rw [mul_comm c m, mul_div_assoc] at hweighted
    have hm0 : 0 ≤ m := by dsimp [r] at hr; linarith
    have herror := mul_le_of_le_one_left hm0 hce
    have hprod := mul_le_mul_of_nonneg_right hm1 (show 0 ≤ 1 - c / e by linarith)
    nlinarith only [hweighted, hprod, hratio]
  refine ⟨h, ρ, (hS h hh).2.1, he', ?_⟩
  have hsq := pow_pos G.gap_pos 2
  dsimp [r] at hupper hlower
  linarith

theorem t3_two_class_proof : T3TwoClassStatement := by
  refine ⟨lengthWeight_total, ?_⟩
  dsimp only
  obtain ⟨Q, hQ⟩ := exists_truncation_code
  intro G
  let ε₁ : ℝ := G.gap ^ 2 / 8
  let ε₂ : ℝ := wrapperFactor Q * G.gap / 4
  have hε₁ : 0 < ε₁ := div_pos (pow_pos G.gap_pos _) (by norm_num)
  have hε₂ : 0 < ε₂ := by
    have hQpos : 0 < wrapperFactor Q := inv_pos.mpr (pow_pos (by norm_num) _)
    exact div_pos (mul_pos hQpos G.gap_pos) (by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro δ hδ hδ1 π hπ hc
  rcases hc with hs | hv
  · obtain ⟨h, ρ, hp, he, hl⟩ := full_support_loss lengthWeight_total G δ hδ hδ1 π hπ hs
    exact ⟨h, ρ, hp, he, (add_le_add_right (min_le_left ε₁ ε₂) _).trans_lt hl⟩
  · obtain ⟨h, ρ, hp, he, hl⟩ := vanishing_loss lengthWeight_total G Q hQ δ hδ hδ1 π hπ hv
    exact ⟨h, ρ, hp, he, (add_le_add_right (min_le_right ε₁ ε₂) _).trans_lt hl⟩

noncomputable def witnessCoin : PMF Bool :=
  PMF.ofFintype (fun a : Bool => if a then 63 / 64 else 1 / 64) (by
    rw [Fintype.sum_bool]
    change (63 : ℝ≥0∞) / 64 + 1 / 64 = 1
    simp only [div_eq_mul_inv, ← add_mul]
    rw [show (63 : ℝ≥0∞) + 1 = 64 by norm_num, ENNReal.mul_inv_cancel] <;> norm_num)

noncomputable def sigma : Policy Bool Bool :=
  fun h => if h = [] then PMF.pure true else witnessCoin

noncomputable def tau : Policy Bool Bool :=
  fun h => if h = [] then witnessCoin else PMF.pure true

noncomputable def witnessHistory : PlayerHistory := [(true, nonVacuityGame.percept true false)]

theorem witness_coins_computable : sigma.Computable ∧ tau.Computable := by
  let Input := EncodedHistory Bool Bool × Bool × ℕ
  let atRoot : Input → Bool := fun input => decide (input.1.length = 0)
  let pureCode : Input → RationalCode := fun input =>
    bif input.2.1 then (1, 0) else (0, 0)
  let coinCode : Input → RationalCode := fun input =>
    bif input.2.1 then (63, 63) else (1, 63)
  have hRoot : Computable atRoot :=
    (Primrec₂.to_comp Primrec.eq.decide).comp
      (Primrec.list_length.to_comp.comp Computable.fst) (Computable.const 0)
  have hAction : Computable (fun input : Input => input.2.1) :=
    Computable.fst.comp Computable.snd
  have hPure : Computable pureCode :=
    Computable.cond hAction (Computable.const (1, 0)) (Computable.const (0, 0))
  have hCoin : Computable coinCode :=
    Computable.cond hAction (Computable.const (63, 63)) (Computable.const (1, 63))
  constructor
  · refine ⟨fun input => bif atRoot input then pureCode input else coinCode input,
      Computable.cond hRoot hPure hCoin, ?_⟩
    intro history action n
    cases history <;> cases action <;>
      norm_num [atRoot, pureCode, coinCode, History.encode, RationalCode.value,
        sigma, witnessCoin, PMF.pure_apply, PMF.ofFintype_apply, ENNReal.toReal_div]
  · refine ⟨fun input => bif atRoot input then coinCode input else pureCode input,
      Computable.cond hRoot hCoin hPure, ?_⟩
    intro history action n
    cases history <;> cases action <;>
      norm_num [atRoot, pureCode, coinCode, History.encode, RationalCode.value,
        tau, witnessCoin, PMF.pure_apply, PMF.ofFintype_apply, ENNReal.toReal_div]

theorem sigma_support (k : LengthKraft) :
    SubtreeFullSupport nonVacuityGame (programLengthPrior k) sigma ∧
      ¬ VanishingOnCounterPaths nonVacuityGame sigma := by
  have hcoin (h : PlayerHistory) (hne : h ≠ []) (a : Bool) : 0 < sigma h a := by
    cases a <;> norm_num [sigma, hne, witnessCoin, PMF.ofFintype_apply]
  constructor
  · refine ⟨witnessHistory, ?_, ?_, ?_⟩
    · change 0 < sigma.historyMass ([] ++ [(true, nonVacuityGame.percept true false)])
      rw [Policy.historyMass, List.reverseRecOn_concat]
      simp [sigma]
    · exact lt_of_lt_of_le (by norm_num) (nonVacuity_zero_history_evidence k).1
    · intro tail a
      exact hcoin _ (by simp [witnessHistory]) a
  · intro hvanishing
    let H := counterPath nonVacuityGame (fun _ => true)
    have hne (t : ℕ) : H (t + 1) ≠ [] := by
      simp [H, counterPath]
    have hstep (t : ℕ) : ∃ a : Bool, 0 < sigma (H t) a ∧
        H (t + 1) = H t ++ [(a, nonVacuityGame.percept a (nonVacuityGame.counterMove a))] := by
      refine ⟨true, ?_, rfl⟩
      cases t with
      | zero => simp [H, counterPath, sigma]
      | succ t => exact hcoin _ (hne t) true
    have hzero := hvanishing H rfl hstep
    have hconst : (fun t => min ((sigma (H t) false).toReal) ((sigma (H t) true).toReal))
        =ᶠ[atTop] (fun _ => (1 / 64 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      cases t with
      | zero => omega
      | succ t =>
        norm_num [sigma, hne t, witnessCoin, PMF.ofFintype_apply, ENNReal.toReal_div, min_def]
    have heq : (0 : ℝ) = 1 / 64 :=
      tendsto_nhds_unique_of_eventuallyEq hzero tendsto_const_nhds hconst
    norm_num at heq

theorem tau_support (k : LengthKraft) :
    VanishingOnCounterPaths nonVacuityGame tau ∧
      ¬ SubtreeFullSupport nonVacuityGame (programLengthPrior k) tau := by
  have tau_false (h : PlayerHistory) (hne : h ≠ []) : tau h false = 0 := by
    simp [tau, hne, PMF.pure_apply]
  constructor
  · intro H _ hstep
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨a, _, hnext⟩ := hstep t
      have hne : H (t + 1) ≠ [] := by simp [hnext]
      rw [tau_false _ hne, ENNReal.toReal_zero]
      exact (min_eq_left ENNReal.toReal_nonneg).symm
  · rintro ⟨h, _, _, hfull⟩
    let tail : PlayerHistory := [(true, nonVacuityGame.percept true false)]
    have hne : h ++ tail ≠ [] := by simp [tail]
    exact (ne_of_gt (hfull tail false)) (tau_false _ hne)

theorem witness_history_masses :
    0 < tau [] false ∧ sigma.historyMass witnessHistory = 1 ∧
      tau.historyMass witnessHistory = 63 / 64 := by
  have historyMass_eq (π : Policy Bool Bool) : π.historyMass witnessHistory = π [] true := by
    change π.historyMass ([] ++ [(true, nonVacuityGame.percept true false)]) = π [] true
    rw [Policy.historyMass, List.reverseRecOn_concat]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp [tau, witnessCoin, PMF.ofFintype_apply]
  · rw [historyMass_eq]
    simp [sigma]
  · rw [historyMass_eq]
    simp [tau, witnessCoin, PMF.ofFintype_apply]

theorem witness_value_upper (k : LengthKraft) (π : Policy Bool Bool)
    (hπ : ∀ h : PlayerHistory, h ≠ [] → (π h false).toReal ≤ 1 / 64)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    normalizedValue nonVacuityGame (programLengthPrior k) π δ witnessHistory ≤ 3 / 64 := by
  let B : ℝ := (3 / 64) / (1 - δ)
  let R : Bool → ℝ := fun a => if a then 1 / 32 else 1
  have hd : 0 < 1 - δ := sub_pos.mpr hδ1
  have hB : B * (1 - δ) = 3 / 64 := (div_mul_cancel₀ _ hd.ne')
  have hB0 : 0 ≤ B := div_nonneg (by norm_num) hd.le
  have hR (a : Bool) : 0 ≤ R a := by cases a <;> norm_num [R]
  have hpayoff (a b : Bool) : (nonVacuityGame.payoff a b : ℝ) ≤ R a := by
    cases a <;> cases b <;> norm_num [nonVacuityGame, R]
  have hcomponent (K : OpponentSemimeasure) (N : ℕ) (h : PlayerHistory) (hh : h ≠ []) :
      componentFinite nonVacuityGame K π δ N h ≤ B := by
    induction N generalizing h with
    | zero => simpa [componentFinite] using hB0
    | succ N ih =>
      have hmass : (∑ b : Bool, (K.moveMass h b).toReal) ≤ 1 := by
        simpa only [Fintype.sum_bool] using kernel_bool_sum_le K h
      have hpolicy : (∑ a : Bool, (π h a).toReal) = 1 := by
        have hsum : π h true + π h false = 1 := by
          simpa [tsum_fintype] using (π h).tsum_coe
        rw [Fintype.sum_bool, ← ENNReal.toReal_add ((π h).apply_ne_top true)
          ((π h).apply_ne_top false), hsum, ENNReal.toReal_one]
      have htrue : (π h true).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((π h).coe_le_one true)
      have hstage : (∑ a : Bool, (π h a).toReal * R a) ≤ 3 / 64 := by
        have hfalse := hπ h hh
        simp only [Fintype.sum_bool, R, ite_true, Bool.false_eq_true, ite_false, mul_one]
        linarith
      rw [componentFinite]
      calc
        _ ≤ ∑ a : Bool, (π h a).toReal * (R a + δ * B) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
            ENNReal.toReal_nonneg
          calc
            _ ≤ ∑ b : Bool, (K.moveMass h b).toReal * (R a + δ * B) := by
              refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
                ENNReal.toReal_nonneg
              exact add_le_add (hpayoff a b)
                (mul_le_mul_of_nonneg_left (ih _ (by simp)) hδ)
            _ ≤ R a + δ * B := by
              rw [← Finset.sum_mul]
              exact mul_le_of_le_one_left (add_nonneg (hR a) (mul_nonneg hδ hB0)) hmass
        _ = (∑ a : Bool, (π h a).toReal * R a) + δ * B := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpolicy, one_mul]
        _ ≤ B := by linarith
  let P := programLengthPrior k
  let e := (nonVacuityGame.evidence P witnessHistory).toReal
  let w : ℕ → ℝ := fun i =>
    (P.weight i * nonVacuityGame.historyMass (P.kernel i) witnessHistory).toReal
  have he : 0 < e := lt_of_lt_of_le (by norm_num) (nonVacuity_evidence_real k).1
  have hsum : HasSum w e := by
    have hfin : nonVacuityGame.evidence P witnessHistory ≠ ⊤ :=
      ((nonVacuity_zero_history_evidence k).2.trans_lt ENNReal.one_lt_top).ne
    unfold e Antagonistic2x2Game.evidence
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.hasSum_toReal hfin
  change (1 - δ) * nonVacuityGame.discountedValue P π δ witnessHistory ≤ 3 / 64
  rw [Antagonistic2x2Game.discountedValue, Real.mul_iSup_of_nonneg hd.le]
  apply ciSup_le
  intro N
  have hle : e * nonVacuityGame.finiteValue P π δ N witnessHistory ≤ e * B := by
    refine hasSum_le (fun i => ?_)
      (weighted_finiteValue_eq nonVacuityGame P π δ N witnessHistory) (hsum.mul_right B)
    exact mul_le_mul_of_nonneg_left
      (hcomponent (P.kernel i) N witnessHistory (by simp [witnessHistory])) ENNReal.toReal_nonneg
  calc
    _ ≤ (1 - δ) * B := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hle he) hd.le
    _ = 3 / 64 := by simpa only [mul_comm] using hB

theorem witness_coins_probability :
    ∀ h : PlayerHistory, h ≠ [] →
      (sigma h false).toReal ≤ 1 / 64 ∧ (tau h false).toReal ≤ 1 / 64 := by
  intro h hh
  constructor
  · norm_num [sigma, hh, witnessCoin, PMF.ofFintype_apply, ENNReal.toReal_div]
  · norm_num [tau, hh, PMF.pure_apply]

theorem t3_two_class_non_vacuity : T3TwoClassNonVacuityStatement := by
  refine ⟨lengthWeight_total, nonVacuityGame, sigma, tau, nonVacuityGame.gap_pos,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  obtain ⟨hsComp, htComp⟩ := witness_coins_computable
  obtain ⟨hsSupport, hsNotVanishing⟩ := sigma_support lengthWeight_total
  obtain ⟨htVanishing, htNotSupport⟩ := tau_support lengthWeight_total
  obtain ⟨htRoot, hsMass, htMass⟩ := witness_history_masses
  have he : 0 < nonVacuityGame.evidence (programLengthPrior lengthWeight_total) witnessHistory :=
    lt_of_lt_of_le (by norm_num) (nonVacuity_zero_history_evidence lengthWeight_total).1
  refine ⟨lengthWeight_computable lengthWeight_total, hsComp, hsSupport, hsNotVanishing,
    htComp, htVanishing, htNotSupport, htRoot, hsMass, htMass, he, ?_⟩
  intro δ hδ hδ1
  have hs := witness_value_upper lengthWeight_total sigma
    (fun h hn => (witness_coins_probability h hn).1) δ hδ hδ1
  have ht := witness_value_upper lengthWeight_total tau
    (fun h hn => (witness_coins_probability h hn).2) δ hδ hδ1
  have hr := nonVacuity_rho_value_ge lengthWeight_total δ hδ hδ1
  change 1 / 8 ≤ normalizedValue nonVacuityGame (programLengthPrior lengthWeight_total)
    (fun _ => PMF.pure false) δ witnessHistory at hr
  change normalizedValue nonVacuityGame (programLengthPrior lengthWeight_total) sigma δ
      witnessHistory + 1 / 16 < normalizedValue nonVacuityGame
        (programLengthPrior lengthWeight_total) (fun _ => PMF.pure false) δ witnessHistory ∧
    normalizedValue nonVacuityGame (programLengthPrior lengthWeight_total) tau δ witnessHistory +
      1 / 16 < normalizedValue nonVacuityGame (programLengthPrior lengthWeight_total)
        (fun _ => PMF.pure false) δ witnessHistory
  constructor <;> linarith

end GrainOfTruth.Games.RandomizedLengthPrior
