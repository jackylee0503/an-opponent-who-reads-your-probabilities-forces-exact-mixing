import Library.GrainOfTruth.Paper1.Games.FiniteGames
import Library.GrainOfTruth.Paper2.H4MeasurePrior
import Library.GrainOfTruth.Paper3.MatchingPenniesDiscountCountability
import Library.GrainOfTruth.Paper3.OracleMismatchImpossibility

namespace GrainOfTruth.Games.RationalMetaGoT

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.MatchingPenniesDiscountCountability
open GrainOfTruth.Games.OracleMismatchImpossibility

/-- Action-bit flip on `Fin 2` (`0 ↦ 1`, `1 ↦ 0`), modeling Player 2 in `matchingPenniesGame`. -/
def flipBit (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

/-- Map a joint history in Player 1's coordinates `(a, (b, r))` to Player 2's flipped-action
coordinates `(flipBit b, (a, 1 - r))`. -/
def toP2 (h : History (Fin 2) (Fin 2)) : History (Fin 2) (Fin 2) :=
  h.map fun x => (flipBit x.2.observation, ⟨x.1, 1 - x.2.reward⟩)

/-- Inverse coordinate map `(b', (a, r')) ↦ (a, (flipBit b', 1 - r'))`. -/
def fromP2 (g : History (Fin 2) (Fin 2)) : History (Fin 2) (Fin 2) :=
  g.map fun x => (x.2.observation, ⟨flipBit x.1, 1 - x.2.reward⟩)

/-- View Player 1's policy `π₁` as a `FiniteOpponentSemimeasure 2 2` in Player 2's coordinates. -/
noncomputable def p1AsOpponent (π₁ : Policy (Fin 2) (Fin 2)) : FiniteOpponentSemimeasure 2 2 where
  moveMass g a := π₁ (fromP2 g) a
  mass_le_one g := by
    have h1 : (∑ a : Fin 2, π₁ (fromP2 g) a) = 1 := by
      simpa [tsum_fintype] using (π₁ (fromP2 g)).tsum_coe
    exact h1.le

/-- View Player 2's policy `π₂` (in Player 2's flipped coordinates) as a
`FiniteOpponentSemimeasure 2 2` in Player 1's coordinates. -/
noncomputable def p2AsOpponent (π₂ : Policy (Fin 2) (Fin 2)) : FiniteOpponentSemimeasure 2 2 where
  moveMass h b := π₂ (toP2 h) (flipBit b)
  mass_le_one h := by
    rw [Fin.sum_univ_two]
    have h1 : (∑ x : Fin 2, π₂ (toP2 h) x) = 1 := by
      simpa [tsum_fintype] using (π₂ (toP2 h)).tsum_coe
    rw [Fin.sum_univ_two] at h1
    have h0 : flipBit 0 = 1 := by decide
    have h1' : flipBit 1 = 0 := by decide
    rw [h0, h1', add_comm, h1]

/-- Multiplicative dominance of an arbitrary opponent kernel `ν` by prior `P` with constant `w > 0`. -/
def DominatesKernel {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (ν : FiniteOpponentSemimeasure 2 2) (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin 2) (Fin 2),
    w * matchingPenniesGame.historyMass ν h ≤ matchingPenniesGame.evidence P h

/-- On-path `ε`-Bayes-optimality: `π` is `ε`-optimal at every `π`-reachable positive-evidence history. -/
def EpsOptimalOnPath {Index : Type} (P : FiniteSemimeasurePrior 2 2 Index)
    (δ ε : ℝ) (π : Policy (Fin 2) (Fin 2)) : Prop :=
  ∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
    0 < π.historyMass h → 0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + ε

/-- Paper 3 Pillar 1-Plus (`RATIONALMETAGOT`): On-path mutual-GoT impossibility for pure
Bayes-optimal opponents in repeated 2×2 Matching Pennies (necessity of randomized tie-breaking).
1. (Core Two-Prior Impossibility, zero oracle axioms) For any two measure priors `P₁, P₂`,
   common discount `δ ∈ [0, 1)`, tolerances `ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ < (1 - δ) / 2`,
   on-path `ε₁`-optimal `π₁` under `(P₁, δ)`, and pure on-path `ε₂`-optimal `π₂` under `(P₂, δ)`,
   it is impossible for `P₁` to dominate `ofPureOpponent (fun h => flipBit (π₂ (toP2 h)))`
   and `P₂` to dominate `p1AsOpponent π₁` simultaneously.
2. (Universal Exclusion in `ReflectiveOracleSystem`, including shared `O₁ = O₂`) For any
   reflective `O₁, O₂`, if `S.completion O₂ T₁ = p1AsOpponent π₁`, then NO pure on-path
   `ε₂`-optimal `π₂` under `(S.universalPrior O₂ hO₂, δ)` can appear in `range (S.completion O₁)`. -/
def RationalMetaGoTStatement : Prop :=
  (∀ (Index₁ Index₂ : Type)
    (P₁ : FiniteSemimeasurePrior 2 2 Index₁) (P₂ : FiniteSemimeasurePrior 2 2 Index₂)
    (δ ε₁ ε₂ : ℝ) (π₁ : Policy (Fin 2) (Fin 2))
    (π₂ : History (Fin 2) (Fin 2) → Fin 2) (w₁ w₂ : ℝ≥0∞),
    (∀ i, IsMeasureKernel (P₁.kernel i)) →
    (∀ j, IsMeasureKernel (P₂.kernel j)) →
    0 ≤ δ → δ < 1 → 0 ≤ ε₁ → 0 ≤ ε₂ → ε₁ + ε₂ < (1 - δ) / 2 →
    EpsOptimalOnPath P₁ δ ε₁ π₁ →
    EpsOptimalOnPath P₂ δ ε₂ (fun g => PMF.pure (π₂ g)) →
    ¬ (DominatesKernel P₁ (ofPureOpponent (fun h => flipBit (π₂ (toP2 h)))) w₁ ∧
       DominatesKernel P₂ (p1AsOpponent π₁) w₂)) ∧
  (∀ (S : ReflectiveOracleSystem)
    (O₁ O₂ : S.Oracle) (hO₁ : S.IsReflective O₁) (hO₂ : S.IsReflective O₂)
    (δ ε₁ ε₂ : ℝ) (π₁ : Policy (Fin 2) (Fin 2))
    (π₂ : History (Fin 2) (Fin 2) → Fin 2),
    0 ≤ δ → δ < 1 → 0 ≤ ε₁ → 0 ≤ ε₂ → ε₁ + ε₂ < (1 - δ) / 2 →
    EpsOptimalOnPath (S.universalPrior O₁ hO₁) δ ε₁ π₁ →
    EpsOptimalOnPath (S.universalPrior O₂ hO₂) δ ε₂ (fun g => PMF.pure (π₂ g)) →
    (∃ T₁ : S.Prog, S.completion O₂ T₁ = p1AsOpponent π₁) →
    ∀ T : S.Prog, S.completion O₁ T ≠ ofPureOpponent (fun h => flipBit (π₂ (toP2 h))))

namespace Proof

open GrainOfTruth.Games.MatchingPenniesDiscountCountability.Proof
open RewardableZeroCounterGame

local notation "G" => matchingPenniesGame
local notation "child" => finiteChild G
local notation "V" => matchingPenniesGame.normalizedValue
local notation "q" => matchingPenniesGame.predictReal
local notation "E" => matchingPenniesGame.evidence
local notation "e" => evidenceReal G
local notation "pay" => matchingPenniesGame.payoff

private theorem flip_twice (a : Fin 2) : flipBit (flipBit a) = a := by
  fin_cases a <;> decide

private theorem from_to (h : Hist) : fromP2 (toP2 h) = h := by
  induction h with
  | nil => rfl
  | cons x h ih =>
      rcases x with ⟨a, b, r⟩
      change (a, (⟨flipBit (flipBit b), 1 - (1 - r)⟩ : Percept (Fin 2))) ::
        fromP2 (toP2 h) = (a, (⟨b, r⟩ : Percept (Fin 2))) :: h
      rw [ih, flip_twice]
      congr 3
      ring

private theorem payoff_flip (a b : Fin 2) : pay (flipBit b) a = 1 - pay a b := by
  fin_cases a <;> fin_cases b <;> norm_num [flipBit, matchingPenniesGame]

private theorem payoff_flip_real (a b : Fin 2) :
    (pay (flipBit b) a : ℝ) = 1 - (pay a b : ℝ) := by
  exact_mod_cast payoff_flip a b

private theorem child_to (h : Hist) (a b : Fin 2) :
    toP2 (child h a b) = child (toP2 h) (flipBit b) a := by
  simp [toP2, finiteChild, percept, payoff_flip]

private theorem policy_step (ρ : Pol) (h : Hist) (a b : Fin 2) :
    ρ.historyMass (child h a b) = ρ.historyMass h * ρ h a := by
  simp [finiteChild, Policy.historyMass]

variable {I : Type} (P : FiniteSemimeasurePrior 2 2 I)

private theorem force_value {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist)
    (he : 0 < E P h) (a : Fin 2) :
    V P (ChronologicalPrior.forceAction uniform h a) δ h = (1 - δ) * q P h a + δ / 2 := by
  classical
  let ρ := ChronologicalPrior.forceAction uniform h a
  have hcont (n : ℕ) (u : Hist) (hu : h.length < u.length) :
      matchingPenniesGame.finiteValue P ρ δ n u = matchingPenniesGame.finiteValue P uniform δ n u := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      have hne : u ≠ h := fun H => (ne_of_gt hu) (congrArg List.length H)
      simp only [finiteValue, ρ, ChronologicalPrior.forceAction, ite_eq_right hne]
      refine Finset.sum_congr rfl fun r _ => congrArg ((uniform u r).toReal * ·) ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ih _ (by simpa using Nat.lt_succ_of_lt hu)]
  have hc (b : Fin 2) : V P ρ δ (child h a b) = V P uniform δ (child h a b) := by
    unfold normalizedValue discountedValue
    have H (n : ℕ) := hcont n (child h a b) (by simp [finiteChild])
    simp_rw [H]
  have hhere : ρ h = PMF.pure a := by simp [ρ, ChronologicalPrior.forceAction]
  change V P ρ δ h = _
  rw [bellman P ρ hd hd' h]
  unfold average
  rw [hhere, Finset.sum_eq_single a]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hb (b : Fin 2) :
        q P h b * ((1 - δ) * (pay a b : ℝ) + δ * V P ρ δ (child h a b)) =
          q P h b * ((1 - δ) * (pay a b : ℝ) + δ * (1 / 2)) := by
      by_cases hp : 0 < q P h b
      · rw [hc b, uniform_value P hm hd hd' _ (child_pos P a he hp)]
      · rw [show q P h b = 0 from le_antisymm (le_of_not_gt hp) ENNReal.toReal_nonneg, zero_mul,
          zero_mul]
    simp_rw [hb, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, predict_sum P hm h he, one_mul]
    fin_cases a <;> simp [Fin.sum_univ_two, matchingPenniesGame] <;> ring
  · intro r _ hne
    rw [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
  · simp

private noncomputable def avg (p f : Fin 2 → ℝ) : ℝ := ∑ a, p a * f a

private theorem avg_const {p : Fin 2 → ℝ} (hp : ∑ a, p a = 1) (c : ℝ) :
    avg p (fun _ => c) = c := by rw [avg, ← Finset.sum_mul, hp, one_mul]

private theorem avg_mono {p f g : Fin 2 → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : ∀ a, 0 < p a → f a ≤ g a) : avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro a _
  rcases (hp a).eq_or_lt with hz | ha
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h a ha) (hp a)

private theorem avg_congr {p f g : Fin 2 → ℝ} (hp : ∀ a, 0 ≤ p a)
    (h : ∀ a, 0 < p a → f a = g a) : avg p f = avg p g :=
  le_antisymm (avg_mono hp fun a ha => (h a ha).le)
    (avg_mono hp fun a ha => (h a ha).ge)

private theorem avg_add (p f g : Fin 2 → ℝ) :
    avg p (fun a => f a + g a) = avg p f + avg p g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

private theorem avg_sub (p f g : Fin 2 → ℝ) :
    avg p (fun a => f a - g a) = avg p f - avg p g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

private theorem avg_scale (p f : Fin 2 → ℝ) (c : ℝ) :
    avg p (fun a => c * f a) = c * avg p f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem binary_compare (p q' f : Fin 2 → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q' a = 1) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    avg q' f ≤ avg p f + |q' 0 - p 0| := by
  rw [Fin.sum_univ_two] at hp hq
  have he : avg q' f - avg p f = (q' 0 - p 0) * (f 0 - f 1) := by
    simp only [avg, Fin.sum_univ_two]
    rw [show p 1 = 1 - p 0 by linarith, show q' 1 = 1 - q' 0 by linarith]
    ring
  have hb : |f 0 - f 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hf 0).1, (hf 1).2],
    by linarith [(hf 1).1, (hf 0).2]⟩
  have H := calc
    (q' 0 - p 0) * (f 0 - f 1) ≤ |(q' 0 - p 0) * (f 0 - f 1)| := le_abs_self _
    _ = |q' 0 - p 0| * |f 0 - f 1| := abs_mul _ _
    _ ≤ |q' 0 - p 0| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  linarith

private theorem pure_compare (q' f : Fin 2 → ℝ) (b : Fin 2)
    (hq : ∑ a, q' a = 1) (hn : ∀ a, 0 ≤ q' a) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    avg q' f ≤ f b + (1 - q' b) := by
  rw [Fin.sum_univ_two] at hq
  simp only [avg, Fin.sum_univ_two]
  fin_cases b
  · change q' 0 * f 0 + q' 1 * f 1 ≤ f 0 + (1 - q' 0)
    rw [show q' 0 = 1 - q' 1 by linarith]
    nlinarith [mul_nonneg (hn 1) (show 0 ≤ 1 - f 1 by linarith [(hf 1).2]),
      mul_nonneg (hn 1) (hf 0).1]
  · change q' 0 * f 0 + q' 1 * f 1 ≤ f 1 + (1 - q' 1)
    rw [show q' 1 = 1 - q' 0 by linarith]
    nlinarith [mul_nonneg (hn 0) (show 0 ≤ 1 - f 0 by linarith [(hf 0).2]),
      mul_nonneg (hn 0) (hf 1).1]

private theorem affinity_bound (p q' : Fin 2 → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q' a = 1)
    (pn : ∀ a, 0 ≤ p a) (qn : ∀ a, 0 ≤ q' a) :
    |q' 0 - p 0| ^ 2 ≤ 8 * (1 - ∑ a, Real.sqrt (p a) * Real.sqrt (q' a)) := by
  rw [Fin.sum_univ_two] at hp hq ⊢
  have ps (a : Fin 2) := Real.sq_sqrt (pn a)
  have qs (a : Fin 2) := Real.sq_sqrt (qn a)
  have ps0 := Real.sqrt_nonneg (p 0)
  have qs0 := Real.sqrt_nonneg (q' 0)
  have hp0 : Real.sqrt (p 0) ≤ 1 := by nlinarith [ps 0, pn 1]
  have hq0 : Real.sqrt (q' 0) ≤ 1 := by nlinarith [qs 0, qn 1]
  have hfactor : q' 0 - p 0 =
      (Real.sqrt (q' 0) - Real.sqrt (p 0)) * (Real.sqrt (q' 0) + Real.sqrt (p 0)) := by
    nlinarith [ps 0, qs 0]
  have hs : (Real.sqrt (q' 0) + Real.sqrt (p 0)) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 - (Real.sqrt (q' 0) + Real.sqrt (p 0)) by linarith)
      (show 0 ≤ 2 + (Real.sqrt (q' 0) + Real.sqrt (p 0)) by linarith)]
  rw [sq_abs, hfactor, mul_pow]
  have ht := mul_le_mul_of_nonneg_left hs (sq_nonneg (Real.sqrt (q' 0) - Real.sqrt (p 0)))
  nlinarith [ps 0, ps 1, qs 0, qs 1, sq_nonneg (Real.sqrt (q' 1) - Real.sqrt (p 1))]

private theorem drift_impossible {p : Hist → Fin 2 → ℝ} {next : Hist → Fin 2 → Hist}
    {Good : Hist → Prop} (root : Good []) (ps : ∀ h, ∑ a, p h a = 1)
    (pn : ∀ h a, 0 ≤ p h a) (closed : ∀ h, Good h → ∀ a, 0 < p h a → Good (next h a))
    (W : Hist → ℝ) (lb : ℝ) (bounded : ∀ h, Good h → lb ≤ W h)
    {κ : ℝ} (hk : 0 < κ)
    (drift : ∀ h, Good h → κ ≤ W h - avg (p h) (fun a => W (next h a))) : False := by
  let S : Set ℝ := {x | ∃ h, Good h ∧ W h = x}
  have hS : S.Nonempty := ⟨W [], [], root, rfl⟩
  have hB : BddBelow S := ⟨lb, by rintro _ ⟨h, hg, rfl⟩; exact bounded h hg⟩
  have hn : ∃ x ∈ S, x < sInf S + κ := by
    by_contra! hl
    have H := le_csInf hS hl
    linarith
  obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := hn
  have hc : sInf S ≤ avg (p h) (fun a => W (next h a)) := by
    rw [← avg_const (ps h) (sInf S)]
    exact avg_mono (pn h) fun a ha => csInf_le hB ⟨next h a, closed h hh a ha, rfl⟩
  linarith [drift h hh]

private theorem stage_bounds {δ v : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (a b : Fin 2) :
    0 ≤ (1 - δ) * (pay a b : ℝ) + δ * v ∧
      (1 - δ) * (pay a b : ℝ) + δ * v ≤ 1 := by
  have hp : (0 : ℝ) ≤ (pay a b : ℝ) := by exact_mod_cast (G).payoff_nonneg a b
  have hp' : (pay a b : ℝ) ≤ 1 := by exact_mod_cast (G).payoff_le_one a b
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd'.le) hp) (mul_nonneg hd hv.1)
  · linarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hd'.le),
      mul_le_mul_of_nonneg_left hv.2 hd]

private theorem bellman_pure_opponent (ρ : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : Hist) (he : 0 < E P h) (b : Fin 2) :
    V P ρ δ h ≤ avg (fun a => (ρ h a).toReal)
      (fun a => (1 - δ) * (pay a b : ℝ) + δ * V P ρ δ (child h a b)) + (1 - q P h b) := by
  rw [bellman P ρ hd hd' h]
  change avg (fun a => (ρ h a).toReal) (fun a => avg (q P h)
    (fun c => (1 - δ) * (pay a c : ℝ) + δ * V P ρ δ (child h a c))) ≤ _
  rw [← avg_const (finite_policy_toReal_sum ρ h) (1 - q P h b), ← avg_add]
  exact avg_mono (fun _ => ENNReal.toReal_nonneg) fun a _ =>
    pure_compare (q P h) _ b (predict_sum P hm h he) (fun _ => ENNReal.toReal_nonneg)
      fun c => stage_bounds hd hd' (normalized_bounds P ρ hd hd' _) a c

private theorem bellman_pure_policy (move : Hist → Fin 2)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    V P (fun g => PMF.pure (move g)) δ h =
      avg (q P h) (fun b => (1 - δ) * (pay (move h) b : ℝ) +
        δ * V P (fun g => PMF.pure (move g)) δ (child h (move h) b)) := by
  rw [bellman P _ hd hd']
  unfold average
  rw [Finset.sum_eq_single (move h)]
  · simp [avg]
  · intro a _ ha
    rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul]
  · simp

private theorem evidence_dominance {ν : FiniteOpponentSemimeasure 2 2} {w : ℝ≥0∞}
    (dom : DominatesKernel P ν w) : w ≠ ⊤ ∧ 0 < w.toReal := by
  have hb : w ≤ 1 := by
    have H := dom.2 []
    simp [historyMass] at H
    exact H.trans (finite_evidence_le_one G P [])
  have ht := (hb.trans_lt ENNReal.one_lt_top).ne
  exact ⟨ht, ENNReal.toReal_pos dom.1.ne' ht⟩

private theorem evidence_real_bound {ν : FiniteOpponentSemimeasure 2 2} {w : ℝ≥0∞}
    (dom : DominatesKernel P ν w) (h : Hist) :
    w.toReal * ((G).historyMass ν h).toReal ≤ e P h := by
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (evidence_finite P h) (dom.2 h)

private theorem ratio_sqrt_step {x y p' q' : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p') (hq : 0 ≤ q') :
    p' * Real.sqrt ((x * q') / (y * p')) =
      Real.sqrt (x / y) * (Real.sqrt p' * Real.sqrt q') := by
  rw [show (x * q') / (y * p') = (x / y) * (q' / p') by ring,
    Real.sqrt_mul (div_nonneg hx hy), Real.sqrt_div hq]
  have hs := Real.sq_sqrt hp.le
  have hsp := (Real.sqrt_pos.2 hp).ne'
  field_simp
  linear_combination Real.sqrt (x / y) * Real.sqrt q' * (-hs)

private theorem core {I₁ I₂ : Type}
    (P₁ : FiniteSemimeasurePrior 2 2 I₁) (P₂ : FiniteSemimeasurePrior 2 2 I₂)
    {δ ε₁ ε₂ : ℝ} (π₁ : Pol) (π₂ : Hist → Fin 2) {w₁ w₂ : ℝ≥0∞}
    (hm₁ : ∀ i, IsMeasureKernel (P₁.kernel i)) (hm₂ : ∀ i, IsMeasureKernel (P₂.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (hε : ε₁ + ε₂ < (1 - δ) / 2)
    (opt₁ : EpsOptimalOnPath P₁ δ ε₁ π₁)
    (opt₂ : EpsOptimalOnPath P₂ δ ε₂ (fun g => PMF.pure (π₂ g)))
    (dom₁ : DominatesKernel P₁ (ofPureOpponent (fun h => flipBit (π₂ (toP2 h)))) w₁)
    (dom₂ : DominatesKernel P₂ (p1AsOpponent π₁) w₂) : False := by
  let opp (h : Hist) := flipBit (π₂ (toP2 h))
  let σ : Pol := fun g => PMF.pure (π₂ g)
  let next (h : Hist) (a : Fin 2) := child h a (opp h)
  let p (h : Hist) (a : Fin 2) := (π₁ h a).toReal
  let m (h : Hist) := (π₁.historyMass h).toReal
  let Good (h : Hist) := 0 < π₁.historyMass h ∧
    (G).historyMass (ofPureOpponent opp) h = 1 ∧ σ.historyMass (toP2 h) = 1 ∧
    (G).historyMass (p1AsOpponent π₁) (toP2 h) = π₁.historyMass h
  have ps (h : Hist) : ∑ a, p h a = 1 := finite_policy_toReal_sum π₁ h
  have pn (h : Hist) (a : Fin 2) : 0 ≤ p h a := ENNReal.toReal_nonneg
  have mn (h : Hist) : 0 ≤ m h := ENNReal.toReal_nonneg
  have mt (h : Hist) : π₁.historyMass h ≠ ⊤ := by
    induction h using List.reverseRecOn with
    | nil => simp [Policy.historyMass]
    | append_singleton h ar ih =>
      simpa [Policy.historyMass] using ENNReal.mul_ne_top ih (PMF.apply_ne_top (π₁ h) ar.1)
  have ht (h : Hist) (a : Fin 2) : toP2 (next h a) = child (toP2 h) (π₂ (toP2 h)) a := by
    simp [next, child_to, opp, flip_twice]
  have root : Good [] := by simp [Good, historyMass, Policy.historyMass, toP2]
  have closed (h : Hist) (hh : Good h) (a : Fin 2) (ha : 0 < p h a) : Good (next h a) := by
    have hpa : 0 < π₁ h a := (ENNReal.toReal_pos_iff.mp ha).1
    rcases hh with ⟨hm, hk, hs, hk'⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show next h a = child h a (opp h) from rfl, policy_step]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hm.ne' hpa.ne')
    · rw [show next h a = child h a (opp h) from rfl, mass_child, hk]
      simp [ofPureOpponent]
    · rw [ht, policy_step, hs]
      simp [σ]
    · rw [ht, mass_child, hk', show next h a = child h a (opp h) from rfl, policy_step]
      simp [p1AsOpponent, from_to]
  have ms (h : Hist) (a : Fin 2) : m (next h a) = m h * p h a := by
    simp [m, next, policy_step, ENNReal.toReal_mul, p]
  let x (h : Hist) := e P₁ h
  let y (h : Hist) := e P₂ (toP2 h)
  let q₁ (h : Hist) := q P₁ h (opp h)
  let q₂ (h : Hist) := q P₂ (toP2 h)
  have xs (h : Hist) (a : Fin 2) : x (next h a) = x h * q₁ h :=
    ((finite_evidence_step G P₁ h a).1 (opp h)).symm
  have ys (h : Hist) (a : Fin 2) : y (next h a) = y h * q₂ h a := by
    simpa only [y, q₂, ht] using ((finite_evidence_step G P₂ (toP2 h) (π₂ (toP2 h))).1 a).symm
  have xn (h : Hist) : 0 ≤ x h := ENNReal.toReal_nonneg
  have yn (h : Hist) : 0 ≤ y h := ENNReal.toReal_nonneg
  have q₁n (h : Hist) : 0 ≤ q₁ h := ENNReal.toReal_nonneg
  have q₂n (h : Hist) (a : Fin 2) : 0 ≤ q₂ h a := ENNReal.toReal_nonneg
  have w₁pos := (evidence_dominance P₁ dom₁).2
  have w₂pos := (evidence_dominance P₂ dom₂).2
  have xb (h : Hist) (hh : Good h) : w₁.toReal ≤ x h := by
    have hb := evidence_real_bound P₁ (ν := ofPureOpponent opp) dom₁ h
    simpa only [x, hh.2.1, ENNReal.toReal_one, mul_one] using hb
  have yb (h : Hist) (hh : Good h) : w₂.toReal * m h ≤ y h := by
    simpa only [y, hh.2.2.2, m] using evidence_real_bound P₂ dom₂ (toP2 h)
  have he₁ (h : Hist) (hh : Good h) : 0 < E P₁ h :=
    (ENNReal.toReal_pos_iff.mp (w₁pos.trans_le (xb h hh))).1
  have mp (h : Hist) (hh : Good h) : 0 < m h := ENNReal.toReal_pos hh.1.ne' (mt h)
  have he₂ (h : Hist) (hh : Good h) : 0 < E P₂ (toP2 h) :=
    (ENNReal.toReal_pos_iff.mp ((mul_pos w₂pos (mp h hh)).trans_le (yb h hh))).1
  have qs₂ (h : Hist) (hh : Good h) : ∑ a, q₂ h a = 1 :=
    predict_sum P₂ hm₂ _ (he₂ h hh)
  let err₁ (h : Hist) := 1 - q₁ h
  let err₂ (h : Hist) := |q₂ h 0 - p h 0|
  have err₁n (h : Hist) (hh : Good h) : 0 ≤ err₁ h := by
    apply sub_nonneg.mpr
    exact (Finset.single_le_sum (f := q P₁ h) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_univ (opp h))).trans_eq (predict_sum P₁ hm₁ h (he₁ h hh))
  let v₁ (h : Hist) := V P₁ π₁ δ h
  let v₂ (h : Hist) := V P₂ σ δ (toP2 h)
  let D (h : Hist) := v₁ h + v₂ h - 1
  let Δ := (1 - δ) / 2 - (ε₁ + ε₂)
  have Δpos : 0 < Δ := sub_pos.mpr hε
  have Dl (h : Hist) (hh : Good h) : Δ - err₁ h ≤ D h := by
    have H₁ := opt₁ h (ChronologicalPrior.forceAction uniform h (opp h)) hh.1 (he₁ h hh)
    rw [force_value P₁ hd hd' hm₁ h (he₁ h hh)] at H₁
    have H₂ := opt₂ (toP2 h) uniform (by rw [hh.2.2.1]; exact zero_lt_one) (he₂ h hh)
    rw [uniform_value P₂ hm₂ hd hd' _ (he₂ h hh)] at H₂
    change (1 - δ) * q₁ h + δ / 2 ≤ v₁ h + ε₁ at H₁
    change 1 / 2 ≤ v₂ h + ε₂ at H₂
    have H := mul_nonneg hd (err₁n h hh)
    change 0 ≤ δ * (1 - q₁ h) at H
    dsimp only [D, Δ, err₁]
    nlinarith
  have Du (h : Hist) : D h ≤ 1 := by
    have H₁ : v₁ h ≤ 1 := (normalized_bounds P₁ π₁ hd hd' h).2
    have H₂ : v₂ h ≤ 1 := (normalized_bounds P₂ σ hd hd' (toP2 h)).2
    dsimp only [D]
    linarith
  -- Evaluate both Bellman expressions under the same distribution of joint moves.
  have Db (h : Hist) (hh : Good h) :
      D h ≤ err₁ h + err₂ h + δ * avg (p h) (fun a => D (next h a)) := by
    let F (a : Fin 2) := (1 - δ) * (pay a (opp h) : ℝ) + δ * v₁ (next h a)
    let H (a : Fin 2) := (1 - δ) * (pay (π₂ (toP2 h)) a : ℝ) + δ * v₂ (next h a)
    have H₁ : v₁ h ≤ avg (p h) F + err₁ h :=
      bellman_pure_opponent P₁ π₁ hd hd' hm₁ h (he₁ h hh) (opp h)
    have H₂ : v₂ h = avg (q₂ h) H := by
      simpa only [v₂, σ, q₂, H, ht] using bellman_pure_policy P₂ π₂ hd hd' (toP2 h)
    have Hb (a : Fin 2) : 0 ≤ H a ∧ H a ≤ 1 :=
      stage_bounds hd hd' (normalized_bounds P₂ σ hd hd' _) _ _
    have H₂' : v₂ h ≤ avg (p h) H + err₂ h :=
      H₂.le.trans (binary_compare (p h) (q₂ h) H (ps h) (qs₂ h hh) Hb)
    have Hsum : avg (p h) F + avg (p h) H =
        1 + δ * avg (p h) (fun a => D (next h a)) := by
      rw [← avg_add]
      have hstage (a : Fin 2) : F a + H a = 1 + δ * D (next h a) := by
        have hf := payoff_flip_real a (opp h)
        have hflip : flipBit (opp h) = π₂ (toP2 h) := flip_twice _
        rw [hflip] at hf
        dsimp only [F, H, D]
        rw [hf]
        ring
      simp_rw [hstage]
      rw [avg_add, avg_const (ps h), avg_scale]
    dsimp only [D]
    linarith
  -- Square roots of the two evidence-to-true-likelihood ratios control prediction error.
  let Z₁ (h : Hist) := Real.sqrt (x h)
  let Z₂ (h : Hist) := Real.sqrt (y h / m h)
  let c₁ := Real.sqrt w₁.toReal / 2
  let c₂ := Real.sqrt w₂.toReal / 8
  have c₁pos : 0 < c₁ := div_pos (Real.sqrt_pos.2 w₁pos) (by norm_num)
  have c₂pos : 0 < c₂ := div_pos (Real.sqrt_pos.2 w₂pos) (by norm_num)
  have drift₁ (h : Hist) (hh : Good h) :
      c₁ * err₁ h ≤ Z₁ h - avg (p h) (fun a => Z₁ (next h a)) := by
    have H (a : Fin 2) : Z₁ (next h a) = Z₁ h * Real.sqrt (q₁ h) := by
      exact (congrArg Real.sqrt (xs h a)).trans (Real.sqrt_mul (xn h) _)
    simp_rw [H]
    rw [avg_const (ps h)]
    have hz : Real.sqrt w₁.toReal ≤ Z₁ h := Real.sqrt_le_sqrt (xb h hh)
    have hs : err₁ h / 2 ≤ 1 - Real.sqrt (q₁ h) := by
      dsimp only [err₁]
      nlinarith only [Real.sq_sqrt (q₁n h), sq_nonneg (1 - Real.sqrt (q₁ h))]
    calc
      c₁ * err₁ h = Real.sqrt w₁.toReal * (err₁ h / 2) := by dsimp only [c₁]; ring
      _ ≤ Z₁ h * (err₁ h / 2) :=
        mul_le_mul_of_nonneg_right hz (div_nonneg (err₁n h hh) (by norm_num))
      _ ≤ Z₁ h * (1 - Real.sqrt (q₁ h)) :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = _ := by ring
  have drift₂ (h : Hist) (hh : Good h) :
      c₂ * err₂ h ^ 2 ≤ Z₂ h - avg (p h) (fun a => Z₂ (next h a)) := by
    let A := ∑ a, Real.sqrt (p h a) * Real.sqrt (q₂ h a)
    have hA : avg (p h) (fun a => Z₂ (next h a)) = Z₂ h * A := by
      unfold avg A
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rcases (pn h a).eq_or_lt with hzero | hpos
      · simp [← hzero]
      · simp only [Z₂, ys, ms]
        exact ratio_sqrt_step (yn h) (mn h) hpos (q₂n h a)
    have hz : Real.sqrt w₂.toReal ≤ Z₂ h :=
      Real.sqrt_le_sqrt ((le_div_iff₀ (mp h hh)).2 (yb h hh))
    have hb : err₂ h ^ 2 ≤ 8 * (1 - A) :=
      affinity_bound _ _ (ps h) (qs₂ h hh) (pn h) (q₂n h)
    have hb' : err₂ h ^ 2 / 8 ≤ 1 - A := by linarith only [hb]
    rw [hA]
    calc
      c₂ * err₂ h ^ 2 = Real.sqrt w₂.toReal * (err₂ h ^ 2 / 8) := by dsimp only [c₂]; ring
      _ ≤ Z₂ h * (err₂ h ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hz (div_nonneg (sq_nonneg _) (by norm_num))
      _ ≤ Z₂ h * (1 - A) := mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg _)
      _ = _ := by ring
  let gap := (1 - δ) * Δ
  have gap_pos : 0 < gap := mul_pos (sub_pos.mpr hd') Δpos
  let k₁ := 2 / c₁
  let k₂ := 1 / (gap * c₂)
  have k₁n : 0 ≤ k₁ := div_nonneg (by norm_num) c₁pos.le
  have k₂n : 0 ≤ k₂ := div_nonneg (by norm_num) (mul_pos gap_pos c₂pos).le
  have k₁c : k₁ * c₁ = 2 := div_mul_cancel₀ _ c₁pos.ne'
  have k₂c : k₂ * c₂ = 1 / gap := by
    dsimp only [k₂]
    field_simp [gap_pos.ne', c₂pos.ne']
  let W (h : Hist) := k₁ * Z₁ h + k₂ * Z₂ h - δ * D h
  refine drift_impossible root ps pn closed W (-δ) (fun h _ => ?_) (show 0 < gap / 2 by positivity)
    (fun h hh => ?_)
  · have H := mul_le_mul_of_nonneg_left (Du h) hd
    have H₁ := mul_nonneg k₁n (Real.sqrt_nonneg (x h))
    have H₂ := mul_nonneg k₂n (Real.sqrt_nonneg (y h / m h))
    change -δ ≤ k₁ * Real.sqrt (x h) + k₂ * Real.sqrt (y h / m h) - δ * D h
    linarith only [H, H₁, H₂]
  · have Ha := mul_le_mul_of_nonneg_left (drift₁ h hh) k₁n
    have Hb := mul_le_mul_of_nonneg_left (drift₂ h hh) k₂n
    rw [← mul_assoc, k₁c] at Ha
    rw [← mul_assoc, k₂c] at Hb
    have Hc := mul_le_mul_of_nonneg_left (Dl h hh) (sub_nonneg.mpr hd'.le)
    have Hd := mul_le_mul_of_nonneg_right (err₁n h hh) hd
    have Hvalue : gap - 2 * err₁ h - err₂ h ≤
        δ * avg (p h) (fun a => D (next h a)) - δ * D h := by
      dsimp only [gap]
      nlinarith only [Hc, Hd, Db h hh]
    have Herr : err₂ h - gap / 2 ≤ (1 / gap) * err₂ h ^ 2 := by
      rw [show (1 / gap) * err₂ h ^ 2 = err₂ h ^ 2 / gap by ring]
      apply (le_div_iff₀ gap_pos).2
      nlinarith only [sq_nonneg (err₂ h - gap / 2), sq_nonneg gap]
    change gap / 2 ≤ W h - avg (p h) (fun a => W (next h a))
    simp only [W, avg_sub, avg_add, avg_scale]
    nlinarith only [Ha, Hb, Hvalue, Herr]

private theorem dominates_component {I : Type} (P : FiniteSemimeasurePrior 2 2 I)
    (i : I) (hi : 0 < P.weight i) : DominatesKernel P (P.kernel i) (P.weight i) := by
  refine ⟨hi, fun h => ?_⟩
  exact le_tsum (fun j => P.weight j * (G).historyMass (P.kernel j) h) i

end Proof

theorem rational_metagot : RationalMetaGoTStatement := by
  constructor
  · intro _ _ P₁ P₂ δ ε₁ ε₂ π₁ π₂ w₁ w₂ hm₁ hm₂ hd hd' _ _ hε opt₁ opt₂ dom
    exact Proof.core P₁ P₂ π₁ π₂ hm₁ hm₂ hd hd' hε opt₁ opt₂ dom.1 dom.2
  · intro S O₁ O₂ hO₁ hO₂ δ ε₁ ε₂ π₁ π₂ hd hd' _ _ hε opt₁ opt₂ hT₁ T hT
    obtain ⟨T₁, hT₁⟩ := hT₁
    let P₁ := S.universalPrior O₁ hO₁
    let P₂ := S.universalPrior O₂ hO₂
    have hm₁ (i : S.Prog) : IsMeasureKernel (P₁.kernel i) := by
      rw [S.universalPrior_kernel]
      exact S.completion_isMeasure O₁ i hO₁
    have hm₂ (i : S.Prog) : IsMeasureKernel (P₂.kernel i) := by
      rw [S.universalPrior_kernel]
      exact S.completion_isMeasure O₂ i hO₂
    have dom₁ := Proof.dominates_component P₁ T (S.universalPrior_weight_pos O₁ hO₁ T)
    have dom₂ := Proof.dominates_component P₂ T₁ (S.universalPrior_weight_pos O₂ hO₂ T₁)
    rw [S.universalPrior_kernel, hT] at dom₁
    rw [S.universalPrior_kernel, hT₁] at dom₂
    exact Proof.core P₁ P₂ π₁ π₂ hm₁ hm₂ hd hd' hε opt₁ opt₂ dom₁ dom₂

end GrainOfTruth.Games.RationalMetaGoT
