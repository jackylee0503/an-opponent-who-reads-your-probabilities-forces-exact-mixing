import Library.GrainOfTruth.Paper3.MergeN

open scoped ENNReal BigOperators
open GrainOfTruth GrainOfTruth.Games.Finite
open H4MeasurePrior
open GrainOfTruth.Games.ZeroSumGen

namespace Paper3.MutualGeneralBinv

namespace Paper3.General

/-- A finite simultaneous stage game with Player-1 payoffs `u(a,b) ∈ [0,1]` (rational, as rewards in
`Percept` are rational) and NO further structure (no zero-counter columns, no rewardability gap). -/
structure PGame (m n : ℕ) where
  payoff : Fin m → Fin n → ℚ
  payoff_nonneg : ∀ a b, 0 ≤ payoff a b
  payoff_le_one : ∀ a b, payoff a b ≤ 1

namespace PGame
variable {m n : ℕ}

def percept (G : PGame m n) (a : Fin m) (b : Fin n) : Percept (Fin n) := ⟨b, G.payoff a b⟩

noncomputable def historyMass (G : PGame m n) (kernel : FiniteOpponentSemimeasure m n)
    (history : History (Fin m) (Fin n)) : ℝ≥0∞ :=
  List.reverseRecOn (motive := fun _ => ℝ≥0∞) history 1 fun past round mass =>
    mass * if round.2.reward = (G.percept round.1 round.2.observation).reward then
      kernel.moveMass past round.2.observation else 0

noncomputable def evidence (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (history : History (Fin m) (Fin n)) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history

noncomputable def nextMass (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (history : History (Fin m) (Fin n)) (move : Fin n) : ℝ≥0∞ :=
  ∑' i, prior.weight i * G.historyMass (prior.kernel i) history * (prior.kernel i).moveMass history move

noncomputable def predictReal (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (history : History (Fin m) (Fin n)) (move : Fin n) : ℝ :=
  (G.nextMass prior history move / G.evidence prior history).toReal

noncomputable def finiteValue (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (policy : Policy (Fin m) (Fin n)) (discount : ℝ) : ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, history =>
    ∑ action : Fin m, (policy history action).toReal *
      ∑ opp : Fin n, G.predictReal prior history opp *
        ((G.payoff action opp : ℝ) +
          discount * G.finiteValue prior policy discount k (history ++ [(action, G.percept action opp)]))

noncomputable def normalizedValue (G : PGame m n) {Index : Type*} (prior : FiniteSemimeasurePrior m n Index)
    (policy : Policy (Fin m) (Fin n)) (discount : ℝ) (history : History (Fin m) (Fin n)) : ℝ :=
  (1 - discount) * ⨆ k, G.finiteValue prior policy discount k history

noncomputable def pathSum (G : PGame m n) (ν : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n))
    (f : History (Fin m) (Fin n) → ℝ) : ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, h => f h + ∑ a : Fin m, ∑ b : Fin n, (π h a).toReal * (ν.moveMass h b).toReal *
      G.pathSum ν π f k (h ++ [(a, G.percept a b)])

def Dominates (G : PGame m n) {Index : Type} (P : FiniteSemimeasurePrior m n Index)
    (ν : FiniteOpponentSemimeasure m n) (w : ℝ≥0∞) : Prop :=
  0 < w ∧ ∀ h : History (Fin m) (Fin n), w * G.historyMass ν h ≤ G.evidence P h

def EpsOptimalOnPath (G : PGame m n) {Index : Type} (P : FiniteSemimeasurePrior m n Index) (δ ε : ℝ)
    (π : Policy (Fin m) (Fin n)) : Prop :=
  ∀ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
    0 < π.historyMass h → 0 < G.evidence P h →
      G.normalizedValue P ρ δ h ≤ G.normalizedValue P π δ h + ε

/-- Actual stage saddle gap `max_a u(a,q) − min_c u(p,c)`. -/
noncomputable def saddleGap [NeZero m] [NeZero n] (G : PGame m n) (π₁ : Policy (Fin m) (Fin n))
    (ν : FiniteOpponentSemimeasure m n) (h : History (Fin m) (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun a : Fin m => ∑ c : Fin n, (ν.moveMass h c).toReal * (G.payoff a c : ℝ)) -
  Finset.univ.inf' Finset.univ_nonempty
      (fun c : Fin n => ∑ a : Fin m, (π₁ h a).toReal * (G.payoff a c : ℝ))

end PGame
end Paper3.General

open Paper3.General

/-- `G1GENB` (Paper 3 continuation, target G1 for GENERAL finite constant-sum games with the improved b⁻¹ patience constant). Same statement as
`MutualFinStatement` (got-batch34) but over `PGame` — payoffs in `[0,1]` and nothing else — with value,
evidence, dominance, optimality and path sums defined verbatim from the library on this structure.
Column game `G₂` with `G₂.payoff b a = 1 − G.payoff a b`; security certificates at the same `v`;
measure-kernel priors; mutual dominance `w₁, w₂`; on-path `ε_i`-optimality; common `0 ≤ δ < 1`.
Then `E Σ_{t<k} [b·g_t − ε₁ − ε₂]_+² ≤ 2(b² + b⁻¹)·ln(1/(w₁w₂))` at every horizon. -/
def GenMutualBinvStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (G : PGame m n) (G₂ : PGame n m) (v : ℝ) (I₁ I₂ : Type)
    (P₁ : FiniteSemimeasurePrior m n I₁) (P₂ : FiniteSemimeasurePrior n m I₂)
    (π₁ : Policy (Fin m) (Fin n)) (π₂ : Policy (Fin n) (Fin m)) (w₁ w₂ : ℝ≥0∞) (δ ε₁ ε₂ : ℝ),
    (∀ a b, G₂.payoff b a = 1 - G.payoff a b) →
    (∃ p_sec : PMF (Fin m), ∀ b : Fin n, v ≤ ∑ a : Fin m, (p_sec a).toReal * (G.payoff a b : ℝ)) →
    (∃ q_sec : PMF (Fin n), ∀ a : Fin m, 1 - v ≤ ∑ b : Fin n, (q_sec b).toReal * (G₂.payoff b a : ℝ)) →
    (∀ i, IsMeasureKernel (P₁.kernel i)) → (∀ j, IsMeasureKernel (P₂.kernel j)) →
    0 ≤ δ → δ < 1 →
    G.Dominates P₁ (p1AsOppGen π₂) w₁ → G₂.Dominates P₂ (p1AsOppGen π₁) w₂ →
    G.EpsOptimalOnPath P₁ δ ε₁ π₁ → G₂.EpsOptimalOnPath P₂ δ ε₂ π₂ →
    ∀ k : ℕ, G.pathSum (p1AsOppGen π₂) π₁
        (fun h => (max 0 ((1 - δ) * G.saddleGap π₁ (p1AsOppGen π₂) h - ε₁ - ε₂)) ^ 2) k [] ≤
      2 * ((1 - δ) ^ 2 + 1 / (1 - δ)) * Real.log (1 / (w₁.toReal * w₂.toReal))

namespace Proof

open GrainOfTruth.Games PGame Filter
open scoped Topology
open ApproxBoundary (pointPriorOf)
open ApproxBoundary.Proof (tv)
open ZeroSumGen.Proof (avg avg_const avg_mono avg_add avg_sub avg_scale row row_sum
  row_pure from_to)

private noncomputable def finiteChild {m n : ℕ} (G : PGame m n)
    (h : History (Fin m) (Fin n)) (a : Fin m) (b : Fin n) : History (Fin m) (Fin n) :=
  h ++ [(a, G.percept a b)]

private noncomputable def evidenceReal {m n : ℕ} (G : PGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) : ℝ :=
  (G.evidence P h).toReal

private theorem finite_historyMass_le_one {m n : ℕ} (G : PGame m n)
    (K : FiniteOpponentSemimeasure m n) (h : History (Fin m) (Fin n)) :
    G.historyMass K h ≤ 1 := by
  induction h using List.reverseRecOn with
  | nil => simp [PGame.historyMass]
  | append_singleton past round ih =>
    have moveMass_le_one : K.moveMass past round.2.observation ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ round.2.observation)).trans (K.mass_le_one past)
    rw [PGame.historyMass, List.reverseRecOn_concat]
    change G.historyMass K past * _ ≤ 1
    split
    · exact (mul_le_of_le_one_right' moveMass_le_one).trans ih
    · simp

private theorem finite_evidence_le_one {m n : ℕ} (G : PGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) :
    G.evidence P h ≤ 1 := by
  unfold PGame.evidence
  exact (tsum_le_tsum fun i => mul_le_of_le_one_right'
    (finite_historyMass_le_one G (P.kernel i) h)).trans P.total_le_one

private theorem finite_evidence_step {m n : ℕ} (G : PGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) (a : Fin m) :
    (∀ b : Fin n, evidenceReal G P h * G.predictReal P h b =
      evidenceReal G P (finiteChild G h a b)) := by
  have hchild (b : Fin n) : G.evidence P (finiteChild G h a b) = G.nextMass P h b := by
    unfold PGame.evidence PGame.nextMass
    refine tsum_congr fun i => ?_
    simp [finiteChild, PGame.historyMass,
      PGame.percept, mul_assoc]
  have hmul : ∀ b : Fin n, evidenceReal G P h * G.predictReal P h b =
      evidenceReal G P (finiteChild G h a b) := by
    intro b
    unfold evidenceReal PGame.predictReal
    rw [hchild b]
    by_cases hz : G.evidence P h = 0
    · have hnb : G.nextMass P h b = 0 := by
        apply le_antisymm _ bot_le
        have hle : G.nextMass P h b ≤ G.evidence P h := by
          unfold PGame.nextMass PGame.evidence
          refine tsum_le_tsum fun i => ?_
          have hm : (P.kernel i).moveMass h b ≤ 1 :=
            (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
              ((P.kernel i).mass_le_one h)
          exact mul_le_of_le_one_right' hm
        exact hle.trans_eq hz
      simp [hz, hnb]
    · have hne_top : G.evidence P h ≠ ⊤ :=
        ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
      rw [← ENNReal.toReal_mul, ENNReal.mul_div_cancel hz hne_top]
  exact hmul


private theorem finite_predictReal_sum_le {m n : ℕ} (G : PGame m n) {Index : Type*}
    (P : FiniteSemimeasurePrior m n Index) (h : History (Fin m) (Fin n)) :
    (∑ b : Fin n, G.predictReal P h b) ≤ 1 := by
  have hmass : (∑ b : Fin n, G.nextMass P h b) ≤ G.evidence P h := by
    unfold PGame.nextMass PGame.evidence
    calc
      _ = ∑' b : Fin n, ∑' i, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := by rw [tsum_fintype]
      _ = ∑' i, ∑' b : Fin n, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := tsum_comm
      _ ≤ _ := by
        apply tsum_le_tsum
        intro i
        dsimp only
        rw [tsum_fintype, ← Finset.mul_sum]
        exact mul_le_of_le_one_right' ((P.kernel i).mass_le_one h)
  by_cases hz : G.evidence P h = 0
  · have hb (b : Fin n) : G.nextMass P h b = 0 := by
      apply le_antisymm _ bot_le
      exact (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans
        (hmass.trans_eq hz)
    simp [PGame.predictReal, hb, hz]
  by_cases ht : G.evidence P h = ⊤
  · simp [PGame.predictReal, ht]
  have hquot : (∑ b : Fin n, G.nextMass P h b / G.evidence P h) ≤ 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact (ENNReal.div_le_iff hz ht).2 (by simpa using hmass)
  have hfinite (b : Fin n) : G.nextMass P h b / G.evidence P h ≠ ⊤ := by
    have hb : G.nextMass P h b / G.evidence P h ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans hquot
    exact (hb.trans_lt ENNReal.one_lt_top).ne
  unfold PGame.predictReal
  rw [← ENNReal.toReal_sum (fun b _ => hfinite b)]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hquot).trans_eq ENNReal.toReal_one


section Values

variable {m n : ℕ} {I : Type} {G : PGame m n} {P : FiniteSemimeasurePrior m n I}
variable {ν : FiniteOpponentSemimeasure m n}
local notation "Hist" => History (Fin m) (Fin n)
local notation "Pol" => Policy (Fin m) (Fin n)
local notation "V" => PGame.normalizedValue
local notation "q" => PGame.predictReal
local notation "e" => evidenceReal

private theorem mass_step (h : History (Fin m) (Fin n)) (a : Fin m) (b : Fin n) :
    G.historyMass ν (finiteChild G h a b) = G.historyMass ν h * ν.moveMass h b := by
  simp [finiteChild, historyMass, percept]

@[simp] private theorem point_evidence (h : History (Fin m) (Fin n)) :
    G.evidence (pointPriorOf ν) h = G.historyMass ν h := by
  simp [evidence, pointPriorOf]

private theorem point_predict {h : History (Fin m) (Fin n)} (hh : 0 < G.historyMass ν h)
    (b : Fin n) : G.predictReal (pointPriorOf ν) h b = (ν.moveMass h b).toReal := by
  have ht := ((finite_historyMass_le_one G ν h).trans_lt ENNReal.one_lt_top).ne
  rw [predictReal, point_evidence]
  have hn : G.nextMass (pointPriorOf ν) h b = G.historyMass ν h * ν.moveMass h b := by
    simp [nextMass, pointPriorOf]
  rw [hn, ENNReal.toReal_div, ENNReal.toReal_mul, mul_comm, mul_div_cancel_right₀]
  exact (ENNReal.toReal_pos_iff.mpr ⟨hh, (lt_top_iff_ne_top.mpr ht)⟩).ne'

private theorem predict_sum (hm : ∀ i, IsMeasureKernel (P.kernel i)) (h : History (Fin m) (Fin n))
    (he : 0 < G.evidence P h) : (∑ b, G.predictReal P h b) = 1 := by
  have hs : (∑ b, G.nextMass P h b) = G.evidence P h := by
    unfold nextMass evidence
    calc
      _ = ∑' b : Fin n, ∑' i, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := by rw [tsum_fintype]
      _ = ∑' i, ∑' b : Fin n, P.weight i * G.historyMass (P.kernel i) h *
          (P.kernel i).moveMass h b := tsum_comm
      _ = _ := tsum_congr fun i => by rw [tsum_fintype, ← Finset.mul_sum, hm i h, mul_one]
  have ht := ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne
  have hq : (∑ b, G.nextMass P h b / G.evidence P h) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hs, ← div_eq_mul_inv, ENNReal.div_self he.ne' ht]
  unfold predictReal
  rw [← ENNReal.toReal_sum, hq, ENNReal.toReal_one]
  intro b hb
  exact ((Finset.single_le_sum (fun _ _ => zero_le) hb |>.trans_eq hq).trans_lt
    ENNReal.one_lt_top).ne

private noncomputable def trunc (G : PGame m n) (P : FiniteSemimeasurePrior m n I)
    (ρ : Policy (Fin m) (Fin n)) (δ : ℝ) (k : ℕ) (h : History (Fin m) (Fin n)) :=
  (1 - δ) * G.finiteValue P ρ δ k h

private theorem trunc_step (ρ : Policy (Fin m) (Fin n)) (δ : ℝ) (k : ℕ)
    (h : History (Fin m) (Fin n)) :
    trunc G P ρ δ (k + 1) h = ∑ a, (ρ h a).toReal * ∑ b, G.predictReal P h b *
      ((1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G h a b)) := by
  rw [trunc, finiteValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  dsimp [trunc, finiteChild]
  ring

private theorem trunc_bounds (ρ : Policy (Fin m) (Fin n)) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ) (h : History (Fin m) (Fin n)) :
    0 ≤ trunc G P ρ δ k h ∧ trunc G P ρ δ k h ≤ 1 := by
  induction k generalizing h with
  | zero => simp [trunc, finiteValue]
  | succ k ih =>
    rw [trunc_step]
    have hb (a : Fin m) (b : Fin n) :
        0 ≤ (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G h a b) ∧
        (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G h a b) ≤ 1 := by
      have h₀ : (0 : ℝ) ≤ G.payoff a b := by exact_mod_cast G.payoff_nonneg a b
      have h₁ : (G.payoff a b : ℝ) ≤ 1 := by exact_mod_cast G.payoff_le_one a b
      constructor
      · positivity [ (ih (finiteChild G h a b)).1 ]
      · nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd'.le),
          mul_le_mul_of_nonneg_left (ih (finiteChild G h a b)).2 hd]
    constructor
    · exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hb a b).1)
    · calc
        _ ≤ ∑ a : Fin m, (ρ h a).toReal * 1 := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb a b).2
            ENNReal.toReal_nonneg).trans (by
              change (∑ b, G.predictReal P h b * 1) ≤ 1
              simpa only [mul_one] using finite_predictReal_sum_le G P h)
        _ = 1 := by simp [finite_policy_toReal_sum]

private theorem trunc_tendsto (ρ : Pol) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    Tendsto (fun k => trunc G P ρ δ k h) atTop (𝓝 (G.normalizedValue P ρ δ h)) := by
  have hstep (k : ℕ) (u : Hist) : G.finiteValue P ρ δ k u ≤ G.finiteValue P ρ δ (k + 1) u := by
    induction k generalizing u with
    | zero =>
      rw [PGame.finiteValue, PGame.finiteValue]
      exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (by
          simpa [PGame.finiteValue] using (show (0 : ℝ) ≤ G.payoff a b by
            exact_mod_cast G.payoff_nonneg a b)))
    | succ k ih =>
      rw [PGame.finiteValue, PGame.finiteValue]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left (ih _) hd) _)
          ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hbdd : BddAbove (Set.range fun k => G.finiteValue P ρ δ k h) := by
    refine ⟨(1 - δ)⁻¹, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hd'), mul_comm]
    exact (trunc_bounds ρ hd hd' k h).2
  exact (tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => hstep k h) hbdd).const_mul (1 - δ)

private theorem policy_step (ρ : Pol) (h : Hist) (a : Fin m) (b : Fin n) :
    ρ.historyMass (finiteChild G h a b) = ρ.historyMass h * ρ h a := by
  simp [finiteChild, Policy.historyMass]

private theorem bellman (ρ : Pol) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (h : Hist) :
    V G P ρ δ h = avg (row ρ h) (fun a => avg (q G P h) (fun b =>
      (1 - δ) * (G.payoff a b : ℝ) + δ * V G P ρ δ (finiteChild G h a b))) := by
  have H := (trunc_tendsto (G := G) (P := P) ρ hd hd' h).comp
    (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, trunc_step] at H
  exact tendsto_nhds_unique H (tendsto_finsetSum _ fun a _ =>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun b _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (trunc_tendsto ρ hd hd' _)))))

private theorem evidence_finite (h : Hist) : G.evidence P h ≠ ⊤ :=
  ((finite_evidence_le_one G P h).trans_lt ENNReal.one_lt_top).ne

private theorem evidence_real_le (h : Hist) : e G P h ≤ 1 := by
  simpa only [evidenceReal, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (finite_evidence_le_one G P h)

private theorem evidence_real_pos {h : Hist} (he : 0 < G.evidence P h) : 0 < e G P h :=
  ENNReal.toReal_pos he.ne' (evidence_finite h)

private theorem child_pos {h : Hist} (a : Fin m) {b : Fin n}
    (he : 0 < G.evidence P h) (hb : 0 < q G P h b) :
    0 < G.evidence P (finiteChild G h a b) := by
  apply (ENNReal.toReal_pos_iff.mp ?_).1
  change 0 < e G P (finiteChild G h a b)
  rw [← finite_evidence_step G P h a b]
  exact mul_pos (evidence_real_pos he) hb

private theorem security (p : PMF (Fin m)) {c δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hs : ∀ b, c ≤ avg (row (fun _ : Hist => p) []) (fun a => (G.payoff a b : ℝ)))
    (h : Hist) (he : 0 < G.evidence P h) : c ≤ V G P (fun _ => p) δ h := by
  let ρ : Pol := fun _ => p
  have H (k : ℕ) (u : Hist) (hu : 0 < G.evidence P u) :
      c * (1 - δ ^ k) ≤ trunc G P ρ δ k u := by
    induction k generalizing u with
    | zero => simp [trunc, finiteValue]
    | succ k ih =>
      rw [trunc_step]
      change _ ≤ avg (row ρ u) (fun a => avg (q G P u) (fun b =>
        (1 - δ) * (G.payoff a b : ℝ) + δ * trunc G P ρ δ k (finiteChild G u a b)))
      have ht := predict_sum hm u hu
      calc
        _ = (1 - δ) * c + δ * (c * (1 - δ ^ k)) := by rw [pow_succ]; ring
        _ ≤ avg (q G P u) (fun b => (1 - δ) *
              avg (row ρ u) (fun a => (G.payoff a b : ℝ)) + δ * (c * (1 - δ ^ k))) := by
          rw [← avg_const ht ((1 - δ) * c + δ * (c * (1 - δ ^ k)))]
          exact avg_mono (fun _ => ENNReal.toReal_nonneg) fun b _ =>
            add_le_add_left (mul_le_mul_of_nonneg_left (hs b) (sub_nonneg.mpr hd'.le)) _
        _ = avg (row ρ u) (fun a => avg (q G P u) (fun b =>
            (1 - δ) * (G.payoff a b : ℝ) + δ * (c * (1 - δ ^ k)))) := by
          have hc (b : Fin n) : (1 - δ) *
              avg (row ρ u) (fun a => (G.payoff a b : ℝ)) + δ * (c * (1 - δ ^ k)) =
              avg (row ρ u) (fun a => (1 - δ) * (G.payoff a b : ℝ) +
                δ * (c * (1 - δ ^ k))) := by
            rw [avg_add, avg_scale, avg_const (row_sum ρ u)]
          simp_rw [hc]
          simp only [avg, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ ≤ _ := avg_mono (fun _ => ENNReal.toReal_nonneg) fun a _ =>
          avg_mono (fun _ => ENNReal.toReal_nonneg) fun b hb =>
            add_le_add_right (mul_le_mul_of_nonneg_left (ih _ (child_pos a hu hb)) hd) _
  have ht : Tendsto (fun k : ℕ => c * (1 - δ^k)) atTop (𝓝 c) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').const_sub 1 |>.const_mul c
  exact le_of_tendsto_of_tendsto ht (trunc_tendsto ρ hd hd' h)
    (Eventually.of_forall fun k => H k h he)

private theorem transpose_child {G₂ : PGame n m}
    (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b) (h : Hist) (a : Fin m) (b : Fin n) :
    toP2Gen (finiteChild G h a b) = finiteChild G₂ (toP2Gen h) b a := by
  simp [toP2Gen, finiteChild, percept, ht]

private theorem kernel_dom_pos {ν : FiniteOpponentSemimeasure m n} {w : ℝ≥0∞}
    (D : Dominates G P ν w) : 0 < w.toReal := by
  have hb : w ≤ G.evidence P [] := by simpa [historyMass] using D.2 []
  exact ENNReal.toReal_pos D.1.ne' (ne_top_of_le_ne_top (evidence_finite []) hb)

end Values

private noncomputable def tvPred {m n : ℕ} (G : PGame m n) {Index : Type}
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (h : History (Fin m) (Fin n)) : ℝ :=
  (1 / 2) * ∑ b : Fin n, |(ν.moveMass h b).toReal - G.predictReal P h b|

variable {m n : ℕ}

variable {Index : Type} {G : PGame m n}
variable {P : FiniteSemimeasurePrior m n Index}
variable {ν : FiniteOpponentSemimeasure m n} {policy : Policy (Fin m) (Fin n)} {δ : ℝ}

private noncomputable def move (ν : FiniteOpponentSemimeasure m n) (h : History (Fin m) (Fin n)) (b : Fin n) :=
  (ν.moveMass h b).toReal

private theorem move_sum (hν : IsMeasureKernel ν) (h : History (Fin m) (Fin n)) :
    ∑ b, move ν h b = 1 := by
  simp only [move]
  have hfinite (b : Fin n) : ν.moveMass h b ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans (ν.mass_le_one h))
  rw [← ENNReal.toReal_sum (fun b _ => hfinite b), hν h, ENNReal.toReal_one]


private theorem compare_prediction (hν : IsMeasureKernel ν)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) {h : History (Fin m) (Fin n)} (he : 0 < G.evidence P h)
    (f : Fin n → ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
    |avg (G.predictReal P h) f - avg (move ν h) f| ≤ tvPred G P ν h := by
  apply tv _ _ _ _ ((predict_sum hm h he).trans (move_sum hν h).symm) _ hf
  unfold tvPred
  simp only [move, abs_sub_comm (G.predictReal P h _)]
  ring_nf
  exact le_rfl

private noncomputable def valueGap (G : PGame m n)
    (P : FiniteSemimeasurePrior m n Index) (ν : FiniteOpponentSemimeasure m n)
    (policy : Policy (Fin m) (Fin n)) (δ : ℝ) (h : History (Fin m) (Fin n)) :=
  |G.normalizedValue P policy δ h - G.normalizedValue (pointPriorOf ν) policy δ h|

namespace Energy

-- Generalize the stopped-outcome argument from StoppingEnergy to bounded game payoffs.
local notation "Prior" => FiniteSemimeasurePrior m n
local notation "Hist" => History (Fin m) (Fin n)
local notation "Pol" => Policy (Fin m) (Fin n)

private noncomputable def conditional (G : PGame m n) (P : Prior Index) (policy : Pol) (h : Hist)
    (a : Fin m) (b : Fin n) : ℝ := (policy h a).toReal * G.predictReal P h b

private theorem conditional_sum (P : Prior Index) (policy : Pol) (h : Hist)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (he : 0 < G.evidence P h) :
    ∑ a, ∑ b, conditional G P policy h a b = 1 := by
  simp only [conditional, ← Finset.mul_sum, predict_sum hm h he, mul_one,
    finite_policy_toReal_sum]

private abbrev Outcome (m n : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => (Fin m × Fin n) × Option (Outcome m n k)

private instance outcomeFintype (k : ℕ) : Fintype (Outcome m n k) := by
  induction k with
  | zero => change Fintype Unit; infer_instance
  | succ k ih => change Fintype ((Fin m × Fin n) × Option (Outcome m n k)); infer_instance

-- At the depth limit the cut outcome pays zero. A stop pays the current stage reward.
private noncomputable def outcomeReward (G : PGame m n) : (k : ℕ) → Outcome m n k → ℝ
  | 0, _ => 0
  | _k + 1, (ab, none) => G.payoff ab.1 ab.2
  | k + 1, (_, some u) => outcomeReward G k u

private noncomputable def stopped (G : PGame m n) (P : Prior Index) (policy : Pol) (δ : ℝ) :
    (k : ℕ) → Hist → Outcome m n k → ℝ
  | 0, _, _ => 1
  | _k + 1, h, (ab, none) => conditional G P policy h ab.1 ab.2 * (1 - δ)
  | k + 1, h, (ab, some u) =>
      conditional G P policy h ab.1 ab.2 * (δ * stopped G P policy δ k (finiteChild G h ab.1 ab.2) u)

private theorem sum_outcome_succ {m n : ℕ} (k : ℕ) (f : Outcome m n (k + 1) → ℝ) :
    ∑ u, f u = ∑ a : Fin m, ∑ b : Fin n, (f ((a, b), none) +
      ∑ u : Outcome m n k, f ((a, b), some u)) := by
  change (∑ u : (Fin m × Fin n) × Option (Outcome m n k), f u) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_option]

private theorem stopped_nonneg (P : Prior Index) (policy : Pol) (hd : 0 ≤ δ) (hd' : δ < 1)
    (k : ℕ) (h : Hist) (u : Outcome m n k) : 0 ≤ stopped G P policy δ k h u := by
  induction k generalizing h with
  | zero => exact zero_le_one
  | succ k ih =>
    obtain ⟨⟨a, b⟩, _ | u⟩ := u
    · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (sub_nonneg.mpr hd'.le)
    · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg hd (ih _ u))

private theorem reward_bounds (k : ℕ) (u : Outcome m n k) :
    0 ≤ outcomeReward G k u ∧ outcomeReward G k u ≤ 1 := by
  induction k with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ k ih =>
    obtain ⟨⟨a, b⟩, _ | u⟩ := u
    · change 0 ≤ (G.payoff a b : ℝ) ∧ (G.payoff a b : ℝ) ≤ 1
      exact ⟨by exact_mod_cast G.payoff_nonneg a b, by exact_mod_cast G.payoff_le_one a b⟩
    · exact ih u

private theorem stopped_sum (P : Prior Index) (policy : Pol) (δ : ℝ)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (k : ℕ) (h : Hist)
    (he : 0 < G.evidence P h) : ∑ u, stopped G P policy δ k h u = 1 := by
  induction k generalizing h with
  | zero => change (∑ _ : Unit, (1 : ℝ)) = 1; simp
  | succ k ih =>
    rw [sum_outcome_succ, ← conditional_sum P policy h hm he]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [stopped, ← Finset.mul_sum, ← mul_add]
    rcases (show 0 ≤ conditional G P policy h a b from
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · have hq : 0 < G.predictReal P h b := pos_of_mul_pos_right hp ENNReal.toReal_nonneg
      rw [ih _ (child_pos a he hq)]
      ring

private theorem stopped_reward (P : Prior Index) (policy : Pol) (δ : ℝ) (k : ℕ) (h : Hist) :
    (∑ u, stopped G P policy δ k h u * outcomeReward G k u) = trunc G P policy δ k h := by
  induction k generalizing h with
  | zero => simp [stopped, outcomeReward, trunc, finiteValue]
  | succ k ih =>
    rw [sum_outcome_succ, trunc_step]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [stopped, outcomeReward, conditional, mul_assoc, ← Finset.mul_sum, ← mul_add]
    rw [ih]

private noncomputable def divergence {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

private theorem pinsker_test {A : Type} [Fintype A] (p q f : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : ∑ i, p i = 1)
    (hqs : ∑ i, q i = 1) (hs : ∀ i, 0 < p i → 0 < q i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ((∑ i, p i * f i) - ∑ i, q i * f i) ^ 2 ≤ divergence p q / 2 := by
  let e := (Fintype.equivFin A).symm
  have hpin := MergeN.kl_merge_n.1 _ (p ∘ e) (q ∘ e) (fun i => hp _) (fun i => hq _)
    ((e.sum_comp p).trans hps) ((e.sum_comp q).trans hqs) (fun i => hs _)
  change ((1 / 2 : ℝ) * ∑ i, |p (e i) - q (e i)|) ^ 2 ≤
    (∑ i, p (e i) * Real.log (p (e i) / q (e i))) / 2 at hpin
  rw [e.sum_comp (fun i => |p i - q i|),
    e.sum_comp (fun i => p i * Real.log (p i / q i))] at hpin
  have ht := tv p q f ((1 / 2) * ∑ i, |p i - q i|) (hps.trans hqs.symm)
    (by ring_nf; exact le_rfl) hf
  rw [← sq_abs ((∑ i, p i * f i) - ∑ i, q i * f i)]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans hpin

private theorem log_branch {x y s t : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hxy : 0 < x → 0 < y) (hst : 0 < s → 0 < t) :
    (x * s) * Real.log ((x * s) / (y * t)) =
      s * (x * Real.log (x / y)) + x * (s * Real.log (s / t)) := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx]
  rcases hs.eq_or_lt with hs | hs
  · simp [← hs]
  rw [mul_div_mul_comm, Real.log_mul (div_pos hx (hxy hx)).ne' (div_pos hs (hst hs)).ne']
  ring

private theorem stop_branch {A : Type} [Fintype A] (p q : A → ℝ) {x y δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ < 1) (hx : 0 ≤ x)
    (hxy : 0 < x → 0 < y)
    (hp : ∀ i, 0 ≤ p i) (hps : 0 < x → ∑ i, p i = 1)
    (hs : 0 < x → ∀ i, 0 < p i → 0 < q i) :
    (x * (1 - δ)) * Real.log ((x * (1 - δ)) / (y * (1 - δ))) +
      (∑ i, (x * (δ * p i)) * Real.log ((x * (δ * p i)) / (y * (δ * q i)))) =
      x * Real.log (x / y) + δ * (x * divergence p q) := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx]
  rw [log_branch hx.le (sub_nonneg.mpr hd'.le) hxy (fun h => h)]
  simp only [div_self (sub_pos.mpr hd').ne', Real.log_one, mul_zero, add_zero]
  have hterm (i : A) :
      (x * (δ * p i)) * Real.log ((x * (δ * p i)) / (y * (δ * q i))) =
        (δ * p i) * (x * Real.log (x / y)) + x * (δ * (p i * Real.log (p i / q i))) := by
    rw [log_branch hx.le (mul_nonneg hd (hp i)) hxy
      (fun hi => mul_pos (pos_of_mul_pos_left hi (hp i)) (hs hx i (pos_of_mul_pos_right hi hd))),
      log_branch hd (hp i) (fun h => h) (hs hx i)]
    by_cases hz : δ = 0
    · simp [hz]
    · simp [div_self hz, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hps hx,
    mul_one, ← Finset.mul_sum, ← Finset.mul_sum, divergence]
  ring

private theorem dom_evidence {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    {h : Hist} (hh : 0 < G.historyMass ν h) : 0 < G.evidence P h :=
  (ENNReal.mul_pos hdom.1.ne' hh.ne').trans_le (hdom.2 h)

private theorem true_evidence {h : Hist} (hh : 0 < G.historyMass ν h) :
    0 < G.evidence (pointPriorOf ν) h := by simpa only [point_evidence] using hh

private noncomputable def stepWeight (ν : FiniteOpponentSemimeasure m n) (policy : Pol)
    (h : Hist) (a : Fin m) (b : Fin n) : ℝ := row policy h a * move ν h b

private theorem true_weight {h : Hist} (hh : 0 < G.historyMass ν h) (a : Fin m) (b : Fin n) :
    conditional G (pointPriorOf ν) policy h a b = stepWeight ν policy h a b := by
  rw [conditional, stepWeight, row, move, point_predict hh b]

private theorem true_child {h : Hist} (hh : 0 < G.historyMass ν h)
    {a : Fin m} {b : Fin n} (hx : 0 < stepWeight ν policy h a b) :
    0 < G.historyMass ν (finiteChild G h a b) := by
  have hb : 0 < (ν.moveMass h b).toReal := pos_of_mul_pos_right hx ENNReal.toReal_nonneg
  rw [mass_step]
  exact ENNReal.mul_pos hh.ne' (ENNReal.toReal_pos_iff.mp hb).1.ne'

private theorem step_support {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    {h : Hist} (hh : 0 < G.historyMass ν h) {a : Fin m} {b : Fin n}
    (hx : 0 < stepWeight ν policy h a b) : 0 < conditional G P policy h a b := by
  have he := evidence_real_pos
    (dom_evidence hdom (true_child hh hx))
  rw [← finite_evidence_step G P h a b] at he
  exact mul_pos (pos_of_mul_pos_left hx ENNReal.toReal_nonneg)
    (pos_of_mul_pos_right he ENNReal.toReal_nonneg)

private theorem stopped_support {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    (hd : 0 ≤ δ) (k : ℕ) {h : Hist} (hh : 0 < G.historyMass ν h) (u : Outcome m n k)
    (hu : 0 < stopped G (pointPriorOf ν) policy δ k h u) : 0 < stopped G P policy δ k h u := by
  induction k generalizing h with
  | zero => exact zero_lt_one
  | succ k ih =>
    obtain ⟨⟨a, b⟩, _ | u⟩ := u
    · simp only [stopped, true_weight hh] at hu ⊢
      have hx : 0 < stepWeight ν policy h a b := by
        rcases (show 0 ≤ stepWeight ν policy h a b from
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
        · rw [← hz, zero_mul] at hu
          exact (lt_irrefl _ hu).elim
        · exact hp
      exact mul_pos (step_support hdom hh hx)
        (pos_of_mul_pos_right hu hx.le)
    · simp only [stopped, true_weight hh] at hu ⊢
      have hx : 0 < stepWeight ν policy h a b := by
        rcases (show 0 ≤ stepWeight ν policy h a b from
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
        · rw [← hz, zero_mul] at hu
          exact (lt_irrefl _ hu).elim
        · exact hp
      have hc := pos_of_mul_pos_right hu hx.le
      have hy := pos_of_mul_pos_right hc hd
      exact mul_pos (step_support hdom hh hx)
        (mul_pos (pos_of_mul_pos_left hc hy.le) (ih (true_child hh hx) u hy))

private noncomputable def expect (G : PGame m n) (ν : FiniteOpponentSemimeasure m n) (policy : Pol)
    (f : Hist → ℝ) (h : Hist) : ℝ :=
  ∑ a, ∑ b, stepWeight ν policy h a b * f (finiteChild G h a b)

private noncomputable def stageKL (G : PGame m n) (P : Prior Index) (ν : FiniteOpponentSemimeasure m n)
    (policy : Pol) (h : Hist) : ℝ :=
  ∑ a, ∑ b, stepWeight ν policy h a b *
    Real.log (stepWeight ν policy h a b / conditional G P policy h a b)

private noncomputable def discountedKL (G : PGame m n) (P : Prior Index) (ν : FiniteOpponentSemimeasure m n)
    (policy : Pol) (δ : ℝ) : ℕ → Hist → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun h => stageKL G P ν policy h + δ * expect G ν policy (discountedKL G P ν policy δ k) h

private theorem stopped_kl {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    (hν : IsMeasureKernel ν) (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ)
    (h : Hist) (hh : 0 < G.historyMass ν h) :
    divergence (stopped G (pointPriorOf ν) policy δ k h) (stopped G P policy δ k h) =
      discountedKL G P ν policy δ k h := by
  induction k generalizing h with
  | zero =>
    change (∑ _ : Unit, (1 : ℝ) * Real.log (1 / 1)) = 0
    simp
  | succ k ih =>
    rw [divergence, sum_outcome_succ]
    change _ = stageKL G P ν policy h + δ * expect G ν policy (discountedKL G P ν policy δ k) h
    unfold stageKL expect
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, stopped, true_weight hh]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    let u := finiteChild G h a b
    have hnon : 0 ≤ stepWeight ν policy h a b :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [stop_branch (stopped G (pointPriorOf ν) policy δ k u) (stopped G P policy δ k u)
      hd hd' hnon (step_support hdom hh) (stopped_nonneg _ _ hd hd' k u)
      (fun hx => stopped_sum _ _ _ (fun _ => hν) k u (true_evidence (true_child hh hx)))
      (fun hx => stopped_support hdom hd k (true_child hh hx))]
    rcases hnon.eq_or_lt with hz | hp
    · simp [← hz]
    · rw [ih _ (true_child hh hp)]

private theorem trunc_gap {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ) (h : Hist) (hh : 0 < G.historyMass ν h) :
    (trunc G P policy δ k h - trunc G (pointPriorOf ν) policy δ k h) ^ 2 ≤
      discountedKL G P ν policy δ k h / 2 := by
  have hp := pinsker_test (stopped G (pointPriorOf ν) policy δ k h) (stopped G P policy δ k h)
    (outcomeReward G k) (stopped_nonneg _ _ hd hd' k h) (stopped_nonneg _ _ hd hd' k h)
    (stopped_sum _ _ _ (fun _ => hν) k h (true_evidence hh))
    (stopped_sum _ _ _ hP k h (dom_evidence hdom hh)) (stopped_support hdom hd k hh)
    (reward_bounds k)
  rw [stopped_reward, stopped_reward, stopped_kl hdom hν hd hd' k h hh] at hp
  convert hp using 1
  ring

private theorem expect_mono {f g : Hist → ℝ} {h : Hist}
    (hle : ∀ a b, 0 < stepWeight ν policy h a b → f (finiteChild G h a b) ≤ g (finiteChild G h a b)) :
    expect G ν policy f h ≤ expect G ν policy g h := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rcases (show 0 ≤ stepWeight ν policy h a b from
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (hle a b hp) hp.le

private theorem path_mono {Good : Hist → Prop}
    (hchild : ∀ h a b, Good h → 0 < stepWeight ν policy h a b → Good (finiteChild G h a b))
    {f g : Hist → ℝ} (hle : ∀ h, Good h → f h ≤ g h) (k : ℕ) (h : Hist) (hh : Good h) :
    pathSum G ν policy f k h ≤ pathSum G ν policy g k h := by
  induction k generalizing h with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_le_add (hle h hh) (expect_mono fun a b hp => ih _ (hchild h a b hh hp))

private theorem expect_linear (c d : ℝ) (f g : Hist → ℝ) (h : Hist) :
    expect G ν policy (fun j => c * f j + d * g j) h =
      c * expect G ν policy f h + d * expect G ν policy g h := by
  simp only [expect, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem path_linear (c d : ℝ) (f g : Hist → ℝ) (k : ℕ) (h : Hist) :
    pathSum G ν policy (fun j => c * f j + d * g j) k h =
      c * pathSum G ν policy f k h + d * pathSum G ν policy g k h := by
  induction k generalizing h with
  | zero => simp [pathSum]
  | succ k ih =>
    change c * f h + d * g h +
        expect G ν policy (pathSum G ν policy (fun j => c * f j + d * g j) k) h =
      c * (f h + expect G ν policy (pathSum G ν policy f k) h) +
        d * (g h + expect G ν policy (pathSum G ν policy g k) h)
    rw [funext ih, expect_linear]
    ring

private theorem path_scale (c : ℝ) (f : Hist → ℝ) (k : ℕ) (h : Hist) :
    pathSum G ν policy (fun j => c * f j) k h = c * pathSum G ν policy f k h := by
  simpa only [zero_mul, add_zero] using path_linear (ν := ν) (policy := policy) c 0 f f k h

private theorem path_expect (f : Hist → ℝ) (k : ℕ) (h : Hist) :
    pathSum G ν policy (expect G ν policy f) k h = expect G ν policy (pathSum G ν policy f k) h := by
  induction k generalizing h with
  | zero => simp [expect, pathSum]
  | succ k ih =>
    change expect G ν policy f h + expect G ν policy (pathSum G ν policy (expect G ν policy f) k) h =
      expect G ν policy (fun j => f j + expect G ν policy (pathSum G ν policy f k) j) h
    rw [funext ih]
    simpa only [one_mul] using
      (expect_linear (ν := ν) (policy := policy) 1 1 f (expect G ν policy (pathSum G ν policy f k)) h).symm

private theorem path_tendsto {f : ℕ → Hist → ℝ} {g : Hist → ℝ}
    (hf : ∀ h, Tendsto (fun n => f n h) atTop (nhds (g h))) (k : ℕ) (h : Hist) :
    Tendsto (fun n => pathSum G ν policy (f n) k h) atTop (nhds (pathSum G ν policy g k h)) := by
  induction k generalizing h with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    refine (hf h).add ?_
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (ih (finiteChild G h a b)).const_mul _

private noncomputable def potential (G : PGame m n) (P : Prior Index) (ν : FiniteOpponentSemimeasure m n)
    (w : ℝ≥0∞) (h : Hist) : ℝ :=
  Real.log (evidenceReal G P h / (w.toReal * (G.historyMass ν h).toReal))

private theorem true_mass_pos {h : Hist} (hh : 0 < G.historyMass ν h) :
    0 < (G.historyMass ν h).toReal :=
  ENNReal.toReal_pos hh.ne' ((finite_historyMass_le_one G ν h).trans_lt ENNReal.one_lt_top).ne

private theorem potential_nonneg {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    {h : Hist} (hh : 0 < G.historyMass ν h) : 0 ≤ potential G P ν w h :=
  Real.log_nonneg ((le_div_iff₀ (mul_pos
    (kernel_dom_pos hdom) (true_mass_pos hh))).2
      (by
        rw [one_mul, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (evidence_finite h) (hdom.2 h)))

private theorem potential_step {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    (hν : IsMeasureKernel ν) (h : Hist) (hh : 0 < G.historyMass ν h) :
    stageKL G P ν policy h + expect G ν policy (potential G P ν w) h = potential G P ν w h := by
  have hw := kernel_dom_pos hdom
  have he := evidence_real_pos (dom_evidence hdom hh)
  have heach (a : Fin m) (b : Fin n) (hx : 0 < stepWeight ν policy h a b) :
      Real.log (stepWeight ν policy h a b / conditional G P policy h a b) +
        potential G P ν w (finiteChild G h a b) = potential G P ν w h := by
    have hr : 0 < (policy h a).toReal := pos_of_mul_pos_left hx ENNReal.toReal_nonneg
    have hp : 0 < (ν.moveMass h b).toReal := pos_of_mul_pos_right hx ENNReal.toReal_nonneg
    have hq : 0 < G.predictReal P h b :=
      pos_of_mul_pos_right (step_support hdom hh hx) ENNReal.toReal_nonneg
    rw [stepWeight, row, move, conditional, mul_div_mul_left _ _ hr.ne']
    unfold potential
    rw [← finite_evidence_step G P h a b, mass_step, ENNReal.toReal_mul,
      ← Real.log_mul (div_pos hp hq).ne'
        (div_pos (mul_pos he hq) (mul_pos hw (mul_pos (true_mass_pos hh) hp))).ne']
    congr 1
    field_simp [hw.ne', (true_mass_pos hh).ne', hp.ne', hq.ne']
  have htotal : ∑ a, ∑ b, stepWeight ν policy h a b = 1 := by
    simp_rw [← true_weight hh]
    exact conditional_sum _ _ _ (fun _ => hν) (true_evidence hh)
  unfold stageKL expect
  simp only [← Finset.sum_add_distrib, ← mul_add]
  calc
    _ = ∑ a, ∑ b, stepWeight ν policy h a b * potential G P ν w h := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rcases (show 0 ≤ stepWeight ν policy h a b from
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [heach a b hp]
    _ = _ := by simp only [← Finset.sum_mul, htotal, one_mul]

private theorem kl_budget {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    (hν : IsMeasureKernel ν) (k : ℕ) (h : Hist) (hh : 0 < G.historyMass ν h) :
    pathSum G ν policy (stageKL G P ν policy) k h ≤ potential G P ν w h := by
  induction k generalizing h with
  | zero => exact potential_nonneg hdom hh
  | succ k ih =>
    change stageKL G P ν policy h + expect G ν policy (pathSum G ν policy (stageKL G P ν policy) k) h ≤ _
    have hnext : expect G ν policy (pathSum G ν policy (stageKL G P ν policy) k) h ≤
        expect G ν policy (potential G P ν w) h := by
      exact expect_mono (ν := ν) (policy := policy) (h := h)
        (f := pathSum G ν policy (stageKL G P ν policy) k) (g := potential G P ν w)
        (fun a b hp => ih (finiteChild G h a b) (true_child (policy := policy) (a := a) (b := b) hh hp))
    calc
      _ ≤ stageKL G P ν policy h + expect G ν policy (potential G P ν w) h :=
        add_le_add le_rfl hnext
      _ = potential G P ν w h := potential_step (policy := policy) hdom hν h hh

private theorem nil_mass (ν : FiniteOpponentSemimeasure m n) : G.historyMass ν [] = 1 := by
  simp [historyMass]

private theorem nil_potential {w : ℝ≥0∞} (hdom : Dominates G P ν w) :
    potential G P ν w [] ≤ Real.log (1 / w.toReal) := by
  have hw := kernel_dom_pos hdom
  have he := evidence_real_pos
    (dom_evidence hdom (h := []) (by simp [nil_mass]))
  simp only [potential, nil_mass, ENNReal.toReal_one, mul_one]
  exact Real.log_le_log (div_pos he hw)
    (div_le_div_of_nonneg_right
      (evidence_real_le []) hw.le)

private theorem simulation_energy {w : ℝ≥0∞} (hdom : Dominates G P ν w)
    (hν : IsMeasureKernel ν) (hP : ∀ i, IsMeasureKernel (P.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1) (k : ℕ) :
    pathSum G ν policy (fun h => valueGap G P ν policy δ h ^ 2) k [] ≤
      Real.log (1 / w.toReal) / (2 * (1 - δ)) := by
  let L := Real.log (1 / w.toReal)
  let K := discountedKL G P ν policy δ
  have hh : 0 < G.historyMass ν [] := by simp [nil_mass]
  have hL : 0 ≤ L := (potential_nonneg hdom hh).trans (nil_potential hdom)
  have hb : 0 < 1 - δ := sub_pos.mpr hd'
  have hK (n : ℕ) (h : Hist) (hh : 0 < G.historyMass ν h) : 0 ≤ K n h := by
    have ht := trunc_gap (policy := policy) hdom hν hP hd hd' n h hh
    change _ ≤ K n h / 2 at ht
    linarith only [ht, sq_nonneg (trunc G P policy δ n h - trunc G (pointPriorOf ν) policy δ n h)]
  -- Moving the expectation through the path sum shifts the starting time by one.
  -- Each shifted path sum can still use the same uniform KL budget.
  have hbulk (n j : ℕ) : pathSum G ν policy (K n) j [] ≤ L / (1 - δ) := by
    induction n generalizing j with
    | zero =>
      have hz (h : Hist) (j : ℕ) : pathSum G ν policy (K 0) j h = 0 := by
        induction j generalizing h with
        | zero => rfl
        | succ j ih =>
          change K 0 h + expect G ν policy (pathSum G ν policy (K 0) j) h = 0
          rw [funext ih]
          simp [K, discountedKL, expect]
      rw [hz]
      exact div_nonneg hL hb.le
    | succ n ih =>
      change pathSum G ν policy (fun h => stageKL G P ν policy h + δ * expect G ν policy (K n) h) j [] ≤ _
      have hlin := path_linear (G := G) (ν := ν) (policy := policy) 1 δ (stageKL G P ν policy)
        (expect G ν policy (K n)) j []
      simp only [one_mul] at hlin
      rw [hlin, path_expect]
      have htail : expect G ν policy (pathSum G ν policy (K n) j) [] ≤
          pathSum G ν policy (K n) (j + 1) [] :=
        le_add_of_nonneg_left (hK n [] hh)
      have hbase := (kl_budget (policy := policy) hdom hν j [] hh).trans (nil_potential hdom)
      calc
        _ ≤ L + δ * (L / (1 - δ)) :=
          add_le_add hbase (mul_le_mul_of_nonneg_left (htail.trans (ih (j + 1))) hd)
        _ = _ := by field_simp [hb.ne']; ring
  -- At a fixed outer horizon, the path sum is a finite sum of truncation gaps.
  have hfinite (n : ℕ) :
      pathSum G ν policy (fun h => (trunc G P policy δ n h -
        trunc G (pointPriorOf ν) policy δ n h) ^ 2) k [] ≤ L / (2 * (1 - δ)) := by
    calc
      _ ≤ pathSum G ν policy (fun h => (1 / 2) * K n h) k [] := by
        refine path_mono (Good := fun h => 0 < G.historyMass ν h)
          (fun h a b hgood hp => true_child hgood hp) (fun h hgood => ?_) k [] hh
        simpa [div_eq_mul_inv, mul_comm] using trunc_gap (policy := policy) hdom hν hP hd hd' n h hgood
      _ = (1 / 2) * pathSum G ν policy (K n) k [] := path_scale _ _ _ _
      _ ≤ (1 / 2) * (L / (1 - δ)) :=
        mul_le_mul_of_nonneg_left (hbulk n k) (by norm_num)
      _ = _ := by rw [div_mul_eq_div_div]; ring
  apply le_of_tendsto (path_tendsto (ν := ν) (policy := policy) (f := fun n h =>
    (trunc G P policy δ n h - trunc G (pointPriorOf ν) policy δ n h) ^ 2) (g := fun h =>
    valueGap G P ν policy δ h ^ 2) ?_ k []) (Eventually.of_forall hfinite)
  intro h
  simpa only [valueGap, sq_abs] using
    ((trunc_tendsto (G := G) (P := P) policy hd hd' h).sub
      (trunc_tendsto (G := G) (P := pointPriorOf ν) policy hd hd' h)).pow 2

private theorem prediction_budget [NeZero m] (hν : IsMeasureKernel ν)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) {w : ℝ≥0∞}
    (dom : Dominates G P ν w) (k : ℕ) :
    pathSum G ν policy (fun h => tvPred G P ν h ^ 2) k [] ≤ Real.log (1 / w.toReal) / 2 := by
  have hh : 0 < G.historyMass ν [] := by simp [nil_mass]
  have hpoint (h : Hist) (hh : 0 < G.historyMass ν h) :
      tvPred G P ν h ^ 2 ≤ 1 / 2 * stageKL G P ν policy h := by
    let p := move ν h
    let q := G.predictReal P h
    have hs (b : Fin n) (hb : 0 < p b) : 0 < q b := by
      have hchild : 0 < G.historyMass ν (finiteChild G h 0 b) := by
        rw [mass_step]
        exact ENNReal.mul_pos hh.ne' (ENNReal.toReal_pos_iff.mp hb).1.ne'
      have he := evidence_real_pos (dom_evidence dom hchild)
      rw [← finite_evidence_step G P h 0 b] at he
      exact pos_of_mul_pos_right he ENNReal.toReal_nonneg
    have hKL : stageKL G P ν policy h = ∑ b, p b * Real.log (p b / q b) := by
      unfold stageKL
      calc
        _ = ∑ a : Fin m, row policy h a * ∑ b, p b * Real.log (p b / q b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          change (row policy h a * p b) * Real.log
            ((row policy h a * p b) / (row policy h a * q b)) =
              row policy h a * (p b * Real.log (p b / q b))
          by_cases ha : row policy h a = 0
          · simp [ha]
          · rw [mul_div_mul_left _ _ ha, mul_assoc]
        _ = _ := by rw [← Finset.sum_mul, row_sum, one_mul]
    rw [hKL, one_div, inv_mul_eq_div]
    exact MergeN.kl_merge_n.1 n p q (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) (move_sum hν h) (predict_sum hm h (dom_evidence dom hh)) hs
  calc
    _ ≤ pathSum G ν policy (fun h => 1 / 2 * stageKL G P ν policy h) k [] :=
      path_mono (Good := fun h => 0 < G.historyMass ν h)
        (fun _ _ _ hgood hp => true_child hgood hp) hpoint k [] hh
    _ = 1 / 2 * pathSum G ν policy (stageKL G P ν policy) k [] := path_scale _ _ _ _
    _ ≤ _ := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        ((kl_budget dom hν k [] hh).trans (nil_potential dom)) (by norm_num)

end Energy

open Energy (expect path_linear prediction_budget)

variable [NeZero m] [NeZero n]

private def Good (G : PGame m n) (ν : FiniteOpponentSemimeasure m n)
    (policy : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) : Prop :=
  0 < policy.historyMass h ∧ 0 < G.historyMass ν h

omit [NeZero m] [NeZero n] in
private theorem good_nil : Good G ν policy [] := by
  simp [Good, historyMass, Policy.historyMass]

omit [NeZero m] [NeZero n] in
private theorem good_child {h : History (Fin m) (Fin n)} (hh : Good G ν policy h) (a : Fin m) (b : Fin n)
    (ha : 0 < row policy h a) (hb : 0 < move ν h b) : Good G ν policy (finiteChild G h a b) := by
  unfold Good
  rw [policy_step, mass_step]
  exact ⟨ENNReal.mul_pos hh.1.ne' (ENNReal.toReal_pos_iff.mp ha).1.ne',
    ENNReal.mul_pos hh.2.ne' (ENNReal.toReal_pos_iff.mp hb).1.ne'⟩

omit [NeZero m] [NeZero n] in
private theorem good_evidence {w : ℝ≥0∞} (dom : Dominates G P ν w)
    {h : History (Fin m) (Fin n)} (hh : Good G ν policy h) : 0 < G.evidence P h :=
  (ENNReal.mul_pos dom.1.ne' hh.2.ne').trans_le (dom.2 h)

omit [NeZero m] [NeZero n] in
private theorem measure_policy (ρ : Policy (Fin m) (Fin n)) : IsMeasureKernel (p1AsOppGen ρ) := fun h => by
  simpa [p1AsOppGen, tsum_fintype] using (ρ (fromP2Gen h)).tsum_coe

omit [NeZero m] [NeZero n] in
private theorem move_transpose (ρ : Policy (Fin m) (Fin n)) (h : History (Fin m) (Fin n)) (a : Fin m) :
    move (p1AsOppGen ρ) (toP2Gen h) a = row ρ h a := by
  simp [move, p1AsOppGen, from_to, row]

omit [NeZero m] [NeZero n] in
private theorem move_policy (σ : Policy (Fin n) (Fin m)) (h : History (Fin m) (Fin n)) (b : Fin n) :
    move (p1AsOppGen σ) h b = row σ (toP2Gen h) b := rfl

variable {G₂ : PGame n m}

omit [NeZero m] [NeZero n] in
private theorem transpose_expect (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    (ρ : Policy (Fin m) (Fin n)) (σ : Policy (Fin n) (Fin m)) (f : History (Fin n) (Fin m) → ℝ) (h : History (Fin m) (Fin n)) :
    expect G₂ (p1AsOppGen ρ) σ f (toP2Gen h) =
      expect G (p1AsOppGen σ) ρ (f ∘ toP2Gen) h := by
  simp only [expect, Energy.stepWeight, move_policy σ, move_transpose, Function.comp_apply, transpose_child ht]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [NeZero m] [NeZero n] in
private theorem transpose_path (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    (ρ : Policy (Fin m) (Fin n)) (σ : Policy (Fin n) (Fin m)) (f : History (Fin n) (Fin m) → ℝ) (k : ℕ) (h : History (Fin m) (Fin n)) :
    pathSum G₂ (p1AsOppGen ρ) σ f k (toP2Gen h) =
      pathSum G (p1AsOppGen σ) ρ (f ∘ toP2Gen) k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    change f (toP2Gen h) + expect G₂ (p1AsOppGen ρ) σ
        (pathSum G₂ (p1AsOppGen ρ) σ f k) (toP2Gen h) =
      f (toP2Gen h) + expect G (p1AsOppGen σ) ρ
        (pathSum G (p1AsOppGen σ) ρ (f ∘ toP2Gen) k) h
    rw [transpose_expect ht, show pathSum G₂ (p1AsOppGen ρ) σ f k ∘ toP2Gen =
      pathSum G (p1AsOppGen σ) ρ (f ∘ toP2Gen) k from funext ih]

omit [NeZero m] [NeZero n] in
private theorem consistent_of_pos {ν : FiniteOpponentSemimeasure m n} {h : History (Fin m) (Fin n)}
    (hh : 0 < G.historyMass ν h) : (∀ x ∈ h, x.2.reward = G.payoff x.1 x.2.observation) := by
  induction h using List.reverseRecOn with
  | nil => simp []
  | append_singleton h x ih =>
    rw [historyMass, List.reverseRecOn_concat] at hh
    by_cases he : x.2.reward = G.payoff x.1 x.2.observation
    · have hp : 0 < G.historyMass ν h := (ENNReal.mul_pos_iff.mp hh).1
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact ih hp y hy
      · simpa only [List.mem_singleton.mp hy] using he
    · simp [percept, he] at hh

-- The support condition supplies reward consistency for the coordinate change.
omit [NeZero m] [NeZero n] in
private theorem transpose_masses (policy : Policy (Fin m) (Fin n)) (σ : Policy (Fin n) (Fin m))
    (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b) (h : History (Fin m) (Fin n))
    (hc : (∀ x ∈ h, x.2.reward = G.payoff x.1 x.2.observation)) :
    G.historyMass (p1AsOppGen σ) h = σ.historyMass (toP2Gen h) ∧
    G₂.historyMass (p1AsOppGen policy) (toP2Gen h) = policy.historyMass h := by
  induction h using List.reverseRecOn with
  | nil => simp [historyMass, Policy.historyMass, toP2Gen]
  | append_singleton h x ih =>
    obtain ⟨a, b, r⟩ := x
    have hr : r = G.payoff a b := hc (a, ⟨b, r⟩) (by simp)
    subst r
    have hc' : (∀ x ∈ h, x.2.reward = G.payoff x.1 x.2.observation) := fun y hy => hc y (List.mem_append_left _ hy)
    obtain ⟨h₁, h₂⟩ := ih hc'
    change G.historyMass (p1AsOppGen σ) (finiteChild G h a b) =
        σ.historyMass (toP2Gen (finiteChild G h a b)) ∧
      G₂.historyMass (p1AsOppGen policy) (toP2Gen (finiteChild G h a b)) =
        policy.historyMass (finiteChild G h a b)
    rw [transpose_child ht, mass_step, mass_step, policy_step, policy_step, h₁, h₂]
    simp [p1AsOppGen, from_to, show fromP2Gen h = toP2Gen h from rfl]

omit [NeZero m] [NeZero n] in
private theorem transpose_good (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    {ρ : Policy (Fin m) (Fin n)} {σ : Policy (Fin n) (Fin m)} {h : History (Fin m) (Fin n)} (hh : Good G (p1AsOppGen σ) ρ h) :
    Good G₂ (p1AsOppGen ρ) σ (toP2Gen h) := by
  have hm := transpose_masses ρ σ ht h (consistent_of_pos hh.2)
  exact ⟨hm.1 ▸ hh.2, hm.2.symm ▸ hh.1⟩

omit [NeZero m] [NeZero n] in
private theorem expect_const (hν : IsMeasureKernel ν) (c : ℝ) (h : History (Fin m) (Fin n)) :
    expect G ν policy (fun _ => c) h = c := by
  simp only [expect, Energy.stepWeight, ← Finset.sum_mul, ← Finset.mul_sum, move_sum hν h, mul_one, row_sum, one_mul]

-- Both truncated true values use the same path weights and complementary payoffs.
omit [NeZero m] [NeZero n] in
private theorem payoff_complement (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    (a : Fin m) (b : Fin n) : (G₂.payoff b a : ℝ) = 1 - (G.payoff a b : ℝ) := by
  exact_mod_cast ht a b

-- Induct on the shared horizon before taking the discounted limit.
omit [NeZero m] [NeZero n] in
private theorem true_trunc_sum (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    (ρ : Policy (Fin m) (Fin n)) (σ : Policy (Fin n) (Fin m))
    (k : ℕ) (u : History (Fin m) (Fin n)) (hu : Good G (p1AsOppGen σ) ρ u) :
    trunc G (pointPriorOf (p1AsOppGen σ)) ρ δ k u +
      trunc G₂ (pointPriorOf (p1AsOppGen ρ)) σ δ k (toP2Gen u) = 1 - δ ^ k := by
  let T₁ := trunc G (pointPriorOf (p1AsOppGen σ)) ρ δ
  let T₂ := trunc G₂ (pointPriorOf (p1AsOppGen ρ)) σ δ
  change T₁ k u + T₂ k (toP2Gen u) = _
  induction k generalizing u with
  | zero => simp [T₁, T₂, trunc, finiteValue]
  | succ k ih =>
    have hu₂ := transpose_good ht hu
    dsimp only [T₁, T₂]
    rw [trunc_step, trunc_step]
    simp_rw [point_predict hu.2, point_predict hu₂.2, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm (f := fun b a =>
      (σ (toP2Gen u) b).toReal * ((p1AsOppGen ρ).moveMass (toP2Gen u) a).toReal *
      ((1 - δ) * (G₂.payoff b a : ℝ) + δ * T₂ k (finiteChild G₂ (toP2Gen u) b a)))]
    simp only [← transpose_child ht, ← Finset.sum_add_distrib, payoff_complement ht]
    calc
      _ = expect G (p1AsOppGen σ) ρ (fun _ => 1 - δ ^ (k + 1)) u := by
        unfold expect
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        change row ρ u a * move (p1AsOppGen σ) u b *
            ((1 - δ) * (G.payoff a b : ℝ) + δ * T₁ k (finiteChild G u a b)) +
          row σ (toP2Gen u) b * move (p1AsOppGen ρ) (toP2Gen u) a *
            ((1 - δ) * (1 - (G.payoff a b : ℝ)) + δ * T₂ k (toP2Gen (finiteChild G u a b))) =
          row ρ u a * move (p1AsOppGen σ) u b * (1 - δ ^ (k + 1))
        rw [move_policy, move_transpose]
        by_cases ha : row ρ u a = 0
        · simp [ha]
        by_cases hb : row σ (toP2Gen u) b = 0
        · simp [hb]
        have hc := ih _ (good_child hu a b
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha))
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)))
        rw [pow_succ]
        linear_combination (row ρ u a * row σ (toP2Gen u) b * δ) * hc
      _ = _ := expect_const (measure_policy σ) _ _

omit [NeZero m] [NeZero n] in
private theorem true_value_sum (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    (ρ : Policy (Fin m) (Fin n)) (σ : Policy (Fin n) (Fin m)) (hd : 0 ≤ δ) (hd' : δ < 1) (h : History (Fin m) (Fin n))
    (hh : Good G (p1AsOppGen σ) ρ h) :
    G.normalizedValue (pointPriorOf (p1AsOppGen σ)) ρ δ h +
      G₂.normalizedValue (pointPriorOf (p1AsOppGen ρ)) σ δ (toP2Gen h) = 1 := by
  let T₁ := trunc G (pointPriorOf (p1AsOppGen σ)) ρ δ
  let T₂ := trunc G₂ (pointPriorOf (p1AsOppGen ρ)) σ δ
  have hv := (trunc_tendsto (G := G) (P := pointPriorOf (p1AsOppGen σ)) ρ hd hd' h).add
    (trunc_tendsto (G := G₂) (P := pointPriorOf (p1AsOppGen ρ)) σ hd hd' (toP2Gen h))
  have hone : Tendsto (fun k : ℕ => T₁ k h + T₂ k (toP2Gen h)) atTop (𝓝 1) := by
    have hsequence : (fun k : ℕ => T₁ k h + T₂ k (toP2Gen h)) =
        (fun k : ℕ => 1 - δ ^ k) :=
      funext fun k => true_trunc_sum (δ := δ) ht ρ σ k h hh
    rw [hsequence]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').const_sub 1
  exact tendsto_nhds_unique hv hone

omit [NeZero m] [NeZero n] in
private theorem force_stage (p : PMF (Fin m)) {c δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (hm : ∀ i, IsMeasureKernel (P.kernel i))
    (hs : ∀ b, c ≤ ∑ a, (p a).toReal * (G.payoff a b : ℝ))
    (h : History (Fin m) (Fin n)) (he : 0 < G.evidence P h) (a : Fin m) :
    (1 - δ) * avg (G.predictReal P h) (fun b => (G.payoff a b : ℝ)) + δ * c ≤
      G.normalizedValue P (ChronologicalPrior.forceAction (fun _ => p) h a) δ h := by
  classical
  let ρ : Policy (Fin m) (Fin n) := ChronologicalPrior.forceAction (fun _ => p) h a
  let σ : Policy (Fin m) (Fin n) := fun _ => p
  have hc (k : ℕ) (u : History (Fin m) (Fin n)) (hu : h.length < u.length) :
      finiteValue G P ρ δ k u = finiteValue G P σ δ k u := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      have hn : u ≠ h := fun H => (ne_of_gt hu) (congrArg List.length H)
      simp only [finiteValue, ρ, σ, ChronologicalPrior.forceAction, ite_eq_right hn]
      refine Finset.sum_congr rfl fun r _ => congrArg ((p r).toReal * ·) ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ih _ (by simpa using Nat.lt_succ_of_lt hu)]
  have hchild (s : Fin n) :
      G.normalizedValue P ρ δ (finiteChild G h a s) = G.normalizedValue P σ δ (finiteChild G h a s) := by
    unfold PGame.normalizedValue
    simp_rw [hc _ _ (by simp [finiteChild] : h.length < (finiteChild G h a s).length)]
  have hh : ρ h = PMF.pure a := by simp [ρ, ChronologicalPrior.forceAction]
  change _ ≤ G.normalizedValue P ρ δ h
  rw [bellman ρ hd hd', show row ρ h = row (fun _ : History (Fin m) (Fin n) => PMF.pure a) h by
    funext r; simp [row, hh], row_pure]
  simp_rw [hchild, avg_add, avg_scale]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hd
  rw [← avg_const (predict_sum hm h he) c]
  exact avg_mono (fun _ => ENNReal.toReal_nonneg) fun s hp =>
    security p hd hd' hm hs _ (child_pos a he hp)

omit [NeZero m] [NeZero n] in
private theorem regret_bound (hν : IsMeasureKernel ν)
    (hm : ∀ i, IsMeasureKernel (P.kernel i)) (hd : 0 ≤ δ) (hd' : δ < 1)
    (p : PMF (Fin m)) {c ε : ℝ} (hs : ∀ b, c ≤ ∑ a, (p a).toReal * (G.payoff a b : ℝ))
    (opt : EpsOptimalOnPath G P δ ε policy) {h : History (Fin m) (Fin n)}
    (hπ : 0 < policy.historyMass h) (he : 0 < G.evidence P h) (a : Fin m) :
    (1 - δ) * (avg (move ν h) (fun b => (G.payoff a b : ℝ)) - tvPred G P ν h)
        + δ * c ≤ G.normalizedValue (pointPriorOf ν) policy δ h + valueGap G P ν policy δ h + ε := by
  have htv := compare_prediction hν hm he (fun b => (G.payoff a b : ℝ))
    (fun b => ⟨by exact_mod_cast G.payoff_nonneg a b, by exact_mod_cast G.payoff_le_one a b⟩)
  have htest : avg (move ν h) (fun b => (G.payoff a b : ℝ)) - tvPred G P ν h ≤
      avg (G.predictReal P h) (fun b => (G.payoff a b : ℝ)) := by
    linarith only [(abs_le.mp htv).1]
  have hlo := mul_le_mul_of_nonneg_left htest (sub_nonneg.mpr hd'.le)
  have hforce := force_stage p hd hd' hm hs h he a
  have hop := opt h (ChronologicalPrior.forceAction (fun _ => p) h a) hπ he
  have hgap := le_abs_self (G.normalizedValue P policy δ h - G.normalizedValue (pointPriorOf ν) policy δ h)
  change _ ≤ valueGap G P ν policy δ h at hgap
  linarith only [hlo, hforce, hop, hgap]

private theorem local_bound {J : Type} {P₂ : FiniteSemimeasurePrior n m J}
    (π₁ : Policy (Fin m) (Fin n)) (π₂ : Policy (Fin n) (Fin m))
    {v ε₁ ε₂ : ℝ} {w₁ w₂ : ℝ≥0∞}
    (ht : ∀ a b, G₂.payoff b a = 1 - G.payoff a b)
    (p : PMF (Fin m)) (hp : ∀ b, v ≤ ∑ a, (p a).toReal * (G.payoff a b : ℝ))
    (q : PMF (Fin n)) (hq : ∀ a, 1 - v ≤ ∑ b, (q b).toReal * (G₂.payoff b a : ℝ))
    (hm₁ : ∀ i, IsMeasureKernel (P.kernel i)) (hm₂ : ∀ i, IsMeasureKernel (P₂.kernel i))
    (hd : 0 ≤ δ) (hd' : δ < 1)
    (dom₁ : Dominates G P (p1AsOppGen π₂) w₁)
    (dom₂ : Dominates G₂ P₂ (p1AsOppGen π₁) w₂)
    (opt₁ : EpsOptimalOnPath G P δ ε₁ π₁)
    (opt₂ : EpsOptimalOnPath G₂ P₂ δ ε₂ π₂)
    (h : History (Fin m) (Fin n)) (hh : Good G (p1AsOppGen π₂) π₁ h) :
    let b := 1 - δ
    let ν₁ := p1AsOppGen π₂
    let ν₂ := p1AsOppGen π₁
    let g := toP2Gen h
    (max 0 (b * saddleGap G π₁ ν₁ h - ε₁ - ε₂)) ^ 2 ≤
      4 * (b ^ 2 * tvPred G P ν₁ h ^ 2 + 1 * valueGap G P ν₁ π₁ δ h ^ 2) +
      4 * (b ^ 2 * tvPred G₂ P₂ ν₂ g ^ 2 + 1 * valueGap G₂ P₂ ν₂ π₂ δ g ^ 2) := by
  let ν₁ := p1AsOppGen π₂
  let ν₂ := p1AsOppGen π₁
  let d₁ := tvPred G P ν₁
  let d₂ := tvPred G₂ P₂ ν₂
  let D₁ := valueGap G P ν₁ π₁ δ
  let D₂ := valueGap G₂ P₂ ν₂ π₂ δ
  let b := 1 - δ
  have hb : 0 ≤ b := sub_nonneg.mpr hd'.le
  let F (h : History (Fin m) (Fin n)) := max 0 (b * saddleGap G π₁ ν₁ h - ε₁ - ε₂)
  let f₁ (h : History (Fin m) (Fin n)) := b ^ 2 * d₁ h ^ 2 + 1 * D₁ h ^ 2
  let f₂ (h : History (Fin n) (Fin m)) := b ^ 2 * d₂ h ^ 2 + 1 * D₂ h ^ 2
  let g := toP2Gen h
  let r (a : Fin m) := avg (move ν₁ h) (fun c => (G.payoff a c : ℝ))
  let s (c : Fin n) := avg (row π₁ h) (fun a => (G.payoff a c : ℝ))
  let v₁ := G.normalizedValue (pointPriorOf ν₁) π₁ δ h
  let v₂ := G₂.normalizedValue (pointPriorOf ν₂) π₂ δ g
  have hh₂ : Good G₂ ν₂ π₂ g := transpose_good ht hh
  have h₁ (a : Fin m) : b * (r a - d₁ h) + δ * v ≤ v₁ + D₁ h + ε₁ :=
    regret_bound (measure_policy π₂) hm₁ hd hd' p hp opt₁ hh.1
      (good_evidence dom₁ hh) a
  have hcol (c : Fin n) : avg (move ν₂ g) (fun a => (G₂.payoff c a : ℝ)) = 1 - s c := by
    change avg (move (p1AsOppGen π₁) (toP2Gen h)) _ = _
    rw [show move (p1AsOppGen π₁) (toP2Gen h) = row π₁ h from funext (move_transpose π₁ h)]
    simp_rw [payoff_complement ht]
    rw [avg_sub, avg_const (row_sum π₁ h)]
  have h₂ (c : Fin n) : b * ((1 - s c) - d₂ g) + δ * (1 - v) ≤ v₂ + D₂ g + ε₂ := by
    have H := regret_bound (measure_policy π₁) hm₂ hd hd' q hq opt₂
      hh₂.1 (good_evidence dom₂ hh₂) c
    change b * (avg (move ν₂ g) (fun a => (G₂.payoff c a : ℝ)) - d₂ g) + δ * (1 - v) ≤ _ at H
    rwa [hcol] at H
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
  have hv : v₁ + v₂ = 1 := true_value_sum ht π₁ π₂ hd hd' h hh
  have hgap : b * saddleGap G π₁ ν₁ h - ε₁ - ε₂ ≤
      b * d₁ h + b * d₂ g + D₁ h + D₂ g := by
    change b * (Finset.univ.sup' Finset.univ_nonempty r -
      Finset.univ.inf' Finset.univ_nonempty s) - ε₁ - ε₂ ≤ _
    rw [ha, hc]
    have hunit : b + δ = 1 := by dsimp [b]; ring
    linarith only [h₁ a, h₂ c, hv, hunit]
  have hn₁ : 0 ≤ d₁ h := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hn₂ : 0 ≤ d₂ g := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD₁ : 0 ≤ D₁ h := abs_nonneg _
  have hD₂ : 0 ≤ D₂ g := abs_nonneg _
  have hR := add_nonneg (add_nonneg (add_nonneg (mul_nonneg hb hn₁)
    (mul_nonneg hb hn₂)) hD₁) hD₂
  have hF : F h ≤ b * d₁ h + b * d₂ g + D₁ h + D₂ g := max_le hR hgap
  refine (pow_le_pow_left₀ (le_max_left 0 _) hF 2).trans ?_
  change (b * d₁ h + b * d₂ g + D₁ h + D₂ g) ^ 2 ≤
    4 * (b ^ 2 * d₁ h ^ 2 + 1 * D₁ h ^ 2) + 4 * (b ^ 2 * d₂ g ^ 2 + 1 * D₂ g ^ 2)
  nlinarith only [sq_nonneg (b * d₁ h - b * d₂ g), sq_nonneg (b * d₁ h - D₁ h),
    sq_nonneg (b * d₁ h - D₂ g), sq_nonneg (b * d₂ g - D₁ h),
    sq_nonneg (b * d₂ g - D₂ g), sq_nonneg (D₁ h - D₂ g)]

private theorem prove : GenMutualBinvStatement := by
  intro m n _ _ G G₂ v I₁ I₂ P₁ P₂ π₁ π₂ w₁ w₂ δ ε₁ ε₂ ht hp hq hm₁ hm₂ hd hd' dom₁ dom₂ opt₁ opt₂ k
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  let ν₁ := p1AsOppGen π₂
  let ν₂ := p1AsOppGen π₁
  let d₁ := tvPred G P₁ ν₁
  let d₂ := tvPred G₂ P₂ ν₂
  let D₁ := valueGap G P₁ ν₁ π₁ δ
  let D₂ := valueGap G₂ P₂ ν₂ π₂ δ
  let B₁ := Real.log (1 / w₁.toReal) / 2
  let B₂ := Real.log (1 / w₂.toReal) / 2
  let b := 1 - δ
  let F (h : History (Fin m) (Fin n)) := max 0 (b * saddleGap G π₁ ν₁ h - ε₁ - ε₂)
  let f₁ (h : History (Fin m) (Fin n)) := b ^ 2 * d₁ h ^ 2 + 1 * D₁ h ^ 2
  let f₂ (h : History (Fin n) (Fin m)) := b ^ 2 * d₂ h ^ 2 + 1 * D₂ h ^ 2
  have hw₁ := kernel_dom_pos dom₁
  have hw₂ := kernel_dom_pos dom₂
  have hlog : Real.log (1 / w₁.toReal) + Real.log (1 / w₂.toReal) =
      Real.log (1 / (w₁.toReal * w₂.toReal)) := by
    rw [← Real.log_mul (div_pos one_pos hw₁).ne' (div_pos one_pos hw₂).ne']
    congr 1
    rw [div_mul_div_comm, one_mul]
  have budget₁ : pathSum G ν₁ π₁ f₁ k [] ≤ b ^ 2 * B₁ + B₁ / b := by
    rw [show f₁ = fun h => b ^ 2 * d₁ h ^ 2 + 1 * D₁ h ^ 2 from rfl, path_linear, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (prediction_budget (measure_policy π₂) hm₁ dom₁ k) (sq_nonneg _))
      (by
        convert Energy.simulation_energy (policy := π₁) dom₁ (measure_policy π₂) hm₁ hd hd' k using 1
        dsimp [B₁, b]
        rw [div_div])
  have budget₂ : pathSum G₂ ν₂ π₂ f₂ k [] ≤ b ^ 2 * B₂ + B₂ / b := by
    rw [show f₂ = fun h => b ^ 2 * d₂ h ^ 2 + 1 * D₂ h ^ 2 from rfl, path_linear, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (prediction_budget (measure_policy π₁) hm₂ dom₂ k) (sq_nonneg _))
      (by
        convert Energy.simulation_energy (policy := π₂) dom₂ (measure_policy π₁) hm₂ hd hd' k using 1
        dsimp [B₂, b]
        rw [div_div])
  calc
    _ ≤ pathSum G ν₁ π₁ (fun h => 4 * f₁ h + 4 * (f₂ ∘ toP2Gen) h) k [] :=
      Energy.path_mono (fun _ a b hh hw => good_child hh a b
        (pos_of_mul_pos_left hw ENNReal.toReal_nonneg)
        (pos_of_mul_pos_right hw ENNReal.toReal_nonneg))
        (local_bound π₁ π₂ ht p hp q hq hm₁ hm₂ hd hd' dom₁ dom₂ opt₁ opt₂) k [] good_nil
    _ = 4 * pathSum G ν₁ π₁ f₁ k [] + 4 * pathSum G₂ ν₂ π₂ f₂ k [] := by
      rw [path_linear]
      rw [← transpose_path ht π₁ π₂ f₂ k []]
      rfl
    _ ≤ 4 * (b ^ 2 * B₁ + B₁ / b) + 4 * (b ^ 2 * B₂ + B₂ / b) :=
      add_le_add (mul_le_mul_of_nonneg_left budget₁ (by norm_num))
        (mul_le_mul_of_nonneg_left budget₂ (by norm_num))
    _ = _ := by
      change _ = 2 * (b ^ 2 + 1 / b) * _
      rw [← hlog]
      dsimp [B₁, B₂]
      ring

end Proof

theorem mutual_general_binv : GenMutualBinvStatement := Proof.prove

end Paper3.MutualGeneralBinv
